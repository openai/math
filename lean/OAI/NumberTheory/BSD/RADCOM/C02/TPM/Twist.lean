module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Bench
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ledger

/-!
# Restriction monotonicity and tensor subadditivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)
open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {K : Type} [Field K]

section Shuffle

variable {X Y I I' B : Type} (L : Layout (Ray × I) X) (M : Layout (Ray × I) Y)
    (p : Ray → Equiv.Perm B)

lemma shuffle_symm (x : B → X) :
    shuffle L (fun i => (p i).symm) (shuffle L p x) = x := by
  funext b
  refine L.separate fun s => L.trans (shuffle_rel ..) ?_
  simpa using shuffle_rel L p x ((p s.1).symm b) s

def shuffleEquiv : Equiv.Perm (B → X) where
  toFun := shuffle L p
  invFun := shuffle L (fun i => (p i).symm)
  left_inv := shuffle_symm L p
  right_inv := shuffle_symm L (fun i => (p i).symm)

lemma shuffle_map (f : Ray × I → Ray × I') (hf : ∀ s, (f s).1 = s.1) :
    shuffle (L.map f) p = shuffle L p := by
  funext x b
  refine L.separate fun s => ?_
  have h := shuffle_rel (L.map f) p x b (f s) s rfl
  rw [hf] at h
  exact L.trans h (L.symm (shuffle_rel ..))

lemma shuffle_prod (x : B → X × Y) (b : B) :
    shuffle (L.prod M) p x b =
      (shuffle L p (fun b => (x b).1) b, shuffle M p (fun b => (x b).2) b) :=
  (L.prod M).separate fun _ =>
    (L.prod M).trans (shuffle_rel ..)
      ⟨L.symm (shuffle_rel L p (fun b => (x b).1) b _),
        M.symm (shuffle_rel M p (fun b => (x b).2) b _)⟩

lemma shuffle_single {i : Ray} (hL : ∀ s ∈ L.supp, s.1 = i) (x : B → X) (b : B) :
    shuffle L p x b = x (p i b) := by
  refine L.separate fun s => ?_
  by_cases hs : s ∈ L.supp
  · rw [← hL s hs]; exact shuffle_rel ..
  · exact L.rel_of_notMem hs ..

variable [Fintype B]

lemma shuffle_pure (x : B → X) {f : X → K} (hf : L.Pure f) :
    ∏ b, f (shuffle L p x b) = ∏ b, f (x b) := by
  obtain ⟨s,c,g,hg,e⟩ := hf
  simp only [e,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ =>
    Fintype.prod_equiv (p i.1) _ _ (fun _ => hg i _ _ (shuffle_rel ..))

lemma shuffle_kernel (x : B → X) (y : B → Y) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    ∏ b, f (shuffle L p x b, shuffle M p y b) = ∏ b, f (x b, y b) := by
  simpa only [shuffle_prod] using shuffle_pure _ p (fun b => (x b, y b)) hf

lemma shuffle_eval [Fintype X] {T : X → K} {U : Y → K} {f : X × Y → K}
    (hf : (L.prod M).Pure f) (h : ∀ y, U y = ∑ x, T x * f (x,y))
    (y : B → Y) :
    ∏ b, U (shuffle M p y b) =
      ∑ x : B → X, (∏ b, T (shuffle L p x b)) * ∏ b, f (x b,y b) := by
  simp only [h, Fintype.prod_sum, Finset.prod_mul_distrib]
  symm
  refine Fintype.sum_equiv (shuffleEquiv L p) _ _ fun x => ?_
  rw [← shuffle_kernel _ _ p x y hf]
  rfl

end Shuffle

variable {S : Type}

namespace Ice

variable (p : Ice S K) {X Y : Type} [Finite X] [Finite Y]

lemma mono_res {L : Layout S X} {M : Layout S Y} {T U} (h : L.Res T M U) :
    p.real M U ≤ p.real L T := by
  by_cases hu : U = 0
  · rw [hu,QPrice.real_zero]; exact p.nonneg ..
  have ht := entry_ne.mp ((entry_res.mpr h).ne (entry_ne.mpr hu))
  rw [← WithBot.coe_le_coe, ← p.val_eq_real _ ht, ← p.val_eq_real _ hu]
  exact p.price.val_le_of_res h

def bid : Obj K S → ℝ :=
  Quotient.lift (fun r => p.real r.lay r.val)
    (fun _ _ (h : Raw.Rel _ _) => le_antisymm (p.mono_res h.symm.res) (p.mono_res h.res))

lemma bid_entry (L : Layout S X) (T) : p.bid (entry L T) = p.real L T := rfl

lemma bid_res {x y} (h : Obj.Res x y) : p.bid y ≤ p.bid x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  exact p.mono_res h

lemma bid_nn (x) : 0 ≤ p.bid x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact p.nonneg ..

lemma bid_zero : p.bid 0 = 0 := p.real_zero _

lemma bid_mul {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    p.bid (x*y) = p.bid x + p.bid y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  exact p.real_tmul _ _ (Raw.obj_ne.mp hx) (Raw.obj_ne.mp hy)

lemma bid_sub (x y) : p.bid (x*y) ≤ p.bid x + p.bid y := by
  by_cases h : x*y = 0
  · rw [h,p.bid_zero]; exact add_nonneg (p.bid_nn _) (p.bid_nn _)
  · exact (p.bid_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).le

lemma bid_prod {I : Type} [Fintype I] {x : I → Obj K S} (hx : ∀ i : I, x i ≠ 0) :
    p.bid (∏ i, x i) = ∑ i, p.bid (x i) :=
  log_prod p.bid p.bid_mul _ (fun i _ => hx i)

lemma bid_pow {x} (hx : x ≠ 0) (n : ℕ) :
    p.bid (x ^ n) = n * p.bid x := by
  simpa using p.bid_prod (fun _ : Fin n => hx)

lemma bid_edge [Nonempty X] (a b : S) :
    p.bid (Raw.edge K a b X).obj = p.dist a b * logsize X := by
  change p.real _ _ = _
  rw [QPrice.real, QPrice.val_wire]; rfl

end Ice

lemma reps {I : Type} (x : I → Obj K S) :
    ∃ (X : I → Type) (_ : ∀ i, Finite (X i))
      (L : ∀ i, Layout S (X i)) (T : ∀ i, X i → K),
      x = fun i => entry (L i) (T i) := by
  choose r hr using fun i => (x i).exists_rep
  exact ⟨_,fun i => (r i).finite,fun i => (r i).lay,fun i => (r i).val,(funext hr).symm⟩

lemma contract {X Y Z : Type} [Finite X] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
    {T : X → K} {U : Y → K} {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (e : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    L.Res T M U :=
  (funext e).symm ▸ Layout.res_pull_contract T hf hg

lemma entry_iso {X Y : Type} [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K}
    (e : X ≃ Y) (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    entry L T = entry M U :=
  Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma entry_pull {X Y : Type} [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K}
    (f : Y → X) (hf : M.Local L f) (h : ∀ y, U y = T (f y)) :
    Obj.Res (entry L T) (entry M U) := by
  rw [funext h,entry_res]
  exact Layout.res_pull _ hf

namespace Bench

variable [MetricSpace S] [Zero S] [SMul ℝ S]
variable {P : Parent S K} (t : Bench P)
variable {X Y : t.D → Type} [∀ d, Finite (X d)] [∀ d, Finite (Y d)]
variable {L : ∀ d, Layout (Pages S) (X d)} {T : ∀ d, X d → K}
    {M : ∀ d, Layout (Pages S) (Y d)} {U : ∀ d, Y d → K}

omit [∀ d, Finite (X d)] in
lemma twist_ne (L : ∀ d, Layout (Pages S) (X d)) :
    t.twist L T ≠ 0 ↔ ∀ d, T d ≠ 0 := by
  constructor
  · intro h d z
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [z])
  · intro h he
    choose x hx using fun d => Function.ne_iff.mp (h d)
    let a := Classical.arbitrary t.A
    let y (d) := (shuffleEquiv (L d) (t.perm a d)).symm (fun _ => x d)
    suffices t.twist L T (a,y) ≠ 0 from this (congrFun he _)
    have sy (d) : shuffle (L d) (t.perm a d) (y d) = fun _ => x d :=
      (shuffleEquiv (L d) (t.perm a d)).apply_symm_apply _
    simpa [twist, Finset.prod_ne_zero_iff, sy] using hx

omit [∀ d, Finite (X d)] [∀ d, Finite (Y d)] in
lemma twist_eval [∀ d, Fintype (X d)] (f : ∀ d, X d × Y d → K)
    (hf : ∀ d, ((L d).prod (M d)).Pure (f d))
    (he : ∀ d y, U d y = ∑ x, T d x * f d (x,y))
    (y) :
    t.twist M U y =
      ∑ x : t.Zone X, t.twist L T (y.1,x) * ∏ d, ∏ b, f d (x d b,y.2 d b) := by
  simp only [twist, fun d => shuffle_eval _ _ _ (hf d) (he d),
    Fintype.prod_sum, Finset.prod_mul_distrib]

omit [∀ d, Finite (Y d)] in
lemma twist_res (h : ∀ d, (L d).Res (T d) (M d) (U d)) :
    (t.lay L).Res (t.twist L T) (t.lay M) (t.twist M U) := by
  let stage (d) := Fintype.ofFinite (X d)
  simp only [Layout.res_iff] at h
  choose f hf he using h
  let N : Layout P.Y (t.Zone X) := .pi fun d => .pi fun _ => (L d).map (P.site (t.j d))
  let Z := (t.A × t.Zone Y) × t.Zone X
  let g (d) (b : t.B d) (z : Z) := (z.2 d b, z.1.2 d b)
  have hg (d b) : ((t.lay M).prod N).Local
      (((L d).prod (M d)).map (P.site (t.j d))) (g d b) :=
    fun _ _ _ h s e => ⟨h.2 d b s e,h.1.2 d b s e⟩
  have h₁ : ((t.lay M).prod N).Local (t.lay L) (fun z => (z.1.1,z.2)) :=
    fun _ _ _ h => ⟨h.1.1,h.2⟩
  have h₂ : ((t.lay M).prod N).Pure (fun z => ∏ d, ∏ b, f d (g d b z)) :=
    Layout.pure_prod (fun d _ => Layout.pure_prod (fun b _ => ((hf d).map _).pull (hg d b)))
  refine contract h₁ h₂ ?_
  exact t.twist_eval f hf he

lemma play_mono (h : ∀ d, Obj.Res (entry (L d) (T d)) (entry (M d) (U d))) :
    t.play M U ≤ t.play L T :=
  P.H.ice.mono_res (t.twist_res h)

variable (L M T U)

lemma ω_entry : t.ω (fun d => entry (L d) (T d)) = t.play L T := by
  let r (d) := (entry (L d) (T d)).exists_rep.choose
  have e (d) : entry (r d).lay (r d).val = entry (L d) (T d) :=
    (entry (L d) (T d)).exists_rep.choose_spec
  change t.play (fun d => (r d).lay) _ = _
  exact le_antisymm (t.play_mono (fun d => by rw [e]))
    (t.play_mono (fun d => by rw [e]))

lemma mono {x y} (h : ∀ d, Obj.Res (x d) (y d)) : t.ω y ≤ t.ω x := by
  obtain ⟨_,_,_,_,rfl⟩ := reps x
  obtain ⟨_,_,_,_,rfl⟩ := reps y
  rw [ω_entry,ω_entry]
  exact t.play_mono h

lemma ω_nn (x) : 0 ≤ t.ω x := P.H.ice.nonneg ..

omit [∀ d, Finite (X d)] [∀ d, Finite (Y d)] in
lemma twist_prod (x) :
    t.twist (fun d => (L d).prod (M d)) (fun d => tmul (T d) (U d)) x =
      t.twist L T (x.1, fun d b => (x.2 d b).1) *
      t.twist M U (x.1, fun d b => (x.2 d b).2) := by
  simp only [twist, shuffle_prod, tmul_apply, Finset.prod_mul_distrib]

abbrev parcel := entry (t.lay L) (t.twist L T)

lemma parcel_res :
    Obj.Res (t.parcel L T * t.parcel M U)
      (t.parcel (fun d => (L d).prod (M d)) (fun d => tmul (T d) (U d))) := by
  unfold parcel
  rw [← entry_mul]
  refine entry_pull
    (fun x => ((x.1,fun d b => (x.2 d b).1),(x.1,fun d b => (x.2 d b).2))) ?_ ?_
  · exact fun _ _ _ h =>
      ⟨⟨h.1,fun d b s e => (h.2 d b s e).1⟩,⟨h.1,fun d b s e => (h.2 d b s e).2⟩⟩
  · exact fun _ => t.twist_prod ..

lemma sub (x y) : t.ω (fun d => x d * y d) ≤ t.ω x + t.ω y := by
  obtain ⟨_,_,_,_,rfl⟩ := reps x
  obtain ⟨_,_,_,_,rfl⟩ := reps y
  simp only [← entry_mul, ω_entry]
  exact (P.H.ice.bid_res (t.parcel_res ..)).trans (P.H.ice.bid_sub ..)

omit [∀ d, Finite (Y d)] in
lemma twist_single (i : Ray) (h : ∀ d s, s ∈ (M d).supp → s.1 = i) (x) :
    t.twist M U x = ∏ d, ∏ b, U d (x.2 d b) := by
  refine Finset.prod_congr rfl fun d _ =>
    Fintype.prod_equiv (t.perm x.1 d i) _ _ fun b => ?_
  rw [shuffle_single _ _ (h d)]

def unzip :
    t.A × t.Zone (fun d => X d × Y d) ≃ (t.A × t.Zone X) × t.Zone Y where
  toFun x := ((x.1,fun d b => (x.2 d b).1),fun d b => (x.2 d b).2)
  invFun y := (y.1.1,fun d b => (y.1.2 d b,y.2 d b))
  left_inv _ := rfl
  right_inv _ := rfl

lemma parcel_single (i : Ray) (h : ∀ d s, s ∈ (M d).supp → s.1 = i) :
    t.parcel (fun d => (L d).prod (M d)) (fun d => tmul (T d) (U d)) =
      t.parcel L T *
        ∏ d, ∏ _ : t.B d, Obj.map (P.site (t.j d)) (entry (M d) (U d)) := by
  simp only [parcel, ← entry_map, ← entry_pi, ← entry_mul]
  refine entry_iso t.unzip ?_ ?_
  · exact fun _ _ _ g =>
      ⟨⟨g.1,fun d b s e => (g.2 d b s e).1⟩, fun d b s e => (g.2 d b s e).2⟩
  · intro x
    rw [twist_prod,t.twist_single M U i h]
    rfl

lemma ω_parcel : t.ω (fun d => entry (L d) (T d)) = P.H.ice.bid (t.parcel L T) :=
  t.ω_entry L T

lemma single {x} (hx : ∀ d, x d ≠ 0)
    (hu : ∀ d, entry (M d) (U d) ≠ 0)
    (i : Ray) (h : ∀ d s, s ∈ (M d).supp → s.1 = i) :
    t.ω (fun d => x d * entry (M d) (U d)) =
      t.ω x +
        t.sum (fun d => P.H.ice.bid (Obj.map (P.site (t.j d)) (entry (M d) (U d)))) := by
  obtain ⟨_,_,N,V,rfl⟩ := reps x
  simp only [← entry_mul, ω_parcel, t.parcel_single _ _ _ _ i h]
  have nz : t.parcel N V ≠ 0 := entry_ne.mpr ((t.twist_ne N).mpr (fun d => entry_ne.mp (hx d)))
  have nn (d) := (mapped_ne (P.site (t.j d))).mpr (hu d)
  have nz' (d) := Finset.prod_ne_zero_iff.mpr
    (fun _ (_ : _ ∈ (Finset.univ : Finset (t.B d))) => nn d)
  rw [P.H.ice.bid_mul nz (Finset.prod_ne_zero_iff.mpr (fun d _ => nz' d)), P.H.ice.bid_prod nz']
  simp only [P.H.ice.bid_prod (fun _ => nn _), sum]

lemma flat {x} (hx : ∀ d, x d ≠ 0)
    (i : Ray) (u v : Duet S ℝ) (Z : Type) [Finite Z] [Nonempty Z] (l : t.D → ℕ) :
    t.ω (fun d => x d * (Raw.edge K (i,u) (i,v) Z).obj ^ l d) =
      t.ω x + t.copies l * (dist u v * logsize Z) := by
  let r := Raw.edge K (i,u) (i,v) Z
  let N (d) := r.lay.pow (l d)
  have h (d s) (hs : s ∈ (N d).supp) : s.1 = i := by
    rcases Layout.supp_prod _ _ (r.lay.supp_pow _ hs) with e|e
    · rw [Set.mem_singleton_iff.mp (Layout.supp_atom _ _ e)]
    · rw [Set.mem_singleton_iff.mp (Layout.supp_atom _ _ e)]
  have eq (d) : entry (N d) (tpow r.val (l d)) = r.obj ^ l d := entry_pow ..
  have nz (d) : entry (N d) (tpow r.val (l d)) ≠ 0 :=
    (eq d).trans_ne (pow_ne_zero _ (Raw.edge_ne _ _ _ Z))
  have w := t.single _ _ hx nz i h
  simp only [eq,r,map_pow,← Raw.map_obj, Raw.map_edge, P.H.ice.bid_pow (Raw.edge_ne _ _ _ Z),
    P.H.ice.bid_edge,P.H.exact_dist,Parent.site,(P.cone _).isom.dist_eq] at w
  rw [w]
  simp only [copies,sum,Finset.sum_mul]

end Bench
end OAI.NumberTheory.BSD.RADCOM.TPM
