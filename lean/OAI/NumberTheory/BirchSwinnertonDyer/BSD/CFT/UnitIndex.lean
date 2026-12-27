module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.GChar.LocalNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.LocalLattice

/-!
# Index of norms for S-units
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Multiplicative Subgroup

namespace Act

variable {G I J : Type} [Group G] [MulAction G I]
variable (G I)

def perm : Act G (I → Multiplicative ℤ) where
  toFun g := MonoidHom.pi fun i => Pi.evalMonoidHom _ (g⁻¹ • i)
  map_one' := by
    refine DFunLike.ext _ _ (fun x => funext fun i => ?_)
    change x (_ • i) = x i; simp
  map_mul' g h := by
    refine DFunLike.ext _ _ (fun x => funext fun i => ?_)
    change x ((g*h)⁻¹ • i) = x (h⁻¹ • g⁻¹ • i); rw [mul_inv_rev,mul_smul]

variable {I} [Fintype G] [IsCyclic G] [Fintype I] [Fintype J]

lemma h_perm (p : I → J) (surj : Function.Surjective p) (d : J → ℕ)
    (orbits : ∀ i i', p i = p i' ↔ ∃ g : G, g • i = i')
    (deg : ∀ i, Nat.card (MulAction.stabilizer G i) = d (p i)) :
    (perm G I).h = (∏ j, d j : ℕ) := by
  classical
  let a := perm G I
  choose r hr using surj
  let rep : (J → Multiplicative ℤ) →* (I → Multiplicative ℤ) :=
    MonoidHom.pi fun i => Pi.evalMonoidHom _ (p i)
  have inj : Function.Injective rep := fun x y e => funext (fun j => by
    rw [← hr j]; exact congrFun e (r j))
  have pp (i) (g : G) : p (g • i) = p i := ((orbits ..).mpr ⟨g,rfl⟩).symm
  have inv (x) (hx : x ∈ a.diff.ker) i : x (r (p i)) = x i := by
    obtain ⟨g,e⟩ := (orbits ..).mp (hr (p i))
    have l : g⁻¹ • i = r (p i) := inv_smul_eq_iff.mpr e.symm
    rw [← l]
    exact congrFun (a.mem_diff_ker.mp hx g) i
  have fixed : a.diff.ker = Subgroup.map rep ⊤ := by
    apply le_antisymm (fun x hx => ⟨x ∘ r,True.intro, funext (inv x hx)⟩)
    rintro _ ⟨y,_,rfl⟩
    exact a.mem_diff_ker.mpr fun g => funext fun i => congrArg y (pp i _)
  let supported (x : I → Multiplicative ℤ) := ∀ i, i ≠ r (p i) → x i = 1
  have move (x) : ∃ y, supported y ∧ y / x ∈ a.diff.range ∧ a.norm y = a.norm x := by
    let v (i) (k) := if k = i then x i else 1
    choose g hg using fun i => (orbits ..).mp (hr (p i)).symm
    let y := ∏ i, a (g i) (v i)
    have m : y / x ∈ a.diff.range := by
      have e : ∏ i, v i = x := funext fun k => by simp [Finset.prod_apply,v]
      rw [← e]
      unfold y
      rw [← Finset.prod_div_distrib]
      exact prod_mem (fun _ _ => a.mem_diff_range _ _)
    refine ⟨y,fun k hk => ?_,m,?_⟩
    · unfold y; rw [Finset.prod_apply]
      refine Finset.prod_eq_one (fun i _ => _root_.ite_eq_right (show (g i)⁻¹ • k ≠ i from fun e => hk ?_))
      rw [inv_smul_eq_iff.mp e,pp,hg]
    · have n : a.norm (y/x) = 1 := a.diff_le m
      rwa [map_div,div_eq_one] at n
  have point (x) (hx : supported x) (j) : a.norm x (r j) = x (r j) ^ d j := by
    rw [Act.norm_apply, Finset.prod_apply]
    change ∏ g : G, x (g⁻¹ • r j) = _
    let H := MulAction.stabilizer G (r j)
    let := Fintype.ofFinite H
    have eq : ∏ g : G, x (g⁻¹ • r j) = ∏ _g : H, x (r j) := by
      symm
      apply Fintype.prod_of_injective _ Subtype.val_injective
      · intro g ng
        apply hx
        rw [pp,hr]
        exact fun e => ng ⟨⟨g,(inv_smul_eq_iff.mp e).symm⟩,rfl⟩
      · intro g
        rw [show g.val⁻¹ • r j = r j from H.inv_mem g.property]
    have d' : Fintype.card H = d j := by rw [← Nat.card_eq_fintype_card]; exact (deg (r j)).trans (by rw [hr])
    rw [eq,Finset.prod_const,Finset.card_univ,d']
  have one : a.h1 = 1 := by
    apply relIndex_eq_one.mpr
    intro x hx
    obtain ⟨y,s,m,e⟩ := move x
    have z : y = 1 := by
      funext i
      by_cases h : i = r (p i)
      · have j := point y s (p i)
        rw [← h,e,(show a.norm x = 1 from hx)] at j
        have n : d (p i) ≠ 0 := by rw [← deg]; exact Nat.card_pos.ne'
        have u : y i ^ d (p i) = 1 := j.symm
        apply toAdd.injective; simpa [n] using congrArg toAdd u
      · exact s i h
    rwa [z,one_div,inv_mem_iff] at m
  let M (j) := zpowers (ofAdd (d j : ℤ))
  have mp (j) (z : ℤ) :
      ofAdd (d j : ℤ) ^ z = ofAdd z ^ d j := by apply toAdd.injective; simp [mul_comm]
  have range : a.norm.range = Subgroup.map rep (Subgroup.pi Set.univ M) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,s,_,e⟩ := move x
      rw [← e]
      refine ⟨a.norm y ∘ r, fun j _ => ⟨(y (r j)).toAdd,?_⟩,
        funext (inv _ (a.norm_le ⟨_,rfl⟩))⟩
      dsimp; rw [mp,ofAdd_toAdd,← point _ s]
    · rintro _ ⟨z,hz,rfl⟩
      have q (j) : ∃ c, c ^ d j = z j := by
        obtain ⟨c,e⟩ := hz j True.intro
        exact ⟨_,(mp _ c).symm.trans e⟩
      choose c hc using q
      let y i := if i = r (p i) then c (p i) else 1
      refine ⟨y,funext fun i => ?_⟩
      rw [← inv _ (a.norm_le ⟨y,rfl⟩) i,point y (fun _ h => _root_.ite_eq_right h)]
      unfold y; rw [hr,_root_.ite_eq_left rfl,hc]; rfl
  have ind (j) : (M j).index = d j :=
    (Int.index_zmultiples (d j)).trans (Int.natAbs_natCast _)
  change a.h = _
  rw [Act.h,one,Act.h0,fixed,range,relIndex_map_map_of_injective _ _ inj,
    relIndex_top_right,index_pi]
  simp [ind]

end Act

namespace GChar
variable {K : Type} [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

variable (m : GChar K) (L) (S : Finset (Place K))

def above : Set (Place L) := Place.below K ⁻¹' S

def weight : ℕ := ∏ v ∈ S, (m.atV v).order

lemma weight_pos : 0 < m.weight S := Finset.prod_pos (fun _ _ => pos _)

/-- Sufficiently large sets used for norm index comparisons. -/
structure Large : Prop where
  arch : ∀ v, Place.infinite v ∈ S
  good : ∀ v, Place.finite v ∉ S → m.unr v
  clears : Clears (S : Set (Place K))
  upstairs : Clears (above L S)

lemma eventually_large : ∀ᶠ S in atTop, m.Large L S := by
  obtain ⟨T,t,c⟩ := clears_exists (K:=K)
  obtain ⟨R,r,d⟩ := clears_exists (K:=L)
  have u := r.image (Place.below K)
  have p : ∀ᶠ v : Place K in cofinite, ∃ w, v = .finite w ∧ m.unr w :=
    Place.eventually_cofinite_iff.mpr (m.tail.mono fun _ h => ⟨_,rfl,h⟩)
  filter_upwards [eventually_ge_atTop t.toFinset,eventually_ge_atTop u.toFinset,RP.tail p]
    with S hs hu g
  refine ⟨fun v => ?_,fun v hv => ?_,c.mono (fun _ h => hs (t.mem_toFinset.mpr h)),
    d.mono (fun _ h => hu (u.mem_toFinset.mpr (Set.mem_image_of_mem _ h)))⟩
  · by_contra h
    obtain ⟨_,e,_⟩ := g _ h; cases e
  · obtain ⟨_,e,k⟩ := g _ hv; cases e; exact k

namespace Large

variable {m L S} (s : m.Large L S)

include s

lemma nice : Good (above L S) K where
  fin := by
    have := (Place.tendsto_below K L) (S.finite_toSet.compl_mem_cofinite)
    simpa [mem_cofinite] using! this
  all v := s.arch (v.below K)
  stable := by
    intro g v hv
    change (g • v).below K ∈ S
    rw [Place.below_smul]
    exact hv

private lemma up_iff (x) :
    up K L x ∈ units (above L S) ↔ x ∈ units S := by
  rw [mem_units _ s.nice.all,mem_units _ s.arch]
  simp only [up,Units.coe_map, RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,Place.abs_algebraMap]
  refine ⟨fun h v hv => ?_, fun h w hw => h _ hw⟩
  obtain ⟨w,rfl⟩ := Place.below_surjective K L v
  exact h w hv

variable [IsGalois K L] [IsCyclic Gal(L/K)] (c : m.Cuts L)

omit [IsGalois K L] [IsCyclic Gal(L/K)] in
private lemma embedding :
    s.nice.unitAct.Intertwines (fieldAct K L) (units (above L S)).subtype :=
  fun _ _ => rfl

omit [IsCyclic Gal(L/K)] in
private lemma norm_eq (x : units (above L S)) :
    up K L (normTo K x.val) = (s.nice.unitAct.norm x).val :=
  (norm_units K L _).trans (Act.map_norm s.embedding _).symm

omit [IsCyclic Gal(L/K)] in
lemma norm_mem : (units (above L S)).map (normTo K) ≤ units S := by
  rintro _ ⟨x,hx,rfl⟩
  apply (s.up_iff _).mp
  rw [show up K L (normTo K x) = _ from s.norm_eq ⟨x,hx⟩]
  exact Subtype.property _

include c

private lemma euler : (m.order : ℚ) * s.nice.unitAct.h = m.weight S := by
  let := s.nice.action
  let := s.nice.fin.fintype
  let d (v : S) := (m.atV v.1).order
  let f (w : above L S) : S := ⟨_,w.property⟩
  have perm : (Act.perm Gal(L/K) (above L S)).h = m.weight S := by
    rw [Act.h_perm _ f _ d]
    · unfold weight
      rw [← Finset.prod_attach S]
      rfl
    · intro i j
      rw [show f i = f j ↔ i.1.below K = j.1.below K from Subtype.ext_iff]
      constructor
      · intro h; obtain ⟨g,e⟩ := Place.exists_smul_eq h; exact ⟨g,Subtype.ext e⟩
      · rintro ⟨g,rfl⟩; exact (Place.below_smul _ _).symm
    · intro w
      have r : MulAction.stabilizer Gal(L/K) w = w.1.decompOver K := by
        ext g; exact (Subtype.ext_iff (a1:=g • w) (a2:=w))
      let := w.1.completionAlg (K:=K) rfl
      rw [r]
      exact c.stab_degree (w.1.isCompletionTower rfl)
    · rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := Place.below_surjective K L v
      exact ⟨⟨w,hv⟩, rfl⟩
  let z := Act.trivial Gal(L/K) (Multiplicative ℤ)
  have zh : z.h = m.order := by
    rw [← c.degree,← IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card]
    exact Act.h_int _
  let a := s.nice.unitAct
  obtain ⟨e,i,r,g⟩ := s.nice.lattice
  have p : (Act.perm Gal(L/K) (above L S)).h ≠ 0 := by rw [perm]; exact_mod_cast (m.weight_pos S).ne'
  have h := Act.h_of_finiteIndex _ (a.prod z) e g i r p
  rw [perm,z.h_exact _ a (MonoidHom.inr _ _) (MonoidHom.fst _ _) (fun g _ => Prod.ext (map_one (a g)).symm rfl) (fun _ _ => rfl)
    (fun _ _ => congrArg Prod.snd) _ (fun x => ⟨(x,1),rfl⟩)
    (by rw [zh]; exact_mod_cast m.pos.ne'),zh] at h
  · exact h
  · ext ⟨x,y⟩; change _ ↔ x = 1; simp [MonoidHom.mem_range,eq_comm]

private lemma descend (y : Lˣ) (d : (fieldAct K L).diff y ∈ units (above L S)) :
    ∃ k : Kˣ, y / up K L k ∈ units (above L S) := by
  have val (w : Place L) (hw : w ∉ above L S) (g : Gal(L/K)) :
      (g • w).abs y = w.abs y := by
    have h : g⁻¹ • y / y ∈ units (above L S) := by
      generalize g⁻¹ = σ
      refine Act.gen_induction (P:=fun t => t • y / y ∈ units (above L S))
        (by simp) (fun t ht => ?_) σ
      let a := Act.gen Gal(L/K)
      have b : a • (t • y / y) ∈ units (above L S) :=
        (s.nice.unitAct a ⟨_,ht⟩).property
      rw [mul_smul]
      rw [smul_div'] at b
      rw [show a • (t • y) / y = (a • (t • y) / (a • y)) * ((a • y) / y) by rw [div_mul_div_cancel]]
      exact (units _).mul_mem b d
    have p : w.abs y ≠ 0 := AbsoluteValue.ne_zero _ y.ne_zero
    have z := (mem_units _ s.nice.all _).mp h w hw
    rw [Units.val_div_eq_div_val,map_div₀,div_eq_one_iff_eq p, abs_act, inv_inv] at z
    exact z
  have loc (v : Place K) :
      ∃ x : v.Completionˣ, v ∉ S →
        ∀ w : Place L, w.below K = v → w.abs y = ‖(x:v.Completion)‖ := by
    by_cases hv : v ∈ S
    · exact ⟨1,fun h => (h hv).elim⟩
    cases v with
    | infinite v => exact (hv (s.arch v)).elim
    | finite v =>
      obtain ⟨w,e⟩ := FPlace.below_surjective K L v
      have e' : (Place.finite w).below K = Place.finite v := congrArg _ e
      let z := atPlace (.finite w) y
      refine ⟨DVR.π v ^ DVR.ord w z,fun _ u eu => ?_⟩
      obtain ⟨g,rfl⟩ := Place.exists_smul_eq (e'.trans eu.symm)
      rw [val _ (show (Place.finite w).below K ∉ S by rwa [e']),
        Units.val_zpow_eq_zpow_val,norm_zpow]
      exact c.norm_ord (s.good v hv) e z
  choose x hx using loc
  have tx : ∀ᶠ v in cofinite, x v ∈ U v := by
    have t := fiber_tail (Place.below K) (principal L y).2
    filter_upwards [t,S.finite_toSet.compl_mem_cofinite] with v hv h
    cases v with
    | infinite => exact U_infinite ..
    | finite v =>
      obtain ⟨w,e⟩ := FPlace.below_surjective K L v
      have e' : (Place.finite w).below K = Place.finite v := congrArg _ e
      exact (U_finite _ _).mpr ((hx _ h _ e').symm.trans ((U_finite _ _).mp (hv ⟨_,e'⟩)))
  obtain ⟨k,hk⟩ := s.clears ⟨x,tx⟩
  have l (v : Place K) (hv : v ∉ S) :
      ‖(x v : v.Completion)‖ = v.abs k := by
    cases v with
    | infinite v => exact (hv (s.arch v)).elim
    | finite v =>
      have h := (U_finite v (x (.finite v) / atPlace (.finite v) k)).mp (hk _ hv)
      rw [Units.val_div_eq_div_val,norm_div,div_eq_one_iff_eq (by simp)] at h
      exact h
  refine ⟨k,(mem_units _ s.nice.all _).mpr fun w hw => ?_⟩
  rw [Units.val_div_eq_div_val,map_div₀]
  change _ / w.abs (algebraMap K L k) = 1
  rw [w.abs_algebraMap,hx _ hw w rfl,l _ hw]
  exact div_self (AbsoluteValue.ne_zero _ k.ne_zero)

private lemma h1 : s.nice.unitAct.h1 = 1 := by
  apply relIndex_eq_one.mpr
  intro x hx
  have z : x.val ∈ (fieldAct K L).norm.ker := by
    rw [MonoidHom.mem_ker]
    exact (Act.map_norm s.embedding x).symm.trans
      (congrArg Subtype.val (show s.nice.unitAct.norm x = 1 from hx))
  obtain ⟨y,e⟩ := hilbert K L z
  obtain ⟨k,hk⟩ := s.descend c y (e.symm ▸ x.property)
  let b : units (above L S) := ⟨_,hk⟩
  refine ⟨b,Subtype.ext ((Act.map_diff s.embedding b).trans ?_)⟩
  have t : (fieldAct K L).diff (up K L k) = 1 :=
    (fieldAct K L).mem_diff_ker.mpr ((mem_up K L _).mp ⟨_,rfl⟩)
  change (fieldAct K L).diff (y / up K L k) = _
  rw [map_div,e,t,div_one]

lemma index :
    m.order * ((units (above L S)).map (normTo K)).relIndex (units S) = m.weight S := by
  let a := s.nice.unitAct
  let i := (units (above L S)).subtype
  have fixed : (units S).map (up K L) = a.diff.ker.map i := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨_,(s.up_iff _).mpr hx⟩,
        a.mem_diff_ker.mpr (fun g => Subtype.ext ((mem_up K L _).mp ⟨_,rfl⟩ g)),rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,e⟩ := (mem_up K L x.val).mpr fun g =>
        congrArg Subtype.val (a.mem_diff_ker.mp hx g)
      exact ⟨z,(s.up_iff _).mp (e.symm ▸ x.property),e⟩
  have range : ((units (above L S)).map (normTo K)).map (up K L) = a.norm.range.map i := by
    apply le_antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨_,⟨⟨z,hz⟩,rfl⟩,(s.norm_eq ⟨z,hz⟩).symm⟩
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,⟨_,x.property,rfl⟩,s.norm_eq x⟩
  rw [← relIndex_map_map_of_injective _ _ (up_inj K L),fixed,range,
    relIndex_map_map_of_injective _ _ (show Function.Injective i from Subtype.val_injective)]
  have g := s.euler c
  rw [Act.h,s.h1 c,Nat.cast_one,div_one] at g
  exact_mod_cast g

end Large
end GChar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
