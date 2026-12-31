module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Ghost
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
# Finite entropy of cohomology and reduction to pressure

Inside any finite test, ghost killing removes arbitrarily deep tails in
all degrees below the number of labels. If one contribution is kept,
the same bounds the cokernel by a kernel cohomology group.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

open scoped ENNReal

variable {h : ℝ} {ι : Type} [Fintype ι]
  {I : Finset ℕ} {F : FanPlan I}
  {E : Point} {N : Net E.R h ι} {P : Sys E.R Area} {L : ι → Sys E.R Area}
  {pay : ∀ i, (L i).Hom P}

structure Kit (N : Net E.R h ι) (F : FanPlan I) where
  sh : Brief F h
  depth (s : Finset ℕ) : ι → ℝ
  safe (i : ι) : Safe (N.vault i) sh (fun s ↦ depth s i)

namespace Kit
variable (k : Kit N F) (M : N.Model P L pay)

abbrev board : Board N.Key I where
  area s p := ⟨k.sh.atFan s p,k.depth s⟩
  anti p q h := ⟨F.anti p q h, fun i ↦ k.safe i p q h⟩

abbrev co : DC E.R := N.slot.co k.board.scene

abbrev kernel : DC E.R := N.collect.ker.co k.board.scene

def dep :
    N.slot.Hom ((P.germ h).reindex _ N.mono) :=
  ((M.pl.symm M.pl_bij).reindex _ N.mono).comp N.collect

theorem dep_app (a x) :
    (dep M).app a x =
      (M.pl.symm M.pl_bij).app a.fan (N.collect.app a x) := rfl

def deposit : k.co ⟶d P.cx F.plan :=
  ((dep M).cell k.board.scene).total

theorem deposit_apply (x s l) :
    (k.deposit M).f x s l =
      (M.pl.symm M.pl_bij).app (k.sh.atFan s l.down)
        (N.collect.app (k.board.area s l.down) (x s l)) :=
  (dep M).cell_total _ _ _ _

theorem pl_deposit (x s l) :
    M.pl.app (k.sh.atFan s l.down) ((k.deposit M).f x s l) =
      N.collect.app (k.board.area s l.down) (x s l) := by
  rw [deposit_apply,M.pl.app_symm]

def coord (i : ι) :
    N.slot.Hom ((N.vault i).slot.reindex (N.atKey i) (fun _ _ h ↦ h.2 i)) where
  app _ := LinearMap.proj i
  map_res _ _ := rfl

def part (i : ι) : k.co ⟶d (N.vault i).slot.co (k.safe i).board.scene :=
  ((coord i).cell k.board.scene).total

omit [Fintype ι] in
theorem part_apply (i x s l) : (k.part i).f x s l = x s l i :=
  (coord i).cell_total _ _ _ _

def localPay (i : ι) : (N.L i).Hom (P.germ h) :=
  (M.pl.symm M.pl_bij).comp (N.pay i)

private theorem sum_H {A B : DC E.R} (f : ι → A ⟶d B) (e) :
    (∑ i, f i).H e = ∑ i, (f i).H e :=
  let u : (A ⟶d B) →+ (A.H e →ₗ[E.R] B.H e) :=
    ⟨⟨fun g ↦ g.H e, Hom.zero_H _⟩, fun _ _ ↦ Hom.add_H ..⟩
  map_sum u f _

theorem deposit_sum (e x) :
    (k.deposit M).H e x = ∑ i,
      ((k.safe i).pay (localPay M i)).H e ((k.part i).H e x) := by
  have dep : k.deposit M = ∑ i, ((k.safe i).pay (localPay M i)).comp (k.part i) := by
    apply Hom.ext_apply
    intro y
    funext s l
    rw [deposit_apply,N.collect_apply,map_sum,Hom.sum_f,LinearMap.sum_apply,
      Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl (fun i _ ↦ by
      rw [Hom.comp_f,LinearMap.comp_apply,Safe.pay_apply,part_apply]
      rfl)
  rw [dep,sum_H,LinearMap.sum_apply]
  simp only [Hom.comp_H,LinearMap.comp_apply]

omit [Fintype ι] in
theorem local_factors (i : ι) :
    (k.safe i).pay (localPay M i) =
      ((pay i).cx F.plan).comp ((k.safe i).pay ((M.ll i).symm (M.ll_bij i))) := by
  apply Hom.ext_apply
  intro x
  funext s l
  rw [Safe.pay_apply,Hom.comp_f,LinearMap.comp_apply,Sys.Hom.cx_apply,Safe.pay_apply]
  apply (M.pl_bij (k.sh.atFan s l.down)).1
  rw [localPay,Sys.Hom.comp_app,LinearMap.comp_apply,M.pl.app_symm]
  exact (M.comm i (k.sh.atFan s l.down) _).trans
    (by rw [(M.ll i).app_symm]) |>.symm

def Clears (i : ι) (U : ℝ) : Prop :=
  ∃ low, Lift (N.vault i) U low ∧ ∀ s, Play I s → low ≤ k.depth s i

variable {b : ℕ → ℝ} {U : ℝ}

theorem killed
    (S : Spring F.plan b h U)
    (p : P.Palm b h) (g : N.Green b) {e : ℤ} (lo : e < I.card)
    (O : Submodule E.R (P.formal.H e))
    (good : ∀ i, k.Clears i U ∨
      ((L i).Palm b h ∧ ((pay i).formal.H e).range ≤ O))
    (x : P.formal.H e)
    (lift : (P.project F.plan).H e x ∈ ((k.deposit M).H e).range) :
    x ∈ O := by
  obtain ⟨J⟩ := S.journey p.width p.horizon
  have ps (D) : E.Stone ((P.germ h).val D) :=
    (g.stone D).of_bijective (E.equivar_linearMap (M.pl.app D)) (M.pl_bij D)
  obtain ⟨y,eq⟩ := lift
  rw [← J.back_proj p lo x, ← eq,k.deposit_sum,map_sum]
  apply O.sum_mem
  intro i _
  rcases good i with ⟨low,a,v⟩|⟨l,out⟩
  · rw [J.kill _ ps (g.tailStone i) (g.separated i) p (g.deep i) a _ v]
    exact O.zero_mem
  · rw [local_factors,Hom.comp_H,LinearMap.comp_apply,J.natural _ l p]
    exact out ⟨_,rfl⟩

def Injects : Prop :=
  ∀ s l, Injective (N.collect.app (k.board.area s l))

def Covers : Prop :=
  ∀ s l, Surjective (N.collect.app (k.board.area s l))

theorem injective (inj : k.Injects) :
    Injective (k.deposit M).f := by
  intro x y eq
  funext s l
  apply inj s l.down
  rw [← k.pl_deposit, ← k.pl_deposit,eq]

theorem exactness (surj : k.Covers) :
    ∃ f : k.kernel ⟶d k.co, Short f (k.deposit M) := by
  let f : N.collect.ker.Hom N.slot :=
    ⟨fun _ ↦ Submodule.subtype _, fun _ _ ↦ rfl⟩
  refine ⟨(f.cell k.board.scene).total,Sys.cell_total_short f (dep M) ?_⟩
  intro s l
  let D := k.board.area s l
  have q (y) : M.pl.app D.fan ((dep M).app D y) = N.collect.app D y := by
    rw [dep_app,M.pl.app_symm]
  refine ⟨Subtype.val_injective,?_,?_⟩
  · intro y
    change (dep M).app D y = 0 ↔ _
    constructor
    · intro e
      have v : N.collect.app D y = 0 := by rw [← q,e,map_zero]
      exact ⟨⟨y,v⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      apply (M.pl_bij D.fan).1
      rw [q,map_zero]
      exact x.property
  · intro z
    obtain ⟨y,hy⟩ := surj s l (M.pl.app D.fan z)
    exact ⟨y,(M.pl_bij D.fan).1 ((q y).trans hy)⟩

include M in
theorem bound (S : Spring F.plan b h U)
    (p : P.Palm b h) (l : ∀ i, (L i).Palm b h) (g : N.Green b)
    (surj : k.Covers)
    (q : ι) (deep : ∀ i, i ≠ q → k.Clears i U)
    (e j : ℤ) (lo : e < I.card) (hj : e+1 = j) :
    E.length (P.formal.H e ⧸ ((pay q).formal.H e).range) ≤
      E.length (k.kernel.H j) := by
  obtain ⟨f,r⟩ := k.exactness M surj
  let δ := (r.δ e j hj).comp ((P.project F.plan).H e)
  apply le_trans _ (E.length_submodule_le δ.range)
  rw [E.length_range,E.length_quotient]
  apply E.h_mono le_rfl
  intro x hx
  have mem := (r.exact_H_δ e j hj ((P.project F.plan).H e x)).mp hx
  apply k.killed M S p g lo _ _ x mem
  intro i
  rcases eq_or_ne i q with rfl|n
  · exact Or.inr ⟨l i,le_rfl⟩
  exact Or.inl (deep i n)

private theorem finite_play (I : Finset ℕ) : Finite {s // Play I s} :=
  (I.powerset.finite_toSet.subset (show {s | Play I s} ⊆ (I.powerset : Set _) from
    fun _ l ↦ mem_powerset.mpr (Play.sub l))).to_subtype

private abbrev Miss (t : {s // Play I s}) : Ob E.R :=
  Ob.of E.R (N.P.val (k.sh.atFan t.val t.property) ⧸
    (N.collect.app (k.board.area t.val t.property)).range)

private def see : P.cx F.plan →ₗ[E.R] ∀ t, k.Miss t where
  toFun x t := (N.collect.app _).range.mkQ
    (M.pl.app (k.sh.atFan t.val t.property) (x t.val ⟨t.property⟩))
  map_add' x y := by
    funext t
    exact (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)
  map_smul' r x := by
    funext t
    exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)

private theorem lifted (inj : k.Injects) {e} (y : (P.cx F.plan).cycles e)
    (hy : k.see M y.val = 0) :
    (P.cx F.plan).mkH e y ∈ ((k.deposit M).H e).range := by
  have m (s) (l : PLift (Play I s)) :
      M.pl.app (k.sh.atFan s l.down) (y.val s l) ∈
        (N.collect.app (k.board.area s l.down)).range :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrFun hy ⟨s,l.down⟩)
  choose x hx using m
  have eq : (k.deposit M).f x = y.val := by
    funext s l
    apply (M.pl_bij (k.sh.atFan s l.down)).1
    rw [k.pl_deposit,hx]
  obtain ⟨py,cy⟩ := mem_cycles.mp y.property
  have xd : k.co.d x = 0 := k.injective M inj (by
    rw [← Hom.d_f,eq,map_zero,cy])
  exact ⟨k.co.cls e x, by rw [Hom.H_cls _ _ xd,eq,cls_val]⟩

include M in
theorem finite (S : Spring F.plan b h U) (p : P.Palm b h)
    (g : N.Green b) (inj : k.Injects) (deep : ∀ i, k.Clears i U)
    (e : ℤ) (lo : e < I.card) : E.length (P.formal.H e) ≠ ⊤ := by
  have := finite_play I
  let := Fintype.ofFinite {s // Play I s}
  have fin : E.length (∀ t, k.Miss t) ≠ ⊤ := by
    rw [E.length_pi]
    exact ENNReal.sum_ne_top.mpr fun t _ ↦ g.finite (k.board.area t.val t.property)
  let v := (k.see M).comp
    ((P.project F.plan).f.comp (P.formal.cycles e).subtype)
  apply ne_top_of_le_ne_top fin
  apply le_trans _ (E.length_submodule_le v.range)
  rw [E.length_range]
  change E.length (↥(P.formal.cycles e) ⧸ P.formal.boundaries e) ≤ _
  rw [E.length_quotient]
  apply E.h_mono le_rfl
  intro x hx
  apply (P.formal.mkH_eq_zero _ _).mp
  have r := k.lifted M inj ((P.project F.plan).cycles e x) hx
  exact k.killed M S p g lo ⊥ (fun i ↦ Or.inl (deep i)) _ r

theorem injects_when (j : ∀ s l, ∃ t, t ≤ k.depth s ∧
      Injective (N.collect.app ⟨k.sh.atFan s l,t⟩)) :
    k.Injects := by
  intro s l x y e
  obtain ⟨t,sm,g⟩ := j s l
  let lift (v : N.slot.val (k.board.area s l)) :
      N.slot.val ⟨k.sh.atFan s l,t⟩ :=
    fun i ↦ ⟨(v i).val,(N.vault i).anti _ (sm i) (v i).property⟩
  have eq : lift x = lift y := by
    apply g
    simpa only [N.collect_apply,lift] using e
  funext i
  apply Subtype.ext
  change (lift x i).val = (lift y i).val
  rw [eq]

open Filter in
theorem good (g : N.Green b) (sh : Brief F h) (pos : 0 < U) :
    ∃ k : Kit N F, k.Injects ∧ ∀ i, k.Clears i U := by
  choose t ht using g.injective
  choose lo hl using fun i ↦ lift (g.deep i) pos
  have ev (i) : ∀ᶠ A in atTop, ∀ s l, t (sh.atFan s l) i ≤ A :=
    eventually_play fun _ _ ↦ eventually_ge_atTop _
  choose A hA using fun i ↦ ((ev i).and (eventually_ge_atTop (lo i))).exists
  choose f hf hf' using fun i ↦ safe_high (g.deep i) sh (A i)
  let k : Kit N F := ⟨sh, fun s i ↦ f i s, hf⟩
  refine ⟨k,k.injects_when ?_,fun i ↦ ⟨lo i,hl i,fun s _ ↦ (hA i).2.trans (hf' i s)⟩⟩
  exact fun s l ↦ ⟨_, fun i ↦ ((hA i).1 s l).trans (hf' i s),ht _⟩

end Kit

theorem finite (M : N.Model P L pay) {b} (p : P.Palm b h)
    (g : N.Green b) (d : ℕ) : E.length (P.formal.H d) ≠ ⊤ := by
  obtain ⟨C,-⟩ := Camp.find b p.horizon (range (d+1)) 0 zero_lt_one
  obtain ⟨U,pos,⟨S⟩⟩ := spring C.firm
  obtain ⟨k,inj,deep⟩ := Kit.good g C.brief pos
  exact k.finite M S p g inj deep d (by simp)

end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
