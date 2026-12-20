module

public import OAI.NumberTheory.BSD.C03.Lit.Consequences
public import OAI.NumberTheory.BSD.C03.Lit.Region

/-! # Regional bounds API -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit

variable {Ω Ω' F E : Amb} {p q : Option Nat.Primes}

namespace Region

variable {R : Region Ω} {w : World}

theorem support_of_mem (hw : w ∈ R) : w.base ∈ R.budget.support := by
  exact Budget.mem_support.mpr ⟨w,rfl,by rw [budget_mem hw]; exact one_ne_zero⟩

theorem exists_notMem_support (R : Region Ω) :
    ∃ p : Nat.Primes, some p ∉ R.budget.support :=
  (Function.Injective.tendsto_cofinite (f := some) (fun _ _ => Option.some.inj) |>.eventually
    R.budget.support.finite_toSet.eventually_cofinite_notMem).exists

theorem onField_mem (h : OnField F R.budget) : OnField F (· ∈ R) :=
  h.comp (· = 1)

def restrict [NumberField F] (R : Region Ω) (h : OnField F R.budget) : Region F where
  budget := R.budget.restrict h
  bits := R.bits
  exists_one := R.exists_one

@[simp] theorem mem_restrict [NumberField F] (R : Region Ω) (h : OnField F R.budget) :
    w ∈ R.restrict h ↔ w ∈ R := Iff.rfl

@[simp] theorem extend_restrict [NumberField F] (R : Region Ω) (h : OnField F R.budget)
    (h' : F ≤ Ω) :
    (R.restrict h).extend h' = R := rfl

/-- Replace d on R with a constant. -/
def setTo (R : Region Ω) (d : Budget Ω) (s : ℝ) : Budget Ω :=
  d - R.budget * d + s • R.budget

@[simp] theorem setTo_apply (R : Region Ω) (d : Budget Ω) (s : ℝ) (w) :
    R.setTo d s w = if w ∈ R then s else d w := by
  by_cases hw : w ∈ R
  · simp [setTo, budget_mem hw, hw]
  · simp [setTo, budget_notMem hw, hw]

/-- A degree zero budget constant on the region. -/
theorem exists_zero_degree (R : Region Ω) (s : ℝ) :
    ∃ d : Budget Ω, d.degree = 0 ∧ ∀ w ∈ R, d w = s := by
  obtain ⟨p,hp⟩ := R.exists_notMem_support
  refine ⟨s • R.budget - (s * R.budget.degree) • Budget.rat (some p), by simp,
    fun w hw => ?_⟩
  have h : w.base ≠ some p := by
    intro he; exact hp (he ▸ support_of_mem hw)
  simp [h, budget_mem hw]

theorem exists_large (R : Region Ω) (s : ℝ) :
    ∃ d : Budget Ω, 0 ≤ d.degree ∧ (∀ w ∈ R, d w = s) ∧ (∀ w ∉ R, 0 ≤ d w) := by
  obtain ⟨d,hd,h'⟩ := R.exists_zero_degree s
  refine ⟨d ⊔ s • R.budget,hd ▸ Budget.degree_mono le_sup_left,
    fun w hw => by simp [h' w hw, budget_mem hw],
    fun w hw => by simp [budget_notMem hw]⟩

end Region

namespace Space.Mat
variable {X Y Z W : Space} {d e : Budget Ω}
variable {A B : X.Mat Y}
variable {R S : Region Ω} {r s : ℝ}

namespace LocalCost

theorem «over» (h : A.LocalCost R r) : A.Over Ω := by
  obtain ⟨_,hF,-,h'⟩ := h.over_nf
  exact h'.mono hF

theorem common_nf (h : A.LocalCost R r) :
    ∃ F ≤ Ω, NumberField F ∧ A.Over F ∧ OnField F R.budget := by
  obtain ⟨F,hF,i,h'⟩ := h.over_nf
  obtain ⟨E,hE,j,h''⟩ := R.budget.over_nf
  exact ⟨F ⊔ E,sup_le hF hE,inferInstance,h'.mono le_sup_left,h''.mono le_sup_right⟩

theorem pair_over_nf {B : Z.Mat W} (h : A.LocalCost R r) (h' : B.LocalCost S s) :
    ∃ F ≤ Ω, NumberField F ∧ A.Over F ∧ B.Over F := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  obtain ⟨E,hE,j,hB⟩ := h'.over_nf
  exact ⟨F ⊔ E,sup_le hF hE,inferInstance,hA.mono le_sup_left,hB.mono le_sup_right⟩

theorem uniform (h : A.LocalCost R r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D in dlarge, ∀ w ∈ R, ∀ i j, w.v (A D i j) ≤ radius D (r+ε) := by
  obtain ⟨F,-,nf,hA,hR⟩ := h.common_nf
  filter_upwards [localBound_uniform hA (OnField.const r) (Region.onField_mem hR)
    h.bound R.budget.support hε] with D hD w hw
  exact hD _ (Region.support_of_mem hw) hw

theorem extend (h : A.LocalCost R r) (h' : Ω ≤ Ω') :
    A.LocalCost (R.extend h') r := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  exact ⟨⟨F,hF.trans h',i,hA⟩,h.bound⟩

theorem restrict [NumberField F] (h : A.LocalCost R r)
    (hd : OnField F R.budget) (hA : A.Over F) :
    A.LocalCost (R.restrict hd) r :=
  ⟨⟨F,le_rfl,inferInstance,hA⟩,h.bound⟩

theorem mono (h : A.LocalCost R r) (h' : r ≤ s) : A.LocalCost R s :=
  ⟨h.over_nf,fun _ hw => (h.bound _ hw).mono h'⟩

theorem anti (h : A.LocalCost R r) (h' : S ≤ R) : A.LocalCost S r :=
  ⟨h.over_nf,fun _ hw => h.bound _ (Region.le_iff.mp h' hw)⟩

theorem of_entries (h : A.LocalCost R r) {B : Z.Mat W} (h' : B.Uses A) :
    B.LocalCost R r := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  exact ⟨⟨F,hF,i,hA.of_entries h'⟩,fun _ hw => (h.bound _ hw).of_entries h'⟩

theorem zero : (0 : X.Mat Y).LocalCost R r :=
  ⟨⟨⊥,bot_le,inferInstance,Over.zero⟩,fun _ _ => localBound.zero⟩

theorem one : (1 : X.Mat X).LocalCost R 0 :=
  ⟨⟨⊥,bot_le,inferInstance,Over.one⟩,fun _ _ => localBound.one⟩

theorem neg (h : A.LocalCost R r) : (-A).LocalCost R r := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  exact ⟨⟨F,hF,i,hA.neg⟩,fun _ hw => (h.bound _ hw).neg⟩

theorem add (h : A.LocalCost R r) (h' : B.LocalCost R r) :
    (A+B).LocalCost R r := by
  obtain ⟨F,hF,i,hA,hB⟩ := h.pair_over_nf h'
  exact ⟨⟨F,hF,i,hA.add hB⟩,fun _ hw => (h.bound _ hw).add (h'.bound _ hw)⟩

theorem mul {A : Y.Mat Z} (h : A.LocalCost R r) (h' : B.LocalCost R s) :
    (A*B).LocalCost R (r+s) := by
  obtain ⟨F,hF,i,hA,hB⟩ := h.pair_over_nf h'
  exact ⟨⟨F,hF,i,hA.mul hB⟩,fun _ hw => (h.bound _ hw).mul (h'.bound _ hw)⟩

theorem tens {B : Z.Mat W} (h : A.LocalCost R r) (h' : B.LocalCost R s) :
    (A.tens B).LocalCost R (r+s) := by
  obtain ⟨F,hF,i,hA,hB⟩ := h.pair_over_nf h'
  exact ⟨⟨F,hF,i,hA.tens hB⟩,fun _ hw => (h.bound _ hw).tens (h'.bound _ hw)⟩

theorem congr (h : A.LocalCost R r) (h' : ∀ᶠ D in dlarge, A D = B D) :
    B.LocalCost R r :=
  h.of_entries (Uses.of_eventuallyEq h')

theorem sub (h : A.LocalCost R r) (h' : B.LocalCost R r) :
    (A-B).LocalCost R r := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem transpose (h : A.LocalCost R r) : A.transpose.LocalCost R r :=
  h.of_entries Uses.transpose

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) :
    (Mat.ofFn f).LocalCost R 0 :=
  one.of_entries (Uses.ofFn f)

theorem reindex (f : ∀ D, X.idx D ≃ Y.idx D) :
    (Mat.reindex f).LocalCost R 0 :=
  ofFn fun D => f D

theorem inl : (Mat.inl X Y).LocalCost R 0 := by
  rw [inl_eq_ofFn]; exact ofFn _

theorem inr : (Mat.inr X Y).LocalCost R 0 := by
  rw [inr_eq_ofFn]; exact ofFn _

theorem fst : (Mat.fst X Y).LocalCost R 0 := by
  rw [← transpose_inl]; exact inl.transpose

theorem snd : (Mat.snd X Y).LocalCost R 0 := by
  rw [← transpose_inr]; exact inr.transpose

theorem scalar {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).LocalCost R r) :
    (Mat.scalar X x).LocalCost R r :=
  h.of_entries (Uses.scalar x)

theorem smul (h : A.LocalCost R r) {x : ℕ+ → ℂ}
    (hx : (Mat.scalar unit x).LocalCost R s) :
    (x • A).LocalCost R (s+r) := by
  rw [← scalar_mul]
  exact hx.scalar.mul h

theorem submatrix (h : A.LocalCost R r)
    (a : ∀ D, W.idx D → Y.idx D) (b' : ∀ D, Z.idx D → X.idx D) :
    (A.submatrix a b').LocalCost R r :=
  h.of_entries (Uses.submatrix ..)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (h : ∀ i ∈ t, (f i).LocalCost R r) :
    (∑ i ∈ t, f i).LocalCost R r :=
  Finset.sum_induction f (fun C => C.LocalCost R r) (fun _ _ => add) zero h

theorem nsmul (h : A.LocalCost R r) (n : ℕ) : (n • A).LocalCost R r := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem zsmul (h : A.LocalCost R r) (n : ℤ) : (n • A).LocalCost R r := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (h.nsmul _).neg

theorem mul_zero_left {A : Y.Mat Z} (h : A.LocalCost R 0) (h' : B.LocalCost R r) :
    (A*B).LocalCost R r := by
  simpa only [zero_add] using h.mul h'

theorem mul_zero_right {A : Y.Mat Z} (h : A.LocalCost R r) (h' : B.LocalCost R 0) :
    (A*B).LocalCost R r := by
  simpa only [add_zero] using h.mul h'

theorem tens_zero_left {B : Z.Mat W} (h : A.LocalCost R 0) (h' : B.LocalCost R r) :
    (A.tens B).LocalCost R r := by
  simpa only [zero_add] using h.tens h'

theorem tens_zero_right {B : Z.Mat W} (h : A.LocalCost R r) (h' : B.LocalCost R 0) :
    (A.tens B).LocalCost R r := by
  simpa only [add_zero] using h.tens h'

theorem add_sup (h : A.LocalCost R r) (h' : B.LocalCost R s) :
    (A+B).LocalCost R (r ⊔ s) :=
  (h.mono le_sup_left).add (h'.mono le_sup_right)

theorem fromCols {B : Z.Mat Y} (h : A.LocalCost R r) (h' : B.LocalCost R r) :
    (A.fromCols B).LocalCost R r := by
  rw [fromCols_eq]
  exact (h.mul_zero_right fst).add (h'.mul_zero_right snd)

theorem fromRows {B : X.Mat Z} (h : A.LocalCost R r) (h' : B.LocalCost R r) :
    (A.fromRows B).LocalCost R r := by
  rw [fromRows_eq]
  exact (inl.mul_zero_left h).add (inr.mul_zero_left h')

end LocalCost

theorem Cost.region (h : A.Cost d) (hle : ∀ w ∈ R, d w ≤ r) :
    A.LocalCost R r :=
  ⟨h.over_nf,fun _ hw => (h.localBound _).mono (hle _ hw)⟩

theorem Cost.region_zero (h : A.Cost (0 : Budget Ω)) (R : Region Ω) :
    A.LocalCost R 0 :=
  h.region fun _ _ => le_rfl

theorem Cost.improve (h : A.Cost d) (hR : A.LocalCost R r)
    (hin : ∀ w ∈ R, r ≤ e w) (hout : ∀ w ∉ R, d w ≤ e w) : A.Cost e := by
  apply h.of_localBound
  intro w
  by_cases hw : w ∈ R
  · exact (hR.bound _ hw).mono (hin _ hw)
  · exact (h.localBound _).mono (hout _ hw)

theorem Cost.setTo (h : A.Cost d) (hR : A.LocalCost R r) :
    A.Cost (R.setTo d r) :=
  h.improve hR (fun _ hw => by simp [hw]) (fun _ hw => by simp [hw])

/-- A good matrix with a regional bound has global cost exactly the
requested budget on the region, nonnegative outside. -/
theorem Good.cost_with_local (h : A.Good Ω) (hR : A.LocalCost R r) :
    ∃ d : Budget Ω, A.Cost d ∧ (∀ w ∈ R, d w = r) ∧ (∀ w ∉ R, 0 ≤ d w) := by
  obtain ⟨e,he⟩ := h.exists_cost
  exact ⟨_,(he.mono (le_sup_left (b:=0))).setTo hR,
    fun _ hw => by simp [hw],fun _ hw => by simp [hw]⟩

theorem localCost.region [NumberField F] {v : Spot F p} (h : A.localCost v r) (hF : F ≤ Ω) :
    A.LocalCost (v.region hF) r :=
  ⟨⟨F,hF,inferInstance,h.over⟩,fun _ hw =>
    (localCost.iff_of_abs_eq h.over (fun x => ((v.mem_region _ _).mp hw x).symm)).mp h⟩

theorem LocalCost.spot [NumberField F] (h : A.LocalCost R r) (hA : A.Over F)
    (v : Spot F p) (hw : v.world ∈ R) :
    A.localCost v r :=
  ⟨hA,h.bound _ hw⟩

theorem localCost_iff [NumberField F] (v : Spot F p) (hF : F ≤ Ω) :
    A.localCost v r ↔ A.Over F ∧ A.LocalCost (v.region hF) r :=
  ⟨fun h => ⟨h.over,h.region hF⟩,fun h => h.2.spot h.1 v (v.world_mem_region hF)⟩

theorem LocalCost.iff_forall_spot [NumberField F] (hA : A.Over F)
    (hF : F ≤ Ω) (hR : OnField F R.budget) :
    A.LocalCost R r ↔ ∀ p (v : Spot F p), v.world ∈ R → A.localCost v r := by
  refine ⟨fun h _ => h.spot hA, fun h =>
    ⟨⟨F,hF,inferInstance,hA⟩,fun w hw => ?_⟩⟩
  exact (localCost.iff_of_abs_eq hA (fun x => (w.spot_abs F x).symm)).mp
    (h _ _ (((Region.onField_mem hR).spot_world w).mpr hw))

end Space.Mat
end OAI.NumberTheory.BSD.Lit

end
end
