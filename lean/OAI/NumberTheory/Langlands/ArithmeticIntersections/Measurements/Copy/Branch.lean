module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Plan
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.Word
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Branch stamp
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open ArithmeticGeometry.Langlands

open Filter MeasureTheory Reading NumberField Classical
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {I : Type} [Finite I]
local notation "R" => AinfC p
variable {K : Type} [Field K]
variable (σ : K →+* Cp p) (e : Module.Basis I ℤ (𝓞 K)) (m : ℕ)
local notation "T" => AinfOrder p K
local notation "β" => AinfOrder.branch p σ 0

def coordinates (y : X → 𝓞 K) (i : I) (x : X) := e.repr (y x) i

variable (p) in
def basis (i : I) : T := algebraMap _ _ (e i)

variable (p) in
lemma reconstruction (t : 𝓞 K) :
    combine p (basis p e) (fun i => e.repr t i) = algebraMap _ _ t := by
  let _ := Fintype.ofFinite I
  convert congrArg (algebraMap (𝓞 K) T) (e.sum_repr t) using 1
  simp [combine_apply,finsum_eq_sum_of_fintype, basis, Algebra.smul_def]

variable (p) in
lemma basis_surj : Function.Surjective (combine p (basis p e)) := by
  intro t
  let L := LinearMap.range (combine p (basis p e))
  have h : Algebra.IsPushout ℤ R (𝓞 K) T := inferInstance
  exact h.out.inductionOn t
    (fun z => ⟨_, reconstruction p e z⟩)
    (fun _ _ => L.smul_mem _) (fun _ _ => L.add_mem)

variable [NumberField K] [BoxBranchAPI]

lemma size_branch (d : ℝ) :
    boxOut p ⊤ ((branch σ m (basis p e)).ball d) = (m : ℝ≥0∞) * ENNReal.ofReal d := by
  have hw : BoxWord p (β^m) m := by
    simpa using (BoxBranchAPI.branch σ 0).letter.word.pow m
  have h := boxOut_comap_surjective _ (basis_surj p e)
    ⊤ ((slice p (β^m) d).restrictScalars R)
  rw [Submodule.comap_top,(sliceSize_word hw).real, ENNReal.ofReal_natCast] at h
  exact h

lemma contact_one : (p : T) ∈ boxSlice p β 1 := by
  simpa using (BoxBranchAPI.branch σ 0).match_p.mem

lemma contact_pow : (p : T)^m ∈ boxSlice p (β^m) 1 := by
  induction m with
  | zero => simpa using boxSlice_left p (1 : T) 1
  | succ m ih =>
    have h := contact_one σ
    rw [boxSlice,boxPair_comm] at ih h ⊢
    rw [pow_succ,pow_succ]
    exact boxPair_mul_mul ih h

lemma contact_slice (d) (hd : d ≤ Real.log p)
    (z : R) (hz : z ∈ slice p ((p : R)^m) d) :
    algebraMap _ T z ∈ slice p (β^m) d := by
  have hp : algebraMap R T ((p : R)^m) ∈ slice p (β^m) d := by
    rw [map_pow,map_natCast]
    exact (mem_slice ..).mpr ⟨1,by simpa,contact_pow σ m⟩
  obtain ⟨q,hq,h⟩ := (mem_slice ..).mp hz
  obtain ⟨u,v,rfl⟩ := mem_boxPair.mp h
  rw [map_add,map_mul,map_mul]
  exact add_mem (Ideal.mul_mem_left _ _ hp)
    (Ideal.mul_mem_left _ _ ((mem_slice ..).mpr ⟨q,hq,boxSlice_scale p (β^m) q⟩))

variable [ProfileAPI]

def branchStamp : Stamp p I where
  m := m
  read := branch σ m (basis p e)
  valid := valid_branch ..
  n := m
  r := Nat.card I * m - m
  split := by
    have := e.index_nonempty
    exact Nat.sub_add_cancel ((one_mul m).symm.le.trans
      (Nat.mul_le_mul_right m (Nat.succ_le_of_lt Nat.card_pos)))
  size := size_branch σ e m
  contact d hd := by
    intro z hz
    let _ := Fintype.ofFinite I
    change combine p (basis p e) z ∈ slice p (β^m) d
    rw [combine_apply,finsum_eq_sum_of_fintype]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    rw [balls,Submodule.mem_iInf] at hz
    exact Ideal.mul_mem_right _ _
      (contact_slice σ m d hd _ (mem_column.mp (hz i)))

def branchPlan (y : X → 𝓞 K) (B : I → ℕ)
    (hb : ∀ i, B i ≠ 0) (hy : ∀ i, Boxed (p^m * B i) (coordinates e y i)) :
    Plan p I X where
  toStamp := branchStamp σ e m
  y := coordinates e y
  B := B
  pos := hb
  boxed := hy

lemma branchPlan_mark (y : X → 𝓞 K) (B hb hy) :
    (branchPlan σ e m y B hb hy).mark = arith σ m y := by
  let P := branchPlan σ e m y B hb hy
  have h : (combine p (basis p e)).comp P.mat =
      combine p (fun i => algebraMap _ _ (y i)) := by
    apply linear_ext
    intro i
    have t : P.mat (Pi.single i 1) = fun j => (e.repr (y i) j : R) := by
      ext j
      simp [Plan.mat,P,branchPlan,coordinates]
    rw [LinearMap.comp_apply,t,reconstruction,combine_single,one_smul]
  apply Reading.ext
  · funext d
    change ((branch σ m (basis p e)).ball d).comap P.mat = _
    simp only [arith,branch,← Submodule.comap_comp,h]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
