module
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Dup
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

namespace Sweep
open C09 Filter
open scoped Quaternion Topology Classical

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.MatrixLaw]

variable {I J K : Type} {n : ℕ}
variable (f : I ↪ J) (q : J) (i : Fin n)

def stepMap : LeavesPlus I K i → (J × Fin n) ⊕ K :=
  Sum.elim (Sum.elim
    (fun j => Sum.inl (f j.1, j.2))
    (fun k => Sum.inl (q, k.castLE i.isLt.le)))
    (Sum.elim Sum.inr (fun _ => Sum.inl (q, i)))

def last : LeavesPlus I K i := .inr (.inr ())

lemma stepMap_last : stepMap f q i (K := K) (last i) = .inl (q, i) := rfl

private lemma cast_lt (k : Fin i.val) : k.castLE i.isLt.le < i := k.isLt

lemma stepMap_injective (hf : ∀ j, f j ≠ q) : Function.Injective (stepMap f q i (K := K)) := by
  rintro ((⟨j, k⟩|k)|(x|_)) ((⟨j', k'⟩|k')|(y|_)) <;>
    simp [stepMap, hf, Ne.symm (hf _), (cast_lt i _).ne, (cast_lt i _).ne']

lemma stepMap_range (hf : ∀ j, j ∈ Set.range f ↔ j ≠ q) (x : (J × Fin n) ⊕ K) :
    x ∈ Set.range (stepMap f q i) ↔ ∀ k, x = .inl (q, k) → k ≤ i := by
  constructor
  · rintro ⟨((⟨j, k⟩|k)|(x|_)), rfl⟩
    · simp [stepMap, (hf _).mp ⟨j, rfl⟩]
    · simpa [stepMap] using (cast_lt i k).le
    · simp [stepMap]
    · simp [stepMap]
  · intro hx
    rcases x with ⟨j, k⟩|x
    · rcases eq_or_ne j q with rfl|hne
      · rcases (hx k rfl).lt_or_eq with hk|rfl
        · exact ⟨.inl (.inr ⟨k.val, hk⟩), rfl⟩
        · exact ⟨.inr (.inr ()), rfl⟩
      · obtain ⟨j', rfl⟩ := (hf _).mpr hne
        exact ⟨.inl (.inl (j', k)), rfl⟩
    · exact ⟨.inr (.inl x), rfl⟩

def scaleLast (x : LeavesPlus I K i) : ℝ := if x = last i then Real.sqrt n else 1

/-- Linearized length divided by a. -/
def cut (a : ℕ) (r : ℝ) : ℝ := (a : ℝ)⁻¹ + rate r (frac i) / n

variable [Fintype I] [Fintype J] [Fintype K]

private lemma push_diag (D : HMat K) (d : K → ℝ) (x y : K) :
    D.push (HMat.diag d).mat x y = d y • d x • D x y := by
  rw [HMat.mat_push, HMat.adj_mat, HMat.mat_diag, QMat.mul_diag_apply, QMat.diag_mul_apply,
    Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul]

omit [Fintype I] in
private lemma leafMap_inl (x : I × Fin n) : leafMap i (.inl x) = .inl x.1 := rfl

omit [Fintype I] in
private lemma leafMap_inr (x : Fin i.val) : leafMap (I := I) i (.inr x) = .inr () := rfl

private lemma fractions (_ : Fin i.val) :
    let x := (Real.sqrt n)⁻¹
    let y := (Real.sqrt i.val)⁻¹
    let z := (frac i).val
    y * Real.sqrt z = x ∧ x * y * Real.sqrt z = x * x ∧
      y * x * Real.sqrt z = x * x ∧ y * y * z = x * x := by
  intro x y z
  have h : y * Real.sqrt z = x := by
    have hi : 0 < (i.val : ℝ) := by exact_mod_cast (‹Fin i.val›).pos
    dsimp only [z, frac, x, y]
    rw [Real.sqrt_div hi.le, div_eq_mul_inv, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨h, by rw [mul_assoc, h], by rw [mul_comm y x, mul_assoc, h], ?_⟩
  rw [← h, mul_mul_mul_comm y (Real.sqrt z), Real.mul_self_sqrt (frac i).prop.1]

lemma push_step (hf : ∀ j, f j ≠ q) (r : ℝ) (D : HMat (J ⊕ K)) :
    ((expand a n D).select (stepMap f q i) - cut i a r • HMat.diagId {last i}).push
        (HMat.diag (scaleLast i)).mat =
      replicate i a r (D.select (peelMap f q)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hz := (Real.sqrt_pos.2 hn).ne'
  ext x y : 2
  rw [push_diag, HMat.mat_sub, QMat.sub_apply, HMat.select_apply]
  rcases x with (⟨j, l⟩|l)|(k|_) <;> rcases y with (⟨j', l'⟩|l')|(k'|_) <;>
    simp [scaleLast, last, expand, stepMap, QMat.diagId_apply, replicate,
      expandMat_inl_inl, expandMat_inl_inr, expandMat_inr_inl, expandMat_inr_inr,
      QMat.one_apply, doubled, dup, dupEdge, amplitude, peelMap,
      hf, Ne.symm (hf _), (cast_lt i _).ne, (cast_lt i _).ne',
      leafMap_inl, leafMap_inr, fiberSize_leafMap_inl, fiberSize_leafMap_inr, HMat.star_apply,
      smul_smul, mul_inv_cancel₀ hz, mul_inv_cancel_left₀ hz]
  case inr.inr.inr.inr =>
    rw [cut, add_smul, add_sub_add_left_eq_sub, smul_sub, smul_smul, smul_smul,
      mul_div_cancel₀ _ hn.ne', ← mul_inv, Real.mul_self_sqrt hn.le, mul_inv_cancel₀ hn.ne',
      one_smul]
  all_goals obtain ⟨h, h₁, h₂, h₃⟩ := fractions i ‹Fin i.val›; simp only [h, h₁, h₂, h₃]

lemma cut_le (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    cut i a r ≤ length a r i / a := by
  have ha' : 0 < (a : ℝ) := by positivity
  rw [le_div_iff₀ ha', cut, add_mul, inv_mul_cancel₀ ha'.ne', mul_comm _ (a : ℝ)]
  exact length_lower a hr i

lemma center_step_le (hf : ∀ j, f j ≠ q) {r : ℝ} (hr : 0 < r) (D : HMat (J ⊕ K)) :
    n * S.center 0 ((expand a n D).select (stepMap f q i) -
      (length a r i / a) • HMat.diagId {last i}) ≤
    S.center 0 (replicate i a r (D.select (peelMap f q))) := by
  have hz : 0 ≤ scaleLast (I := I) (K := K) i := fun x => by
    rw [Pi.zero_apply, scaleLast]; split <;> positivity
  rw [← push_step f q i hf, S.center_scale _ _ _ hz (fun _ _ _ => rfl)]
  have hp : ∏ x : LeavesPlus I K i, scaleLast i x ^ 2 = (n : ℝ) := by
    simp [scaleLast, apply_ite (· ^ 2)]
  rw [hp]
  apply mul_le_mul_of_nonneg_left (S.center_mono 0 (sub_le_sub_left ?_ _)) (by positivity)
  exact smul_le_smul_of_nonneg_right (cut_le i (Sky.Basic.pos' S) hr) (HMat.diagId_nonneg _)

omit [Fintype K] in
lemma select_trim (D : HMat K) (t : ℝ) {e : J → K} (he : e.Injective) (j : J) :
    (D - t • HMat.diagId {e j}).select e = D.select e - t • HMat.diagId {j} := by
  ext x y : 2
  simp only [HMat.select_apply, HMat.mat_sub, QMat.sub_apply, HMat.mat_smul,
    QMat.smul_apply, HMat.mat_diagId, QMat.diagId_apply, Finset.mem_singleton, he.eq_iff]

omit [Fintype K] in
lemma center_trim_congr (D : HMat K) (t : ℝ) {e : I → K} {e' : J → K}
    (he : e.Injective) (he' : e'.Injective) (hr : Set.range e = Set.range e')
    {x : I} {y : J} (h : e x = e' y) :
    S.center 0 (D.select e - t • HMat.diagId {x}) =
    S.center 0 (D.select e' - t • HMat.diagId {y}) := by
  rw [← select_trim D t he, ← select_trim D t he', h]
  let u := Equiv.ofInjective e he
  let v := Equiv.ofInjective e' he'
  let g := (u.trans (Set.equivOfEq hr)).trans v.symm
  have hg (i : I) : e' (g i) = e i := by
    change (v (v.symm _)).val = _
    rw [v.apply_symm_apply]; rfl
  rw [← center_select S ((D - _).select e') g]
  congr 1
  ext i j : 2
  simp only [HMat.select_apply, hg]

lemma eventually_step {q : J} {D : HMat (J ⊕ K)}
    {r m c : ℝ} {b : QCol K} {C : HMat K}
    (hr : 0 < r) (h : Peel D q m c b C)
    {ι : Type} {u : Filter ι} {N : ι → ℕ} (hN : Tendsto N u atTop)
    {D' : ι → HMat (J ⊕ K)} (hD : Tendsto D' u (𝓝 D)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u, StepLE (center S) a (N t) (D' t) q r (m ^ a * bill (center S) a r c b C + ε) := by
  obtain ⟨hc, I, _, f, hf, A, B, C₀, hD₀, hA, rfl, hs⟩ := h
  have hf' (j : I) := (hf _).mp ⟨j, rfl⟩
  have ht : Tendsto (fun t => (D' t).select (peelMap f q)) u (𝓝 (A.block B C₀)) := by
    rw [← hD₀]
    exact ((HMat.continuous_select _).tendsto D).comp hD
  filter_upwards [eventually_replicate S r hr A B C₀ hA hc hs ht hN hε] with t hrep
  intro i L _ e l hl he
  dsimp only [center]
  rw [center_trim_congr S _ _ e.injective (stepMap_injective f q i hf')
    (by ext; rw [he, stepMap_range f q i hf]) (hl.trans (stepMap_last ..).symm),
    le_div_iff₀' (by exact_mod_cast i.pos : 0 < (N t : ℝ))]
  exact (center_step_le S f q i hf' hr _).trans (hrep i)

end Sweep
end OAI.NumberTheory.BSD.RADCOM.C10
