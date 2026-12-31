module

public import OAI.NumberTheory.Langlands.ED.Division.UnaryPencil
public import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
import OAI.NumberTheory.Langlands.ED.Code.Grid

/-!
# Square pencil spans in width 9

Proof via unary theta codes. Reduce to finite-level twisted codes by
deck decomposition; interpolate modulo θ (twice).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Division

open _root_.OAI.NumberTheory.Langlands.ED.Torsion Code

variable [Division] [TorsionData] [TorsionLaws] [Phases] [UnaryLaws]

namespace UnaryPencilProof

variable {f : P → K0} {d : ℤ} {u : P}

lemma step (hd : 1 < d) (hf : f ∈ code (2 + d) u) :
    ∃ g ∈ code (1 + d) u, ∃ h ∈ code d u, f = thetaFn * g + thetaX * h := by
  have ht : Function.Injective (red ∘ fun _ : Unit => 0) := fun _ _ _ => rfl
  obtain ⟨⟨h, hh⟩, eh⟩ := eval_surjective u ht (d := d) (by simpa) (fun _ => f 0 / thetaX 0)
  have hz : (f - thetaX * h) 0 = 0 := by
    have hx := (TorsionLaws.nonvanishing 0).resolve_left <|
      not_not.mpr ((TorsionLaws.zero_iff _).mpr period_zero)
    change f 0 - thetaX 0 * h 0 = 0
    rw [show h 0 = _ from congrFun eh (), mul_div_cancel₀ _ hx, sub_self]
  have hx : thetaX ∈ code 2 0 := (code_no_twist _).symm ▸ TorsionLaws.thetaX_mem

  have hh' := code_add_mul hx hh
  rw [zero_add] at hh'
  obtain ⟨g, ⟨hg, e⟩, -⟩ := code_div (sub_mem hf hh') ht (fun _ => hz)
  refine ⟨g, by simpa [show 2+d-1=1+d by omega] using hg, h, hh, ?_⟩
  rw [← sub_eq_iff_eq_add]
  exact funext fun x => by simpa [mul_comm] using e x

lemma split (hf : f ∈ code 9 u) :
    ∃ g ∈ code 7 u, ∃ h ∈ code 7 u, f = thetaFn^2 * g + thetaX * h := by
  obtain ⟨g, hg, h, hh, rfl⟩ := step (d := 7) (by decide) hf
  obtain ⟨g', hg', h', hh', rfl⟩ := step (d := 6) (by decide) hg
  refine ⟨g', hg', h + thetaFn * h', add_mem hh ?_, by ring⟩
  have hx : thetaFn ∈ code 1 0 := (code_no_twist _).symm ▸ TorsionLaws.theta_mem
  simpa only [zero_add] using! code_add_mul hx hh'

variable (n : ℤ) [NeZero n]

def join (v : Grid n → P → K0) (x : P) : K0 :=
  ∑ i, phase (0 - n * grid n 0 i) (x / n) * v i x

omit [Division] [TorsionData] [TorsionLaws] [Phases] [UnaryLaws] in
lemma per (i : Grid n) : Period (0 - n * grid n 0 i) :=
  red_eq_iff.mp (grid_red_mul 0 i).symm

omit [TorsionLaws] in
lemma decompose (hf : (fun x => f (n*x)) ∈ code (n^2*d) 0) :
    ∃ v, (∀ i, v i ∈ code d (grid n 0 i)) ∧ f = join n v := by
  obtain ⟨v, ⟨hv, e⟩, -⟩ := code_deck (NeZero.ne n) (grid_injective 0) grid_card (per n) hf
  refine ⟨v, hv, funext fun x => ?_⟩
  have hz : (n:P) ≠ 0 := by exact_mod_cast NeZero.ne n
  simpa only [mul_div_cancel₀ _ hz] using! e (x/n)

lemma join_mem {v} (hv : ∀ i, v i ∈ code d (grid n 0 i)) : join n v ∈ unary d := by
  have hz : (n:P) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine (unary_scale_iff (m := n) (by exact_mod_cast NeZero.ne n)).mp ?_
  rw [← Int.cast_pow, ← Int.cast_mul]
  apply TorsionLaws.tower
  rw [← code_no_twist]
  suffices ∑ i, (fun x => v i (n*x)) * phase (0 - n * grid n 0 i) ∈ code (n^2*d) 0 by
    convert this using 1
    funext x
    simp [join, hz, mul_comm]
  apply sum_mem
  intro i _
  simpa using code_phase (code_scale (hv i) n) (per n i)

lemma spanning (hf : f ∈ unary 9) :
    ∃ g ∈ unary 7, ∃ h ∈ unary 7, f = thetaFn^2 * g + thetaX * h := by
  obtain ⟨m, hm, hf⟩ := TorsionLaws.descend (n := 9) (by simpa using hf)
  have : NeZero (m:ℤ) := ⟨by positivity⟩
  obtain ⟨v, hv, rfl⟩ := decompose (d := 9) (f := f) m (by simpa [code_no_twist] using hf)
  choose g hg h hh e using fun i => split (hv i)
  refine ⟨_, ?_, _, ?_, show _ = _ * join m g + _ * join m h from ?_⟩
  · simpa using join_mem m hg
  · simpa using join_mem m hh
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, join, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [e, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  ring

abbrev w : Width Unit := Width.diag (fun _ => 9)

omit [Phases] [UnaryLaws] in
lemma lift_arrow (hf : f ∈ unary 7) :
    ∃ g : Arrow (0 + twice 1) w, arEval g = fun x => f (x ()) := by
  have hw : (7:ℚ) • 1 = w - (0 + twice 1) := by
    refine Width.ext (fun ⟨⟩ ⟨⟩ => ?_)
    norm_num [w, Width.diag, twice, Rat.smul_def]
  rw [mem_unary, hw, gamma_eq_range] at hf
  exact hf

set_option backward.isDefEq.respectTransparency.types false in
lemma conclusion : UnaryPencil := by
  constructor
  intro a
  have hw : (9:ℚ) • 1 = w := by
    refine Width.ext (fun ⟨⟩ ⟨⟩ => ?_)
    norm_num [w, Width.diag, Rat.smul_def]
  obtain ⟨g, hg, h, hh, e⟩ := spanning (f := fun z => arEval a (fun _ => z))
    (by rw [mem_unary, hw]; exact ⟨a, rfl⟩)
  obtain ⟨b, hb⟩ := lift_arrow hg
  obtain ⟨c, hc⟩ := lift_arrow hh
  refine ⟨b, c, TorsionLaws.injective _ _ ?_⟩
  funext x
  simpa [TorsionLaws.eval_comp, sqS, sqT, sqArrow, TorsionLaws.eval_tensor, TorsionLaws.eval_id,
    TorsionLaws.eval_pull, TorsionLaws.eval_s, TorsionLaws.eval_t,
    Matrix.mulVec, dotProduct, row, hb, hc] using! congrFun e (x ())

end UnaryPencilProof

public theorem unaryPencil : UnaryPencil := UnaryPencilProof.conclusion

end OAI.NumberTheory.Langlands.ED.Division

namespace OAI.NumberTheory.Langlands.ED.Standard

public scoped instance : Division.UnaryPencil := Division.unaryPencil

end OAI.NumberTheory.Langlands.ED.Standard
