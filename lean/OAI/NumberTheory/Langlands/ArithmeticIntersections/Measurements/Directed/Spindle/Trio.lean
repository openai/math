module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Star.Foliage
import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.RankedMoments

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open Curvature Pricing.Prism Spool
open scoped Ac

variable {I : Type} {c : Clock I} {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
  [LengthComplete D] [TensorMeasured D] {F : Frame c D} {h : F.Valid}

/-! `starV` is indeed the V in the curvature inequality in the special
case of the star on three binary registers. -/

namespace Trio

abbrev row : Row := .ch .tip (.ch .tip .tip)
abbrev bin (_ : row.pos) := bit
abbrev α := row.word bin

def flip (a : α) : α :=
  Sum.elim (fun u => a (.inl u))
    (fun j => Bool.xor (a (.inl ())) (a (.inr j)))

def gate := moveMatrix flip

theorem invol [Fintype α] [DecidableEq α] : gate * gate = 1 := by
  have e : flip ∘ flip = id := by
    funext a j
    cases j with
    | inl => rfl
    | inr k =>
      change Bool.xor (a (.inl ())) (Bool.xor (a (.inl ())) (a (.inr k))) = a (.inr k)
      simp
  unfold gate
  rw [← moveMatrix_comp, e, moveMatrix_id]

private abbrev ctl (c : Clock I) := (Control.add c).both (Control.add c)

private theorem path (i) (a : (Row.bus c row bin).idx i) (j) :
    Row.paths c row bin i ((ctl c).perm i a) j = flip (Row.paths c row bin i a j) := by
  funext u
  cases u with
  | inl => rfl
  | inr k => cases k <;> rfl

private theorem operator :
    Spool.power (Row.paths c row bin) gate = fun i => moveMatrix ((ctl c).perm i) := by
  classical
  funext i
  refine Matrix.ext fun v w => ?_
  erw [moveMatrix_apply]
  unfold Spool.power gate
  rw [Matrix.of_apply]
  split
  · next e =>
      apply Finset.prod_eq_one
      intro j _
      rw [moveMatrix_apply, e, path, ite_eq_left rfl]
  · next ne =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp
        ((Row.paths c row bin i).injective.ne ne)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [moveMatrix_apply, ← path, ite_eq_right hj]

variable (x y : Vapor h)

abbrev sites : row.pos → Vapor h :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => x) (fun _ => y))

private abbrev glow : F.Flag (Row.bus c row bin) :=
  F.right c.bit _ (F.pack c.bit c.bit (x.read.flag _) (y.read.flag _))

private theorem flag (a : Arc h) : row.flag bin (sites x y) = glow x y := by
  have hz := a.read (Vapor.gaussian_zero h)
  rw [Vapor.encode_zero] at hz
  change F.pack c.bit _ ((0 : Vapor h).read.flag _)
    (F.pack c.bit c.bit (x.read.flag _) (y.read.flag _)) = _
  rw [hz]
  exact Frame.zero_pack _ _

theorem motion_eq [Fintype α] [DecidableEq α] (a : Arc h) :
    row.excursion bin (sites x y) gate invol = starV h.toLaw x.read y.read := by
  have e : powerIso (Row.paths c row bin) gate h.toLaw invol =
      (h.toLaw.control (ctl c)).toIsoA := by
    apply IsoA.ext
    exact congrArg (F.map (Row.bus c row bin) _) operator
  unfold Row.excursion displacement
  rw [flag x y a, e]
  rfl

end Trio

/-! Normalization side checks. -/

open MeasureTheory

theorem dist_sq_expansion {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (x y : Score2 L) :
    (dist x y ^ 2 = ∫ p, (p.1 - p.2)^2 ∂x.pairLaw y) ∧
      Integrable (fun p => (p.1 - p.2)^2) (x.pairLaw y) := by
  refine ⟨x.d2_sq_eq_integral y, ?_⟩
  rw [← Score.law_pairGrid]
  exact (((x.realizes_fst y).memLp x.l2).sub ((x.realizes_snd y).memLp y.l2)).integrable_sq

theorem Row.mass_bus (c : Clock I) (r : Row) (d : r.pos → Letter) :
    (Row.bus c r d).mass = 1 := by
  induction r with
  | tip =>
    exact (tendsto_const_nhds.congr (fun i => (Row.total c (d ()) i).symm)).limUnder_eq
  | ch s t ih ik =>
    change ((Row.bus c s (d ∘ Sum.inl)).tensor (Row.bus c t (d ∘ Sum.inr))).mass = 1
    rw [PureWire.mass_tensor, ih, ik, one_mul]

theorem ArcPrice.diag {p} (hp : ArcPrice h p)
    (s : Finset (Vapor h × ℝ)) (hn : s.Nonempty) :
    p.eval (.diag s hn) (fun _ : Bool => 1) =
      ((p.width .trivial s * Real.log 2 : ℝ) : WithBot ℝ) := by
  rw [Tensor.Price.width, dite_eq_left hn]
  cases e : p.eval (.diag s hn) (fun _ : Bool => 1) with
  | bot => exact (one_ne_zero (congrFun (hp.law.bot_iff.mp e) true)).elim
  | coe r =>
    rw [show Tensor.Tariff.trivial.side = 0 from rfl, sub_zero,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    rfl

open scoped NNReal in
/-- Equality in recovery's weighted motion assertion. -/
theorem Arc.motion (b : Arc h) {m} (hm : 2 ≤ m) {x : Fin m → Assignment F}
    (hx : Recovered h.toLaw x) (s : Star m) (a : s.Leaf → ℝ≥0) :
    let W := s.total (fun i => (x i).flag c.bit) a
    dist W (s.turn h.toLaw W) ^ 2 = Real.log 2 * (∑ i, (a i : ℝ)^2) := by
  dsimp only
  rw [Star.moves s a hx.motionLaw, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ((b.recovered hx).2 hm _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
