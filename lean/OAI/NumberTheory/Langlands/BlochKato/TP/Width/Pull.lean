module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Budget
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid.Hinge

/-!
# Pulling solutions apart in spectator splitting

Along two complementary steps to the same desk, we define a pullback
on the entire ambient module. This splits the push maps on scores
supported on the active axes, even before imposing any bounds. We prove
that on solution balls the pullback lands in bare tame scores, using the
pressure estimate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Gait Studio
open Filter Amp Concerto
open scoped NNReal

private theorem transfer_fee {E : Point} {X Y : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    {V : ACloud E X} {W : ACloud E Y} {f : X →ₗ[E.R] Y} {b c : ℝ}
    (h : V.Bound W f b c) (x : X) (r : ℝ≥0) :
    W.fee (f x) (b * r).toNNReal ≤ V.fee x r + ENNReal.ofReal c := by
  unfold ACloud.fee
  refine E.payBind le_rfl fun m hm => ?_
  simp only [mul_smul, ← E.equivar_linearMap f m x]
  exact (ACloud.bound_iff ..).mp h r r.prop (m • x)
    (by rw [Real.toNNReal_coe]; exact hm)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (S : Finset (Place ℚ)) {J : Type} [Fintype J] (r : Echo.Radar K J)

/-- Ambient map by pointwise cut. -/
def pull (d d' e : Desk K) :
    (e.concerto B T r).Score →ₗ[T.target.R] (d.concerto B T r).Score :=
  LinearMap.piMap fun x => LinearMap.piMap fun k => LinearMap.piMap fun _ : J =>
    B.cut T (e.page x k) (d.page x k) (d'.page x k)

variable {B T S r} (he : B.Endorsed T)
  {A : Finset ℕ} {z : ℕ} {d d' e : Desk K}

theorem pull_off {x : ℕ} {y : (e.concerto B T r).Score}
    (h : y x = 0) : pull B T r d d' e y x = 0 := by
  funext k j
  change B.cut T _ _ _ (y x k j) = _
  rw [h]
  exact map_zero _

include he

namespace Tripod

variable (s : Tripod D S A z d d' e)
include s

theorem push_pull {u : (e.concerto B T r).Score} (hu : ∀ x ∉ A, u x = 0) :
    push B T r d e (pull B T r d d' e u) + push B T r d' e (pull B T r d' d e u) = u := by
  funext x
  by_cases hx : x ∈ A
  · funext k j
    exact he.cut_add (s.pages hx k) (u x k j)
  · rw [Pi.add_apply, push_off (pull_off (hu x hx)),
      push_off (pull_off (hu x hx)), zero_add, hu x hx]

theorem pull_push {y : (d.concerto B T r).Score} {y' : (d'.concerto B T r).Score}
    (hy : ∀ x ∉ A, y x = 0) (hy' : ∀ x ∉ A, y' x = 0) :
    pull B T r d d' e (push B T r d e y + push B T r d' e y') = y := by
  funext x
  by_cases hx : x ∈ A
  · funext k j
    let f := B.rise T (d.page x k) (e.page x k)
    let g := B.rise T (d'.page x k) (e.page x k)
    exact (he.cut_iff (s.pages hx k) (f (y x k j) + g (y' x k j)) _).mpr
      ⟨y' x k j, (add_sub_cancel_left ..).symm⟩
  · rw [hy x hx]
    exact pull_off (by rw [Pi.add_apply, push_off (hy x hx), push_off (hy' x hx), zero_add])

/-- Pulls from a full solution ball are tame in the bare gauge.
For the proof, combine pressure with the polynomial loss for cutting.
This is our direct use of pressure in passing from the bounded-score
criterion to the splitting law. -/
theorem bare_tame (res : (e.tactus B T r).Result)
    {a : ℝ≥0} {u : (e.concerto B T r).Score} (hu : u ∈ full B T r e A a) :
    pull B T r d d' e u ∈ (bare B T r d).tame := by
  refine ACloud.pi_tame_finite _ A _ ?_ (fun x hx => pull_off (hu.2.1 x hx))
  intro x hx
  refine stream_tail (fun k => B.cloud T (d.page x k)) _ (fun k j => ?_) ?_
  · exact he.cut_tame (s.pages hx k)
      ((B.cloud T (e.page x k)).bounded (bare_of_full hu x k j))
  obtain ⟨C, _, vol⟩ := s.left.src.vol_page (by rw [s.left.src.b]; exact D.pos) x
  simp only [s.left.src.b, days, dy, Nat.cast_pow, Nat.cast_ofNat] at vol
  have gain := res.pressure (η := 0.06) (by norm_num) s.left.many a x hx
  filter_upwards [cutoff B.loudness C, gain] with k cfg hk j
  obtain ⟨H, hi, growth, cash⟩ := cfg
  rw [← vol] at cash
  exact ((B.cloud T (d.page x k)).fee_anti _ growth).trans <|
    (transfer_fee (he.cut_bound (s.pages hx k) hi) _ _).trans <|
      add_le_add (T.target.payMono (hk u hu) (fun _ ok => ok j)) cash

end Tripod

namespace Step

variable (s : Step D S A z d e)
include s

/-- Pushes on full solution balls have bare bounds. -/
theorem bare_ball {a : ℝ≥0} {y : (d.concerto B T r).Score} (hy : y ∈ full B T r d A a) :
    push B T r d e y ∈ (bare B T r e).ball (B.loudness * a) := by
  intro x
  by_cases hx : x ∈ A
  · intro k j
    have hit := he.rise_ball (page_high s.src x k) ((s.shared hx).page k)
      (NNReal.coe_nonneg (w k * a))
    rw [Real.toNNReal_coe, ← NNReal.coe_natCast, ← NNReal.coe_mul,
      Real.toNNReal_coe, mul_left_comm] at hit
    exact hit (bare_of_full hy x k j)
  · rw [push_off (hy.2.1 x hx)]
    exact ACloud.zero ..

end Step

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
