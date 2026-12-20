module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
public import OAI.NumberTheory.BSD.C05.Energy.EI

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints
open HeckeWeil.AR

variable {P : Paint}

namespace MatrixDegree

variable {L : Type*} [RankLat L] (D : MatrixDegree P L) {X Y : P.Swatch} {e : P.Euler}

section

variable {ι : Type*} [Fintype ι] (V : ι → L) {a : ι → ℝ}

lemma channel_bid (hx : 0 ≤ X) (ha : 0 ≤ a) :
    D.channel (bid X V a) = (D.view X).fee V a := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun x hr => ?_
  rw [D.d_channel_bid hx V ha hr, (D.view X).d_fee V ha hr, D.d_view hx]

lemma energy_bid (hx : 0 ≤ X) (ha : 0 ≤ a) :
    D.energy (bid X V a) = ((D.view X).fee V a).energy := by
  rw [energy, D.channel_bid _ hx ha]

end

variable {D}

lemma Basic.gain_fee {ι : Type} [Fintype ι] (h : D.Basic e)
    {V : ι → L} (hv : ∀ i, D.reg (V i)) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {a : ι → ℝ} (ha : 0 ≤ a) :
    ((D.view X).fee V a).energy + e X Y + ∑ i, a i * (Y ⬝ₘ D.d (V i)) ≤
      ((D.view (X+Y)).fee V a).energy := by
  have k := h.dec hv hx hy ha le_rfl
  rw [pay_bid, ← bid_add, add_zero, D.energy_bid _ hx ha,
    D.energy_bid _ (add_nonneg hx hy) ha] at k
  simpa only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, add_assoc] using k

lemma Basic.gain_feeOne (h : D.Basic e) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {x : L} (hr : D.reg x) :
    ((D.view X).feeOne x).energy + e X Y + Y ⬝ₘ D.d x ≤
      ((D.view (X+Y)).feeOne x).energy := by
  simpa [Degree.feeOne] using h.gain_fee (fun _ : Unit => hr) hx hy
    (a := fun _ => 1) (fun _ => zero_le_one)

lemma Basic.draft_good (h : D.Basic e) : D.draft.Good e where
  finite hx := by simpa only [draft_view] using h.finite hx
  gain hx i y p := by
    rw [D.draft_view]
    exact h.gain_feeOne hx.nonneg (P.probe_nonneg i y) p.2

end MatrixDegree

namespace MatrixDegree.Basic

variable [DraftAPI] {L : Type 1} [RankLat L] {D : MatrixDegree P L} {e : P.Euler}

lemma isClose (h : D.Basic e) : D.IsClose D.close :=
  h.draft_good.isClose

lemma close_eq (h : D.Basic e) (hc : D.Closed) : D.close = D :=
  (h.isClose.eq_of_closed hc).symm

lemma rusc (h : D.Basic e) (hc : D.Closed) : D.RUSC := by
  rw [← h.close_eq hc]
  exact h.isClose.rusc

end MatrixDegree.Basic

end OAI.NumberTheory.BSD.Paints
