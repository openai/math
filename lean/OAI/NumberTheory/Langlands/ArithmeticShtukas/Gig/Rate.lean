module
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fee
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass

/-!
# Gauge-normalized contact fee

The KH receipt uses the width of two slots, in colors relative to the
gauge (not the actual lagged colors). No area factor here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Supply Filter Topology

variable {Leg : Type} [Fintype Leg]
variable (c : ClockData Leg) (s : Regional.Sign)

def rate (fc : Col → c.Color) (j : ℚ) (x : PIT.Qty) : ℝ :=
  c.fee s.pair.face fc (c.speed (fc s.left)) j (fun a => x a)

lemma rate_shift (fc : Col → c.Color) (j : ℚ) (x : PIT.Qty) (δ : Leg → ℝ) :
    rate c s (fun a => c.shift δ (fc a)) j x =
      c.vol δ ^ 2 * rate c s fc j x :=
  c.fee_shift ..

variable {c s}
variable {s' : Regional.Sign} {fc fc' : Col → c.Color} {j : ℚ} {x : PIT.Qty}

lemma left_inside (s : Regional.Sign) : (s.left : Col) ∈ s.pair.face :=
  Finset.mem_union_left _ s.left.property

lemma rate_color
    (e : ∀ a ∈ s.pair.face, fc a = fc' a) :
    rate c s fc j x = rate c s fc' j x := by
  unfold rate ClockData.fee
  have h : (fun a : s.pair.face => fc a) = fun a : s.pair.face => fc' a :=
    funext fun a => e a a.property
  rw [e _ (left_inside _),h]

lemma rate_inc
    (i : s.pair.face ⊆ s'.pair.face) (hub : (s.left : Col) = s'.left)
    (e : ∀ a ∈ s.pair.face, fc a = fc' a)
    (supp : s.pair.face.supports x) :
    rate c s fc j x = rate c s' fc' j x := by
  unfold rate
  rw [e _ (left_inside _),hub]
  refine c.fee_mono i e ?_
  intro a ha
  rw [supp a ha,Rat.cast_zero]

lemma rate_tendsto_qty (hw : ∀ i, c.speed (fc s.left) i ≠ 0)
    {I : Type} {f : Filter I} {xs : I → PIT.Qty}
    (hx : ∀ a ∈ s.pair.face, Tendsto (fun i => (xs i a : ℝ)) f (𝓝 (x a : ℝ))) :
    Tendsto (fun i => rate c s fc j (xs i)) f (𝓝 (rate c s fc j x)) :=
  c.tendsto_fee hw (fun _ _ => tendsto_const_nhds) hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
