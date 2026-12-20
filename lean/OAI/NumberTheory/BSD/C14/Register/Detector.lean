module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Maps
import OAI.NumberTheory.BSD.Prob.Penalty.EndpointClosed
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} {B C : A.Bundle}

@[expose]
public def probePrice (B : A.Bundle) (x : B.Cut) : ℝ :=
  capCost len B.D.pressure x 1 1

public theorem probePrice_zero (h : B.Neutral) (x) :
    B.probePrice x = 0 ↔ B.Clear x := by
  rw [Clear, B.deg_eq_zero, and_iff_right h]
  exact B.closed_D.capCost_eq_zero (fun y _ => h.price_nonpos y) one_pos one_pos

public theorem probePrice_le (x) {y} (hy : B.Good y) :
    B.probePrice x ≤ -B.price y + dist y x := by
  simpa only [one_mul, probePrice, d_D] using B.D.capCost_diag_le hy x zero_le_one

public theorem le_probePrice {x z}
    (hz : ∀ y, B.Good y → z ≤ -B.price y + dist y x) :
    z ≤ B.probePrice x :=
  B.D.le_capCost_diag zero_le_one fun y hy => by rw [one_mul]; exact hz y hy

public theorem probePrice_lip (B : A.Bundle) (x y) :
    dist (B.probePrice x) (B.probePrice y) ≤ dist x y := by
  have h (x y) : B.probePrice y - B.probePrice x ≤ dist x y := by
    rw [sub_le_comm]
    apply le_probePrice
    intro z hz
    linarith only [probePrice_le y hz, dist_triangle z x y]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(h y x).trans_eq (dist_comm y x), h x y⟩

private theorem probePrice_map_le (e : B ≅ᵦ C) (x) :
    C.probePrice (e.fiber.hom.map x) ≤ B.probePrice x := by
  apply le_probePrice
  intro y hy
  refine (probePrice_le _ ((e.good_map y).mpr hy)).trans ?_
  rw [e.price_map]
  exact add_le_add le_rfl (e.fiber.hom.dist_map_le y x)

public theorem probePrice_map (e : B ≅ᵦ C) (x) :
    C.probePrice (e.fiber.hom.map x) = B.probePrice x := by
  apply le_antisymm (probePrice_map_le e x)
  have h := probePrice_map_le e.symm (e.fiber.hom.map x)
  change B.probePrice (e.fiber.symm.hom.map (e.fiber.hom.map x)) ≤ _ at h
  rw [← Obj.Hom.comp_map] at h
  simpa using h

private theorem press (B : A.Bundle) (p : Penalty B.Cut) (t : ℝ) :
    B.D.pressure t p = (B.D.penalize p).law.call (-t) := by
  rw [(B.closed_D.penalize p).call_law]
  rfl

variable [A.Tensor] [A.Tilted]

public theorem press_spectate (B : A.Bundle) (h : C.Neutral) (p : Penalty B.Cut) (t : ℝ) :
    (B ⊗ᵦ C).D.pressure t (p.push fun x => x ⊗ₛ ⊤) = C.rank * B.D.pressure t p := by
  have eq := Tilted.convolution B C p 0
  rw [Penalty.zero_push, add_zero, Degree.penalize_zero, law_D, neutral_iff_law.mp h,
    Law.amp, mul_smul_comm, mul_one, ← Law.amp] at eq
  rw [press, eq, Law.call_amp _ C.rank_nonneg, press B]

public theorem probePrice_spectate (B : A.Bundle) (h : C.Neutral) (x) :
    (B ⊗ᵦ C).probePrice (x ⊗ₛ ⊤) = C.rank * B.probePrice x := by
  unfold probePrice capCost
  have eq := press_spectate B h (Penalty.one (1+1) x) 1
  rw [Penalty.one_push] at eq
  rw [eq, Cut.len_tens, show len (⊤ : C.Cut) = C.rank from rfl]
  ring

end OAI.NumberTheory.BSD.AC.Bundle
