module

public import OAI.NumberTheory.BSD.Cat.Form.Metric
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.Cat.Form.Pole
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Pole control of slope tails

In particular both call and put functions are Lipschitz in form distance,
uniformly in the threshold.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace Bundle.Paid

variable {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber} {k : ℝ}
variable (hf : B.Paid D f k)
include hf

lemma call_le (hi : Injective f) (s : ℝ) : B.call s ≤ D.call s + k := by
  refine B.call_le fun X hx => ?_
  have h := D.le_call (hf.good_map hx) s
  rw [Obj.Hom.len_map_of_injective hi] at h
  linarith only [h, hf.price_le_map_of_injective hi X]

lemma quot_le_comap (hs : Surjective f) {Y : D.Cut} (hy : D.Good Y) :
    B.mass - B.price (f.comap Y) ≤ D.mass - D.price Y + k := by
  have h := hf.rebate_deg ⊤ Y
  rw [top_inf_eq, Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hs, sup_top_eq,
      deg_top, deg_top, hy.deg_eq, (hf.rational.good_comap hy).deg_eq] at h
  simp only [← WithBot.coe_add, WithBot.coe_le_coe] at h
  linarith only [h]

lemma put_le (hs : Surjective f) (s : ℝ) : D.put s ≤ B.put s + k := by
  refine D.put_le fun Y hy => ?_
  have hr : B.rank - len (f.comap Y) = D.rank - len Y := by
    have h := f.len_grade ⊤ Y
    rw [top_inf_eq, Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hs, top_sup_eq,
        Obj.len_top, Obj.len_top] at h
    unfold Bundle.rank
    linarith only [h]
  have h := B.le_put (hf.rational.good_comap hy) s
  rw [hr] at h
  linarith only [h, hf.quot_le_comap hs hy]

end Bundle.Paid

namespace Form

variable {X : A.G.Obj} {L M : A.Form X}

lemma lipschitz_price (U : X.Cut) :
    LipschitzWith 1 (fun L : A.Form X => L.bundle.price U) :=
  lipschitz_of_directed _ fun _ _ h => by
    have hp := (paid_edist h).price_le_map_of_injective injective_id U
    rw [Obj.Hom.id_map U] at hp
    exact hp

lemma good_of_edist_ne_top (h : edist L M ≠ ∞) (U : X.Cut) :
    L.Good U ↔ M.Good U := by
  have hg := (paid_edist h).rational.good_map_iff (X := U) injective_id
  rw [Obj.Hom.id_map U] at hg
  exact hg.symm

lemma lipschitz_call (s : ℝ) : LipschitzWith 1 (fun L : A.Form X => L.bundle.call s) :=
  lipschitz_of_directed _ fun _ _ h => (paid_edist h).call_le injective_id s

lemma lipschitz_put (s : ℝ) : LipschitzWith 1 (fun L : A.Form X => L.bundle.put s) :=
  lipschitz_of_directed _ fun L M h => by
    rw [edist_comm] at h ⊢
    exact (paid_edist h).put_le surjective_id s

end Form
end OAI.NumberTheory.BSD.AC
