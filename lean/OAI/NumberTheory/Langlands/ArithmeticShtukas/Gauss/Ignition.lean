module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Receiver
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel.Valid.PhysicalHeat
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# The heat channel fires in a valid physical meter
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open Digit EN ArithmeticIntersections.Meters

private lemma tensor {K : LabelKit} {G : Geo K} {A B : Lab K}
    (x : State G A) (y : State G B) :
    entropy (.snd A B) (x ⊗ₑ y) = - lon y := by
  have lim := tendsto_neg_entropy (.snd A B) (x ⊗ₑ y)
  have eq : - entropy (.snd A B) (x ⊗ₑ y) = lon y := by
    refine tendsto_nhds_unique lim (Filter.Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    rw [readLine_snd, pairing_tens, pairing_comm (anchor ..), pairing_anchor,
      zero_pairing, zero_add, mul_div_cancel_left₀ _ ht.ne']
  exact neg_eq_iff_eq_neg.mp eq

lemma fires [ShellAPI] {p : Nat.Primes} {G : Geo finiteKit} {M : PhysicalModel p G}
    {w} (v : M.Valid w) : Fires M where
  heat D E := by
    refine ⟨readDir G (.snd D.lab E.lab),?_⟩
    intro x hx t ht box
    have e := v.heat_snd D E hx box ht (sub_zero _).le
    refine ⟨e,?_⟩
    change entropy (.snd D.lab E.lab) (M.read (D.prod E) x) = - lon (M.read E (right x))
    have line := entropy_heat (.snd D.lab E.lab) (M.read (D.prod E) x) ht
    rw [e, tensor, lon_warm] at line
    linarith
  cool A := by
    refine ⟨thermalDir G A (-1),?_⟩
    intro x t ht
    rw [thermalDir_ray _ _ _ ht, busemann_thermalDir]
    simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
