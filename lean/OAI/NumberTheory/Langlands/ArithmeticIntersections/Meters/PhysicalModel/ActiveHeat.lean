module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cat
public import OAI.NumberTheory.Langlands.EN.HeatTail
public import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Heat in activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN

namespace PhysicalModel

variable {p : Nat.Primes} {G : Geo finiteKit} {M : PhysicalModel p G}
    {r : Reading} {ι : r.F →+* Cp p} {h : ℝ} {X : State G r.lab}

lemma IsReading.heat_snd (hx : M.IsReading r ι h X)
    (D : ALab finiteKit) [PPower p D] (d : D →+ DepthRing p (r.b * h)) (z : r.lab → D)
    (hm : r.Match ι h d z) {t : ℝ} (ht : 0 ≤ t) (hh : h ≤ t) :
    heat (.snd ..) (push (back r.lab D z)
      (0 ⊗ₑ M.read D (catalyst r.a r.b h d))) t =
      X ⊗ₑ anchor G D.lab t :=
  heat_tail_snd _ X 0 ht (fun _ hu => hx D d z hm _ (hh.trans hu))

lemma IsReading.unique (hx : M.IsReading r ι h X)
    {Y : State G r.lab} (hy : M.IsReading r ι h Y) :
    X = Y := by
  obtain ⟨D,hD,d,z,hm⟩ := r.exists_match p ι h
  have he := (hx.heat_snd D d z hm (le_max_right h 0) (le_max_left ..)).symm.trans
    (hy.heat_snd D d z hm (le_max_right h 0) (le_max_left ..))
  rw [← dist_eq_zero, ← dist_tens_tens_right X Y (anchor G D.lab (max h 0)), he, dist_self]

lemma Activates.heat_snd (ha : M.Activates)
    (L : Lab finiteKit) (hL : 2 ≤ Nat.card L)
    (f : L → ZMod p) (hf : Function.Injective f)
    (x h t : ℝ) (hpos : 0 < h) (hh : h ≤ t) :
    heat (.snd ..) (push (back L (primeLab p) f)
      (0 ⊗ₑ M.read (primeLab p) (pulse p x (Real.log (Nat.card L)) h))) t =
      anchor G L h ⊗ₑ anchor G (primeLab p).lab t :=
  heat_tail_snd _ _ 0 (hpos.le.trans hh)
    (fun _ hu => ha L hL f hf x h _ hpos (hh.trans hu))

end PhysicalModel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
