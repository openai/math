module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
public import OAI.NumberTheory.Langlands.Digit.Catalyst
public import OAI.ArithmeticGeometry.Langlands.IntegerMap
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# Identification of physical installations, and alphabet activation

See Paper 1 `realization:physical-installation`, `mixed:alphabet-distance`. Both
expressed in terms of distances to products on a full ray tail.
-/

@[expose] public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab

/-- Read the second letter after adding something depending on the first: this is
the **pullback gate**. -/
abbrev back (L : Lab finiteKit) (D : ALab finiteKit) (z : L → D) :
    Gate (L.prod D.lab) (L.prod D.lab) :=
  (shear D ⟨z, True.intro⟩).symm

variable {p : Nat.Primes} {G : Geo finiteKit}

/-- Match of catalyst data. -/
def Reading.Match (r : Reading) (ι : r.F →+* Cp p) (h : ℝ) {D : Type} [AddCommGroup D]
    (d : D →+ DepthRing p (r.b * h)) (z : r.lab → D) : Prop :=
  ∀ x, d (z x) = depthMk p (r.b * h) (integerMap ι (r.y x))

/-- Identification of a reading state by the catalyst rule, at one sector
and one duration `h > 0`. -/
def PhysicalModel.IsReading (M : PhysicalModel p G)
    (r : Reading) (ι : r.F →+* Cp p) (h : ℝ) (X : State G r.lab) : Prop :=
  ∀ (D : ALab finiteKit) [PPower p D] (d : D →+ DepthRing p (r.b * h)) (z : r.lab → D),
    r.Match ι h d z → ∀ t, h ≤ t →
      dist (push (back r.lab D z) (0 ⊗ₑ M.read D (catalyst r.a r.b h d)))
        (X ⊗ₑ anchor G D.lab t) ^ 2 = t^2 * G.rate D.lab

/-- The first digit label. -/
abbrev primeLab (p : Nat.Primes) : ALab finiteKit :=
  .ofFinite (ZMod p)

/-- First digit pulse, on the band of log frequencies (x, x+w]. -/
def pulse (p : Nat.Primes) (x w h : ℝ) : DShell p (ZMod p) :=
  let g := physical p (ZMod p)
  fun u => if toIocMod (logP_pos p) x u ≤ x+w then g.delta h g.std u else g.std u

/-- Activate k letters with a band of length log k. -/
def PhysicalModel.Activates (M : PhysicalModel p G) : Prop :=
  ∀ (L : Lab finiteKit), 2 ≤ Nat.card L →
  ∀ (f : L → ZMod p), Function.Injective f →
  ∀ x h t, 0 < h → h ≤ t →
    dist (push (back L (primeLab p) f) (0 ⊗ₑ M.read (primeLab p)
        (pulse p x (Real.log (Nat.card L)) h)))
      (anchor G L h ⊗ₑ anchor G (primeLab p).lab t) ^ 2 = t^2 * G.rate (primeLab p).lab

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Existence of catalyst data
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit

/-- Uniform choice of label and shear for all readings on a fixed alphabet and all
placements into `Cp`, up to a bounded depth. -/
lemma universal_cat (p : Nat.Primes) (L : Lab finiteKit) (B : ℝ) :
    ∃ D : ALab finiteKit, PPower p D ∧ ∃ z : L → D,
      ∀ t, t ≤ B → ∀ v : L → DepthRing p t,
        ∃ d : D →+ DepthRing p t, ∀ i, d (z i) = v i := by
  classical
  have hp : ‖((p : ℕ) : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap (Padic p) (Cp p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-B)) hp
  let := Fintype.ofFinite L
  let N := (p : ℕ) ^ k
  refine ⟨.ofFinite (L → ZMod N), inferInstanceAs (PPower (p : ℕ) (L → ZMod N)),
    fun i => Pi.single i 1, fun t ht v => ?_⟩
  have hn : (N : DepthRing p t) = 0 := by
    rw [← map_natCast (depthMk p t), depthMk_eq_zero]
    have hl := hk.le.trans (Real.exp_le_exp.mpr (neg_le_neg ht))
    rw [← norm_pow, ← Nat.cast_pow] at hl
    change ‖((N : unitBall (Cp p)) : Cp p)‖ ≤ _
    rw [Subring.coe_natCast]
    exact hl
  let g := ZMod.castHom (ringChar.dvd hn) (DepthRing p t)
  change ∃ d : (L → ZMod N) →+ DepthRing p t, ∀ i, d (Pi.single i 1) = v i
  refine ⟨⟨⟨fun x => ∑ j, g (x j) * v j, ?_⟩, ?_⟩, ?_⟩
  · simp
  · intro f f'
    simp [add_mul, Finset.sum_add_distrib]
  · intro i
    change ∑ j : L, g ((Pi.single i 1 : L → ZMod N) j) * v j = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

lemma Reading.exists_match (r : Reading) (p : Nat.Primes) (ι : r.F →+* Cp p) (h : ℝ) :
    ∃ D : ALab finiteKit, PPower p D ∧
      ∃ (d : D →+ DepthRing p (r.b * h)) (z : r.lab → D), r.Match ι h d z := by
  obtain ⟨D, hp, z, hz⟩ := universal_cat p r.lab (r.b * h)
  obtain ⟨d, hd⟩ := hz _ le_rfl (fun x => depthMk p _ (integerMap ι (r.y x)))
  exact ⟨D, hp, d, z, hd⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
