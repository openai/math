module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Sample

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.SampleDigit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Cable

/-! Identification at samples, by digit catalyst comparison and heat. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open ArithmeticGeometry.Langlands
open Cyc Digit Fr LatticeModifications.Period EN Lab ArithmeticIntersections.Meters

variable {p : Nat.Primes} {G : Geo finiteKit} {m : ℕ}


open _root_.NumberField

variable [Observation] [Fr.API p] [CatalystAPI]

theorem Tone.sample_Z {M : PhysicalModel p G} {w : ℝ} (r : Tone p m)
    (law : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w) {i : ℕ} (hi : r.I = {i})
    (a : ℤ_[p.val]ˣ) (k : ℤ) {E : GField} (c : 𝓞 E) {ι : E →+* Cp p}
    (hc : ι c = character (r.n+i) a)
    (s : ℝ) (hs : s = ((i:ℤ)+k) • logP p) {t : ℝ} (ht : 0 ≤ t)
    {X : State G (leaf p m)}
    (hx : M.IsReading (r.β.riff m c s) ι t X) :
    r.Z M (sample a k) t = X := by
  have hz := sample_good a k
  obtain ⟨l₀,hl₀⟩ := clear_high r.I hz t
  obtain ⟨l₁,hl₁⟩ := exists_k_mul_logP p (r.β.hi s * t)
  let l := max l₀ l₁
  let b := mesh p l
  have hl := (hl₀ l (le_max_left ..)).packet r.β r.n hz.disk
  have wide : r.β.hi s * t ≤ l * logP p := hl₁.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right l₀ l₁) (logP_pos p).le)
  obtain ⟨d,hd⟩ := exists_tuned (integerMap ι c) wide
  let R := r.β.riff m c s
  let P := pick M m
  let D := P.D b
  have : PPower p D := meshPPower p l
  let z : leaf p m → D := P.view b
  have e : R.Match ι t d z := by
    intro x
    change d (digit 1 b (key p (lx x) (ly x))) =
      depthMk p _ (integerMap ι (value c x))
    erw [hd, value, map_sub (integerMap ι), map_mul (integerMap ι),
      map_natCast (integerMap ι), map_natCast (integerMap ι)]
  have hZ : Echo M t z (r.Z M (sample a k) t) (path 1 b (r.frame (sample a k)) t) :=
    (laws law m).heard (r.receives law hz) ht hl le_rfl
  apply hZ.eq law.model (reading_echo R hx ht e) ((path_ray hl).window ⟨ht, le_rfl⟩).valid
  rw [Tone.frame, hi]
  change Set.EqOn _ (catalyst (r.β.lo s) (r.β.hi s) t d) _
  apply r.β.sample_path (r.β.hi_pos s) _ _ _ _ ht
  · rw [Band.log_hi, hs]
  · rw [Band.log_lo, hs]
  · have ee : integerMap ι c = Ainf.theta p (Cp p) (Cyc.E (sample a (-((r.n+i:ℕ):ℤ)))) :=
      Subtype.ext (hc.trans (theta_sample ..).symm)
    rwa [← ee]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
