module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Consequence
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Plain

/-!
# Pulse consequences of the RAD principle

Plain wires-ribbons-rays and arbitrary sound shape cones. For length
formulas assume `hs : B.Shimmers`; if `hl : B.Luminous`, one can
use `hl.shimmers`. Conversely `hr.luminous hs`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable [RadAPI]
variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U] [IsReduced R]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {a : U}

namespace Budget.Radial

variable (hr : B.Radial E)
include hr
open Shape

theorem wire_pair {I : Band} (hi : I.Pos) (p : U) (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (B.wire I p) (B.wire (I.stretch n hn) (n • p)) :=
  (flat_sound hr).level_pair hr hi p (0:ℝ) n hn

theorem ribbon_pair {I : Band} (hi : I.Pos) (a p : U) (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (B.ribbon I a p) (B.ribbon (I.stretch n hn) a (n • p)) := by
  simpa only [strip, flat_family] using (flat_sound hr).strip_pair hr hi a p (0:ℝ) 0 n hn

theorem ray_pair {I : Band} (hi : I.Pos) (a : U) (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (B.ray I a) (B.ray (I.stretch n hn) a) := by
  simpa only [cone, flat_family] using (flat_sound hr).cone_pair hr hi a (0:ℝ) n hn

theorem sensor_pair (a : U) :
    B.SensorPair E (B.ray .high a) ((flat B ℝ).sensor a 0) := by
  simpa only [cone, flat_family] using (flat_sound hr).sensor_pair hr a (0:ℝ)

theorem luminous (hs : B.Shimmers) : B.Luminous := by
  intro a x hx
  obtain ⟨e,h,he,hx⟩ := (hr.sensor_pair a).lift hs hx
  rw [(flat_regular hr.closed).mem_sensor, cone, flat_family] at h
  exact ⟨e,he,h,hx⟩

theorem detect {e : B.Trunc} (he : IsIdempotentElem e) (ht : B.Tame e) (a : U) :
    e.val ∈ B.ray .unit a ↔ B.slice .high e.val ∈ B.ray .high a := by
  simpa only [(flat_regular hr.closed).mem_sensor, cone, flat_family, and_iff_right ht]
    using (hr.sensor_pair a).test he

end Budget.Radial

namespace Budget.SensorPair

variable {H : AddSubgroup R} {A : Subring B.Trunc}
variable (h : B.SensorPair E H A) (hr : B.Radial E) (hs : B.Shimmers)
variable (G : Type) [AddCommGroup G] [Finite G]
include h hr hs

theorem part_size :
    E.size (Color.part B.quiet A G) = ENNReal.ofReal (Label.factor G) * E.size H :=
  h.part_size_of_quiet hs hr.day.quiet_pair G

theorem part_dime :
    E.dime (Color.part B.quiet A G) = Label.factor G * E.dime H := by
  rw [Point.dime, h.part_size hr hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Label.factor_nonneg G)]
  rfl

theorem part_tidy : E.Tidy (Color.part B.quiet A G) :=
  h.part_tidy_of_quiet hs hr.day.quiet_pair G

end Budget.SensorPair

variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {X : Shape B S} {s : S}

namespace Shape.Sound

variable (h : X.Sound E) (hr : B.Radial E)
include h hr

theorem detect {e : B.Trunc} (he : IsIdempotentElem e) (ht : B.Tame e) (a : U) (s : S) :
    e.val ∈ X.cone .unit a s ↔ B.slice .high e.val ∈ X.cone .high a s :=
  h.mem_sensor.symm.trans <| ((h.sensor_pair hr a s).test he).trans (and_iff_right ht)

theorem pulse_le_of_high {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]
    [IsOrderedAddMonoid T] [PosSMulMono ℝ T]
    {Y : Shape B T} (k : Y.Sound E) {b : U} {t : T}
    (hk : X.cone .high a s ≤ Y.cone .high b t) (G : Type*) [AddCommGroup G] :
    X.pulse G a s ≤ Y.pulse G b t :=
  (h.sensor_pair hr a s).part_le (k.sensor_pair hr b t) hk G

theorem pulse_bot_of_high (hk : X.cone .high a s = ⊥) (G : Type*) [AddCommGroup G] :
    X.pulse G a s = ⊥ := by
  apply le_bot_iff.mp
  rw [← Color.part_self (G := G) (Q := B.quiet)]
  exact (h.sensor_pair hr a s).part_le hr.day.quiet_pair hk.le G

variable (hs : B.Shimmers)
include hs

theorem lift {x : R} (hx : x ∈ X.cone .high a s) :
    ∃ e : B.Trunc, IsIdempotentElem e ∧ e.val ∈ X.cone .unit a s ∧ B.slice .high e.val = x := by
  obtain ⟨e,he,he',hx⟩ := (h.sensor_pair hr a s).lift hs hx
  exact ⟨e,he',h.mem_sensor.mp he,hx⟩

variable (G : Type) [AddCommGroup G] [Finite G] (a : U) (s : S)

theorem pulse_size :
    E.size (X.pulse G a s) = ENNReal.ofReal (Label.factor G) * E.size (X.cone .high a s) :=
  (h.sensor_pair hr a s).part_size hr hs G

theorem pulse_dime :
    E.dime (X.pulse G a s) = Label.factor G * E.dime (X.cone .high a s) :=
  (h.sensor_pair hr a s).part_dime hr hs G

theorem pulse_tidy : E.Tidy (X.pulse G a s) :=
  (h.sensor_pair hr a s).part_tidy hr hs G

end Shape.Sound

namespace Budget.Radial

variable (hr : B.Radial E) (hs : B.Shimmers)
include hr hs

variable (G : Type) [AddCommGroup G] [Finite G] (a : U)

theorem pulse_size :
    E.size (B.pulse G a) = ENNReal.ofReal (Label.factor G) * E.size (B.ray .high a) :=
  (hr.sensor_pair a).part_size hr hs G

theorem pulse_dime :
    E.dime (B.pulse G a) = Label.factor G * E.dime (B.ray .high a) :=
  (hr.sensor_pair a).part_dime hr hs G

theorem pulse_tidy : E.Tidy (B.pulse G a) :=
  (hr.sensor_pair a).part_tidy hr hs G

end Budget.Radial
end OAI.NumberTheory.Langlands.BlochKato.TP
