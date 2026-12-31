module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowScale

/-!
# Retaining the ordinary deformation streams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Glass

variable (g : Glass)

/-- Parameters to read a solo leg in the old units. -/
def solo (m : SoloLeg) : SoloLeg := ⟨m.x + g.shift, m.ℓ, g.a * m.a, g.a * m.b⟩

lemma solo_bijective : Function.Bijective g.solo := by
  let f (m : SoloLeg) : SoloLeg := ⟨m.x - g.shift, m.ℓ, m.a / g.a, m.b / g.a⟩
  have l : Function.LeftInverse f g.solo := fun m => by
    simp [f, solo, mul_div_cancel_left₀ _ g.age_pos.ne']
  have r : Function.LeftInverse g.solo f := fun m => by
    simp [f, solo, mul_div_cancel₀ _ g.age_pos.ne']
  exact ⟨l.injective, Function.RightInverse.surjective r⟩

lemma solo_fits (m : SoloLeg) (p : ℕ) (w : ℝ) :
    (g.solo m).Fits p (g.a * w) ↔ m.Fits p w := by
  constructor
  · rintro ⟨h,t,l,s,r⟩
    simp only [solo, mul_left_comm m.ℓ g.a] at *
    exact ⟨pos_of_mul_pos_right h g.age_pos.le,
      (mul_le_mul_iff_right₀ g.age_pos).mp t, l, s, (mul_lt_mul_iff_right₀ g.age_pos).mp r⟩
  · rintro ⟨h,t,l,s,r⟩
    refine ⟨mul_pos g.age_pos h, (mul_le_mul_iff_right₀ g.age_pos).mpr t, l, s, ?_⟩
    simpa only [solo, mul_left_comm m.ℓ g.a] using (mul_lt_mul_iff_right₀ g.age_pos).mpr r

lemma solo_request (m : SoloLeg) (p : ℕ) :
    g.request (m.req p) = (g.solo m).req p := by
  have z : g.read (0 : Profile (⊥ : GField).G) = 0 := by
    ext x
    exact mul_zero _
  simp only [solo, request, SoloLeg.req, z]

end Glass

namespace Flow

variable {B : Base} {s : Spindle B.R} (d : Flow B s)

theorem scale_solo (c : {x : ℝ // 0 < x}) (w : ℝ) (p : Nat.Primes) (m : SoloLeg) :
    (d.scale c).solo w p m = (d.solo w p ((Glass.scale c).solo m)).scale c := by
  simp only [solo, scale, Glass.solo_request]

open Arith

theorem along_solo {I : Type} {U : UFrame I} {A : I → Base} {t : ∀ i, Spindle (A i).R}
    (r : Base.Relay U A B) (k : Spindle.Thread r.p t s Set.univ)
    (f : ∀ i, Flow (A i) (t i)) {w : ℝ} (hw : 0 ≤ w) (p : Nat.Primes) (m : SoloLeg) :
    (along r k f).solo w p m =
      Stream.along (r.prime p) (k.bridge w hw) (fun i => (f i).solo w p m) := by
  simp only [solo, along, dite_eq_left hw]

end Flow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
