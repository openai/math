module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Channel
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Elevator

/-!
# Rise at fixed appointment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

abbrev higher (K : Career s U W) (n : (B.theme S W).Records) : Career s U W :=
  {K with m := n}

namespace Origin

variable (z : Origin l a) (K : Career s U W) (r : Mission.Run W o l (fun _ => a))
variable (x : ℕ) (D : Face) (f : Pose l)
variable {n : (B.theme S W).Records}

lemma rise (law : Elevator s) (r₁ : (castAt K D).Runs)
    (r₂ : (castAt (higher K n) D).Runs) (up : Rise U D K.m D n) (w) :
    RiseSails w (z.imprint K r x f D)
      (z.imprint (higher K n) r x f D) := by
  intro t v _ v' e Ω
  by_cases h : () ∈ Ω
  · simp only [imprint, ink, ite_eq_left h]
    apply law.speak (K := castAt K D) up r₁ r₂ t v v'
    filter_upwards [(castAt K D).extend_note up r₂ 0 0 v.focal.toLit] with i h
    have eq : K.word t.toSticker i = (higher K n).word t.toSticker i :=
      congrArg Almanac.Shipment.w h
    have aux : ∀ v w : Sigils, v = w → z.pledge f x (r i) v ≍ z.pledge f x (r i) w :=
      by rintro v w rfl; rfl
    exact aux _ _ eq
  · simp only [imprint, ink, ite_eq_right h]
    change (climb e).hom.push ⊤ = ⊤
    rw [Mor.push_top, (climb e).hom_epic.range]

variable {z K r x D f} {b : Bay D} {R : Recipe U (gloss K) (Set Unit)}

theorem Lit.rise [Solver] (law : Elevator s) (r₁ : (castAt K D).Runs)
    (r₂ : (castAt (higher K n) D).Runs) {p : K.years.Buttons} {code}
    (pr : Primed U p code D K.m) (pr' : Primed U p code D n)
    (up : Rise U D K.m D n)
    (h : z.Lit K r x b f R)
    {R' : Recipe U (gloss (higher K n)) (Set Unit)}
    (h' : z.Lit (higher K n) r x b f R') :
    RiseCross K.years D K.m n b.Wide R R' :=
  (Solver.urise pr pr' up _).high h.lamp.live h'.lamp.live
    h.backs h'.backs (Origin.rise z K r x D f law r₁ r₂ up b.Wide)

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
