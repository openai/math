module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Folio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Degree

/-!
# Relaying lit status at common appointments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open Supply Stereo Cuisine Tide Emission PIT Anchor
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [Serre.Available.{0}]
namespace Origin

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (z : Origin l a) (K : Career s U W) (r : Mission.Run W o l (fun _ => a))

variable (q : Mission.Run W o l (fun _ => a))
variable (x : ℕ) {D : Face} (b : Bay D) (f : Pose l)

def Gown : Prop :=
  ∀ t : Buoy I B.N.op, t.Valid (quay K D) → b.Wide t.fare →
    z.Degree f x r q U (K.word t.toSticker)

variable {z K r q x b f}
variable {R T : Recipe U (gloss K) (Set Unit)}

omit [Serre.Available] in
lemma Gown.charged (g : z.Gown K r q x b f) : z.Charged K r x b f :=
  fun t v h => (g t v h).left

lemma Lit.exchange (g : z.Gown K r q x b f)
    (h : z.Lit K r x b f R) (e : z.Lit K q x b f T) :
    z.Lit K q x b f R where
  lamp := h.lamp
  charged := e.charged
  stamped t v hi p hp Ω := by
    obtain ⟨d,hr,hq⟩ := (g t v hi).common
    exact (e.stamped t v hi p hp Ω).trans
      ((e.stamped t v hi d hq Ω).symm.trans (h.stamped t v hi d hr Ω))

end Origin


end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
