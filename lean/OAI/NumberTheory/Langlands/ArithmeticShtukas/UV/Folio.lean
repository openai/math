module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pledge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Promo
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive

/-!
# Claiming the URI

`Origin.Pages`: one lit pose fleet per side, issued at an appointment.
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

section
variable (K : Career s U W)

abbrev quay (D : Face) := K.years.harbor U D K.m
abbrev gloss := K.years.lamp K.m

open Classical in
def ink (t : Buoy I B.N.op) (p : K.Issue t.toSticker) (Ω : Set Unit) :=
  if () ∈ Ω then (K.radio t).speak U p else ⊤

end

namespace Origin

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (z : Origin l a) (K : Career s U W) (r : Mission.Run W o l (fun _ => a))

variable (x : ℕ) {D : Face} (b : Bay D) (f : Pose l)

def postal (t : Stereo.Sticker I) : K.Issue t :=
  fun i => z.pledge f x (r i) (K.word t i)

def imprint (D : Face) : Inlay (quay K D) (Set Unit) where
  k t := ink K t (z.postal K r x f t.toSticker)

def Paid (t : Buoy I B.N.op) (p : K.Issue t.toSticker) : Prop :=
  z.Grade f x r U (K.word t.toSticker) p

def Charged : Prop :=
  ∀ t : Buoy I B.N.op, t.Valid (quay K D) → b.Wide t.fare →
    z.Paid K r x f t (z.postal K r x f t.toSticker)

structure Lit (R : Recipe U (gloss K) (Set Unit)) : Prop where
  lamp : ULit b K.m R
  charged : z.Charged K r x b f
  stamped (t : Buoy I B.N.op) : t.Valid (quay K D) → b.Wide t.fare →
    ∀ p, z.Paid K r x f t p →
    ∀ Ω, ink K t p Ω = R.k t.fare (t.batch (quay K D)) Ω

def Page (R : Fleet l U (gloss K)) : Prop :=
  ∀ f, z.Valid f → z.Lit K r x b f (R f)

/-- The face field `K.f` has no mathematical effect; conventionally `d.face`. -/
structure Pages {d : Stereo.Twin} (σ : Strait d) (R T : Fleet l U (gloss K)) : Prop where
  left : z.Page K r d.x σ.left R
  right : z.Page K r d.y σ.right T

variable {z K r x b f} {R : Recipe U (gloss K) (Set Unit)}

lemma Lit.backs (h : z.Lit K r x b f R) :
    Backs b.Wide (z.imprint K r x f D) R :=
  fun t v w => h.stamped t v w _ (h.charged t v w)

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
