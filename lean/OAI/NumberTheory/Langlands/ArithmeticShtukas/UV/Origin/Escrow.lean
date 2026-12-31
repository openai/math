module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Folio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Prism.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver

/-!
# Escrow activation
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

variable {J : Type} {W' : J → WireSys B.N} {V : UFrame J} {s' : g.Shop}
variable (L : Career s' V W')
variable (x : ℕ) {D : Face} (b : Bay D) (f : Pose l)
variable {c : U.Branch V}
variable {P : Projector (quay K D) (quay L D) c}

variable (hp : P.Plugged)
variable (T : Recipe V (gloss L) (Set Unit))

def varnish (D : Face) : Inlay (quay L D) (Set Unit) :=
  ⟨fun t => T.k t.fare (t.batch (quay L D))⟩

def Beams : Prop :=
  ∀ (u : P.Band) (t : Buoy I B.N.op) (w : t.Valid (quay K D)), b.Wide t.fare →
    (t.reindex c.base).Valid (quay L D) →
    ∀ p, z.Paid K r x f t p →
    ∀ Ω, Paints hp.flash.left (Flash.right c (quay L D).H)
      (((t.strip u).place hp).total w.holds)
      (ink K t p Ω) ((varnish L T D).k (t.reindex c.base) Ω)

variable {z K r L x b f hp T}


variable (deep : UDeep (Feed.lens hp (Set Unit)))

lemma Beams.sails (e : z.Beams K r L x b f hp T)
    (h : z.Charged K r x b f) :
    Sails hp b.Wide (z.imprint K r x f D) (varnish L T D) :=
  fun u t w hi v => e u t w hi v _ (h t w hi)

omit [GenericKit] [VelocityKit] in
lemma varnish_backs :
    Backs b.Wide (varnish L T D) T :=
  fun _ _ _ _ => rfl

include deep

lemma Beams.cross (e : z.Beams K r L x b f hp T) {R} (h : z.Lit K r x b f R)
    (t : ULit b L.m T) :
    Cross hp b.Wide R T :=
  deep.high h.lamp.live t.live h.backs varnish_backs (e.sails h.charged)

lemma Beams.acquire (u : P.Band) (sound : b.Sound)
    (he : ∀ t : Buoy I B.N.op, t.Valid (quay K D) → b.Wide t.fare →
      (t.reindex c.base).Valid (quay L D))
    (e : z.Beams K r L x b f hp T)
    (h : z.Charged K r x b f) (l : ULit b L.m T) :
    ∃ R, z.Lit K r x b f R := by
  obtain ⟨R,live,backs,cross,-,hw⟩ :=
    deep.pull l.live varnish_backs (e.sails h) (fun _ i => i.1)
  have kept := (deep.keep sound ⟨live, hw l.wavy⟩ ⟨l.live, l.wavy⟩ cross).mpr l.kept
  refine ⟨R, ⟨live,kept,hw l.wavy⟩, h, ?_⟩
  intro t w hi p hp' Ω
  have m := e u t w hi (he t w hi)
  refine Eq.trans ?_ (backs t w hi Ω)
  let k := Prism.paints (((t.strip u).place hp).total w.holds)
    hp.flash.left_scales zero_lt_one (Flash.right_scales _ _)
  exact (k.eq_iff (m p hp' Ω) (m _ (h t w hi) Ω)).mpr rfl

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
