module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Graduation
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat

/-!
# Seats for URI authorization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Notary
open scoped _root_.Topology

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape} {I : Type} {W : I → WireSys B.N}

variable (z : Origin l a) (x : ℕ)

open Terrain Tender Supply

variable (r s : Mission.Run W o l (fun _ => a))
variable (U : UFrame I) (G : Face) (t t' : Terrain l (fun _ => a))

/-- Form the camp for an appointment over the rig of this origin
(reads the rig's phases and displacements; fills in its nest by `z`). -/
abbrev camp {J : Type} (u : l.Rigging J I) : Camp S W J :=
  ⟨o,l,⟨z.cradle.nest, u.x, u.k⟩,z.cradle.ready,r,t⟩

/-- Paired URI authority at one epoch, before checking the hub price. -/
structure Seats : Prop where
  common : ∀ A g, Rate U G A g → ∃ p, Pass (hike r) U A g p ∧ Pass (hike s) U A g p
  office : ∃ (J : Type) (u v : l.Rigging J I),
    let p := z.camp r t u
    let q := z.camp s t' v
    p.Fair U G ∧ q.Fair U G ∧
    ∃ ban M, ∃ (H : Face) (_ : G ⊆ H) (c : Tuner) (L : ∀ i, Lobby S B (W i) H c),
      p.Hears U ban M L ∧ q.Hears U ban M L ∧
      ∀ᶠ i in U.f, p.rig.multiplier M i = q.rig.multiplier M i

/-- Epoch guarantees for the price permits. -/
structure Dawn (D : Daylight S) (b : Col) (A : Badges) (g : I → Badge → ℕ) : Prop where
  slot : b.1 = x
  hub : S.clock.speed (t.colors b) = z.w
  shaft : insert b A.face ⊆ G
  flight : Flight U A Badge.chip (fun i => (lens (g i)).micro)
  locked : z.Locked (r.during U) x (fun j => (r.site j).venue)
  morn : ∀ d : r.Fleck x, d.FirstLight (r.during U) z.root → d.blot.w = z.w →
    D.Morn (r.during U) r.site t (r.zoom g) A d z.j

/-- An epoch of years over which the receipt pair is authorized. -/
def Showing (D : Daylight S) (w : I → Sigils) : Prop :=
  ∃ G t t', z.Seats r s U G t t' ∧ ∃ b A g,
    z.Dawn x r U G t D b A g ∧ z.Dawn x s U G t' D b A g ∧
    (∀ᶠ i in U.f, w i = A.withZoom (g i))

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
