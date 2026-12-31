module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.PitWear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafAlbum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseAlbum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Across
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint

/-!
# All-stage joint show
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology
open BX Selection

section
variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {u : Basis}

namespace Gala

variable (s : Story.Schedule) (T : PlaceTower)

section
variable {stockN : Counts} [StackBook stockN]

/-- Worn ordinary swatch for any frame. -/
def ord (h : g.d.U = u.U) (o : Frame u) : Swatch g.A o.val.loom (Ordinary.agenda o T s E) :=
  (Ordinary.album o T s E).tailor.wear (g.sky (h.trans o.prop.symm)) E

/-- Worn physical swatch at any tune. -/
def phys (h : g.d.U = u.U) (d : DialWeight u.single) : PhysProto g.A T u :=
  ⟨(Physical.album d T).tailor.wear (g.sky h) E⟩

def banner (h : g.d.U = u.U) (a' : Archive g.A) : Marking g.A :=
  a'.marking ⊔ (⨆ d, (phys T h d).marking) ⊔
    (⨆ o, (ord s T h o).mark (Ordinary.strong o))

end

/-- Joint markings across all repetition counts. -/
def marquee (h : g.d.U = u.U) (a' : Archive g.A) : Marking g.A :=
  ⨆ (c : Counts) (b : StackBook c), letI := b; banner s T h a'

lemma banner_le {stockN : Counts} [StackBook stockN]
    (h : g.d.U = u.U) (a' : Archive g.A) :
    banner s T h a' ≤ marquee s T h a' :=
  le_iSup_of_le stockN (le_iSup_of_le ‹StackBook stockN› le_rfl)

/-- Every worn swatch plays. -/
structure Show (h : g.d.U = u.U) (a : Archive B) (a' : Archive g.A) : Prop where
  valid : g.Valid s T a
  archive : a'.Valid
  across : Archive.Across (B.preserves_push g.v.m) a a'
  physical {stockN : Counts} [StackBook stockN] (d) : (phys T h d).Ready E
  ordinary {stockN : Counts} [StackBook stockN] (o) : (ord s T h o).Valid E
  tight {stockN : Counts} [StackBook stockN] (o) : (ord s T h o).Tight E
  joint (p) : p ∈ E → Marking.JointAt (marquee s T h a') p


end Gala
end

/-- Archiving any event in a basis makes a joint show possible. -/
class ShowAPI [VerticalSystem] : Prop where
  exists_show {rawFog : UFrame ℕ} [RawFree rawFog]
    {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [Full B.R] [HaveSun]
    {E} {g : Gala B E} {s T a} (hg : g.Valid s T a)
    {u : Basis} (h : g.d.U = u.U) : ∃ a', Gala.Show s T h a a'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

