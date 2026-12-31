module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Lobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KBrokerCore

/-!
# Studio certification from the cabinet qualifications

Here we state the guarantees at which we can use the studio assembled
on this stage. Besides the year studio credentials (for the vacuum
output), all the way from broad use as a working studio to the
sparse footprints and the year pricing, we have:

* `event` for making general calls using the crown;
* `face`, `sync` for spacetime motions;
* direct per-pen settlement;
* criteria for no activity at a point.

Where the arguments for optics are the same (e.g., spacetime
motion), this also includes optical conclusions. For the optical
application proper and recovery, finer criteria can build on these.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Rotate

variable [Request] [Design] [Forecast]

namespace Cabinet

variable [Zoom] {σ : Type} (b : Cabinet)

/-- Optics on stage. -/
abbrev look [Pen.Press] [Pen.Chief] : b.studio.View := ⟨b.back, fun a => (b.score a).rig⟩

/-- Matching geometry. Here the criterion is global and including
remote samples for the occupied cells; there's no wing exchange. -/
structure Facing (a a' : Sky) (i : Iso) : Prop where
  nom : NomMatch i Set.univ (b.lobby a).base (b.lobby a').base
  cell (l) : l ∈ b.cells → CellMatch ⟨i,false⟩ Set.univ b.port 1 b.y b.scene.leaflet l
    false true (b.lobby a) (b.lobby a')

theorem facing_refl (a : Sky) : b.Facing a a .ident where
  nom := .refl ..
  cell _ _ := .refl

abbrev gear (l : Year.Cell) := (b.scene.soil l).gear b.toll b.y b.scene.leaflet l
abbrev mast (a : Sky) (l : Year.Cell) := (b.scene.soil l).mast ((),a)

/-- Criterion for no activity at a point. -/
structure Dark (a : Sky) (x : K4) : Prop where
  tiled (l) : l ∈ b.cells → ((b.lobby a).stave l).tiled = false
  away (l) : l ∈ b.cells → ∀ e z r, ((b.lobby a).stave l).Face e z r →
    (((b.lobby a).stave l).wing e).hit z r ≠ x

variable [Pen.Press]

abbrev snap (a : Sky) (l : Year.Cell) : Pen.Snap b.staff K :=
  (b.scene.stage ((),a)).snap b.y.menu l

/-- Criterion for sparse twin property at a point. -/
structure Twin (a a' : Sky) (x : K4) : Prop where
  pen (l) : l ∈ b.cells → (b.snap a l).Twin (b.snap a' l) x
  tile (l) : l ∈ b.cells → (b.mast a l).Afloat x → (b.mast a' l).Afloat x →
    ∀ k, (b.gear l).Freq k → (b.mast a l).tile k x = (b.mast a' l).tile k x

variable [Pen.Chief]

def stars (σ : Type) : Equiv.Perm (b.studio.Tag σ) :=
  have h : Function.Involutive (b.studio.flipTag (σ := σ)) :=
    Sum.rec (fun _ => rfl) (fun i => congrArg Sum.inr (b.flipStamp_twice i))
  ⟨_,_,h,h⟩

theorem perm_stars (d : MI (b.studio.Tag σ)) :
    perm (b.stars σ) d = b.studio.flip d := rfl

end Cabinet

class CrewTheory [Pen.Press] [Pen.Chief] : Prop where
  /-- Clearing an event for crown usage. The grammar is common to all
  qualifying plays. -/
  event [Zoom] {b : Cabinet} (h : b.Open) {σ β ρ : Type} [Finite σ] [Finite ρ]
      {e : b.Event σ β ρ} (he : e.Fit) :
    ∃ G, e.Admit G
  /-- Era studio certification, including fuel for broad use,
  recording, sparse use and pricing. -/
  mint [Zoom] {b : Cabinet} (h : b.Open) : b.studio.Mint b.y b.j b.drive
  /-- Sparse twin theorem for silent cabinets. -/
  frost [Zoom] {b : Cabinet} (h : b.Open) (hs : b.studio.Silent) :
    b.studio.Frost b.Twin
  /-- Pricing at the rank of the programs. -/
  fancy [Zoom] {b : Cabinet} (h : b.Open) :
    b.studio.Fancy b.y b.k b.drive (b.rich b.k)
  /-- Per-pen settlement. -/
  settled [Zoom] {b : Cabinet} (h : b.Open) {a g f}
      (hf : (b.studio.single a g f).Fine) {d} (hd : d.size ≤ b.studio.cap)
      (hne : (b.studio.single a g f).eff d ≠ 0) (l) (hl : l ∈ b.cells) :
    Pen.Settled (fun c => d (.inr (l,c)))
  /-- Optical flesh. -/
  flesh [Zoom] {b : Cabinet} (h : b.Open) {a g f}
      (hf : (b.studio.single a g f).Fine) {d} (hd : d.size ≤ b.studio.cap)
      {θ z} (hz : z ∈ b.port)
      (hne : (b.score a).ham (b.color (b.studio.single a g f)) Set.univ d (θ,z) ≠ 0) :
    b.studio.Flesh b.drive (b.rich b.k) d
  /-- Conjugate calls. -/
  pair [Zoom] {b : Cabinet} (h : b.Open) {σ : Type} [Finite σ]
      {t t' : b.studio.Take σ} (ht : t.Fine) (ht' : t'.Fine) (hp : t.Pair t') :
    ScoreSync ⟨.ident,true⟩ Set.univ b.port 1 (fun _ => false) (b.stars σ) (b.studio.domain σ)
      (b.score t.sky) (b.score t'.sky) (b.color t) (b.color t')
  /-- Calls matching under a spacetime motion. -/
  face [Zoom] {b : Cabinet} (h : b.Open) {σ : Type} [Finite σ]
      {t t' : b.studio.Take σ} {i} (hf : b.Facing t.sky t'.sky i)
      (ht : t.Fine) (ht' : t'.Fine) (hp : t.Cov t' i) :
    ScoreSync ⟨i,false⟩ Set.univ b.port 1 (fun _ => false) (Equiv.refl _) (b.studio.domain σ)
      (b.score t.sky) (b.score t'.sky) (b.color t) (b.color t')
  sync [Zoom] {b : Cabinet} (h : b.Open) {a a' i} (hf : b.Facing a a' i) :
    b.studio.Sync a a' i
  /-- Angular background guarantees. -/
  backdrop [Zoom] {b : Cabinet} (h : b.Open) :
    (∃ w, ∀ f ∈ b.back, UniformZ w (Function.uncurry f)) ∧
    ∀ f ∈ b.back, ∀ a z, z ∈ b.port → Hol (Function.uncurry f) (disc b.wA (a,z))
  /-- Away from all activity the metric is unchanged. -/
  empty [Zoom] {b : Cabinet} (h : b.Open) {σ : Type} [Finite σ]
      {t : b.studio.Take σ} (ht : t.Fine) {x} (hx : b.Dark t.sky x) {d}
      (hd : d.size ≤ b.studio.cap) (θ) :
    t.h d (θ,x) = t.meter d (θ,x)

namespace Cabinet.Open
export CrewTheory (event mint frost fancy settled flesh pair face sync backdrop empty)
end Cabinet.Open

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
