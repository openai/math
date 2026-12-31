module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Matching geometry for WKB symmetry

Symmetry for the solver need not refer to a global deck group action on
each spacetime chart, nor even be global in spacetime: we'll also use it
for agreement with a different invocation on a common subregion. Thus, we
give a local criterion for comparing two sets of stave data on the region
of interest. It's exact, in the zoom field. The criterion includes some
width and some ruling movements; it's tailored to the actual pen
implementation.

The region has to accommodate movements to/from switches. On every active
wing aperture at a point in the region, we ask for a matching patch in the
partner geometry. We ask for pairing on a pitch halo **in patch
coordinates**, and also along the motion involving the hinge.

We don't ask for full-slope agreement if the nonlocal ink samples are
blank. Compare ADS bchirp (*Prescribing phases by sampling a function on
the ruling*); the blank program doesn't use even the Legendre phase of a
remote sample. To also have the option of sampling nonblank, there's a
stronger criterion, `full = true`.

This file gives the **stave** part of the criterion. Paired usage will
involve other parts too, like band/angle cutoff agreement (for optics),
matching nominal data, and ink rules on sets of samples.

Entry points: `StaveMatch`; `Samples` and `Centers` for the sets used in ink
rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open DSL Stave
open scoped Matrix

variable [Zoom]

section Wing

/-- A root aperture at which we ask for matching. -/
structure Flash (f : Wing K) (a : Coord K) : Prop where
  shine : 1 / 2 ≤ f.shine a.1
  canvas : 1 / 10 ≤ f.canvas a

/-- Matching at a pair of patch points. Compare `Wing.Deck`.
Note in particular the allowance for a jump in the eikonal; only the
rounded mask is to have integer jump. -/
structure Patch (ratio : K) (i : Iso) (f g : Wing K) (a b : Coord K) : Prop where
  ruling : b.2 = a.2
  pos : g.chart.pos b = i.pos (f.chart.pos a)
  hit (z) : g.hit z b = i.pos (f.hit z a)

  shine : g.shine b.1 = f.shine a.1
  canvas : g.canvas b = f.canvas a
  hinge : g.hinge b = f.hinge a
  slope : g.warp.slope b = f.warp.slope a
  q : g.q b.1 = f.q a.1
  p : g.p b.1 = f.p a.1
  w (z) : g.w z b = f.w z a
  pol (z) : g.pol z b = f.pol z a

  theta : IntK (g.theta b.1 - f.theta a.1)
  knit (j) : IntK (g.knit b.1 j - f.knit a.1 j)
  mask (z) : IntK (g.mask ratio z b.1 - f.mask ratio z a.1)

/-- Pair of patches, with a pitch halo and matching increments. -/
structure Paired (pitch : ℝ) (ratio : K) (i : Iso)
    (f g : Wing K) (a b : Coord K) : Prop where
  halo {h} : High pitch h → Patch ratio i f g (a + h) (b + h)
  theta_shift {h} : High pitch h →
    g.theta (b.1 + h) - g.theta b.1 = f.theta (a.1 + h) - f.theta a.1
  knit_shift {h} : High pitch h →
    g.knit (b.1 + h) - g.knit b.1 = f.knit (a.1 + h) - f.knit a.1
  fine_shift {h} : High pitch h →
    g.fine (b.1 + h) - g.fine b.1 = f.fine (a.1 + h) - f.fine a.1
  u_shift {h} : High pitch h →
    ∀ z, g.u z (b.1 + h) - g.u 0 b.1 = f.u z (a.1 + h) - f.u 0 a.1

/-- Ruling movement to be covered in root matching. -/
def Trail (f : Wing K) (a : Coord K) (s : K) : Prop :=
  (a.2 ≤ s ∧ f.hinge (a.1, s) < 1) ∨ (s ≤ a.2 ∧ 0 < f.hinge (a.1, s))

/-- Extra pairing along a whole ruling to enable sampling: in slope
coordinates, for a wing pair, compare what will be used by the sample.
If either light is bright we ask that they agree, also comparing positions
and the Legendre value. -/
def SlopePair (i : Iso) (f g : Wing K) (l l' : Launch K) : Prop :=
  ∀ y : K,
    let a := f.warp.unbend (l, y)
    let b := g.warp.unbend (l', y)
    (Bright (f.chart.light a) ∨ Bright (g.chart.light b)) →
      g.chart.light b = f.chart.light a ∧
      g.chart.pos b = i.pos (f.chart.pos a) ∧
      g.leg (l', y) = f.leg (l, y)

/-- Pair of patches at the root and along the motion. In `full` mode also
includes slope pairing. Here `U` is the region of interest on the first
side; the partner region is automatically `i.symm.pos ⁻¹' U`. -/
structure BridgePair (pitch : ℝ) (ratio : K) (U : Set K4) (i : Iso) (full : Bool)
    (f g : Wing K) (z : K) (a b : Coord K) : Prop where
  here : Paired pitch ratio i f g a b
  trail {s} : Trail f a s ∨ Trail g b s →
    f.hit z (a.1, s) ∈ U ∧ Paired pitch ratio i f g (a.1, s) (b.1, s)
  slope : full = true → ∀ ⦃h⦄, High pitch h → SlopePair i f g (a.1 + h) (b.1 + h)

/-- Stave criterion on a single wing. -/
structure WingMatch (pitch : ℝ) (ratio : K) (offsets : Set K) (U : Set K4) (i : Iso) (full : Bool)
    (f g : Wing K) : Prop where
  left {a z} : z ∈ offsets → Flash f a → f.hit z a ∈ U →
    ∃ b, BridgePair pitch ratio U i full f g z a b
  right {b z} : z ∈ offsets → Flash g b → i.symm.pos (g.hit z b) ∈ U →
    ∃ a, BridgePair pitch ratio U i full f g z a b

/-- Positions at which the nearby mesh along a slope can sample ink. -/
def Samples (pitch : ℝ) (offsets : Set K) (U : Set K4) (f : Wing K) : Set K4 :=
  { x | ∃ a z, z ∈ offsets ∧ Flash f a ∧ f.hit z a ∈ U ∧
    ∃ b : Coord K, High pitch (b.1 - a.1) ∧ Bright (f.chart.light b) ∧ x = f.chart.pos b }

/-- Positions at root centers. -/
def Centers (offsets : Set K) (U : Set K4) (f : Wing K) : Set K4 :=
  { x | ∃ a z, z ∈ offsets ∧ Flash f a ∧ f.hit z a ∈ U ∧ x = f.chart.pos a }

end Wing

/-- Offsets to be considered when asking for root matching. -/
def offsets (s : Stave K) : Set K :=
  bif s.tiled then {z | ∃ k, IntK k ∧ z - k ∈ Set.Icc 0 s.port} else Set.univ

/-- Stave criterion for comparing on `U`. Both staves use the given pitch
and mask ratio. With `flip`, the wings are swapped and we negate the tile
frequency in relating the two sail areas. `full` chooses the stronger
version. -/
structure StaveMatch (pitch : ℝ) (ratio : K) (U : Set K4) (i : Iso) (flip full : Bool)
    (s t : Stave K) : Prop where
  tiled : t.tiled = s.tiled
  port : t.port = s.port
  wing (e) : WingMatch pitch ratio (offsets s) U i full (s.wing e) (t.wing (xor e flip))
  flag {x} : x ∈ U → t.sail.flag (i.pos x) = s.sail.flag x
  freq {x} : x ∈ U → Bright (s.sail.flag x) →
    t.sail.freq (i.pos x) = (Wing.sign flip : K) • (i.m *ᵥ s.sail.freq x)

section Refl

variable (pitch : ℝ) (ratio : K) (full : Bool) (f : Wing K) (z : K) (a : Coord K)

theorem Patch.refl : Patch ratio .ident f f a a := by
  constructor <;> simp [IntK.zero]

theorem Paired.refl : Paired pitch ratio .ident f f a a := by
  constructor
  · intro _ _; exact .refl ..
  all_goals intros; rfl

theorem SlopePair.refl (l : Launch K) : SlopePair .ident f f l l := by
  simp [SlopePair]

theorem BridgePair.refl : BridgePair pitch ratio Set.univ .ident full f f z a a where
  here := .refl ..
  trail _ := ⟨Set.mem_univ _, .refl ..⟩
  slope _ _ _ := .refl _ _

theorem WingMatch.refl (zs : Set K) : WingMatch pitch ratio zs Set.univ .ident full f f where
  left _ _ _ := ⟨_, .refl ..⟩
  right _ _ _ := ⟨_, .refl ..⟩

theorem StaveMatch.refl (s : Stave K) :
    StaveMatch pitch ratio Set.univ .ident false full s s where
  tiled := rfl
  port := rfl
  wing e := by rw [Bool.xor_false]; exact .refl ..
  flag _ := by rw [Iso.pos_ident]
  freq _ _ := by rw [Iso.pos_ident, Wing.sign, Iso.m_ident, Matrix.one_mulVec, one_smul]

end Refl

variable {pitch : ℝ} {ratio : K} {U : Set K4} {i : Iso} {full : Bool}
  {f g : Wing K} {z : K} {a b : Coord K}

theorem Paired.patch (h : Paired pitch ratio i f g a b) : Patch ratio i f g a b := by
  simpa only [add_zero] using h.halo High.zero

theorem Patch.flash_iff (h : Patch ratio i f g a b) : Flash g b ↔ Flash f a := by
  constructor
  · intro hb; exact ⟨h.shine ▸ hb.shine, h.canvas ▸ hb.canvas⟩
  · intro ha; exact ⟨h.shine.symm ▸ ha.shine, h.canvas.symm ▸ ha.canvas⟩

theorem Patch.mem_iff (h : Patch ratio i f g a b) :
    i.symm.pos (g.hit z b) ∈ U ↔ f.hit z a ∈ U := by rw [h.hit, Iso.pos_symm_pos]

theorem BridgePair.weak (h : BridgePair pitch ratio U i full f g z a b) :
    BridgePair pitch ratio U i false f g z a b :=
  ⟨h.here, h.trail, by simp⟩

theorem WingMatch.weak {zs : Set K} (h : WingMatch pitch ratio zs U i full f g) :
    WingMatch pitch ratio zs U i false f g where
  left hz ha hx := (h.left hz ha hx).imp fun _ g => g.weak
  right hz hb hx := (h.right hz hb hx).imp fun _ g => g.weak

theorem StaveMatch.weak {flip} {s t : Stave K} (h : StaveMatch pitch ratio U i flip full s t) :
    StaveMatch pitch ratio U i flip false s t :=
  ⟨h.tiled, h.port, fun e => (h.wing e).weak, h.flag, h.freq⟩

theorem StaveMatch.offsets_eq {flip} {s t : Stave K}
    (h : StaveMatch pitch ratio U i flip full s t) : offsets t = offsets s := by
  rw [offsets, offsets, h.tiled, h.port]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
