module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.EquationTransfer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize

/-!
# Transferring through the same area

Changing tile, including layer-label resolution. We only need agreement
on the region in question.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a b : Tile X} {s : Set X}

open EmissionCurve in
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.same_surface
    [Frame X] [Params] [EmissionCurve] [Props] [Fits a] [Fits b]
    {z} (l : z ⊆ a.dom) (r : z ⊆ b.dom) : SameWall z (surface a) (surface b) where
  R _ hx := ((stamp_R _).apply (l hx)).trans ((stamp_R _).apply (r hx)).symm
  Z _ hx := ((stamp_Z _).apply (l hx)).trans ((stamp_Z _).apply (r hx)).symm
  nr _ hx := ((stamp_nr _).apply (l hx)).trans ((stamp_nr _).apply (r hx)).symm
  nz _ hx := ((stamp_nz _).apply (l hx)).trans ((stamp_nz _).apply (r hx)).symm

/-! ## Changing tile

Feed the two tile pages into the general transfer calculus over the shared
region. Same for columns (vacuum).
-/

namespace SameArea

variable (r : SameArea s a b)

include r

theorem symm : SameArea s b a := ⟨r.isOpen, r.right, r.left⟩

theorem prod {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {t : Set Y} {a' b' : Tile Y} (q : SameArea t a' b') :
    SameArea (s ×ˢ t) (a.prod a') (b.prod b') :=
  ⟨r.isOpen.prod q.isOpen, prod_mono r.left q.left, prod_mono r.right q.right⟩

theorem pd (v : X) {f g} (h : Same s (a := a) (b := b) f g) :
    Same s (TrigonometricField.pd v f) (TrigonometricField.pd v g) := by
  intro x hx
  have e : ⇑f =ᶠ[𝓝 x] ⇑g := eventually_of_mem (r.isOpen.mem_nhds hx) h
  exact TrigonometricField.pd_congr (r.left hx) (r.right hx) e v

theorem pdSky (v : X × 𝓡) {f : TrigonometricField a.sky}
    {g : TrigonometricField b.sky} (h : SameSky s f g) :
    SameSky s (TrigonometricField.pd v f) (TrigonometricField.pd v g) :=
  have q : SameArea (s ×ˢ Column.heightTile.dom) a.sky b.sky :=
    r.prod ⟨Column.heightTile.isOpen, Subset.rfl, Subset.rfl⟩
  fun x hx y hy => q.pd v (fun z hz => h z.1 hz.1 z.2 hz.2) (x, y) ⟨hx, hy⟩

variable (t x α : X)

def pass (_r : SameArea s a b) : Pass (Column.fld a t x α) (Column.fld b t x α) where
  region := s
  map := id
  read _ := RingHom.id _
  left := TrigonometricField.ev
  right := TrigonometricField.ev

theorem flatPass : (r.pass t x α).Flat where
  lift h y hy z hz := (TrigonometricField.fst_apply _
    (show (y, z) ∈ a.sky.dom from ⟨r.left hy, hz⟩)).trans
    ((h y hy).trans (TrigonometricField.fst_apply _
      (show (y, z) ∈ b.sky.dom from ⟨r.right hy, hz⟩)).symm)
  tr h y hy := (TrigonometricField.slice_apply _ Column.height_zero (r.left hy)).trans
    ((h y hy _ Column.height_zero).trans
      (TrigonometricField.slice_apply _ Column.height_zero (r.right hy)).symm)
  H y hy z hz := (Column.fld_H t x α (show (y, z) ∈ a.sky.dom from ⟨r.left hy, hz⟩)).trans
    (Column.fld_H t x α (show (y, z) ∈ b.sky.dom from ⟨r.right hy, hz⟩)).symm
  dx h := r.pdSky _ h
  da h := r.pdSky _ h
  dh h := r.pdSky _ h
  smul z _ _ h y hy := congrArg (z • ·) (h y hy)
  cont_left y := TrigonometricField.continuous_apply y
  cont_right y := TrigonometricField.continuous_apply y

variable {t x α : X}

theorem vacuum {w v c d} (hw : SameWall s w v) (hc : SameAir s c d)
    (h : (Column.fld a t x α).Vacuum s w c) :
    (Column.fld b t x α).Vacuum s v d :=
  (r.flatPass t x α).vacuum hw hc (mapsTo_id _) h

variable (t x α : X)

section
variable {z : TrigonometricField a} {z' : TrigonometricField b} (hz : Same s z z')
  (l : ‖z‖ < Column.reach) (l' : ‖z'‖ < Column.reach)
  {f : TrigonometricField a.sky} {g : TrigonometricField b.sky} (h : SameSky s f g)
include hz l l' h

theorem eval : Same s ((Column.fld a t x α).eval z f) ((Column.fld b t x α).eval z' g) :=
  (r.flatPass t x α).eval hz h l l'

end

variable [CellCap a] [CellCap b]

theorem covers : SameArea ((s ×ˢ yBand.dom) ×ˢ qBand.dom) a.qSlab b.qSlab :=
  ((r.prod (a' := yBand.tile) (b' := yBand.tile)
    ⟨yBand.tile.isOpen, Subset.rfl, Subset.rfl⟩).prod
      ⟨a.qBand.tile.isOpen, Subset.rfl, Subset.rfl⟩)

theorem pdLayer (v : (X × 𝓡) × 𝓡) {f : a.FVol} {g : b.FVol} (h : SameLayer s f g) :
    SameLayer s (stripMap (TrigonometricField.pd v) f) (stripMap (TrigonometricField.pd v) g) :=
  fun _ hy k i _ hz _ hq =>
    r.covers.pd v (f := f k i) (g := g k i)
      (fun _ h' => h _ h'.1.1 k i _ h'.1.2 _ h'.2) _ ⟨⟨hy, hz⟩, hq⟩

attribute [local instance high] cacheFVol

def pull (_r : SameArea s a b) : Pull (fld a t x α) (fld b t x α) where
  region := s
  map := id
  read _ := AlgHom.id _ _

theorem flat : (r.pull t x α).Flat where
  patch := ⟨r.isOpen, r.right⟩
  valid := fun _ h => r.left h
  dh u _ _ h := by cases u <;> exact r.pd _ h
  dhL u _ _ h := by cases u <;> exact r.pdLayer _ h
  dq h := r.pdLayer _ h

end SameArea

section

variable [CellCap a] [CellCap b]

namespace SameArea

attribute [local instance high] cacheFVol

variable [PagesTheory] {s : Set X} (r : SameArea s a b) (t x α : X)
  {w : Wall (TrigonometricField a)} {w' : Wall (TrigonometricField b)} (hw : SameWall s w w')
include r hw

theorem velocity {l l'} (hl : SameFilm s l l') :
    Trip.Rel (SameLayer s) ((fld a t x α).velocity w l) ((fld b t x α).velocity w' l') :=
  (r.flat t x α).velocity hw hl

variable {t x α}

theorem laws {S S'} (hS : SameStory s S S') {f f'} (hf : SameLayer s f f')
    (h : (fld a t x α).Laws s w f S) : (fld b t x α).Laws s w' f' S' :=
  (r.flat t x α).laws (mapsTo_id _) hw hS hf h

theorem meets {i i'} (hi : SameRim s i i') {p p'} (hp : Same s p p') {v v'}
    (hr : Same s v.r v'.r) (hz : Same s v.z v'.z) (ha : Same s v.a v'.a)
    (h : (fld a t x α).Meets s w i p v) : (fld b t x α).Meets s w' i' p' v' :=
  (r.flat t x α).meets (mapsTo_id _) hw hi hp ⟨hr, hz, ha⟩ h

theorem traces {i i'} (hi : SameRim s i i') {v v'} (hv : SameAir s v v')
    (l : ‖i.h‖ < Column.reach) (l' : ‖i'.h‖ < Column.reach)
    (h : (Column.fld a t x α).Traces (fld a t x α) s w i v) :
    (Column.fld b t x α).Traces (fld b t x α) s w' i' v' :=
  r.meets hw hi (r.eval t x α hi.h l l' hv.φ)
    (r.eval t x α hi.h l l' hv.r) (r.eval t x α hi.h l l' hv.z) (r.eval t x α hi.h l l' hv.ang) h

end SameArea

end

/-! ## Chaining agreements -/

variable {c : Tile X} {t : Set X}

namespace Same

theorem refl {f : TrigonometricField a} : Same s f f :=
  fun _ _ => rfl

variable {f : TrigonometricField a} {g : TrigonometricField b} (h : Same s f g)
include h

theorem mono (i : t ⊆ s) : Same t f g :=
  fun x hx => h x (i hx)

theorem symm : Same s g f :=
  fun x hx => (h x hx).symm

theorem trans {k : TrigonometricField c} (i : Same s g k) : Same s f k :=
  fun x hx => (h x hx).trans (i x hx)

end Same

namespace SameSky

variable {f : TrigonometricField a.sky} {g : TrigonometricField b.sky} (h : SameSky s f g)
include h

theorem symm : SameSky s g f :=
  fun x hx y hy => (h x hx y hy).symm

theorem trans {k : TrigonometricField c.sky} (i : SameSky s g k) : SameSky s f k :=
  fun x hx y hy => (h x hx y hy).trans (i x hx y hy)

end SameSky

namespace SameWall

variable {f : Wall (TrigonometricField a)} {g : Wall (TrigonometricField b)} (h : SameWall s f g)
include h

theorem symm : SameWall s g f :=
  ⟨h.R.symm, h.Z.symm, h.nr.symm, h.nz.symm⟩

end SameWall

namespace SameAir

variable {f : Air (TrigonometricField a.sky)} {g : Air (TrigonometricField b.sky)} (h : SameAir s f g)
include h

theorem symm : SameAir s g f :=
  ⟨h.φ.symm, h.r.symm, h.z.symm, h.ang.symm⟩

theorem trans {k : Air (TrigonometricField c.sky)} (i : SameAir s g k) : SameAir s f k :=
  ⟨h.φ.trans i.φ, h.r.trans i.r, h.z.trans i.z, h.ang.trans i.ang⟩

end SameAir

namespace SameLayer

theorem refl [CellCap a] {f : a.FVol} : SameLayer s f f :=
  fun _ _ _ _ _ _ _ _ => rfl

variable [CellCap a] [CellCap b] {f : a.FVol} {g : b.FVol} (h : SameLayer s f g)
include h

theorem mono (i : t ⊆ s) : SameLayer t f g :=
  fun x hx => h x (i hx)

theorem symm : SameLayer s g f :=
  fun x hx y hy z hz q hq => (h x hx y hy z hz q hq).symm

theorem trans [CellCap c] {k : c.FVol} (i : SameLayer s g k) : SameLayer s f k :=
  fun x hx y hy z hz q hq => (h x hx y hy z hz q hq).trans (i x hx y hy z hz q hq)

end SameLayer

namespace SameStory

theorem refl [CellCap a] {f : Story (TrigonometricField a) a.FVol} : SameStory s f f :=
  Story.Rel.of_all (fun _ => .refl) (fun _ => .refl)

variable [CellCap a] [CellCap b] {f : Story (TrigonometricField a) a.FVol}
  {g : Story (TrigonometricField b) b.FVol}
  (h : SameStory s f g)
include h

theorem mono (i : t ⊆ s) : SameStory t f g :=
  Story.Rel.of_all (fun j => (h.cell j).mono i) (fun j => (h.base j).mono i)

theorem symm : SameStory s g f :=
  Story.Rel.of_all (fun j => (h.cell j).symm) (fun j => (h.base j).symm)

theorem trans [CellCap c] {k : Story (TrigonometricField c) c.FVol}
    (i : SameStory s g k) : SameStory s f k :=
  Story.Rel.of_all (fun j => (h.cell j).trans (i.cell j)) (fun j => (h.base j).trans (i.base j))

end SameStory

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
