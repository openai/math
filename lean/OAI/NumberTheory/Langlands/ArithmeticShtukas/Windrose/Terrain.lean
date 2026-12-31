module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Catalog
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Crosswind

/-!
# Wider appointment geometry

Laying out exercise sites for a meeting in a Vista plain campaign.
A mast records the common Era station at the joint palette;
a license supplies exercises to both slots on that mast.
(The unary payroll endpoints need not agree.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Emission Gov Filter

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    [Serre.Available.{0}] {D : Depot L} {Ξ : Galaxy g K}

section geometry

omit [Serre.Available]

variable {v : Vista g K} {x : Swatch g} {u : Spark g}

lemma paint (h : x.All (porch v)) :
    (x.ramp MainIdx).All ((day v).color mainU) :=
  fun i hi => ⟨_, (porch_fits (h i hi)).plain, Eventually.of_forall (fun _ => rfl)⟩

lemma spur (h : u.All (porch v)) :
    (day v).Pal u.slot (u.swatch.palette mainU) :=
  ⟨u.slots,Swatch.stars (b := u) le_rfl mainU,paint (fun i _ => h i)⟩

namespace lot

variable {q p : Pole g K} {a : Pilot q p} {b : Spark g} {w : Coord g}
    (h : lot b a w)
include h

lemma front : (day a.v).Pal b.slot (w.x.palette mainU) :=
  ⟨h.xslot,Swatch.stars (b := a.box b) h.extensions.1 _,paint (h.all.mono w.left)⟩

lemma back : (day a.v).Pal b.twin.slot (w.y.palette mainU) :=
  ⟨h.yslot,Swatch.stars (b := (a.box b).twin) h.extensions.2 _,paint (h.all.mono w.right)⟩

lemma joint : (day a.v).Eligible mainU (w.xy.ramp MainIdx) :=
  ⟨⟨_, w.left.1 h.lefts⟩,paint h.all⟩

end lot
end geometry

variable {q p : Pole g K}

def Mast (R : RGov g K L) (v : Vista g K) (w : Coord g) (i : R.Pad mainU) : Prop :=
  (R.plainPatch v (w.xy.palette mainU)).Apt w.xy.shape w.xy.shape i ∧ i.tempo = mainTempo

abbrev Trial (R : RGov g K L) (v : Vista g K) (slot : ℕ) (x z : Swatch g) :=
  R.Exercise v slot (x.palette mainU) (z.palette mainU)

structure License (R : RGov g K L) (b : Spark g) (a : Pilot q p) (w : Coord g)
    (i jx jy : R.Pad mainU) : Prop where
  lot : lot b a w
  mast : Mast R a.v w i
  front : Trial R a.v b.slot w.x w.xy i jx
  back : Trial R a.v b.twin.slot w.y w.xy i jy

variable [Theme.GrowLaw] {a : Pilot q p} {b : Spark g} {w : Coord g} {f : Fuel}
    (h : R.Crosswind D f a.v)
include h

lemma raise_mast (l : lot b a w) : ∃ i, Mast R a.v w i := by
  obtain ⟨_,k⟩ := (h.noon.full l.joint).era.valid.has_stop
    (b := w.xy.shape) (t := mainTempo) ⟨le_rfl, le_rfl⟩ h.time 0
  exact ⟨_,k,rfl⟩

lemma license (l : lot b a w) {i} (m : Mast R a.v w i) :
    ∃ jx jy, License R b a w i jx jy := by
  have less {c : Face} (cl : c ⊆ w.xy.shape) :
      (R.plainPatch a.v (w.xy.palette mainU)).Fits (⊤ : TempoBand mainU) c w.xy.shape i :=
    fits_narrow cl m.1
  obtain ⟨_,fx⟩ := h.exercise l.front l.joint (Swatch.mono w.left _)
    (less w.left.1) m.2
  obtain ⟨_,fy⟩ := h.exercise l.back l.joint (Swatch.mono w.right _)
    (less w.right.1) m.2
  exact ⟨_,_,l,m,fx,fy⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
