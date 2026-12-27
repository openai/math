module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap.FaceMapWith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Flooring

/-!
# Finite criteria on raw rectangular diagrams

* `Strong`: operational laws of the frame, skim splitting, shrinking acyclicity and
  guarded subdivision.
* `StableOn`: strong, and on the indicated axes insertion acyclicity
  and rectangle cohomology tests.

In the arithmetic input the rectangle tests will follow from the
augmented plate cubes. Here it is important that the tests themselves
are phrased just on the nonempty faces. No choice of packing pool nor
augmentation data needs to be tracked in morphisms or in the testing
argument for mobile diagrams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open SharedCat Tail

universe v u

variable {p : Cfg} {C : Type u} [Category.{v} C] [Abelian C]

structure Strong (X : Raw p C) (r : Rate p) : Prop extends FrameLaw X r where
  epi_skim {s : p.Plays} {A : Plate} (g : Gen s A) : Epi (X.sight.skim g)
  split {s : p.Plays} {A B : Plate} (g : Gen s A) (ab : A ≤ B) (e : A.face = B.face) :
    ∃ k, X.sight.skim g ≫ k = X.sight.act ab ≫ toSightLaw.inset ab e ≫ X.sight.skim g
  shrink (q : Spot p) [Finite q.Stars] {c a} (ha : q.Paid r c a) :
    AcyclicShrink (toFrameLaw.upper ha)
  guard (q : Spot p) [Finite q.Stars] {c a} (ha : q.Paid r c a)
    (b : BinaryCut ℝ Unit) (w : b.Within q.locus) :
    Guard (cutMap b w (toFrameLaw.raise ha (le_add_of_nonneg_right (r.nonneg b))))

namespace Cfg

abbrev span (p : Cfg) : ℝ := 200 * p.T
abbrev width (p : Cfg) : ℝ := p.T / 2 - 100
abbrev bw (p : Cfg) : ℝ → ℝ := fun _ ↦ p.width

/-- Generously long (used for testing rectangle-stability). -/
def Long (p : Cfg) (I : Slab) := p.T < Real.exp I.hi - Real.exp I.lo
abbrev Broad (p : Cfg) (U : Slabs) := ∀ i, p.Long (U i)

end Cfg

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Plate with all slabs the same. -/
def Slab.plate (I : Slab) (F : Finset ℝ) (h : F.Nonempty) : Plate :=
  ⟨F,h,fun _ ↦ I⟩

namespace SightLaw

variable {X : Sight p C} (h : SightLaw X)

def pane (J : Finset ℝ) (I : Slabs) : Faces J ⥤ C where
  obj s := X.cell (I.plate s.val s.property.2)
  map f := X.act ⟨f.le,fun _ _ ↦ le_rfl⟩
  map_id _ := h.act_id _
  map_comp _ _ := (h.act_act ..).symm

def narrow (J : Finset ℝ) {I Z : Slabs} (le : I ≤ Z) : h.pane J I ⟶ h.pane J Z where
  app _ := X.act ⟨le_rfl,fun i _ ↦ le i⟩
  naturality _ _ _ := (h.act_act ..).trans (h.act_act ..).symm

def paneRes {J K : Finset ℝ} (k : K ⊆ J) {I Z : Slabs} (le : I ≤ Z) :
    (simplex J).cochain (h.pane J I) ⟶ (simplex K).cochain (h.pane K Z) :=
  (simplexFaceMap k).resWith (h.narrow K le)

end SightLaw

structure StableOn (X : Raw p C) (r : Rate p) (A : Set ℝ) : Prop extends Strong X r where
  insert_upper (q : Spot p) [Finite q.Stars] (h : q.inside A)
    {c a} (ha : q.Paid r c a) :
    AcyclicInsert (toFrameLaw.upper ha) p.span p.bw
  insert_strip (q : Spot p) [Finite q.Stars] (h : q.inside A) (v k l) :
    AcyclicInsert (toFrameLaw.strip q v k l) p.span p.bw
  insert_slice (q : Spot p) [Finite q.Stars] (h : q.inside A) (I) :
    AcyclicInsert (toSightLaw.slice q I) p.span p.bw
  pane_exact {J : Finset ℝ} (h : ↑J ⊆ A) {I} (hi : p.Broad I) (n : ℤ)
    (hn : n ≠ 1) (lt : n < J.card) :
    ((simplex J).cochain (toSightLaw.pane J I)).ExactAt n
  pane_quasi {J K : Finset ℝ} (h : ↑J ⊆ A) (k : K ⊆ J) (many : 3 ≤ K.card)
    {I Z} (hi : p.Broad I) (hz : p.Broad Z) (le : I ≤ Z) :
    QuasiIsoAt (toSightLaw.paneRes k le) 1


theorem StableOn.mono {X : Raw p C} {r : Rate p} {A B : Set ℝ}
    (s : StableOn X r B) (ab : A ⊆ B) : StableOn X r A where
  toStrong := s.toStrong
  insert_upper q _ h := s.insert_upper q (fun t ↦ (h t).trans ab)
  insert_strip q _ h := s.insert_strip q (fun t ↦ (h t).trans ab)
  insert_slice q _ h := s.insert_slice q (fun t ↦ (h t).trans ab)
  pane_exact h := s.pane_exact (h.trans ab)
  pane_quasi h := s.pane_quasi (h.trans ab)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
