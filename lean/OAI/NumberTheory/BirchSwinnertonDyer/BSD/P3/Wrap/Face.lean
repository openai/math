module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.InvertLoop
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# The strict section after turning

From an outward star F, one gets a backward one B by taking the
mapping fiber of localization (the combined arrow to the sum of
the outer vertices) and mapping in the shifted slots. Then F has
a strict pointwise quasi-isomorphism to turn(B), natural in the
data. With our conventions for mapping fiber and shifts, the
component at the center is x ↦ (loc x, (x, 0)).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open _root_.CochainComplex CochainComplex CochainComplex.mappingFiber _root_.HomologicalComplex HomologicalComplex
open scoped ZeroObject

open Opposite Layers Replay BSD.SharedCat

variable {D : Type*} [Category* D] [Abelian D]

section Wedge

variable {X Y : CochainComplex D ℤ} (f : X ⟶ Y)

/-- Section at the center, before suspending and changing coordinates. -/
def wedge : loop X ⟶ mappingFiber (ι f) :=
  mappingFiber.lift (ι f) (loopMap f)
    (fun i j h => snd _ i j h ≫ inl f j) (by
      intro i k j hik hji
      apply mappingFiber.hom_ext f j hji
      · simp [d_snd _ i k j hik hji]
      · simp [d_snd _ j i (j-1) hji (by omega), loopMap])

theorem wedge_π : wedge f ≫ π (ι f) = loopMap f :=
  lift_π ..

theorem wedge_cokernel : wedge f ≫ cokernelMap _ _ (ses f).zero = 𝟙 _ := by
  ext i
  apply mappingFiber.hom_ext _ (i-1) (by omega)
  · exact ((eval D (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)).eq_of_tgt ..
  · simp [wedge, cokernelMap]

theorem wedge_quasi : QuasiIso (wedge f) := by
  have := quasiIso_cokernelMap _ _ (ses f)
  have h : QuasiIso (wedge f ≫ cokernelMap _ _ (ses f).zero) := by
    rw [wedge_cokernel]; infer_instance
  exact quasiIso_of_comp_right (wedge f) (cokernelMap _ _ (ses f).zero)

theorem wedge_nat {X' Y' : CochainComplex D ℤ} (f' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (w : a ≫ f' = f ≫ b) :
    loopMap a ≫ wedge f' =
      wedge f ≫ mappingFiber.map _ _ _ _ (loopMap_ι _ _ _ _ w) := by
  ext i
  apply mappingFiber.hom_ext _ (i-1) (by omega)
  · rw [← π_f, ← comp_f, ← comp_f, Category.assoc, wedge_π, Category.assoc,
      map_π, ← Category.assoc (wedge f), wedge_π]
    simp [loopMap, ← mappingFiber.map_comp, w]
  · simp [wedge, loopMap, inl_map_f]

end Wedge

variable {V : Type} [Finite V] (F : Front V D) (B : Back V D)

structure Face where
  Y : CochainComplex D ℤ
  p : Parts (fun v => F.obj (.place v)) Y
  loc : F.obj .star ⟶ Y
  arrow (v) : loc ≫ p.π v = F.map (Leg.Arr.loc v)
  middle : mappingFiber loc ≅ B.obj (op .star)
  side (v) : loop (F.obj (.place v)) ≅ slot B v
  match_arrow (v) : loopMap (p.ι v) ≫ ι loc ≫ middle.hom =
    (side v).hom ≫ B.map (Quiver.Hom.op (Leg.Arr.loc v))

variable {F B}

namespace Face

variable (m : Face F B)

def explode : loop m.Y ⟶ bundle B :=
  (m.p.map (loops D)).diag (parts B) fun v => (m.side v).hom

instance : IsIso m.explode :=
  (m.p.map (loops D)).isIso_diag (parts B) m.side fun _ => Parts.ι_diag ..

@[reassoc]
theorem ι_explode (v) :
    loopMap (m.p.ι v) ≫ m.explode = (m.side v).hom ≫ (parts B).ι v :=
  (m.p.map (loops D)).ι_diag _ _ _

theorem explode_π (v) :
    m.explode ≫ (parts B).π v = loopMap (m.p.π v) ≫ (m.side v).hom :=
  (m.p.map (loops D)).diag_π _ _ _

theorem explode_total :
    m.explode ≫ total B = ι m.loc ≫ m.middle.hom := by
  apply (m.p.map (loops D)).ι_ext
  intro v
  change loopMap (m.p.ι v) ≫ _ = _
  rw [ι_explode_assoc, ι_total]
  exact (m.match_arrow v).symm

def embed : F ⋙ loops D ⟶ preObj B where
  app
    | .star => wedge m.loc ≫ mappingFiber.map _ _ _ _ m.explode_total
    | .place v => (m.side v).hom
  naturality := by
    rintro a _ (_|v)
    · rw [show Leg.Arr.id a = 𝟙 a from rfl]
      rw [CategoryTheory.Functor.map_id, (preObj B).map_id, Category.id_comp, Category.comp_id]
    · change loopMap (F.map _) ≫ (m.side v).hom =
        (wedge _ ≫ mappingFiber.map _ _ _ _ m.explode_total) ≫ π _ ≫ (parts B).π v
      rw [Category.assoc, map_π_assoc, explode_π, ← Category.assoc (wedge _), wedge_π]
      rw [← Category.assoc]
      simp only [loopMap, ← mappingFiber.map_comp, Category.id_comp, m.arrow]

theorem embed_quasi (a) : QuasiIso (m.embed.app a) := by
  cases a <;> dsimp only [embed]
  · have := wedge_quasi m.loc
    change QuasiIso (wedge m.loc ≫ mappingFiber.map _ _ _ _ m.explode_total)
    infer_instance
  · infer_instance

/-- The strict section to the turned diagram. -/
def point : F ⟶ (turn V D).obj B :=
  Functor.whiskerLeft F (unLoopNatIso D).inv ≫
    Functor.whiskerRight m.embed (CategoryTheory.shiftFunctor _ (1:ℤ))

theorem point_quasi (a) : QuasiIso (m.point.app a) := by
  change QuasiIso ((unLoopNatIso D).inv.app (F.obj a) ≫ (m.embed.app a)⟦(1:ℤ)⟧')
  have h := (quasiIso_shift_iff _ 1).mpr (m.embed_quasi a)
  have h' : QuasiIso ((unLoopNatIso D).inv.app (F.obj a)) := by infer_instance
  exact quasiIso_comp _ _ (hφ := h') (hφ' := h)

variable {F' : Front V D} {B' : Back V D} (n : Face F' B')

structure Step (f : F ⟶ F') (g : B ⟶ B') where
  y : m.Y ⟶ n.Y
  onSide (v) : m.p.ι v ≫ y = f.app _ ≫ n.p.ι v
  loc : f.app .star ≫ n.loc = m.loc ≫ y
  middle : m.middle.hom ≫ g.app _ = mappingFiber.map _ _ _ _ loc ≫ n.middle.hom
  side (v) : (m.side v).hom ≫ g.app _ = loopMap (f.app _) ≫ (n.side v).hom

variable {m n} {f : F ⟶ F'} {g : B ⟶ B'}

-- For rewriting after mixed composites of functors.
set_option backward.isDefEq.respectTransparency false

theorem Step.explode_nat (q : Step m n f g) :
    loopMap q.y ≫ n.explode = m.explode ≫ bundleMap g := by
  apply (m.p.map (loops D)).ι_ext
  intro v
  have factor : loopMap (m.p.ι v) ≫ loopMap q.y = loopMap (f.app _) ≫ loopMap (n.p.ι v) := by
    simp [loopMap, ← mappingFiber.map_comp, q.onSide]
  change loopMap (m.p.ι v) ≫ loopMap q.y ≫ n.explode =
    loopMap (m.p.ι v) ≫ m.explode ≫ bundleMap g
  rw [← Category.assoc, factor, Category.assoc, ι_explode, ι_explode_assoc, ι_bundleMap,
    ← Category.assoc, ← Category.assoc, q.side]

theorem Step.embed_nat (q : Step m n f g) (a : Leg V) :
    loopMap (f.app a) ≫ n.embed.app a =
      m.embed.app a ≫ ((pre V D).map g).app a := by
  cases a with
  | place v => exact (q.side v).symm
  | star =>
    change loopMap _ ≫ wedge n.loc ≫ mappingFiber.map _ _ _ _ n.explode_total =
      (wedge m.loc ≫ mappingFiber.map _ _ _ _ m.explode_total) ≫
        mappingFiber.map _ _ _ _ (bundleMap_total g)
    rw [← Category.assoc, wedge_nat _ _ _ _ q.loc, Category.assoc,
      ← mappingFiber.map_comp, Category.assoc, ← mappingFiber.map_comp]
    simp only [q.explode_nat, q.middle]

theorem Step.point_nat (q : Step m n f g) :
    f ≫ n.point = m.point ≫ (turn V D).map g := by
  apply NatTrans.ext; funext a
  change (𝟭 _).map (f.app a) ≫ (unLoopNatIso D).inv.app _ ≫
    (n.embed.app a)⟦(1:ℤ)⟧' =
    ((unLoopNatIso D).inv.app _ ≫ (m.embed.app a)⟦(1:ℤ)⟧') ≫
      (((pre V D).map g).app a)⟦(1:ℤ)⟧'
  rw [(unLoopNatIso D).inv.naturality_assoc, Category.assoc, ← Functor.map_comp,
    ← q.embed_nat a, Functor.map_comp]
  rfl

end Face

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
