import OAI.CategoryTheory.DG.MoritaInvariance
import OAI.CategoryTheory.DG.TwistedCocones

/-!
Changes of coefficients and restriction of scalars assemble the transposition equivalence and its
comparisons on derived maps.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

open Function (Bijective)

namespace SegalRep

variable {V : Type} {A : AlgebraDiagram V DG.DGCat}
  {K K' : AlgebraRep A} {w : K ⟶ K'} {X : ModuleDiagram A}
  {v : V} {B : DGModule (X.atVertex v)} {M : SegalRep K X}

theorem pushCoeffNaturalMap_app (hw : WeakEq w) (M : SegalRep K X) (x : VertexString V) :
    ((pushCoeffNaturalMap X hw).cell M).app x = 𝟙 _ :=
  ((M.raw.changeCoeffMap w).derivedMap_app x).trans (ho_id _)

theorem bijective_after_pushCoeff (hw : WeakEq w) (M : SegalRep K X) (N : SegalRep K' X) :
    Bijective (fun f : (pushCoeff X hw).obj M ⟶ N =>
      ((pushCoeffNaturalMap X hw).cell M).after f.hom) :=
  (((pushCoeffNaturalMap X hw).cell M).bijective_after X.denseRestriction_refl
    (DerivedMap.iso_hom hw (vertexIso_pushCoeff X hw M)) N.raw).comp
      (hom_bijective ((pushCoeff X hw).obj M) N)

theorem after_pushCoeff_atVertex (hw : WeakEq w) {N : SegalRep K' X}
    (f : (pushCoeff X hw).obj M ⟶ N) (v : V) :
    (((pushCoeffNaturalMap X hw).cell M).after f.hom).atVertex v =
      (atVertex K' X v).map f := by
  rw [ModuleRep.DerivedMap.atVertex, ModuleRep.DerivedMap.after_app, pushCoeffNaturalMap_app,
      id_comp]
  exact DGModule.derivedRestrict_id ((atVertex K' X v).map f)

theorem IsFree.adjusted {i : DerivedHom B (M.raw.atVertex v)}
    (hi : M.IsFree i) (H : HasFreeModules K X) (hw : WeakEq w) :
    ((pushCoeff X hw).obj M).IsFree i := by
  intro N
  simpa only [Function.comp_def, after_pushCoeff_atVertex] using
    (hi.universalOver H w X.refl N).comp (bijective_after_pushCoeff hw M N)

def atVertexPushCoeff (X : ModuleDiagram A) (hw : WeakEq w) (v : V) :
    atVertex K X v ≅ pushCoeff X hw ⋙ atVertex K' X v :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by
      intro m n f
      rw [Iso.refl_hom, Iso.refl_hom, comp_id, id_comp]
      exact (ModuleRep.derivedEval_changeCoeffD w f.hom (one v)).symm)

theorem equivalence_pushCoeff_of (H : HasFreeModules K X) (H' : HasFreeModules K' X)
    (hw : WeakEq w) :
    (pushCoeff X hw).IsEquivalence := by
  apply H'.test (exactSums_pushCoeff X hw) H.freeAdj (comm_atVertex K X)
    (fun _ _ => isIso_of_atVertex) (atVertexPushCoeff X hw)
  intro v i
  apply H'.free_iff_freeAtEdges.mp
  erw [show (atVertexPushCoeff X hw v).hom.app _ = 𝟙 _ from rfl, comp_id]
  exact (H.isFree_unit v (DGModule.generators _ i)).adjusted H hw

end SegalRep

end

end OAI.CategoryTheory.DG

/-! ## Construction of the transposition equivalence -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

open CofiberCalculus

section

variable {V : Type} {A B : AlgebraDiagram V DG.DGCat} {a : AlgebraDiagram.Hom A B}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {c : AlgebraRep.Map a K L}
  {X : ModuleDiagram A} {Y : ModuleDiagram B}
  {u : ModuleDiagram.Map a X Y}

theorem ModuleDiagram.Map.Weak.denseRestriction
    {loose : Bool} {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}
    {u : ModuleDiagram.Map a X Y} (hu : u.Weak) :
    u.DenseRestriction := by
  intro _ _ _ hc N N'
  exact ModuleRep.bijective_pull (ModuleRep.hasResolution_all _ _) hc hu (.of N) (.of N')

theorem ModuleDiagram.weak_refl (X : ModuleDiagram A) :
    X.refl.Weak :=
  fun _ => WeakEq.id _

namespace SegalRep

theorem equivalence_pushCoeff (hs : K.Segal) (hx : X.Segal)
    {K' : AlgebraRep A} {w : K ⟶ K'} (hw : WeakEq w) :
    (pushCoeff X hw).IsEquivalence :=
  equivalence_pushCoeff_of (hasFreeModules hs hx) (hasFreeModules
      ((AlgebraRep.segal_weakEq hw).mp hs) hx) hw

section

variable {D : Type*} [Category* D]
  {F : D ⥤ SegalRep K X} {G : D ⥤ SegalRep L Y}

namespace VertexIsoMap

def asIso (w : VertexIsoMap c u F G) (hc : c.Quasi) :
    F ⋙ pushCoeff X hc.weakEq_verticalMap ≅ G ⋙ pull (L.resCartesian a) u := by
  have hi (d) : IsIso ((w.asMap hc).app d) :=
    (DerivedMap.iso_iff_vertexIso hc (w.cell d)).mpr (w.vertexIso d)
  have := NatIso.isIso_of_isIso_app (w.asMap hc)
  exact CategoryTheory.asIso (w.asMap hc)

def ofIso (hc : c.Quasi)
    (e : F ⋙ pushCoeff X hc.weakEq_verticalMap ≅ G ⋙ pull (L.resCartesian a) u) :
    VertexIsoMap c u F G where
  toNaturalMap := NaturalMap.ofMap hc e.hom
  vertexIso d :=
    (DerivedMap.iso_iff_vertexIso hc ((NaturalMap.ofMap hc e.hom).cell d)).mp
      (show IsIso (e.hom.app d) from (e.app d).isIso_hom)

theorem preserves [_root_.CategoryTheory.Preadditive D] [CofiberCalculus D]
    (w : VertexIsoMap c u F G)
    (hs : K.Segal) (hx : X.Segal) (hc : c.Quasi) (hu : u.Weak) :
    ExactEquivalence F ↔ ExactEquivalence G := by
  have f : ExactEquivalence (pushCoeff X hc.weakEq_verticalMap) :=
    ⟨exactSums_pushCoeff _ _, equivalence_pushCoeff hs hx _⟩
  have g : ExactEquivalence (pull (L.resCartesian a) u) :=
    ⟨exactSums_pull _ _, equivalence_pull _ hu⟩
  rw [← f.comp_iff, ← g.comp_iff]
  exact ExactEquivalence.iso_iff (w.asIso hc)

end VertexIsoMap

theorem vertexIso_forward (hc : c.Quasi) (hu : u.Weak) (F : D ⥤ SegalRep K X) :
    ∃ G, Nonempty (VertexIsoMap c u F G) := by
  have := equivalence_pull (L.resCartesian a) hu
  let e := (pull (L.resCartesian a) u).asEquivalence
  let H := F ⋙ pushCoeff X hc.weakEq_verticalMap
  let i := Functor.isoWhiskerLeft H e.counitIso.symm
  exact ⟨H ⋙ e.inverse, ⟨.ofIso hc i⟩⟩

theorem vertexIso_backward (hs : K.Segal) (hx : X.Segal)
    (hc : c.Quasi) (u : ModuleDiagram.Map a X Y) (G : D ⥤ SegalRep L Y) :
    ∃ F, Nonempty (VertexIsoMap c u F G) := by
  have := equivalence_pushCoeff hs hx hc.weakEq_verticalMap
  let e := (pushCoeff X hc.weakEq_verticalMap).asEquivalence
  let H := G ⋙ pull (L.resCartesian a) u
  let i := Functor.isoWhiskerLeft H e.counitIso
  exact ⟨H ⋙ e.inverse, ⟨.ofIso hc i⟩⟩

end

variable {L : AlgebraRep A}
  {D : Type 1} [Category.{1} D]

theorem nonempty_liftsZigzag (hs : K.Segal) (hx : X.Segal)
    (p : WeakZigzag K L) (F : D ⥤ SegalRep K X) :
    ∃ G, Nonempty (LiftsZigzag p F G) := by
  induction p with
  | refl => exact ⟨F, ⟨Iso.refl F⟩⟩
  | @fwd _ _ f p w ih =>
    obtain ⟨G, ⟨t⟩⟩ := ih
    obtain ⟨H, ⟨z⟩⟩ := vertexIso_forward (c := f) w X.weak_refl G
    exact ⟨H, ⟨⟨G, t, z⟩⟩⟩
  | @bwd _ _ f p w ih =>
    obtain ⟨G, ⟨t⟩⟩ := ih
    obtain ⟨H, ⟨z⟩⟩ := vertexIso_backward (hs.along (p.bwd w)) hx (c := f) w X.refl G
    exact ⟨H, ⟨⟨G, t, z⟩⟩⟩

theorem LiftsZigzag.preserves [_root_.CategoryTheory.Preadditive D] [CofiberCalculus D]
    (hs : K.Segal) (hx : X.Segal)
    {p : WeakZigzag K L} {F : D ⥤ SegalRep K X} {G : D ⥤ SegalRep L X}
    (t : LiftsZigzag p F G) : ExactEquivalence F ↔ ExactEquivalence G := by
  induction p with
  | refl => exact ExactEquivalence.iso_iff t
  | fwd p w ih =>
    exact (ih t.2.1).trans (t.2.2.preserves (hs.along p) hx w X.weak_refl)

  | bwd p w ih =>
    exact (ih t.2.1).trans (t.2.2.preserves (hs.along (p.bwd w)) hx w X.weak_refl).symm

end SegalRep

theorem DiagonalComparison.restrictionMap_quasi (G : DiagonalComparison K B) :
    G.restrictionMap.Quasi :=
  (B.diagonal.resCartesian G.pair).quasi

end

namespace Transposition

variable {V : Type}
  {A B : AlgebraDiagram V DG.DGCat} {X Y : ModuleDiagram A}
  {K : AlgebraRep B} {F : ModuleDiagram B} {Z : DG.DGCat} {e : V → ℤ}
  {S : Transposition K F Z e X Y}

theorem Hypotheses.factorization (h : S.Hypotheses) :
    ∃ theta, Nonempty (S.Factorization theta) := by
  obtain ⟨hub, ⟨t⟩⟩ :=
    SegalRep.nonempty_liftsZigzag (h.repSegal.twist e) h.moduleSegal S.diagonalComparison.path
    (h.equivalence.toLiftsToSegalRep.twistedLift e)
  obtain ⟨theta, ⟨z⟩⟩ :=
    SegalRep.vertexIso_forward S.diagonalComparison.restrictionMap_quasi h.split hub
  exact ⟨theta, ⟨⟨h.equivalence.toLiftsToSegalRep, hub, t, z⟩⟩⟩

theorem Factorization.equivalence (h : S.Hypotheses) {theta : Ho (DGModule Z) ⥤ SegalKernel Y X}
    (r : S.Factorization theta) : ExactEquivalence theta := by
  have g := h.repSegal.twist e
  have hg := (r.liftsZigzag.preserves g h.moduleSegal).mp (h.equivalence.twistedLift_equivalence e)
  exact (r.finish.preserves (g.along S.diagonalComparison.path) h.moduleSegal
      S.diagonalComparison.restrictionMap_quasi h.split).mp hg

theorem Hypotheses.nonempty_equivalenceData (h : S.Hypotheses) : Nonempty S.EquivalenceData := by
  obtain ⟨theta, ⟨r⟩⟩ := h.factorization
  exact ⟨⟨h, theta, (r.equivalence h).equivalence, r.evalIso, r, rfl⟩⟩

end Transposition

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

section

variable {V : Type} {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{1} D]
  {H J : V → Type 1}
  [∀ v, Category.{1} (H v)] [∀ v, Category.{1} (J v)]

structure CellFamily (R : ∀ v, J v ⥤ H v) (s : ∀ v, C → H v) (t : ∀ v, D → J v) where
  Cell : C → D → Type 1
  pre {x y z} : (x ⟶ y) → Cell y z → Cell x z
  post {x y z} : Cell x y → (y ⟶ z) → Cell x z
  read {x y} : Cell x y → ∀ v, s v x ⟶ (R v).obj (t v y)

namespace CellFamily

abbrev ComponentIso (s s' : ∀ v, C → H v) :=
  ∀ v x, s v x ≅ s' v x

variable {R : ∀ v, J v ⥤ H v}
  {s s' s'' : ∀ v, C → H v} {t t' t'' : ∀ v, D → J v}

abbrev same (s : ∀ v, C → H v) : ComponentIso s s := fun _ _ => Iso.refl _

structure EquivData (P : CellFamily R s t) (Q : CellFamily R s' t')
    (e : ComponentIso s s') (f : ComponentIso t t') where
  cells {x y} : P.Cell x y ≃ Q.Cell x y
  pre {x y z} (g : x ⟶ y) (i : P.Cell y z) :
    cells (P.pre g i) = Q.pre g (cells i)
  post {x y z} (i : P.Cell x y) (g : y ⟶ z) :
    cells (P.post i g) = Q.post (cells i) g
  square {x y} (i : P.Cell x y) (v) :
    P.read i v ≫ (R v).map (f v y).hom =
      (e v x).hom ≫ Q.read (cells i) v

attribute [reassoc] EquivData.square

def Equivalent (P : CellFamily R s t) (Q : CellFamily R s' t') (e : ComponentIso s s')
    (f : ComponentIso t t') :=
  Nonempty (EquivData P Q e f)

variable {P : CellFamily R s t} {Q : CellFamily R s' t'} {Q' : CellFamily R s'' t''}
  {e : ComponentIso s s'} {f : ComponentIso t t'}
  {e' : ComponentIso s' s''} {f' : ComponentIso t' t''}

theorem EquivData.square_rev (d : EquivData P Q e f) {x y}
    (i : P.Cell x y) (v) :
    (e v x).inv ≫ P.read i v =
      Q.read (d.cells i) v ≫ (R v).map (f v y).inv := by
  rw [← cancel_epi (e v x).hom, Iso.hom_inv_id_assoc,
    ← d.square_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    (R v).map_id, comp_id]

namespace Equivalent

theorem symm (h : Equivalent P Q e f) :
    Equivalent Q P (fun v x => (e v x).symm) (fun v x => (f v x).symm) :=
  let ⟨d⟩ := h
  ⟨{
    cells := d.cells.symm
    pre g i := by
      apply d.cells.injective
      rw [Equiv.apply_symm_apply, d.pre, Equiv.apply_symm_apply]
    post i g := by
      apply d.cells.injective
      rw [Equiv.apply_symm_apply, d.post, Equiv.apply_symm_apply]
    square i v := by
      simpa only [Equiv.apply_symm_apply] using! (d.square_rev (d.cells.symm i) v).symm
  }⟩

theorem trans (h : Equivalent P Q e f) (h' : Equivalent Q Q' e' f') :
    Equivalent P Q' (fun v x => e v x ≪≫ e' v x) (fun v x => f v x ≪≫ f' v x) :=
  let ⟨d⟩ := h
  let ⟨d'⟩ := h'
  ⟨{
    cells := d.cells.trans d'.cells
    pre g i := by rw [Equiv.trans_apply, d.pre, d'.pre]; rfl
    post i g := by rw [Equiv.trans_apply, d.post, d'.post]; rfl
    square i v := by
      rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, d.square_assoc, d'.square, assoc]
      rfl
  }⟩

theorem left {Q' : CellFamily R s'' t'}
    (h : Equivalent P Q e f) (h' : Equivalent Q Q' e' (same _)) :
    Equivalent P Q' (fun v x => e v x ≪≫ e' v x) f := by
  simpa only [same, Iso.trans_refl] using h.trans h'

theorem right {Q' : CellFamily R s' t''}
    (h : Equivalent P Q e f) (h' : Equivalent Q Q' (same _) f') :
    Equivalent P Q' e (fun v x => f v x ≪≫ f' v x) := by
  simpa only [same, Iso.trans_refl] using h.trans h'

theorem two_sides {Q : CellFamily R s' t} {Q' : CellFamily R s' t'}
    (h : Equivalent P Q e (same _)) (h' : Equivalent Q Q' (same _) f) :
    Equivalent P Q' e f := by
  simpa only [same, Iso.refl_trans] using h.right h'

theorem source {Q : CellFamily R s' t}
    (j : ∀ x y, P.Cell x y → Q.Cell x y)
    (bij : ∀ x y, Function.Bijective (j x y))
    (pre : ∀ x y z (g : x ⟶ y) (i : P.Cell y z),
      j x z (P.pre g i) = Q.pre g (j y z i))
    (post : ∀ x y z (i : P.Cell x y) (g : y ⟶ z),
      j x z (P.post i g) = Q.post (j x y i) g)
    (read : ∀ x y (i : P.Cell x y) v,
      Q.read (j x y i) v = (e v x).inv ≫ P.read i v) :
    Equivalent P Q e (same _) :=
  ⟨{
    cells := Equiv.ofBijective _ (bij _ _)
    pre := pre _ _ _
    post := post _ _ _
    square i v := by
      rw [Equiv.ofBijective_apply, read, Iso.hom_inv_id_assoc,
        same, Iso.refl_hom, (R v).map_id, comp_id]
  }⟩

theorem target {Q : CellFamily R s t'}
    (j : ∀ x y, P.Cell x y → Q.Cell x y)
    (bij : ∀ x y, Function.Bijective (j x y))
    (pre : ∀ x y z (g : x ⟶ y) (i : P.Cell y z),
      j x z (P.pre g i) = Q.pre g (j y z i))
    (post : ∀ x y z (i : P.Cell x y) (g : y ⟶ z),
      j x z (P.post i g) = Q.post (j x y i) g)
    (read : ∀ x y (i : P.Cell x y) v,
      Q.read (j x y i) v = P.read i v ≫ (R v).map (f v y).hom) :
    Equivalent P Q (same _) f :=
  ⟨{
    cells := Equiv.ofBijective _ (bij _ _)
    pre := pre _ _ _
    post := post _ _ _
    square i v := by
      rw [Equiv.ofBijective_apply, read, same, Iso.refl_hom, id_comp]
  }⟩

end Equivalent
end CellFamily

end

namespace SegalRep
open DGModule

variable {V W : Type} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {a : AlgebraDiagram.Map j A B}
  {K K' : AlgebraRep A} {L L' : AlgebraRep B}
  {X : ModuleDiagram A} {Y : ModuleDiagram B}
  {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{1} D]
  {F : C ⥤ SegalRep K X} {G : D ⥤ SegalRep L Y}

/-- Cells across a change, varying with parameters. -/
def cellFamily (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (F : C ⥤ SegalRep K X) (G : D ⥤ SegalRep L Y) :
    CellFamily (fun v => (derivedRestrict (u.atVertex v)).functor)
      (fun v => (F ⋙ atVertex K X v).obj)
      (fun v => (G ⋙ atVertex L Y (j v)).obj) where
  Cell x y := DerivedMap c u (F.obj x) (G.obj y)
  pre f i := i.before (F.map f).hom
  post i g := i.after (G.map g).hom
  read i v := i.atVertex v

/-! ## Chain naturality with a passage -/

section

variable {U : Type} {A' : AlgebraDiagram U DG.DGCat} {K' : AlgebraRep A'} {Z : ModuleDiagram A'}
  {c : AlgebraRep.Map a K L} {u : ModuleDiagram.Map a X Y}

open ModuleRep.DerivedMap

theorem NaturalMap.pre_chain
    {k : U → V} {b : AlgebraDiagram.Map k A' A}
    {d : AlgebraRep.Map b K' K} {r : ModuleDiagram.Map b Z X}
    {F' : C ⥤ SegalRep K' Z} (p : NaturalMap d r F' F)
    {N : SegalRep L Y} {x y : C} (g : x ⟶ y)
    (i : DerivedMap c u (F.obj y) N) :
    (p.cell x).compOver (i.before (F.map g).hom) =
      ((p.cell y).compOver i).before (F'.map g).hom := by
  rw [← compOver_exchange, p.natural, compOver_before]

theorem NaturalMap.post_chain
    {k : W → U} {b : AlgebraDiagram.Map k B A'}
    {d : AlgebraRep.Map b L K'} {r : ModuleDiagram.Map b Y Z}
    {G' : D ⥤ SegalRep K' Z} (p : NaturalMap d r G G')
    {M : SegalRep K X} {y z : D}
    (i : DerivedMap c u M (G.obj y)) (g : y ⟶ z) :
    (i.after (G.map g).hom).compOver (p.cell z) =
      (i.compOver (p.cell y)).after (G'.map g).hom := by
  rw [compOver_after, p.natural, compOver_exchange]

end

open CellFamily

theorem swap_left
    {F' : C ⥤ SegalRep K' X} {f : K ⟶ K'} (h : WeakEq f)
    (p : VertexIsoMap f X.refl F F')
    (c : AlgebraRep.Map a K' L) (u : ModuleDiagram.Map a X Y)
    (G : D ⥤ SegalRep L Y) :
    Equivalent (cellFamily (f.comp c) u F G) (cellFamily c u F' G)
      (fun v => (p.showHere v).app) (same _) := by
  suffices s : Equivalent (cellFamily c u F' G) (cellFamily (f.comp c) u F G)
      (fun v x => ((p.showHere v).app x).symm) (same _) from s.symm
  apply Equivalent.source (fun x _ i => (p.cell x).compOver i)
  · exact fun x y => DerivedMap.bijective_compOver_pre (c := f)
      h X.denseRestriction_refl (p.vertexIso x) _ _ _
  · exact fun _ _ _ g i => p.pre_chain g i
  · exact fun x _ _ i g =>
      ((p.cell x).compOver_after i (G.map g).hom).symm
  · intro x y i v
    exact (DerivedMap.compOver_atVertex (p.cell x) i v).trans
      (congrArg (_ ≫ ·) (derivedRestrict_id _))

theorem swap_right (H : HasFreeModules K X)
    {G' : D ⥤ SegalRep L' Y} {g : L ⟶ L'}
    (p : VertexIsoMap g Y.refl G G')
    (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (F : C ⥤ SegalRep K X) :
    Equivalent (cellFamily c u F G) (cellFamily (c.comp g) u F G')
      (same _) (fun v => (p.showHere (j v)).app) :=
  Equivalent.target (fun _ y i => ModuleRep.DerivedMap.compOver i (p.cell y))
    (fun _ y => DerivedMap.bijective_compOver_post (p.vertexIso y) H _ _ _)
    (fun _ _ z t i =>
      (ModuleRep.DerivedMap.compOver_before i (p.cell z) (F.map t).hom).symm)
    (fun _ _ _ i t => p.post_chain i t)
    (fun _ y i v => DerivedMap.compOver_atVertex i (p.cell y) v)

namespace VertexIsoMap

variable {F' : C ⥤ SegalRep K X}

open ModuleRep.DerivedMap

def trivial (e : F ≅ F') : VertexIsoMap K.refl X.refl F F' where
  cell x := (selfNaturalMap.cell (F'.obj x)).before (e.hom.app x).hom
  natural {x y} t := by
    erw [exchange, selfNaturalMap.natural (F'.map t),
      ← before_comp, ← before_comp]
    exact congrArg
      (fun f : F.obj x ⟶ F'.obj y => (selfNaturalMap.cell (F'.obj y)).before f.hom)
      (e.hom.naturality t).symm
  vertexIso x :=
    have := isIso_hom (e.hom.app x)
    (F'.obj x).raw.cartesian_refl.quasi.vertexIso.before _

theorem showHere_trivial (e : F ≅ F') (v : V) :
    (trivial e).showHere v = Functor.isoWhiskerRight e (SegalRep.atVertex K X v) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  refine ((selfNaturalMap.cell (F'.obj x)).before_app (e.hom.app x).hom (one v)).trans ?_
  have h : (selfNaturalMap.cell (F'.obj x)).app (one v) = 𝟙 _ :=
    ((F'.obj x).raw.refl.derivedMap_app (one v)).trans (ho_id _)
  rw [h, comp_id]
  rfl

end VertexIsoMap

theorem swap_iso (H : HasFreeModules K X)
    (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    {F' : C ⥤ SegalRep K X} {G' : D ⥤ SegalRep L Y}
    (e : F ≅ F') (d : G ≅ G') :
    Equivalent (cellFamily c u F G) (cellFamily c u F' G')
      (fun v => (Functor.isoWhiskerRight e (atVertex K X v)).app)
      (fun v => (Functor.isoWhiskerRight d (atVertex L Y (j v))).app) := by
  have l := swap_left (WeakEq.id _) (.trivial e) c u G
  have r := swap_right H (.trivial d) c u F'
  simp only [VertexIsoMap.showHere_trivial] at l r
  exact l.two_sides r

/-- Translating cells along two matching trails. -/
theorem swap_liftsZigzag (hs : K.Segal) (hx : X.Segal)
    {c : AlgebraRep.Map a K L} {r : AlgebraRep.Map a K' L'}
    {l : WeakZigzag K K'} {m : WeakZigzag L L'}
    (b : AlgebraRep.ZigzagSquare c r l m) (u : ModuleDiagram.Map a X Y)
    {F' : C ⥤ SegalRep K' X} {G' : D ⥤ SegalRep L' Y}
    (p : LiftsZigzag l F F') (q : LiftsZigzag m G G') :
    Equivalent (cellFamily c u F G) (cellFamily r u F' G')
      (fun v => (p.showAtVertex v).app)
      (fun v => (q.showAtVertex (j v)).app) := by
  induction b with
  | nil => exact swap_iso (hasFreeModules hs hx) c u p q
  | leftF r h _ ih =>
    exact (ih p.2.1 q).left (swap_left h p.2.2 r u _)
  | leftB r h _ ih =>
    exact (ih p.2.1 q).left (swap_left h p.2.2 r u _).symm
  | @rightF _ _ _ r _ _ l _ _ ih =>
    exact (ih p q.2.1).right
      (swap_right (hasFreeModules (hs.along l) hx) q.2.2 r u _)
  | @rightB _ _ _ r _ _ l _ _ ih =>
    exact (ih p q.2.1).right
      (swap_right (hasFreeModules (hs.along l) hx) q.2.2 r u _).symm

end SegalRep

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

namespace SegalRep
open DGModule CellFamily

variable {V W : Type} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {a : AlgebraDiagram.Map j A B}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {X : ModuleDiagram A} {Y : ModuleDiagram B}
  {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{1} D]
  {F : C ⥤ SegalRep K X} {G : D ⥤ SegalRep L Y}
  {A' : AlgebraDiagram V DG.DGCat} {B' : AlgebraDiagram W DG.DGCat}
  {a' : AlgebraDiagram.Map j A' B'}
  {m : AlgebraDiagram.Hom A A'} {n : AlgebraDiagram.Hom B B'}
  {K' : AlgebraRep A'} {L' : AlgebraRep B'}
  {X' : ModuleDiagram A'} {Y' : ModuleDiagram B'}
  {c : AlgebraRep.Map a K L} {c' : AlgebraRep.Map a' K' L'}
  {r : AlgebraRep.Map m K K'} {s : AlgebraRep.Map n L L'}
  {u : ModuleDiagram.Map a X Y} {u' : ModuleDiagram.Map a' X' Y'}
  {i : ModuleDiagram.Map m X X'} {k : ModuleDiagram.Map n Y Y'}
  {F' : C ⥤ SegalRep K' X'} {G' : D ⥤ SegalRep L' Y'}

abbrev viaAtVertex (i : ModuleDiagram.Map m X X') (F' : C ⥤ SegalRep K' X') (v : V) :=
  (F' ⋙ atVertex K' X' v ⋙ (derivedRestrict (i.atVertex v)).functor).obj

theorem atVertex_square (hu : (i.comp u').Agree (u.comp k)) (v) :
    CommSq (i.atVertex v) (u.atVertex v) (u'.atVertex v) (k.atVertex (j v)) :=
  ⟨hu (one v)⟩

def baseChangeFamily (c' : AlgebraRep.Map a' K' L') (hu : (i.comp u').Agree (u.comp k))
    (F' : C ⥤ SegalRep K' X') (G' : D ⥤ SegalRep L' Y') :
    CellFamily (fun v => (derivedRestrict (u.atVertex v)).functor)
      (viaAtVertex i F') (fun v => viaAtVertex k G' (j v)) where
  Cell x y := DerivedMap c' u' (F'.obj x) (G'.obj y)
  pre g t := t.before (F'.map g).hom
  post t g := t.after (G'.map g).hom
  read t v := square (atVertex_square hu v) (t.atVertex v)

private def compositeFamily (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (s : AlgebraRep.Map n L L') (k : ModuleDiagram.Map n Y Y')
    (F : C ⥤ SegalRep K X) (G' : D ⥤ SegalRep L' Y') :
    CellFamily (fun v => (derivedRestrict (u.atVertex v)).functor)
      (fun v => (F ⋙ atVertex K X v).obj) (fun v => viaAtVertex k G' (j v)) where
  Cell x y := DerivedMap (c.comp s) (u.comp k) (F.obj x) (G'.obj y)
  pre g t := t.before (F.map g).hom
  post t g := t.after (G'.map g).hom
  read t v := t.atVertex v

private theorem swap_compositeFamily (H : HasFreeModules K X) (q : VertexIsoMap s k G G')
    (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (F : C ⥤ SegalRep K X) :
    Equivalent (cellFamily c u F G) (compositeFamily c u s k F G')
      (same _) (fun v => (q.showAtVertex (j v)).app) :=
  Equivalent.target (fun _ y i => ModuleRep.DerivedMap.compOver i (q.cell y))
    (fun _ y => DerivedMap.bijective_compOver_post (q.vertexIso y) H _ _ _)
    (fun _ _ z t i =>
      (ModuleRep.DerivedMap.compOver_before i (q.cell z) (F.map t).hom).symm)
    (fun _ _ _ i t => q.post_chain i t)
    (fun _ y i v => DerivedMap.compOver_atVertex i (q.cell y) v)

theorem DerivedMap.move_atVertex {a' : AlgebraDiagram.Map j A B}
    {c' : AlgebraRep.Map a' K L} {u' : ModuleDiagram.Map a' X Y}
    {M : SegalRep K X} {N : SegalRep L Y} (t : DerivedMap c u M N)
    (hc : c.Agree c') (hu : u.Agree u') (v : V) :
    (t.castMap hc hu).atVertex v = t.atVertex v ≫ derivedCast (hu (one v))
      (N.raw.atVertex (j v)) := by
  induction hc, hu using AlgebraRep.Map.Agree.ind
  rw [derivedCast_rfl, comp_id]
  rfl

private theorem swap_baseChangeFamily_compositeFamily (hr : r.Quasi) (hi : i.Weak)
    (p : VertexIsoMap r i F F')
    (hc : (r.comp c').Agree (c.comp s))
    (hu : (i.comp u').Agree (u.comp k))
    (G' : D ⥤ SegalRep L' Y') :
    Equivalent (baseChangeFamily c' hu F' G') (compositeFamily c u s k F G')
      (fun v x => ((p.showAtVertex v).app x).symm) (same _) := by
  apply Equivalent.source (fun x _ t => ((p.cell x).compOver t).castMap hc hu)
  · exact fun x _ => (ModuleRep.DerivedMap.congrEquiv hc hu).bijective.comp
      (DerivedMap.bijective_compOver_pre hr hi.denseRestriction (p.vertexIso x) _ _ _)
  · intro x y z g t
    exact (congrArg (fun h => ModuleRep.DerivedMap.castMap h hc hu)
      (p.pre_chain g t)).trans (ModuleRep.DerivedMap.castMap_before ..).symm
  · intro x y z t g
    exact (congrArg (fun h => ModuleRep.DerivedMap.castMap h hc hu)
      ((p.cell x).compOver_after t (G'.map g).hom).symm).trans
        (ModuleRep.DerivedMap.castMap_after ..).symm
  · intro x y t v
    refine (DerivedMap.move_atVertex ((p.cell x).compOver t) hc hu v).trans ?_
    rw [DerivedMap.compOver_atVertex, Category.assoc]
    rfl

theorem swap_baseChangeFamily (hr : r.Quasi) (hi : i.Weak) (H : HasFreeModules K X)
    (p : VertexIsoMap r i F F') (q : VertexIsoMap s k G G')
    (hc : (r.comp c').Agree (c.comp s))
    (hu : (i.comp u').Agree (u.comp k)) :
    Equivalent (baseChangeFamily c' hu F' G') (cellFamily c u F G)
      (fun v x => ((p.showAtVertex v).app x).symm)
      (fun v y => ((q.showAtVertex (j v)).app y).symm) :=
  (swap_baseChangeFamily_compositeFamily hr hi p hc hu G').two_sides
    (swap_compositeFamily H q c u F).symm

end SegalRep

end

end OAI.CategoryTheory.DG
