import OAI.CategoryTheory.BigradedDG.MarkedFamilies
import OAI.CategoryTheory.DG.BimoduleGraph.ClassZigzag
import OAI.CategoryTheory.DG.Grassmann.BimoduleActions

/-!
The graph bimodule of a functor realizes the pullback of a diagonal representation and transports
marked comparisons.
-/

/-! Split a marked module on a tensor product. Same marked module implies a
`Morita.DerivedEquivalence` on split matrices. -/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

def cut (M : DGModule (A ⊠ B).toCategory) : Morita.Bimodule A B.op :=
  Morita.Bimodule.split (BimoduleGraph.column M) ()

open DG.Grassmann
variable {i i' : I} {j j' : J}

lemma cut_l (M : DGModule (A ⊠ B).toCategory) (a : GrassmannHom A.toCategory i i')
    (x : Grassmann.BimoduleFiber (cut M) i j) :
    leftAct (cut M) a x = Grassmann.act (A := (A ⊠ B).toCategory) M (a := (i, j)) (b := (i', j))
      (tensorHom a (ident B.toCategory j)) x :=
  split_l (A := A) (B := B) (BimoduleGraph.column M) () a x

lemma cut_r (M : DGModule (A ⊠ B).toCategory) (x : Grassmann.BimoduleFiber (cut M) i j)
    (b : GrassmannHom B.toCategory j j') :
    rightAct (cut M) x (Grassmann.op b) = Grassmann.act (A := (A ⊠ B).toCategory) M (a := (i, j))
      (b := (i, j')) (tensorHom (ident A.toCategory i) b) x :=
  split_r (A := A) (B := B) (BimoduleGraph.column M) () x b

def cutMap {M N : DGModule (A ⊠ B).toCategory} (f : M ⟶ N) :
    Morita.BimoduleMap (cut M) (cut N) :=
  splitMap (A := A) (B := B) _ () _ (BimoduleGraph.columnMap f)

variable {L : Type} {x : L → I × J}

def distinguishedFamily (X : MarkedFamily (A := (A ⊠ B).toCategory) x) (i : L) :
    (cut X.carrier).cohomology (x i).1 (x i).2 :=
  coeff ∅ (X.pt i)

lemma cutMap_distinguishedFamily {X Y : MarkedFamily (A := (A ⊠ B).toCategory) x} (f : X.carrier ⟶ Y.carrier) (i : L)
    (h : GrassmannH.arrow (f.app (x i)) (X.pt i) = Y.pt i) :
    (cutMap f).mapCohomology (distinguishedFamily X i) = distinguishedFamily Y i :=
  congrArg (coeff ∅) h

private def Opens (X Y : MarkedFamily (A := (A ⊠ B).toCategory) x) : Prop :=
  ∃ d : Morita.DerivedEquivalence (cut X.carrier) (cut Y.carrier), ∀ i,
    d.cohomMap (distinguishedFamily X i) = distinguishedFamily Y i

lemma opens {X Y : MarkedFamily (A := (A ⊠ B).toCategory) x} (h : X.Same Y) :
    ∃ d : Morita.DerivedEquivalence (cut X.carrier) (cut Y.carrier), ∀ i,
      d.cohomMap (distinguishedFamily X i) = distinguishedFamily Y i := by
  refine MarkedFamily.induct (motive := Opens) h ?_ ?_ ?_
  · intro U V f w k
    exact ⟨.forward (cutMap f) (fun _ i j => w (i, j)), fun i =>
      (Morita.Zigzag.forward_cohomMap ..).trans (cutMap_distinguishedFamily f i (k i))⟩
  · rintro U V ⟨d, k⟩
    exact ⟨d.symm, fun i => by rw [← k, Morita.Zigzag.symm_apply]⟩
  · rintro U V T ⟨d, k⟩ ⟨e, g⟩
    exact ⟨d.trans e, fun i => by rw [Morita.Zigzag.trans_cohomMap, k, g]⟩

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.Grassmann DG.DGCat

/-- Legs into the diagonal. -/
def pairWithOpposite {A B : DG.DGCat} (m : A ⟶ opp.obj B) :
    A ⊗ B ⟶ B ⊗ opp.obj B :=
  (m ⊗ₘ 𝟙 B) ≫ (β_ _ _).hom

def diagonalPullback {A B : DG.DGCat} (m : A ⟶ opp.obj B) : DGModule (A ⊗ B) :=
  DGModule.restrict (pairWithOpposite m) (TotalKernel.diagonal B)

lemma diagonalPullback_act {A B : DG.DGCat} (m : A ⟶ opp.obj B)
    {i i' : A.Obj} {j j' : B.Obj} (a : GrassmannHom A i i') (b : GrassmannHom B j j')
    (x : GrassmannHom B (m.obj i) j) :
    act (A := A ⊗ B) (diagonalPullback m) (a := (i, j)) (b := (i', j')) (tensorHom a b) x =
      b ⋄ₛ x ⋄ₛ unop (Grassmann.via m a) := by
  unfold diagonalPullback pairWithOpposite
  rw [act_restrict, via_comp, via_tensorHom, via_id, via_braiding,
    TotalKernel.act_diagonal]

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
variable (m : Morita.DGFunctor A B.op) (t : ℤ)
variable {i i' : I} {j j' : J}

/-- Strict graph. -/
abbrev graphBimodule := (Morita.toQuasiFunctor m).bimodule

lemma graphBimodule_l (a : GrassmannHom A.toCategory i i')
    (x : GrassmannHom B.toCategory (m.obj i) j) :
    leftAct (graphBimodule m) a x = x ⋄ₛ unop (Grassmann.via (B := opp.obj B.toCategory) m a) := by
  refine (leftAct_restrict B.op.diagonal m (.id _) a (j := j) x).trans ?_
  exact unop_mul (A := B.toCategory) _ (Grassmann.op x)

lemma graphBimodule_r (x : GrassmannHom B.toCategory (m.obj i) j)
    (b : GrassmannHom B.toCategory j j') :
    rightAct (graphBimodule m) x (Grassmann.op b) = b ⋄ₛ x :=
  unop_mul (A := B.toCategory) (Grassmann.op x) (Grassmann.op b)

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

/-! Compatibility of splitting with shifting. -/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.Grassmann DG.DGCat

lemma shifted_act {A : DG.DGCat} (t : ℤ) (M : DGModule A) {i i' : A.Obj}
    (a : GrassmannHom A i i') (x : Grassmann (M.C i)) :
    act (M.shiftQ t) a (shift t x) = shift t (act M a x) :=
  bi_shiftQ₂ t (M.act i i') a x

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
variable (t : ℤ)
variable {i i' : I} {j j' : J}

lemma shifted_l {C : Morita.IndexedCategory J} (P : Morita.Bimodule A C)
    (a : GrassmannHom A.toCategory i i') (x : Grassmann.BimoduleFiber P i j) :
    leftAct (P.shiftQ t) a (shift t x) = shift t (leftAct P a x) :=
  bi_shiftQ₂ t (P.pairLeft ..) a x

lemma shifted_r {C : Morita.IndexedCategory J} (P : Morita.Bimodule A C)
    (x : Grassmann.BimoduleFiber P i j) (b : GrassmannHom C.toCategory j' j) :
    rightAct (P.shiftQ t) (shift t x) b = shift t (rightAct P x b) :=
  bi_shiftQ₁ t (P.pairRight ..) x b

open OAI.Algebra.BigradedComplex BigradedDG

lemma tilt_map {X Y : Cochain} (f : X ⟶ Y) (x : Grassmann X) :
    Grassmann.map (QDegree.shiftQMap rfl f) (shift t x) = shift t (Grassmann.map f x) :=
  Grassmann.ext fun _ => rfl

structure BimoduleComparison (P : Morita.Bimodule A B.op) (M : DGModule (A ⊠ B).toCategory) where
  f : ∀ i j, P.c i j ⟶ M.C (i, j)
  we : ∀ i j, WeakEq (f i j)
  l {i i' : I} {j : J} (a : GrassmannHom A.toCategory i i') (x : Grassmann.BimoduleFiber P i j) :
    Grassmann.map (f i' j) (leftAct P a x) =
      act (A := (A ⊠ B).toCategory) M (a := (i, j)) (b := (i', j))
        (tensorHom a (ident B.toCategory j)) (Grassmann.map (f i j) x)
  r {i : I} {j j' : J} (x : Grassmann.BimoduleFiber P i j) (b : GrassmannHom B.toCategory j j') :
    Grassmann.map (f i j') (rightAct P x (Grassmann.op b)) =
      act (A := (A ⊠ B).toCategory) M (a := (i, j)) (b := (i, j'))
        (tensorHom (ident A.toCategory i) b) (Grassmann.map (f i j) x)

namespace BimoduleComparison
variable {P : Morita.Bimodule A B.op} {M : DGModule (A ⊠ B).toCategory} (T : BimoduleComparison P M)

abbrev leg (i : I) (j : J) :
    (P.shiftQ t).c i j ⟶ (cut (M.shiftQ t)).c i j :=
  QDegree.shiftQMap rfl (T.f i j)

lemma arm (a : GrassmannHom A.toCategory i i') (x : Grassmann.BimoduleFiber (P.shiftQ t) i j) :
    Grassmann.map (T.leg t _ _) (leftAct (P.shiftQ t) a x) =
      leftAct (cut (M.shiftQ t)) a (Grassmann.map (T.leg t _ _) x) := by
  obtain ⟨x, rfl⟩ := (shift_bijective (X := P.c i j) t).surjective x
  unfold leg
  rw [shifted_l, tilt_map, tilt_map, cut_l, shifted_act, T.l]

lemma aft (x : Grassmann.BimoduleFiber (P.shiftQ t) i j) (b : GrassmannHom B.op.toCategory j' j) :
    Grassmann.map (T.leg t _ _) (rightAct (P.shiftQ t) x b) =
      rightAct (cut (M.shiftQ t)) (Grassmann.map (T.leg t _ _) x) b := by
  obtain ⟨x, rfl⟩ := (shift_bijective (X := P.c i j) t).surjective x
  obtain ⟨b, rfl⟩ : ∃ y : GrassmannHom B.toCategory j j', Grassmann.op y = b :=
    ⟨unop (A := B.toCategory) b, rfl⟩
  unfold leg
  rw [shifted_r, tilt_map, tilt_map, cut_r, shifted_act, T.r]

def run : Morita.BimoduleMap (P.shiftQ t) (cut (M.shiftQ t)) :=
  bimoduleHom _ _ (T.leg t) (T.arm t) (T.aft t)

lemma run_we : (T.run t).QuasiIso :=
  fun _ _ => (QDegree.quasi_shiftQMap rfl _).mpr (T.we _ _)

lemma run_h (x : P.cohomology i j) :
    (T.run t).mapCohomology (P.shiftQClass t x) = mapH (T.f i j) x :=
  rfl

end BimoduleComparison

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

/-! Split the diagonal graph kernel. -/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.Grassmann DG.DGCat

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  (m : Morita.DGFunctor A B.op)

abbrev shiftedDiagonal : DGModule (A ⊠ B).toCategory :=
  diagonalPullback (A := A.toCategory) (B := B.toCategory) m

def graphComparison : BimoduleComparison (graphBimodule m) (shiftedDiagonal m) where
  f i j := 𝟙 ((graphBimodule m).c i j)
  we _ _ := WeakEq.id _
  l := by
    intro i i' j a x
    unfold shiftedDiagonal
    rw [Grassmann.map_id, Grassmann.map_id, graphBimodule_l, diagonalPullback_act, ident_mul]
  r := by
    intro i j j' x b
    unfold shiftedDiagonal
    rw [Grassmann.map_id, Grassmann.map_id, graphBimodule_r, diagonalPullback_act, via_ident,
        unop_ident, mul_ident]

open OAI.Algebra.BigradedComplex BigradedDG

lemma graphComparison_f {i : I} {j : J} (x : (graphBimodule m).cohomology i j) :
    mapH ((graphComparison m).f i j) x = x := by
  change mapH ((graphBimodule m).c i j).id x = _
  rw [mapH_id]; rfl

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open MarkedFamily DG.DGCat
open DG.MarkedDG (strict)
attribute [local instance] relativeDK

variable {A B C D : DG.DGCat} {L : Type}

lemma geared_aux (m : A ⟶ opp.obj B) {u : (A ⊗ B).Obj} {a : A.Obj}
    (e : u = (a, m.obj a)) :
    ((pairWithOpposite m).obj u).2 = ((pairWithOpposite m).obj u).1 := by
  cases e; rfl

def HasDiagonalComparison (m : A ⟶ opp.obj B) (t : ℤ)
    (g : (A ⊗ B).marked ⟶ C.marked)
    (c : C.Obj) (z : A.Obj → C.Obj)
    (u : ∀ a, GrassmannHomH C c (z a)) : Prop :=
  ∀ {L : Type} (a : L → A.Obj),
    ∃ (D : DG.DGCat) (p : D ⟶ A ⊗ B) (s : D ⟶ C) (x : L → D.Obj)
      (hp : ∀ i, p.obj (x i) = (a i, m.obj (a i)))
      (hs : ∀ i, z (a i) = s.obj (x i)),
      DKEquivalence p ∧ strict p ≫ g = strict s ∧
      ((twist (x := x) (p ≫ pairWithOpposite m) (fun i => geared_aux m (hp i))).shift t).Same
        (representable s c (fun i => send (𝟙 C) rfl (hs i) (u (a i))))

variable {A' B' C' : DG.DGCat}

lemma pairWithOpposite_square (m : A ⟶ opp.obj B) (m' : A' ⟶ opp.obj B')
    (e : A ⟶ A') (f : B ⟶ B')
    (h : m ≫ opp.map f = e ≫ m') :
    pairWithOpposite m ≫ (f ⊗ₘ opp.map f) = (e ⊗ₘ f) ≫ pairWithOpposite m' := by
  unfold pairWithOpposite
  rw [assoc, ← BraidedCategory.braiding_naturality, ← assoc,
    tensorHom_comp_tensorHom, h, id_comp]
  rw [← assoc (e ⊗ₘ f), tensorHom_comp_tensorHom, comp_id]

variable {m : A ⟶ opp.obj B} {m' : A' ⟶ opp.obj B'}
variable {t : ℤ}
variable {g : (A ⊗ B).marked ⟶ C.marked} {g' : (A' ⊗ B').marked ⟶ C'.marked}
variable {c : C.Obj} {c' : C'.Obj}
variable {z : A.Obj → C.Obj} {z' : A'.Obj → C'.Obj}
variable {u : ∀ a, GrassmannHomH C c (z a)} {u' : ∀ a, GrassmannHomH C' c' (z' a)}

theorem HasDiagonalComparison.transfer (w : HasDiagonalComparison m' t g' c' z' u')
    (e : A ⟶ A') (f : B ⟶ B') (r : C ⟶ C')
    [IsIso e] [IsIso f] [IsIso r]
    (hm : m ≫ opp.map f = e ≫ m')
    (hg : g ≫ strict r = strict (e ⊗ₘ f) ≫ g')
    (hc : r.obj c = c')
    (hz : ∀ a, r.obj (z a) = z' (e.obj a))
    (hu : ∀ a, send r hc (hz a) (u a) = u' (e.obj a)) :
    HasDiagonalComparison m t g c z u := by
  intro L a
  obtain ⟨D, p', s', x, hp', hs', wp', square', comp⟩ := w (fun i => e.obj (a i))
  obtain ⟨p, hp⟩ : ∃ p : D ⟶ A ⊗ B, p ≫ (e ⊗ₘ f) = p' :=
    ⟨p' ≫ inv _, by rw [assoc, IsIso.inv_hom_id, comp_id]⟩
  obtain ⟨s, hs⟩ : ∃ s : D ⟶ C, s ≫ r = s' :=
    ⟨s' ≫ inv _, by rw [assoc, IsIso.inv_hom_id, comp_id]⟩
  have ep (i : L) : p.obj (x i) = (a i, m.obj (a i)) := by
    apply (obj_bijective (e ⊗ₘ f)).injective
    exact (obj_congr hp (x i)).trans ((hp' i).trans (Prod.ext rfl (obj_congr hm.symm _)))
  have es (i : L) : z (a i) = s.obj (x i) := by
    apply (obj_bijective r).injective
    exact (hz (a i)).trans ((hs' i).trans (obj_congr hs (x i)).symm)
  refine ⟨D, p, s, x, ep, es, ?_, ?_, ?_⟩
  · exact (weakEq_dk _).mp ((WeakEq.iso (e ⊗ₘ f)).left.mp
      ((weakEq_dk _).mpr (hp.symm ▸ wp')))
  · have : IsIso (strict r) := inferInstanceAs (IsIso (MarkedDG.Q.map r))
    rw [← cancel_mono (strict r), assoc, hg, ← assoc,
      ← MarkedDG.strict_comp, ← MarkedDG.strict_comp, hp, hs]
    exact square'
  · have sq : (p ≫ pairWithOpposite m) ≫ (f ⊗ₘ opp.map f) = p' ≫ pairWithOpposite m' := by
      rw [assoc, pairWithOpposite_square m m' e f hm, ← assoc, hp]
    refine ((twist_ff _ _ f ((weakEq_dk _).mp (WeakEq.iso f)).1 sq).shift t).trans
      (comp.trans (representable_ff _ _ r ((weakEq_dk _).mp (WeakEq.iso r)).1 hs hc ?_).symm)
    intro i
    rw [← hu, send_comp, send_comp]
    exact send_congr ((id_comp _).trans (comp_id _).symm) _ _ _ _ _

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
