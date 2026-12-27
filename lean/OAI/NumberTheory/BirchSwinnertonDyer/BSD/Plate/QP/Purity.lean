module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.LES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Gysin sequence and projective Poincaré duality

Passing to complex points, transversality via tangent spaces,
and applying topological Thom isomorphism.

For projective QP, `X.trace` is the trace on Betti cohomology (assuming
pure dimension, concentrated at the top degree). Normalized for the
complex orientation. `X.pd` is its composition with cup product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {X X' Y Y' : QP R} {i : Y ⟶ X} {i' : Y' ⟶ X'}
variable {g : Y' ⟶ Y} {f : X' ⟶ X} {c : ℕ}

theorem ClosedCodim.scene (h : ClosedCodim i c) (s : R →+* ℂ) :
    (Y.scene s).ClosedCodim (Y := Y.pt s) (X := X.pt s) (X.scene s) (i.pt s) c where
  closed :=
    letI := h.closed
    i.hom.isClosedEmbedding_app s
  hol := i.hol_pt s
  injective_D y := by
    have := h.closed
    rw [i.D_pt]
    exact i.injective_tangent y
  dim y := (X.space.scene_cdim s _).trans <|
    (h.rank y).trans <| congrArg (· + c) (Y.space.scene_cdim s y).symm

theorem TransverseAt.scene {s : R →+* ℂ} {y : Y.space.pt s} {x : X'.space.pt s}
    {e : i.hom.app s y = f.hom.app s x} (h : TransverseAt i f y x e) :
    ((Y.scene s).D (X.scene s) (i.hom.app s) y).range ⊔
      ((X'.scene s).DTo (X.scene s) (f.hom.app s) x (i.hom.app s y)).range = ⊤ := by
  rw [i.hom.D_app, f.hom.DTo_app e.symm]
  change ((i.hom.tangent y).restrictScalars ℝ).range ⊔
    ((f.hom.tangentTo e.symm).restrictScalars ℝ).range = ⊤
  rw [LinearMap.range_restrictScalars,
    LinearMap.range_restrictScalars, ← Submodule.restrictScalars_sup,
    show _ = _ from h, Submodule.restrictScalars_top]

theorem PB.scene_square (q : PB g i' i f) (h : ClosedCodim i c) (h' : ClosedCodim i' c)
    (s : R →+* ℂ) : (h'.scene s).Square (h.scene s) (f.pt s) (g.pt s) where
  hol := f.hol_pt s
  hol' := g.hol_pt s
  comm y := (q.square y).symm
  sub _ := (q.range _).mpr
  transverse y := (((q.codim_iff h).mp h').atPt _ _ (q.square y)).scene

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

theorem point_codim (h : X.Dim c) (i : trivial R ⟶ X) : ClosedCodim i c := by
  have : SmoothOfRelativeDimension c X.toTrivial.hom.scheme.left :=
    (prop_toTrivial _ _).mpr h
  exact section_codim i X.toTrivial rfl c

theorem graph_codim (h : X.Dim c) (i : Y ⟶ X) : ClosedCodim (prodLift i (𝟙 Y)) c := by
  have : SmoothOfRelativeDimension c (prodSnd X Y).hom.scheme.left := prop_prodSnd _ h
  exact section_codim _ (prodSnd X Y) rfl c

theorem graph_scene_square (h : X.Dim c) (i : Y ⟶ X) (s : R →+* ℂ) :
    (Scene.ClosedCodim.graph (i.hol_pt s) (fun _ => h.cdim _)).Square
      ((graph_codim h i).scene s) (fun p => p) (fun y => y) := by
  refine Scene.ClosedCodim.square_of_submersion _ _ (prod_hol_inv X Y s)
    (Y.scene s).hol_id (fun _ => rfl) (fun _ => id) (fun y => ?_)
  exact (SceneCat.localIso (sceneProd X Y s).symm _).toLocalIso.bijective.surjective

end BSD.Plate.QP

namespace BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

open Sing Function

variable {R : Type} [CommRing R] {Y X U : QP R} {i : Y ⟶ X} {j : U ⟶ X} {c : ℕ}

theorem Complement.range_pt (t : Complement i j) (s : R →+* ℂ) :
    Set.range (j.pt s) = (Set.range (i.pt s))ᶜ :=
  Set.ext (fun x => t.field x)

namespace ClosedCodim
variable (h : ClosedCodim i c) (t : Complement i j) (s : R →+* ℂ)
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {A : Type} [CommRing A]

/-- Purity isomorphism to cohomology with supports. -/
@[instance_reducible]
def support (M : Type) [AddCommGroup M] :
    (Y.B s M).Hom (BettiIn (Set.range (i.pt s)) M) (2*c) :=
  ((h.bc s).scene (.id ℂ)).purity M

theorem support_def (M : Type) [AddCommGroup M] :
    h.support s M = (h.scene s).purity M := by rfl

/-- Purity isomorphism to cohomology of the complement-pair. -/
@[instance_reducible]
def purity (M : Type) [AddCommGroup M] :
    (Y.B s M).Hom (j.relB s M) (2*c) :=
  (kRelIn (j.cont s) (t.range_pt s).subset M).H.composeLeft (h.support s M)

theorem purity_eq (x) :
    h.purity t s M x =
      (kRelIn (j.cont s) (t.range_pt s).subset M).H ((h.scene s).purity M x) := by
  rw [purity, support_def]; rfl

/-- Gysin map: purity, forgetting supports. -/
@[instance_reducible]
def gysin (M : Type) [AddCommGroup M] :
    (Y.B s M).Hom (X.B s M) (2*c) :=
  (kι _ M).H.composeLeft (h.support s M)

theorem gysin_def (M : Type) [AddCommGroup M] :
    h.gysin s M = (h.scene s).gysin M := by
  rw [gysin, support_def]; rfl

theorem purity_bijective (M : Type) [AddCommGroup M] : Bijective (h.purity t s M) := by
  have := t.opened
  rw [purity, support_def]
  change Bijective ((kRelIn _ _ M).H ∘ (h.scene s).purity M)
  exact Bijective.comp (kRel_qi_open (j.hom.isOpenEmbedding_app s) (t.range_pt s) M)
    ((h.scene s).purity_bijective M)

/-- Inverse purity. -/
def purityInv (M : Type) [AddCommGroup M] :
    (j.relB s M).Hom (Y.B s M) (-(2*c)) :=
  (h.purity t s M).inverse (h.purity_bijective t s M)

@[simp] theorem purity_inv (x) :
    h.purity t s M (h.purityInv t s M x) = x :=
  DG.Hom.apply_inverse ..

@[simp] theorem inv_purity (x) :
    h.purityInv t s M (h.purity t s M x) = x :=
  DG.Hom.inverse_apply ..

/-- Boundary in the Gysin sequence, often called residue. Uses
`bRelIn` sign convention: include as second component in fiber. -/
def residue (M : Type) [AddCommGroup M] :
    (U.B s M).Hom (Y.B s M) (1 - 2*c) :=
  ((h.purityInv t s M).compose (bRelIn (j.cont s) M)).cast (by omega)

theorem out_purity (x) :
    bRelOut (j.cont s) M (h.purity t s M x) = h.gysin s M x := by
  rw [purity_eq, gysin_def]
  exact bRelOut_kRel _ _ _

theorem purity_residue (x) :
    h.purity t s M (h.residue t s M x) = bRelIn (j.cont s) M x :=
  h.purity_inv t s _

section
variable (M)

/-- The Gysin long exact sequence. -/
theorem gysin_les : DG.LES (h.gysin s M) (j.B s M) (h.residue t s M) := by
  have q : DG.LES (bRelOut (j.cont s) M) (j.B s M) (bRelIn (j.cont s) M) :=
    (pull (j.cont s) M).fiber_les
  exact (DG.LES.equiv (h.purity t s M) (X.B s M).id (U.B s M).id
    (h.out_purity t s) (fun _ => rfl) (fun x => (h.purity_residue t s x).symm)
    (h.purity_bijective t s M) bijective_id bijective_id).mpr q

variable (A) [Module A M]

theorem purity_linear : (h.purity t s M).Linear A := by
  rw [purity, support_def]
  exact (kRel_linear _ _ M A).H.composeLeft ((h.scene s).purity_linear M A)

theorem gysin_linear : (h.gysin s M).Linear A := by
  rw [gysin_def]; exact (h.scene s).gysin_linear M A

theorem purityInv_linear : (h.purityInv t s M).Linear A :=
  (h.purity_linear t s M A).inverse _

theorem residue_linear : (h.residue t s M).Linear A := by
  intro a x
  apply (h.purity_bijective t s M).injective
  rw [purity_residue, (h.purity_linear t s M A).map_smul, purity_residue]
  exact bRelIn_linear _ _ _ _ _

end

theorem coeff_purity (l : M →+ N) (x) :
    bRelCoeff (j.cont s) l (h.purity t s M x) = h.purity t s N (bCoeff _ l x) := by
  rw [purity_eq, purity_eq, (h.scene s).purity_coeff l x]
  exact (kRel_kCoeff_H _ _ _ _).symm

theorem coeff_gysin (l : M →+ N) (x) :
    bCoeff _ l (h.gysin s M x) = h.gysin s N (bCoeff _ l x) := by
  rw [gysin_def, gysin_def]
  exact ((h.scene s).gysin_coeff l x).symm

theorem coeff_residue (l : M →+ N) (x) :
    bCoeff _ l (h.residue t s M x) = h.residue t s N (bCoeff _ l x) := by
  apply (h.purity_bijective t s N).injective
  rw [← coeff_purity, purity_residue, purity_residue, bRelCoeff_bRelIn]

/-- Projection formula. -/
theorem purity_cup (x : Y.B s A) (y : X.B s A) :
    h.purity t s A (bCup _ _ x (i.B s A y)) =
      bRelCup (j.cont s) A (h.purity t s A x) y := by
  rw [purity_eq, purity_eq, Hom.B, (h.scene s).purity_mul_right x y]
  exact kRel_kRightWith_H _ _ _ _ _

theorem gysin_cup (x : Y.B s A) (y : X.B s A) :
    h.gysin s A (bCup _ _ x (i.B s A y)) =
      bCup _ _ (h.gysin s A x) y := by
  rw [gysin_def]
  exact (h.scene s).gysin_mul_right x y

section
variable {Y' X' U' : QP R} {i' : Y' ⟶ X'} {j' : U' ⟶ X'}
  {g : Y' ⟶ Y} {f : X' ⟶ X} {u : U' ⟶ U}
variable (h' : ClosedCodim i' c) (t' : Complement i' j')
variable (q : PB g i' i f) (w : j' ≫ f = u ≫ j)

include q

theorem pull_purity (x : Y.B s M) :
    relBMap w s M (h.purity t s M x) = h'.purity t' s M (g.B s M x) := by
  rw [purity_eq, purity_eq, Hom.B, ← (q.scene_square h h' s).pull_purity]
  exact bRelPull_kRel _ _ _ _ _ _ _ _ _

theorem pull_gysin (x : Y.B s M) :
    f.B s M (h.gysin s M x) = h'.gysin s M (g.B s M x) := by
  rw [gysin_def, gysin_def]
  exact (q.scene_square h h' s).pull_gysin x

include w in
theorem pull_residue (x : U.B s M) :
    g.B s M (h.residue t s M x) = h'.residue t' s M (u.B s M x) := by
  apply (h'.purity_bijective t' s M).injective
  rw [← h.pull_purity t s h' t' q w, purity_residue, purity_residue, relBMap_in]

end

section
-- Strict BC.
variable {S : Type} [CommRing S] (a : R →+* S) (b : S →+* ℂ)
variable (M)

theorem purity_bc :
    (h.bc a).purity (t.bc a) b M = h.purity t (b.comp a) M := rfl

theorem gysin_bc :
    (h.bc a).gysin b M = h.gysin (b.comp a) M := rfl

theorem residue_bc :
    (h.bc a).residue (t.bc a) b M = h.residue t (b.comp a) M := rfl

end

end ClosedCodim
end BSD.Plate.QP

/-! ## Projective trace and duality -/

namespace BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

open Sing Function

variable {R S : Type} [CommRing R] [CommRing S]
variable (X : QP R) (p : X.Proj) {d : ℕ} (h : X.Dim d) (s : R →+* ℂ)
variable {A B : Type} [CommRing A] [CommRing B]

theorem Dim.rdim {X : QP R} (h : X.Dim d) (x : X.pt s) :
    (X.scene s).dim x = 2*d := by
  rw [← Scene.two_cdim, h.cdim]

/-- Projective trace. Used with `X.Dim d`. -/
@[instance_reducible]
def trace (A : Type) [CommRing A] : X.B s A →ₗ[A] A :=
  letI := p.bc s
  ((X.bc s).scene (.id ℂ)).orientation.classicL A

/-- Projective Poincaré duality pairing. -/
@[instance_reducible]
def pd (A : Type) [CommRing A] : X.B s A →ₗ[A] X.B s A →ₗ[A] A :=
  (bCup_bilinear _ A).map.compr₂ (X.trace p s A)

theorem trace_def (A : Type) [CommRing A] :
    X.trace p s A = (X.scene s).orientation.classicL A := by rfl

theorem trace_eq (x : X.B s A) :
    X.trace p s A x = (X.scene s).orientation.classic A x := by
  rw [trace_def]
  rfl

theorem trace_kι (x : CompactBetti (X.pt s) A) :
    X.trace p s A ((kι _ A).H x) = (X.scene s).orientation.trace A x := by
  rw [trace_eq]
  exact (X.scene s).orientation.classic_kι x

theorem pd_eq (x y : X.B s A) :
    X.pd p s A x y = X.trace p s A (bCup _ _ x y) := rfl

theorem trace_bc (a : R →+* S) (t : S →+* ℂ) (A : Type) [CommRing A] :
    (X.bc a).trace (p.bc a) t A = X.trace p (t.comp a) A := rfl

theorem pd_bc (a : R →+* S) (t : S →+* ℂ) (A : Type) [CommRing A] :
    (X.bc a).pd (p.bc a) t A = X.pd p (t.comp a) A := rfl

theorem trace_coeff (u : A →+ B) (x : X.B s A) :
    X.trace p s B (bCoeff _ u x) = u (X.trace p s A x) := by
  rw [trace_eq, trace_eq]
  exact (X.scene s).orientation.classic_bCoeff _ _

theorem pd_coeff (u : A →+* B) (x y : X.B s A) :
    X.pd p s B (bCoeff _ u.toAddMonoidHom x) (bCoeff _ u.toAddMonoidHom y) =
      u (X.pd p s A x y) := by
  rw [pd_eq, ← bCoeff_bCup, trace_coeff]; rfl

include h

theorem trace_part (x : X.B s A) :
    X.trace p s A ((X.B s A).part (2*d) x) = X.trace p s A x := by
  rw [show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl]
  rw [trace_eq, trace_eq]
  exact (X.scene s).orientation.classic_part (h.rdim s) _

theorem trace_zero {i : ℤ} {x} (hx : (X.B s A).Deg i x) (ne : i ≠ 2*d) :
    X.trace p s A x = 0 := by
  rw [← X.trace_part p h, hx.eq_zero ne.symm, map_zero]

theorem pairAt_pd (A : Type) [CommRing A] : PairAt (2*d) (X.pd p s A) :=
  fun _ _ _ _ hx hy ne => X.trace_zero p h s ((bCup _ _).deg hx hy) ne

theorem trace_top_bijective [ConnectedSpace (X.pt s)] (A : Type) [CommRing A] :
    Bijective (fun x : (X.B s A).slice (2*d) => X.trace p s A x) := by
  rw [show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl]
  rw [trace_def]
  exact (X.scene s).orientation.classic_top_bijective (h.rdim s) A

include p in
theorem B_le_of_proj (M : Type) [AddCommGroup M] : (X.B s M).LE (2*d) := by
  rw [show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl]
  exact (X.scene s).orientation.betti_le_of_compact (h.rdim s) M

theorem B_le (K : Type) [Field K] : (X.B s K).LE (2*d) := by
  rw [show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl]
  exact (X.scene s).orientation.betti_le (h.rdim s) K

open Filter in
theorem pd_perfect (K : Type) [Field K] : (X.pd p s K).IsPerfPair := by
  let o := (X.scene s).orientation
  let e : X.B s K ≃ₗ[K] CompactBetti (X.pt s) K :=
    LinearEquiv.ofBijective (kFull_linear cocompact_eq_bot K K).H.map (kFull_QI ..)
  have eq (x y) : o.pd K (e x) y = X.pd p s K x y := by
    rw [pd_eq, trace_eq]
    exact o.pd_compactFull x y
  have t : Bijective (X.pd p s K).flip := by
    rw [← show e.dualMap ∘ (o.pd K).flip = (X.pd p s K).flip from
      funext fun y => LinearMap.ext fun x => eq _ _]
    exact e.dualMap.bijective.comp (o.duality (h.rdim s) K)
  have : FiniteDimensional K (X.B s K) :=
    Basis.linearEquiv_dual_iff_finiteDimensional.mp ⟨LinearEquiv.ofBijective _ t⟩
  exact .of_injective' (by
    intro x x' r
    apply e.injective
    apply o.pd_injective (h.rdim s) K
    ext y; rw [eq, eq, r]) t.injective

theorem pd_slice_perfect (K : Type) [Field K] {i j : ℤ} (e : i+j = 2*d) :
    (slicePair (X.pd p s K) i j).IsPerfPair :=
  (X.pairAt_pd p h s K).slice_perfect (X.pd_perfect p h s K) e

open Filter in
theorem trace_iso {Y : QP R} (q : Y.Proj) (e : Y ≅ X) (x : X.B s A) :
    Y.trace q s A (e.hom.B s A x) = X.trace p s A x := by
  let g := TopCat.homeoOfIso ((ptFunctor s).mapIso e)
  have hg := g.isOpenEmbedding
  obtain ⟨x,rfl⟩ := (kι_QI cocompact_eq_bot A).surjective x
  obtain ⟨y,rfl⟩ := (bCompactPush_bijective hg g.surjective A).surjective x
  rw [show e.hom.B s A = bPull hg.continuous A from rfl, bPull_bCompactPush,
    trace_kι, trace_kι]
  exact ((Y.scene s).orientation.trace_push (X.scene s).orientation (h.rdim s) hg
    (fun z => (SceneCat.localIso ((toScene s).mapIso e) z).preservesAt) y).symm

theorem pd_iso {Y : QP R} (q : Y.Proj) (e : Y ≅ X) (x y : X.B s A) :
    Y.pd q s A (e.hom.B s A x) (e.hom.B s A y) = X.pd p s A x y := by
  rw [pd_eq, pd_eq, ← Hom.B_bCup, X.trace_iso p h]

/-! ## Top degree generated by points -/

omit h
variable {M : Type} [AddCommGroup M]

/-- Class of a complex point. -/
def pointClass (x : X.pt s) : M →+ X.B s M :=
  (kι _ M).H.toAddMonoidHom.comp ((X.scene s).orientation.pointC x)

theorem pointClass_eq (x : X.pt s) (m : M) :
    X.pointClass s x m = (kι _ M).H ((X.scene s).orientation.point x m) :=
  kι_kIncl_H _ _

theorem pointClass_lc (M : Type) [AddCommGroup M] :
    IsLocallyConstant (X.pointClass s (M := M)) :=
  ((X.scene s).orientation.pointC_locally_constant M).comp
    ((kι _ M).H.toAddMonoidHom.comp ·)

include h

theorem pointClass_deg (x) (m : M) :
    (X.B s M).Deg (2*d) (X.pointClass s x m) := by
  rw [pointClass_eq, show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl, ← h.rdim s x]
  exact (kι _ _).H.deg₀ ((X.scene s).orientation.deg_point x m)

theorem trace_pointClass (x) (a : A) : X.trace p s A (X.pointClass s x a) = a := by
  rw [pointClass_eq, trace_eq]
  exact (X.scene s).orientation.classic_point (h.rdim s) x a

theorem pointClass_trace [PreconnectedSpace (X.pt s)] (x) (a : X.B s A) :
    X.pointClass s x (X.trace p s A a) = (X.B s A).part (2*d) a := by
  rw [pointClass_eq, show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl]
  rw [trace_eq]
  exact (X.scene s).orientation.point_classic (h.rdim s) x a

include p in
theorem top_induction {P : X.B s M → Prop}
    (zero : P 0)
    (pt : ∀ x m, P (X.pointClass s x m))
    (add : ∀ a b, P a → P b → P (a+b))
    {a} (ha : (X.B s M).Deg (2*d) a) : P a := by
  rw [← show (kι _ _).H ((compactFull (X.pt s) _).H a) = a by simp]
  rw [show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl] at ha
  exact (X.scene s).orientation.top_induction (P := fun b => P ((kι _ _).H b))
    (h.rdim s) (by simpa)
    pt
    (fun x y hx hy => by rw [map_add]; exact add _ _ hx hy)
    ((compactFull _ _).H.deg₀ ha)

theorem gysin_point (i : trivial R ⟶ X) (m : M) :
    (point_codim h i).gysin s M (bCnst _ _ m) =
      X.pointClass s (i.pt s ()) m := by
  let : Unique ((trivial R).pt s) := inferInstanceAs (Unique Unit)
  rw [pointClass_eq]
  rw [ClosedCodim.gysin_def]
  exact ((point_codim h i).scene s).gysin_point () m

theorem trace_gysin_point (i : trivial R ⟶ X) (a : A) :
    X.trace p s A ((point_codim h i).gysin s A (bCnst _ _ a)) = a := by
  rw [X.gysin_point h, X.trace_pointClass p h]

theorem trace_gysin_point_one (i : trivial R ⟶ X) (A : Type) [CommRing A] :
    X.trace p s A ((point_codim h i).gysin s A (bOne _ _)) = 1 :=
  X.trace_gysin_point p h s i 1

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
