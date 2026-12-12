import OAI.CategoryTheory.BigradedDG.Morita.PairedActions

/-!
Dot actions respect tangle substitution and the partition of marked inputs.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle

namespace Geometry.Skein.PhasedTangle.InputPartition

variable {I K : Type} {J : I → Type} {r : ∀ i, J i → K}

/-- Bijection on mark indices. -/
def marks (hr : InputPartition r) (A : K → Type) :
    (Σ i, Σ j, A (r i j)) ≃ Sigma A :=
  (Equiv.sigmaAssoc (fun i j => A (r i j))).symm.trans
    (Equiv.sigmaCongrLeft (β := A) (Equiv.ofBijective _ hr))

end Geometry.Skein.PhasedTangle.InputPartition

namespace Geometry.Skein.TangleOperad.OperadLaws

variable {F : TangleOperad} (P : OperadLaws F)
variable {h : PhaseMode} {I : Type} [Finite I]
variable {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}

variable (i : ∀ t, Color h (M t)) (k : Color h N)

/-- Evaluation on marked objects. -/
abbrev insertDots (p : Insertion (fun t => (i t).background) k.background)
    {A : I → Type} (x : ∀ t, (F.category (i t)).Dotted (A t)) :
    (F.category k).Dotted (Sigma A) :=
  (P.onMorphisms i k p).dotted x

lemma unit_dotted [Subsingleton I] (t : I)
    {A : I → Type} (x : ∀ t, (F.category (i t)).Dotted (A t)) :
    ((P.insertDots i (i t) (.unit _ t) x).reindexDots (fun a => ⟨t, a⟩)).DotIsomorphic (x t) :=
  (P.unit i t).dotIsomorphic_proj t x

lemma path_dotted (p : unitInterval → Insertion (fun t => (i t).background) k.background)
    (hp : InsertionFamily FramedFamily.R (s := unitInterval) p)
    {A : I → Type} (x : ∀ t, (F.category (i t)).Dotted (A t)) :
    (P.insertDots i k (p 0) x).DotIsomorphic (P.insertDots i k (p 1) x) :=
  (P.path i k p hp).dotIsomorphic x

lemma erase_dotted (b : ∀ t, Color .lifted (M t)) (c : Color .lifted N)
    (p : Insertion (fun t => (b t).background) c.background)
    {A : I → Type} (x : ∀ t, (F.category (b t)).Dotted (A t)) :
    ((F.forgetPhase c).dotted (P.insertDots b c p x)).DotIsomorphic
      (P.insertDots (fun t => (b t).forgetPhase) c.forgetPhase p.forget
        (fun t => (F.forgetPhase (b t)).dotted (x t))) :=
  (P.forget_compatible b c p).dotIsomorphic_square x

lemma subst_dotted (p : Insertion (fun t => (i t).background) k.background)
    {K : Type} [Finite K] {L : K → Manifold.Collars.CollaredPiece 2} (j : ∀ t, Color h (L t))
    {J : I → Type} [∀ t, Finite (J t)] {r : ∀ t, J t → K} (hr : InputPartition r)
    (q : ∀ t, Insertion (fun u => (j (r t u)).background) (i t).background)
    {A : K → Type} (x : ∀ t, (F.category (j t)).Dotted (A t)) :
    ((P.insertDots j k (p.subst _ hr q) x).reindexDots (hr.marks A)).DotIsomorphic
      (P.insertDots i k p (fun t =>
        P.insertDots (fun u => j (r t u)) (i t) (q t) (fun u => x (r t u)))) :=
  (P.subst i k p j hr q).dotIsomorphic_subst hr.1 x

variable {B : Bool → Manifold.Collars.CollaredPiece 2} (b : ∀ t, Color h (B t)) (c : Color h N)
variable (p : Insertion (fun t => (b t).background) c.background) {A : Bool → Type}

lemma binary_apply
    (x : (F.category (b false)).Dotted (A false)) (y : (F.category (b true)).Dotted (A true)) :
    (P.two b c p).dotted₂ x y =
      (P.insertDots b c p (A := A) (Morita.BundledCategory.Dotted.pairFamily x y)).reindexDots
        Morita.BundledCategory.sumEquivSigma :=
  (P.binary b c p).dotted₂_pairFamily x y

lemma two_dotted (x : ∀ t, (F.category (b t)).Dotted (A t)) :
    (P.two b c p).dotted₂ (x false) (x true) = (P.insertDots b c p x).reindexDots
      Morita.BundledCategory.sumEquivSigma :=
  (P.binary b c p).dotted₂ x

end Geometry.Skein.TangleOperad.OperadLaws

end

end OAI
