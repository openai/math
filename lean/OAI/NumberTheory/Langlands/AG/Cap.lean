module

public import OAI.NumberTheory.Langlands.AG.Tensor
public import OAI.NumberTheory.Langlands.AG.GBasic
public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.AG.FTSep
public import OAI.NumberTheory.Langlands.AG.BComplex.Resolve

/-!
# Weak-perfect cap action

Over ordinary separated finite-type schemes, weak-perfect classes act on rational G,
including with support. This file defines the action (via a specification); `CapAPI`
records its properties.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Limits Space BComplex

variable {k : Type} [Field k] {X Y : Space k} {s t u : Set X.Pt}

namespace WPerf

/-- A homology sheaf `T` of `P ⊗ M`, with natural value maps, isomorphic on flat points. -/
structure TorSystem (P : WPerf X) (M : QC X) (i : ℤ) (T : QC X) where
  app {A} (x : X A) : T.obj x →ₗ[A] ((P.obj x).tensor (single (M.obj x) 0)).H i
  nat {A B} {x : X A} {y : X B} (φ : A ⟶ B) (e : X.map φ x = y) (v) :
    app y (T.map φ e v) =
      ((P.map ⟨e⟩).tensor (singleMap (M.mapL φ e) 0)).H i (app x v)
  bij {A} (x : X A) (hx : Flat (ofPoint x)) : Function.Bijective (app x)

end WPerf

namespace WK

def CapSpec (f : WK s →ₗ[ℚ] G t →ₗ[ℚ] G u) : Prop :=
  ∀ ⦃P : WPerf X⦄ (hp : P.Supp s) ⦃M : QC X⦄ (_ : M.CohOn t) (T : ℤ → QC X),
    (∀ i, Nonempty (P.TorSystem M i (T i))) →
      f (of P hp) (G.cl t M) = ∑ᶠ i, (-1 : ℚ)^i • G.cl u (T i)

open Classical in
def cap (_ : s ∩ t ⊆ u) : WK s →ₗ[ℚ] G t →ₗ[ℚ] G u :=
  if h : ∃ f, CapSpec (s := s) (t := t) (u := u) f then h.choose else 0

def gclass : WK s →ₗ[ℚ] G s :=
  (cap Set.inter_subset_left).flip (G.cl Set.univ (QC.unit X))

lemma gclass_eq (x : WK s) : gclass x = cap Set.inter_subset_left x (G.cl Set.univ (QC.unit X)) :=
  rfl

end WK

/-- Admits finite projective resolution on all flat points. -/
def QC.Res (M : QC X) : Prop :=
  ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) → (single (M.obj x) 0).Res

open WK

variable (k) in
class CapAPI : Prop where
  tor {X : Space k} [FTSep X] (P : WPerf X) (M : QC X) :
    ∃ T : ℤ → QC X, ∀ i, Nonempty (P.TorSystem M i (T i))

  tor_coh {X : Space k} [FTSep X] {s t : Set X.Pt} {P : WPerf X} (hp : P.Supp s)
    {M : QC X} (hm : M.CohOn t) {T : ℤ → QC X}
    (h : ∀ i, Nonempty (P.TorSystem M i (T i))) :
    (∀ i, (T i).CohOn (s ∩ t)) ∧ Set.Finite {i | ¬Limits.IsZero (T i)}
  cap_spec {X : Space k} [FTSep X] {s t u : Set X.Pt} (h : s ∩ t ⊆ u) : CapSpec (cap h)
  cap_unit {X : Space k} [FTSep X] {s : Set X.Pt} (z : G s) :
    cap (s := Set.univ) Set.inter_subset_right 1 z = z
  cap_assoc {X : Space k} [FTSep X] {s t u v r r' : Set X.Pt}
    (a : s ∩ t ⊆ r) (b : r ∩ u ⊆ v) (c : t ∩ u ⊆ r') (d : s ∩ r' ⊆ v)
    (x : WK s) (y : WK t) (z : G u) :
    cap b (mul a x y) z = cap d x (cap c y z)
  cap_enlarge {X : Space k} [FTSep X] {s t u s' t' u' : Set X.Pt}
    (hs : s ⊆ s') (ht : t ⊆ t') (hu : u ⊆ u') (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u')
    (x : WK s) (z : G t) :
    G.incl u u' (cap h x z) = cap h' (enlarge hs x) (G.incl t t' z)
  cap_pull {X Y : Space k} [FTSep X] [FTSep Y] {f : Y ⟶ X} (hf : Flat f)
    {s t u : Set X.Pt} {s' t' u' : Set Y.Pt} (hs : ptMap f ⁻¹' s ⊆ s') (ht : ptMap f ⁻¹' t ⊆ t')
    (hu : ptMap f ⁻¹' u ⊆ u') (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u')
    (x : WK s) (z : G t) :
    G.pull f u' u (cap h x z) = cap h' (pull f hs x) (G.pull f t' t z)
  gclass_bijective {X : Space k} [FTSep X] {s : Set X.Pt}
    (h : ∀ M : QC X, M.CohOn s → M.Res) : Function.Bijective (gclass (s := s))

namespace WK
export CapAPI (tor tor_coh cap_spec cap_unit cap_assoc cap_enlarge cap_pull gclass_bijective)
end WK

namespace WPerf

/-- `P` resolves `M` (a compatible map that's a quasi-isomorphism on flat tests). -/
def Resolves (P : WPerf X) (M : QC X) : Prop :=
  ∃ f : ∀ ⦃A⦄ (x : X A), (P.obj x).Hom (single (M.obj x) 0),
    (∀ ⦃A⦄ (x : X A), Flat (ofPoint x) → (f x).QI) ∧
    ∀ ⦃A B⦄ ⦃x : X A⦄ ⦃y : X B⦄ (φ : A ⟶ B) (e : X.map φ x = y),
      (singleMap (M.mapL φ e) 0).comp (f x) ≈ₕ (f y).comp (P.map ⟨e⟩)

end WPerf

/-- Flat on affine charts. -/
def QC.FrameFlat (M : QC X) (f : X ⟶ Y) : Prop :=
  ∀ ⦃A B⦄ (x : X B) (y : Y A) (φ : A ⟶ B), IsChart x → IsChart y →
    Y.map φ y = f.app x →
      letI : Module A (M.obj x) := Module.compHom _ φ.hom.toRingHom
      Module.Flat A (M.obj x)

variable (k) in
class CapResolveAPI : Prop where
  resolves {X : Space k} [FTSep X] {s : Set X.Pt} {M : QC X}
    (hm : M.CohOn s) (hr : M.Res) : ∃ P : WPerf X, P.Supp s ∧ P.Resolves M
  resolves_gclass {X : Space k} [FTSep X] {s : Set X.Pt} {M : QC X}
    {P : WPerf X} (hp : P.Supp s) (hm : M.CohOn s) (h : P.Resolves M) :
    gclass (WK.of P hp) = G.cl s M
  resolves_pull {X Y X' Y' : Space k} [FTSep X] [FTSep Y] [FTSep X'] [FTSep Y']
    {f : X ⟶ Y} (hf : Flat f) {P : WPerf X} {M : QC X} (h : P.Resolves M)
    (hm : M.FrameFlat f) {g : Y' ⟶ Y} {p : X' ⟶ X} {q : X' ⟶ Y'}
    (sq : IsPullback p q f g) : (P.pull p).Resolves ((QC.pull p).obj M)

end OAI.NumberTheory.Langlands.AG
