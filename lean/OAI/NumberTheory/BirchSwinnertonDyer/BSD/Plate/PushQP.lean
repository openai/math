module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Drops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology

/-!
# Restriction to finite-étale open
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k] {r : k →+* ℂ}
variable {X Y E L : QP k} {f : X ⟶ E} {e : E.space.pt r} {t : ℕ}

variable {M : Type} [AddCommGroup M]

/-- Precomposition with a finite étale map. -/
theorem Scene.Feeds.pour_bTransfer_et
    (h : (X.scene r).Feeds (E.scene r) t e (f.pt r))
    {p : Y ⟶ X} {f' : Y ⟶ E}
    (h' : (Y.scene r).Feeds (E.scene r) t e (f'.pt r))
    (hp : p.hom.IsEtCover) (w : p ≫ f = f')
    (a : Betti (Y.space.pt r) M) :
    h.pour M ((hp.top r).bTransfer M a) = h'.pour M a := by
  have := hp.etale
  cases w
  refine h.pour_bTransfer h' (hp.top r) (p.hom.hol_app r) ?_ (fun _ => rfl) a
  intro y
  rw [p.hom.D_app y]
  exact p.hom.bijective_tangent y

variable {p : Y ⟶ L} {j : L ⟶ E} {i : Y ⟶ X}

private lemma D_bij (sq : QP.PB i p f j)
    (oj : IsOpenImmersion j.hom.scheme.left)
    (hp : p.hom.IsEtCover)
    (y : Y.space.pt r) :
    Function.Bijective ((X.scene r).D (E.scene r) (f.pt r) (i.hom.app r y)) := by
  rw [f.D_pt]
  have := hp.etale
  have : IsOpenImmersion i.hom.scheme.left :=
    MorphismProperty.of_isPullback sq.scheme.flip oj
  have : Etale (i.hom ≫ f.hom).scheme.left := by
    rw [sq.w, Common.Sch.scheme_comp, Over.comp_left]
    infer_instance
  exact (Function.Bijective.of_comp_iff _ (i.hom.bijective_tangent y)).mp
    ((i.hom ≫ f.hom).bijective_tangent y)

/-- On every open missing the marked point, over which a curve-to-curve map
is finite étale, the push restricts to ordinary transfer. -/
theorem Scene.Feeds.bPull_pour_et
    (h : (X.scene r).Feeds (E.scene r) 0 e (f.pt r))
    (sq : QP.PB i p f j) (oj : IsOpenImmersion j.hom.scheme.left)
    (miss : e ∉ Set.range (j.pt r))
    (hp : p.hom.IsEtCover)
    {a : Betti (X.space.pt r) M} (ha : (Betti (X.space.pt r) M).Deg 1 a) :
    bPull (j.hom.continuous_app r) M (h.pour M a) =
      (hp.top r).bTransfer M (bPull (i.hom.continuous_app r) M a) :=
  h.bPull_pour (sq.topPB r) (j.hom.isOpenEmbedding_app r) miss
    (hp.top r) (fun _ => f.hol_pt r _) (D_bij sq oj hp) ha

/-- Pencil to an affine line. -/
theorem QP.bTransfer_bPull_zero_et
    (dx : X.Dim 1) (de : E.Dim 1)
    (contr : ContractibleSpace (E.space.pt r)) (hf : IsProperMap (f.pt r))
    (sq : QP.PB i p f j) (oj : IsOpenImmersion j.hom.scheme.left)
    (hp : p.hom.IsEtCover)
    {a : Betti (X.space.pt r) M} (ha : (Betti (X.space.pt r) M).Deg 1 a) :
    (hp.top r).bTransfer M (bPull (i.hom.continuous_app r) M a) = 0 :=
  Scene.bTransfer_bPull_zero dx.cdim de.cdim contr hf (sq.topPB r)
    (j.hom.isOpenEmbedding_app r) (hp.top r)
    (fun _ => f.hol_pt r _) (D_bij sq oj hp) ha

/-! ### Split pullback test for a finite restriction -/

/-- A family of sheets splitting the finite map `p` above `W`, detected
on complex points. `W` maps étale to `L` and still sees all rational
degree-one cohomology of `L`. -/
structure QP.TestSheets (r : k →+* ℂ) (p : Y ⟶ L)
    {W : QP k} (o : W ⟶ L) {I : Type} (y : I → (W ⟶ Y)) : Prop where
  comm (i : I) : y i ≫ p = o
  inj (w : W.space.pt r) :
    Function.Injective fun i => (y i).pt r w
  surj (w : W.space.pt r) (x : Y.space.pt r)
    (h : p.pt r x = o.pt r w) : ∃ i, (y i).pt r w = x
  etale : Etale o.hom.scheme.left
  tangent (w : W.space.pt r) (x : Y.space.pt r)
    (h : p.pt r x = o.pt r w) : Function.Bijective (p.hom.tangent x)
  detects {a : Betti (L.space.pt r) ℚ}
    (ha : (Betti (L.space.pt r) ℚ).Deg 1 a)
    (h : bPull (o.hom.continuous_app r) ℚ a = 0) : a = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
