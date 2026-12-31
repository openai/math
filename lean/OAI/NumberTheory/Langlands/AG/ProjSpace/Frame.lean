module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Point
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Homogeneous coordinates

Points framed for `O1` are classified by tuples generating the unit ideal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace ProjSpace

open QC

variable {k : Type} [CommRing k] {X : Space k} {ι : Type}
  {A B : CommAlgCat.{0} k} {x : ProjSpace X ι A}

/-- Tuple of homogeneous coordinates in a frame. -/
def coords (e : (O1 X ι).Frame x) (i : ι) : A :=
  e.coeff ((coord X i).eval x)

lemma coords_map {y : ProjSpace X ι B}
    (e : (O1 X ι).Frame x) (φ : A ⟶ B) (h : (ProjSpace X ι).map φ x = y) (i : ι) :
    coords (e.map φ h) i = φ (coords e i) := by
  rw [coords, ← (coord X i).naturality φ h, e.coeff_map]
  rfl

lemma coords_scale (e : (O1 X ι).Frame x) (a : Aˣ) (i : ι) :
    coords (e.scale a) i = ↑(a⁻¹) * coords e i :=
  e.coeff_scale a _

lemma span_coords (e : (O1 X ι).Frame x) : Ideal.span (Set.range (coords e)) = ⊤ := by
  have h := Submodule.map_span e.coeffL.toLinearMap (Set.range fun i => (coord X i).eval x)
  rw [span_coord, Submodule.map_top, ← Set.range_comp] at h
  exact h.symm.trans (LinearMap.range_eq_top.mpr e.coeffL.surjective)

lemma isUnit_coords [IsLocalRing A] (e : (O1 X ι).Frame x) : ∃ i, IsUnit (coords e i) := by
  by_contra! h
  apply (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  rw [eq_top_iff, ← span_coords e, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i

lemma point_ext_coords {y : ProjSpace X ι A} (hb : x.base = y.base)
    {e : (O1 X ι).Frame x} {e' : (O1 X ι).Frame y} (h : coords e = coords e') :
    x = y :=
  point_ext_frame hb e e' (congrFun h)

lemma coords_injective {e e' : (O1 X ι).Frame x} (h : coords e = coords e') :
    e = e' := by
  have hl : e.coeffL.toLinearMap = e'.coeffL.toLinearMap := by
    refine LinearMap.ext_on (span_coord x) ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  refine Line.Frame.ext _ _ (e.coeff_injective ?_)
  have he : e.coeff e'.vec = e'.coeff e'.vec := DFunLike.congr_fun hl _
  rw [he, e.coeff_vec, e'.coeff_vec]

lemma exists_coords (b : X A) (v : ι → A) (h : Ideal.span (Set.range v) = ⊤) :
    ∃ (x : ProjSpace X ι A) (e : (O1 X ι).Frame x), x.base = b ∧ coords e = v := by
  let s (i : ι) : (Line.one (Spec A)).sheaf.Sec :=
    ⟨fun φ => φ.hom (v i), by intros; subst_vars; rfl⟩
  have hs : ∀ ⦃B⦄ (p : Spec A B),
      Submodule.span B (Set.range fun i => (s i).eval p) = ⊤ := by
    intro B p
    have he := Ideal.map_span p.hom (Set.range v)
    rw [h, Ideal.map_top, ← Set.range_comp] at he
    exact he.symm
  let g := Space.ofPoint b
  let p : Spec A A := 𝟙 A
  refine ⟨(lift g (Line.one _) s hs).app p, ⟨appEquiv (liftIso _ _ _ _) p⟩,
    X.map_id b, funext fun i => ?_⟩
  exact congrArg (fun t => Sec.eval t p) (liftIso_hom_coord g (Line.one _) s hs i)

end ProjSpace

end OAI.NumberTheory.Langlands.AG
