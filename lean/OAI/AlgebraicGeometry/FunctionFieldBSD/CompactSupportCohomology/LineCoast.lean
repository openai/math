module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Chart
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Coast
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Carve
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension

/-!
# The Laurent line geometry
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Polynomial
open scoped LaurentPolynomial

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open ProjectiveLine Shore Line

variable (k : Type) [Field k]


private lemma landing (v : Bool) :
    inc k ≫ dep k ≫ ofPoly k (idx v) = center (Sp k) (idx v) := by
  let f : k[X] →+* k :=
    PowerSeries.constantCoeff.comp Polynomial.coeToPowerSeries.ringHom
  have t : f.comp C = RingHom.id k := RingHom.ext fun x => by
    change PowerSeries.constantCoeff (C x : k[X]) = x
    simp
  have x : f X = 0 := by
    change PowerSeries.constantCoeff (X : k[X]) = (0 : k)
    simp
  rw [inc, dep, ← Category.assoc, ← Sp.map_comp, map_comp_ofPoly, t, x,
    map_zero, Sp.map_id]
  rfl

private lemma inject :
    Function.Injective fun v => center (Sp k) (idx v) default := by
  intro v w h
  by_contra n
  have hidx : idx v ≠ idx w := by cases v <;> cases w <;> simp_all [idx]
  exact ((range_center _ hidx).le ⟨default,h⟩) ((lands_center _ _).mem _)

private lemma compl :
    (Set.range (Gm.j k))ᶜ = Set.range fun v => center (Sp k) (idx v) default := by
  rw [Gm.range_j, Set.compl_inter, ← range_center _ one_ne_zero,
    ← range_center _ zero_ne_one, Set.range_unique, Set.range_unique]
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Bool.exists_bool]
  exact or_comm.trans (or_congr eq_comm eq_comm)


/-- Full coast: G_m with both boundary disks in P¹. -/
def line : Coast k (Sp (LaurentPolynomial k)) where
  P := ProjectiveLine (Sp k)
  π := π (Sp k)
  j := Gm.j k
  disk v := dep k ≫ ofPoly k (idx v)
  tip v := Sp.map (La.ι v)
  sq v := by
    rw [← chart_j k v, ← Category.assoc, ← Sp.map_comp, iota_toLaur,
      Sp.map_comp, Category.assoc]
  secn v := by rw [landing, center_π]
  ends := by simpa only [landing] using inject k
  cmp := by simpa only [landing] using compl k
  chart v := ⟨_,𝟙 _,ofPoly _ (idx v),inferInstance,Category.comp_id _⟩
  conn := by
    have : GeometricallyIrreducible (π (Sp k)) := by
      unfold ProjectiveLine.π
      infer_instance
    have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (π (Sp k))
    infer_instance
  dim := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, rdim_π⟩
  affU := by infer_instance

lemma line_projective : IsProjective (line k).π :=
  inferInstanceAs (IsProjective (π (Sp k)))

lemma line_base : (line k).base = Sp.map LaurentPolynomial.C :=
  Gm.j_π k

variable {k} (σ : k →+* k)

def sweep : (line k).Motion σ where
  main := Sp.map (La.Gmap σ)
  total := ProjectiveLine.map (Sp.map σ)
  sq := (Line.map_pullback σ).w.symm
  semi := ProjectiveLine.map_π _
  disk v := by
    dsimp only [line]
    rw [Category.assoc, ofPoly_map, ← Category.assoc, ← Category.assoc (rot σ),
      dep, rot, ← Sp.map_comp, ← Sp.map_comp]
    congr 2
    ext
    all_goals simp


/-- Choose a cutting open upstairs in P¹, induced from P¹ over ℤ. -/
lemma line_cut : ∃ (K : (line k).Cut) (s : K.U' ⟶ K.U'),
    s ≫ K.u = K.u ≫ (sweep σ).main := by
  let f : (line k).P ⟶ ProjectiveLine (Sp ℤ) :=
    ProjectiveLine.map (Sp.map (Int.castRingHom k))
  have : IsAffineHom f := MorphismProperty.of_isPullback
    (ProjectiveLine.isPullback_map (Sp.map (Int.castRingHom k))).flip inferInstance
  have := IsProjective.isQuasiProjective (π (Sp ℤ))
  obtain ⟨W,hW,h,-⟩ := IsQuasiProjective.exists_affine_finite (π (Sp ℤ)) (U := ⊤)
    (Set.finite_range (fun v => f ((line k).edge v default))) (fun _ _ => trivial)
  have eq : (sweep σ).total ≫ f = f := by
    change ProjectiveLine.map _ ≫ ProjectiveLine.map _ = _
    rw [← ProjectiveLine.map_comp, ← Sp.map_comp,
      Subsingleton.elim (σ.comp (Int.castRingHom k)) (Int.castRingHom k)]
  exact (sweep σ).cut (f ⁻¹ᵁ W) (hW.preimage _) (fun v => h (Set.mem_range_self v))
    (by rw [← Scheme.Hom.comp_preimage, eq])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
