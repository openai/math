module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Evaluation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Unit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import Mathlib.Algebra.Module.Injective

/-!
# Frames: products, existence after positive lifting

Use constant positive rank of nonzero Gaussian multiplications; constant
rank bundles are free over flat rings by the primitive-vector test. Once
points are divisible we lift compatibly by the PID injectivity criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space ED Sites

-- Same Baer argument as `Mathlib`'s `Module.Baer.of_divisible` (over ℤ).
lemma baer_pid {D M : Type} [CommRing D] [IsPrincipalIdealRing D]
    [AddCommGroup M] [Module D M]
    (h : ∀ a : D, a ≠ 0 → Function.Surjective (fun x : M => a • x)) :
    Module.Baer D M := by
  intro I g
  obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
  let v : Submodule.span D ({a} : Set D) := ⟨a, Submodule.subset_span rfl⟩
  have ex : ∃ x, a • x = g v := by
    by_cases ha : a = 0
    · have hv : v = 0 := Subtype.ext ha
      exact ⟨0, by rw [smul_zero, hv, map_zero]⟩
    exact h a ha (g v)
  obtain ⟨x, hx⟩ := ex
  refine ⟨.toSpanSingleton D M x, fun b hb => ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
  change _ = g (r • v)
  rw [map_smul, map_smul, LinearMap.toSpanSingleton_apply, hx]

variable [Curve]

/-- Fiber nonemptiness over a finite locally free extension of constant positive rank. -/
class FiberLift : Prop where
  lift {A} (x : E A) (z : GaussianInt) (hz : z ≠ 0) :
    ∃ (B : CommAlgCat.{0} K0) (f : A ⟶ B) (y : E B), z • y = E.map f x ∧
      letI := f.hom.toRingHom.toAlgebra
      ∃ n, 0 < n ∧ HasRank A B n

variable {k : Type} [Field k] [Algebra K0 k] {R : CommAlgCat.{0} k}

omit [Curve] in
lemma positive_overK0
    (hs : ∀ {S} (f : R ⟶ S), PositiveFree f.op → ∃ g, f ≫ g = 𝟙 _)
    {B} (f : restrictAlg (algebraMap K0 k) R ⟶ B) (hf : PositiveFree f.op) :
    ∃ g, f ≫ g = 𝟙 _ := by
  let := (f.hom.toRingHom.comp (algebraMap k R)).toAlgebra
  let φ : R ⟶ CommAlgCat.of k B := CommAlgCat.ofHom {
    __ := f.hom.toRingHom
    commutes' _ := rfl }
  obtain ⟨g, hg⟩ := hs φ hf
  have hg' (r : R) : g (f r) = r := ConcreteCategory.congr_hom hg r
  let u : B →+* restrictAlg (algebraMap K0 k) R := g.hom.toRingHom
  let ψ : B ⟶ restrictAlg (algebraMap K0 k) R := ConcreteCategory.ofHom {
    __ := u
    commutes' c := by rw [← f.hom.commutes]; exact hg' _ }
  exact ⟨ψ, ConcreteCategory.hom_ext _ _ hg'⟩

lemma div_pts [FiberLift] (hr : IsFlatRing R)
    (hs : ∀ {S} (f : R ⟶ S), PositiveFree f.op → ∃ g, f ≫ g = 𝟙 _)
    (z : GaussianInt) (hz : z ≠ 0) :
    Function.Surjective (fun x : Ek k R => z • x) := by
  intro x
  obtain ⟨B, f, y, hy, ⟨_ | n, hn, hm⟩⟩ := FiberLift.lift x z hz
  · omega
  let := f.hom.toRingHom.toAlgebra
  obtain ⟨g, hg⟩ := positive_overK0 hs f ⟨n, hm.basis_of_primitive hr⟩
  refine ⟨E.map g y, ?_⟩
  change z • E.map g y = _
  erw [← e_map_smul, hy, ← map_comp, hg, map_id]

lemma tower_surj (h : ∀ z : GaussianInt, z ≠ 0 →
    Function.Surjective (fun x : Ek k R => z • x)) (p : RPt R) :
    ∃ x : TE Unit (overK0 k R), RPt.of (R := R) ((TE.eval 1).app x) = p := by
  obtain ⟨d, hd, x, hx⟩ := RPt.den p
  obtain ⟨y, hy⟩ := h d (by exact_mod_cast hd.ne') x
  change (d : GaussianInt) • y = x at hy
  rw [Nat.cast_smul_eq_nsmul] at hy
  have ey : RPt.of y = p := by
    have ed : d • RPt.of y = d • p := by rw [← map_nsmul, hy, hx]
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at ed
    exact smul_right_injective _ (by positivity : (d : ℚ) ≠ 0) ed
  obtain ⟨v, hv⟩ := (baer_pid h).extension_property
    (Algebra.linearMap GaussianInt GaussRat) GaussRat.ofInt_injective
      (LinearMap.toSpanSingleton GaussianInt _ y)
  refine ⟨fun _ => v, ?_⟩
  have he : v 1 = y := by simpa using LinearMap.congr_fun hv 1
  erw [TE.eval_app]
  rw [Fintype.sum_unique]
  exact (congrArg (RPt.of (R := R)) he).trans ey

omit [Curve] in
lemma fresh_frame {A B : CommAlgCat.{0} K0} (f : A ⟶ B) {c : B}
    (hf : Trop.FreshParam f.hom.toRingHom c)
    {X : Space K0} (x : X A) (M : QC.Line X) : Nonempty (M.Frame (X.map f x)) := by
  have := (M.isLine x).finite
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := M.sheaf.obj x)
  obtain ⟨m, u, hu, h⟩ := (M.isLine x).exists_primitive_test (by decide) hv
  obtain ⟨d, hd⟩ := h f.hom.toRingHom (M.sheaf.mapL f rfl) (M.sheaf.isBC f rfl) c (hf m u hu)
  exact ⟨(QC.Line.IsFrame.of_pair d hd).frame⟩

variable [OriginData] [LineData] [Division] [Realize] [FramedLaw]

theorem productLaw : Framed.ProductLaw :=
  Framed.productLaw_of_fresh fresh_frame

theorem flatProductLaw : Framed.FlatProductLaw where
  exists_splits h x y := by
    exact Framed.exists_product_of_nonempty x y (Sum.elim x.point y.point)
      rfl rfl (fun _ => nonempty_frame h.isFlatRing)

variable [Division.Laws] [FiberLift] [Theta k] [Valid k] [Good k] [Pieces k] [Fit k]

theorem frameSurj : Points.FrameSurj k where
  exists_frame' {R} hr hs p := by
    obtain ⟨x, hx⟩ := tower_surj (div_pts hr hs) p
    obtain ⟨y, hy⟩ := FramedLaw.exists_framed k R x
      (fun _ => (nonempty_frame (x := x) hr).some)
    refine ⟨y, ?_⟩
    change value y 1 = p
    rw [value_apply, hy.point]
    exact hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
