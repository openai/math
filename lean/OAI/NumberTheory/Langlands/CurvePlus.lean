module

public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.HasRank
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.PushAffine

/-!
# Two supplements to CurveLaw

Finite locally free divisibility, and linear independence of the basic pencil.
For divisibility we use constancy of rational fiber rank of pushforward.
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space
namespace QC

variable {k : Type} [Field k] {X : Space k} {M : QC X}
variable {A : CommAlgCat.{0} k} {n : ℕ}

lemma rank_chart [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced A]
    {N : QC (Spec A)} (h : ∀ y : A ⟶ .of k k, Module.finrank k (N.obj y) = n)
    (p : free (Spec A) (Fin n) ⟶ N) (hp : Surjective p) :
    N.HasRank n := by
  have hp' (y : A ⟶ .of k k) : Function.Injective (p.app y) := by
    have hs := hp y
    have hr := free_fin_hasRank (Spec A) n y
    have := hr.finite
    have := Module.Finite.of_surjective (p.appL y) hs
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k) (f := p.appL y)
      (hr.finrank.trans (h y).symm)).mpr hs
  have hi : Function.Injective (p.app (𝟙 A)) := by
    intro v w e
    change Fin n →₀ A at v w
    apply Finsupp.ext
    intro i
    apply eq_of_rat
    intro y
    have h' : (free (Spec A) (Fin n)).specMap y v = (free (Spec A) (Fin n)).specMap y w :=
      hp' y (by rw [p.app_specMap, p.app_specMap, e])
    exact DFunLike.congr_fun h' i
  have hr := (free_fin_hasRank (Spec A) n (𝟙 A)).equiv
    (LinearEquiv.ofBijective (p.appL (𝟙 A)) ⟨hi, hp _⟩)
  exact fun _ x => hr.baseChange (N.specMap_isBC x)

lemma rank_map {N : QC (Spec A)} (h : N.IsFinite) (y : A ⟶ .of k k)
    (hr : Module.finrank k (N.obj y) = n) :
    ∃ p : free (Spec A) (Fin n) ⟶ N, ratPt (X := Spec A) y ∈ surjLocus p := by
  have := h y
  let b := Module.finBasisOfFinrankEq k (N.obj y) hr
  have he (v : N.obj y) : ∃ s : N.Sec, s.eval y = v := by
    induction v using (N.specMap_isBC y).inductionOn with
    | mem m => exact ⟨specSec m, rfl⟩
    | add u v ih ik =>
      obtain ⟨s, rfl⟩ := ih
      obtain ⟨t, rfl⟩ := ik
      exact ⟨s+t, rfl⟩
    | smul a u ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨(a : k) • s, rfl⟩
  choose s hs using fun i => he (b i)
  refine ⟨freeLift s, (surjLocus_field _ _).mpr ?_⟩
  apply (LinearMap.range_eq_top (f := (freeLift s).appL y)).mp
  erw [freeLift_range, funext hs]
  exact b.span_eq

lemma hasRank_of_const [IsAlgClosed k] (r : Reduced X) (t : LocallyFiniteType (toPt X))
    (fin : M.IsFinite) (h : ∀ y : X (.of k k), Module.finrank k (M.obj y) = n) :
    M.HasRank n := by
  have := t.representable.scheme
  have ex (x : X.Pt) :
      ∃ (B : CommAlgCat.{0} k) (f : Spec B ⟶ X), OpenImm f ∧
        x ∈ Set.range (ptMap f) ∧ ((pull f).obj M).HasRank n := by
    obtain ⟨y, hy⟩ := t.exists_ratPt isClosed_closure.isLocallyClosed
      (Set.singleton_nonempty x).closure
    obtain ⟨A, z, hz, hz'⟩ := IsScheme.exists_chart (ratPt y)
    obtain ⟨φ, rfl⟩ := hz.factor_rat _ hz'
    obtain ⟨p, hp⟩ := rank_map (fin.pull (ofPoint z)) φ (h _)
    obtain ⟨B, w, hw, hw', hs⟩ := IsScheme.exists_chart_subset
      ((fin.pull (ofPoint z)).isOpen_surjLocus p) hp
    let f := ofPoint w ≫ ofPoint z
    have hf : OpenImm f := hw.comp hz
    refine ⟨B, f, hf, ?_, ?_⟩
    · apply (specializes_iff_mem_closure.mpr hy).mem_open hf.isOpen
      rw [← range_ptMap_ofPoint] at hw'
      obtain ⟨u, hu⟩ := hw'
      exact ⟨u, by erw [ptMap_comp, hu, ptMap_ratPt]; rfl⟩
    · have chart := hf.isChart_iff.mpr (isChart_id B)
      have := t.ft_chart_rat chart
      have := chart.isReduced r
      apply rank_chart (fun y => h _) ((pull (ofPoint w)).map p)
      apply ((fin.pull (ofPoint z)).surjective_pull_iff p _).mpr
      rw [← range_ptMap_ofPoint] at hs
      exact fun v => hs (Set.mem_range_self _)
  choose B f hf hs hr using ex
  exact (ZarJoint.of_open hf (fun x => ⟨x, hs x⟩)).fpqc.hasRank hr

end QC

open QC
variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}
variable {A B : CommAlgCat.{0} k}

lemma fiber_push [HasPush f] (hf : Affine f) {y : Y A}
    {i : Spec B ⟶ X} {φ : A ⟶ B}
    (sq : IsPullback i (Spec.map φ) f (ofPoint y)) :
    letI := φ.hom.toRingHom.toAlgebra
    Nonempty ((((push f).obj (unit X)).obj y) ≃ₗ[A] B) := by
  let := φ.hom.toRingHom.toAlgebra
  let M := (push f).obj (unit X)
  let u : M.obj y →ₛₗ[algebraMap A B] B :=
    ((pushCounit f (unit X)).appL (i.app (𝟙 B))).comp (M.mapL φ (sq.w_app (𝟙 B)).symm)
  have h := (pushCounit_isPush f (unit X)).at_affine hf y
  exact ⟨LinearEquiv.ofBijective (ofSL u) ((isPushAt_iff_spec sq).mp h)⟩

lemma finite_push [HasPush f] (hf : FiniteMap f) :
    ((push f).obj (unit X)).IsFinite := by
  intro A y
  obtain ⟨B, φ, i, sq⟩ := hf.affine.exists_sq (ofPoint y)
  let := φ.hom.toRingHom.toAlgebra
  have : Module.Finite A B := (finiteMap_spec _).mp (hf.base sq)
  obtain ⟨e⟩ := fiber_push hf.affine sq
  exact Module.Finite.equiv e.symm

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.ED

open AG Space QC

namespace CurveLaw

variable [Curve] [OriginData] [CurveLaw]

section
omit [OriginData] [CurveLaw]

@[simps] noncomputable def translate (x : E (baseAlg K0)) : E ⟶ E where
  app y := y + E.map (fromBase _) x
  naturality _ _ := by simp [← Space.map_comp]

instance (x : E (baseAlg K0)) : IsIso (translate x) :=
  ⟨translate (-x), Space.hom_ext fun _ _ => by simp,
    Space.hom_ext fun _ _ => by simp⟩

lemma translate_pull (x : E (baseAlg K0)) (z : GaussianInt) :
    IsPullback (translate x) (eMul z) (eMul z) (translate (z • x)) :=
  .of_horiz_isIso ⟨Space.hom_ext fun _ _ => by simp [smul_add]⟩

end

lemma push_rank (z : GaussianInt) (hz : z ≠ 0) [HasPush (eMul z)] :
    ∃ n, ((push (eMul z)).obj (unit E)).HasRank n := by
  have hf := finite_mul z hz
  let M := (push (eMul z)).obj (unit E)
  refine ⟨Module.finrank K0 (M.obj (0 : E (baseAlg K0))),
    hasRank_of_const reduced proper.finiteType.locallyFiniteType (finite_push hf) ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := surj_mul z hz y
  have sq := translate_pull x z
  have := hf.affine.isIso_pullPushMap sq (unit E)
  have he : (pull (translate (z • x))).obj M ≅ M :=
    @asIso _ _ _ _ _ this
  change Module.finrank K0 (M.obj (z • x)) = _
  rw [← show (translate (z • x)).app 0 = z • x by simp]
  exact (appEquiv he (0 : E (baseAlg K0))).finrank_eq

/-- Nonzero Gaussian multiplication is finite locally free of positive constant rank. -/
public lemma mul_locally_free (z : GaussianInt) (hz : z ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ (A : CommAlgCat.{0} K0) (y : E A),
      ∃ (B : CommAlgCat.{0} K0) (φ : A ⟶ B) (i : Spec B ⟶ E),
        IsPullback i (Spec.map φ) (eMul z) (ofPoint y) ∧
        letI := φ.hom.toRingHom.toAlgebra
        HasRank A B n := by
  have hf := (finite_mul z hz).affine
  have := hf.hasPush
  obtain ⟨n, hn⟩ := push_rank z hz
  refine ⟨n, Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    obtain ⟨g, hg⟩ := (pushCounit_isPush (eMul z) (unit E) (unit E)).2 (𝟙 _)
    let x : E (baseAlg K0) := 0
    have := (hn ((eMul z).app x)).subsingleton
    have : (pushCounit _ _).app x (g.app _ 1) = 1 :=
      congrArg (fun f => f.app x (1 : K0)) hg
    rw [Subsingleton.elim (g.app _ 1) 0] at this
    have hzero := (pushCounit (eMul z) (unit E)).app_zero x
    exact zero_ne_one (α := K0) (hzero.symm.trans this)
  · intro A y
    obtain ⟨B, φ, i, sq⟩ := hf.exists_sq (ofPoint y)
    let := φ.hom.toRingHom.toAlgebra
    obtain ⟨e⟩ := fiber_push hf sq
    exact ⟨B, φ, i, sq, (hn y).equiv e⟩
public lemma infinite_pts : Infinite (E (baseAlg K0)) := by
  refine ⟨fun _ => ?_⟩
  have z : (2 : GaussianInt) ≠ 0 := by norm_num
  obtain ⟨x, hx, h⟩ := torsion_mul 2 z (mt Zsqrtd.norm_eq_one_iff.mpr (by decide))
  exact hx ((Finite.injective_iff_surjective.mpr (surj_mul 2 z))
    (h.trans (smul_zero _).symm))

lemma s_zero (x : E (baseAlg K0)) : (Sec.ofHom thetaS).eval x = 0 ↔ x = 0 := by
  obtain ⟨e⟩ := Line.Frame.nonempty theta x
  rw [sq, Sec.eval_tensor, ← (e.mul e).coeff_injective.eq_iff]
  rw [(e.mul e).coeff_zero, e.coeff_mul, mul_self_eq_zero, ← e.coeff_zero, e.coeff_injective.eq_iff]
  exact theta_zero _ x

public lemma pencil_independent :
    LinearIndependent K0 ![Sec.ofHom thetaT, Sec.ofHom thetaS] := by
  rw [linearIndependent_fin2]
  constructor
  · have := infinite_pts
    obtain ⟨x, hx⟩ := exists_ne (0 : E (baseAlg K0))
    exact fun h => hx ((s_zero x).mp (congrArg (·.eval x) h))
  · let x : E (baseAlg K0) := 0
    intro a h
    change a • Sec.ofHom thetaS = Sec.ofHom thetaT at h
    let e := thetaFrame.mul thetaFrame
    have hc : IsCoprime (e.coeff ((Sec.ofHom thetaS).eval x))
        (e.coeff ((Sec.ofHom thetaT).eval x)) := basefree _ _ _
    rw [← h, Sec.eval_smul, (s_zero x).mpr rfl, smul_zero, e.coeff_zero] at hc
    simp at hc

end CurveLaw
end OAI.NumberTheory.Langlands.ED
