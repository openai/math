module

public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Schwarz
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# A dimension bound for images in projective space

This is the algebraization engine. Quantitative jet bound; algebraic
independence of coordinates via function fields; apply analytically.
-/


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

section
open Metric Module Submodule Set Asymptotics Filter Topology

namespace BSD.Common.FullFaith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

section

variable {ι : Type} [Fintype ι]

private def jets (b : Basis ι ℂ E) (n : ℕ) : Submodule ℂ (E → ℂ) :=
  span ℂ (range fun (e : ι → Fin (n+1)) x => ∏ i, b.repr x i ^ (e i).val)

private lemma diag_mem (b : Basis ι ℂ E) {m n : ℕ} (hm : m ≤ n)
    (l : ContinuousMultilinearMap ℂ (fun _ : Fin m => E) ℂ) :
    (fun x => l fun _ => x) ∈ jets b n := by
  classical
  have eq : (fun x => l fun _ => x) = ∑ f : Fin m → ι,
      l (b ∘ f) • (fun x => ∏ j, b.repr x (f j)) := by
    funext x
    have eq := l.map_sum (fun (_ : Fin m) (i : ι) => b.repr x i • b i)
    rw [b.sum_repr] at eq
    rw [eq, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [l.map_smul_univ]
    exact mul_comm ..
  rw [eq]
  refine Submodule.sum_mem _ (fun f _ => Submodule.smul_mem _ _ (subset_span ?_))
  let e (i : ι) : Fin (n+1) :=
    ⟨(Finset.univ.filter fun j => f j = i).card,
      Nat.lt_succ_iff.mpr (le_trans (Finset.card_le_univ _) (by simpa))⟩
  refine ⟨e, funext (fun x => ?_)⟩
  rw [← Finset.prod_fiberwise _ f]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  dsimp [e]
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])

private lemma approx (b : Basis ι ℂ E) (n : ℕ) {f : E → ℂ} (h : AnalyticAt ℂ f 0) :
    ∃ q : jets b n, (fun x => f x - q.val x) =O[𝓝 0] (fun x => ‖x‖ ^ (n+1)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨⟨p.partialSum (n+1), ?_⟩, by simpa using hp.isBigO_sub_partialSum_pow (n+1)⟩
  rw [show p.partialSum (n+1) = ∑ m ∈ Finset.range (n+1), (fun x => p m fun _ => x)
    from funext (fun x => by rw [Finset.sum_apply]; rfl)]
  exact Submodule.sum_mem _ (fun m hm => diag_mem b (by simpa [Nat.lt_succ_iff] using hm) (p m))

end

variable [FiniteDimensional ℂ E]
variable {s a : Type} [Fintype s] [Fintype a]

private lemma schwarz (n : ℕ) (r : s → ℝ) (pos : ∀ i, 0 < r i)
    (g : s → E → ℂ) (an : ∀ i, DifferentiableOn ℂ (g i) (ball 0 (2*r i)))
    (van : ∀ i, g i =O[𝓝 0] (fun x => ‖x‖ ^ (n+1)))
    (overlap : ∀ i, ∀ x ∈ ball (0 : E) (2*r i), ∃ k, ∃ y ∈ closedBall (0 : E) (r k),
      ‖g i x‖ ≤ 2^n * ‖g k y‖)
    (j : s) (z : E) (hz : z ∈ closedBall (0 : E) (r j)) : g j z = 0 := by
  let S := ⋃ i, g i '' closedBall 0 (r i)
  have sub i : closedBall (0 : E) (r i) ⊆ ball 0 (2*r i) :=
    closedBall_subset_ball (by linarith [pos i])
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have compact : IsCompact S := isCompact_iUnion fun i =>
    (isCompact_closedBall ..).image_of_continuousOn ((an i).continuousOn.mono (sub i))
  have gj : g j z ∈ S := mem_iUnion.mpr ⟨j, z, hz, rfl⟩
  obtain ⟨u, hu, max⟩ := compact.exists_isMaxOn ⟨_, gj⟩ continuous_norm.continuousOn
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hu
  have zero : g i 0 = 0 := (van i).eq_zero_imp.self_of_nhds (by simp)
  let M := 2^n * ‖g i x‖
  have hn : (g i · - g i 0) =o[𝓝 0] (fun x => ‖x - 0‖ ^ n) := by
    simp_rw [zero,sub_zero]
    exact (van i).trans_isLittleO (isLittleO_norm_pow_norm_pow (lt_add_one n))
  have maps : MapsTo (g i) (ball 0 (2*r i)) (closedBall (g i 0) M) := by
    intro t ht
    obtain ⟨k, y, hy, h⟩ := overlap i t ht
    rw [zero,mem_closedBall,dist_zero_right]
    exact h.trans (mul_le_mul_of_nonneg_left (max <| mem_iUnion.mpr ⟨k,y,hy,rfl⟩)
      (by positivity))
  have B := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (an i) maps hn (sub i hx)
  rw [zero,dist_zero_right] at B
  have hdiv : dist x 0 / (2*r i) ≤ 1/2 :=
    (div_le_iff₀ (by linarith [pos i])).mpr (by linarith [mem_closedBall.mp hx])
  have : ‖g i x‖ ≤ ‖g i x‖ / 2 := calc
    _ ≤ _ := B
    _ ≤ M * (1/2)^(n+1) := by
      dsimp [M]
      have := pos i
      gcongr
    _ = _ := by rw [div_pow, one_pow, pow_succ]; dsimp [M]; field_simp
  have gj' : ‖g j z‖ ≤ ‖g i x‖ := max gj
  exact norm_le_zero_iff.mp (by linarith)

/-- Siegel's jet bound. We have sections on finitely many balls of radius `2*r`, with
`overlap`: every point has the same evaluations up to rescaling as some point of an
inner ball of radius `r`, by a scalar of norm at most `2^n`. Then linearly independent
sections are bounded in number by the size of n-jets on all balls. -/
lemma card_bound (n : ℕ) (r : s → ℝ) (pos : ∀ i, 0 < r i)
    (f : a → s → E → ℂ)
    (an : ∀ b i, AnalyticOnNhd ℂ (f b i) (ball 0 (2*r i)))
    (overlap : ∀ i, ∀ x ∈ ball (0 : E) (2*r i), ∃ k, ∃ y ∈ closedBall (0 : E) (r k),
      ∃ u : ℂ, ‖u‖ ≤ 2^n ∧ ∀ b, f b i x = u * f b k y)
    (ind : ∀ c : a → ℂ, (∀ i, ∀ x ∈ closedBall (0 : E) (r i), ∑ b, c b * f b i x = 0) →
      ∀ b, c b = 0) :
    Fintype.card a ≤ Fintype.card s * (n+1)^Module.finrank ℂ E := by
  let B := Module.finBasis ℂ E
  choose q hq using fun b i => approx B n (an b i 0 (mem_ball_self (by linarith [pos i])))
  suffices lin : LinearIndependent ℂ q by
    have : Module.Finite ℂ (jets B n) := .span_of_finite _ (finite_range _)
    refine lin.fintype_card_le_finrank.trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    refine Nat.mul_le_mul_left _ ((finrank_range_le_card _).trans ?_)
    simp
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g i x := ∑ b, c b * f b i x
  refine ind c (schwarz n r pos g ?_ ?_ ?_)
  · intro i
    exact DifferentiableOn.fun_sum (fun b _ => (an b i).differentiableOn.const_mul _)
  · intro i
    refine (IsBigO.sum (s := Finset.univ) (fun b _ => (hq b i).const_mul_left (c b))).congr_left ?_
    intro x
    have h : ∑ b, c b * (q b i).val x = 0 := by
      have := congrArg (fun z : s → jets B n => (z i).val x) hc
      simpa [Finset.sum_apply, Submodule.coe_sum] using this
    simp_rw [Finset.sum_apply, mul_sub]
    rw [Finset.sum_sub_distrib,h,sub_zero]
  · intro i x hx
    obtain ⟨k,y,hy,u,hu,h⟩ := overlap i x hx
    have eq : g i x = u * g k y := by
      unfold g
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by rw [h,mul_left_comm])
    refine ⟨k,y,hy,?_⟩
    rw [eq,norm_mul]
    gcongr

end BSD.Common.FullFaith
end

section
open AlgebraicGeometry CategoryTheory Function Set MvPolynomial

namespace BSD.Common.FullFaith

variable {ι K L : Type} [Field K] [Field L]

/-- Normalized coordinates are obtained by chart coordinate functions. -/
lemma normed_coord (i : ι) {f : K →+* L} (x : (PS K ι).pt f)
    (hx : PS.Point.InChart x i) (j : ι) :
    (PS.aff K i).coord ((PS.taut K i).z j) x = hx.normed j := by
  have h := (PS.aff_contains K i x).mpr hx
  rw [(PS.aff K i).coord_of_contains h]
  have eq : (PS.taut K i).map ((PS.aff K i).lift h) = (⟨x,hx⟩ : PS.ChartPt i L) :=
    Subtype.ext ((PS.aff K i).map_lift h)
  rw [← PS.ChartPt.z_map, eq]
  rfl

private lemma opens_nonvan (i : ι) (p : MvPolynomial ι K) :
    ∃ U : (PS K ι).scheme.left.Opens, ∀ {F : Type} [Field F] [Algebra K F]
      (x : (PS K ι).pts F), (PS K ι).support x ∈ U ↔
        ∃ hx : PS.Point.InChart x i, aeval hx.normed p ≠ 0 := by
  let c := PS.aff K i
  let w := eval₂Hom c.a (PS.taut K i).z p
  refine ⟨(c.away w).opens, ?_⟩
  intro F _ _ x
  rw [← (c.away w).contains_iff]
  by_cases hx : PS.Point.InChart x i
  · have h := (PS.aff_contains K i x).mpr hx
    have eq : c.lift h w = aeval hx.normed p := by
      unfold w
      rw [map_eval₂Hom, c.lift_a, aeval_eq_eval₂Hom]
      congr 2
      funext j
      exact (c.coord_of_contains h _).symm.trans (normed_coord i x hx j)
    rw [c.contains_away_iff w h, eq, isUnit_iff_ne_zero]
    exact ⟨fun a => ⟨hx,a⟩, fun ⟨_,a⟩ => a⟩
  · refine iff_of_false ?_ (by simp [hx])
    intro hy
    exact hx ((PS.aff_contains K i x).mp
      (Sch.AffChart.contains_mono (c.away_le w) hy))

private lemma enough_coords {Y : Sch K} [AlgebraicGeometry.IsIntegral Y.scheme.left]
    [LocallyOfFiniteType Y.scheme.hom] (u : Y ⟶ PS K ι) [Mono u]
    (z : ι → Y.ff) (hz : PS.Point.Coords (u.app _ Y.eta) z) :
    ∃ s : Fin Y.dim → ι, AlgebraicIndependent K (z ∘ s) := by
  let E := IntermediateField.adjoin K (range z)
  let Ω := AlgebraicClosure Y.ff
  have : Nonempty (Y.ff →+* Ω) := ⟨algebraMap _ _⟩
  have : IsPurelyInseparable E Y.ff := by
    refine IsPurelyInseparable.of_injective_comp_algebraMap E Y.ff Ω ?_
    intro f g eq
    have eq' (x) (hx : x ∈ E) : f x = g x :=
      DFunLike.congr_fun eq (⟨x,hx⟩ : E)
    have base : f.comp (algebraMap K Y.ff) = g.comp (algebraMap K Y.ff) :=
      DFunLike.ext _ _ (fun x => eq' _ (E.algebraMap_mem x))
    refine Y.eta_inj (hi := base) (hj := rfl) ((Sch.mono_iff_app u).mp inferInstance _ ?_)
    rw [u.naturality,u.naturality]
    exact (hz.map f).unique (by
      rw [show (fun i => f (z i)) = fun i => g (z i) from funext (fun i =>
        eq' _ (IntermediateField.subset_adjoin _ _ (mem_range_self i)))]
      exact hz.map g)
  have : Algebra.IsAlgebraic (Algebra.adjoin K (range z)) Y.ff :=
    ⟨fun x => IntermediateField.isAlgebraic_adjoin_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (R := E) x)⟩
  obtain ⟨t,sub,h⟩ := exists_isTranscendenceBasis_subset (R := K) (range z)
  obtain ⟨e⟩ : Nonempty (Fin Y.dim ≃ t) :=
    Cardinal.eq.mp (by rw [Cardinal.mk_fin,h.cardinalMk_eq_trdeg,Y.dim_eq_trdeg.2])
  choose s hs using fun i => sub (e i).prop
  exact ⟨s, (show Subtype.val ∘ e = z ∘ s from funext hs |>.symm) ▸ h.1.comp e e.injective⟩

private lemma polys [Algebra K L] (z : ι → L) (i : ι) (one : z i = 1)
    (d : ℕ) (s : Fin d → ι) (h : AlgebraicIndependent K (z ∘ s)) (m : ℕ) :
    ∃ p : (Fin d → Fin (m+1)) → MvPolynomial ι K, (∀ e, (p e).IsHomogeneous (d*m)) ∧
      LinearIndependent K (fun e => aeval z (p e)) := by
  refine ⟨fun e => ∏ j, (X (s j))^(e j).val * (X i)^(m-(e j).val), ?_, ?_⟩
  · intro e
    rw [show d*m = ∑ _ : Fin d, m from by simp]
    refine IsHomogeneous.prod _ _ (fun _ => m) (fun j _ => ?_)
    simpa [Nat.add_sub_of_le (Fin.is_le (e j))] using
      ((isHomogeneous_X K (s j)).pow (e j).val).mul ((isHomogeneous_X K i).pow (m-(e j).val))
  · let ex (e : Fin d → Fin (m+1)) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => e j)
    have li := ((basisMonomials (Fin d) K).linearIndependent.map'
      (aeval (z ∘ s)).toLinearMap (LinearMap.ker_eq_bot.mpr h)).comp ex (by
        intro a b eq
        exact funext fun j => Fin.ext (DFunLike.congr_fun eq j))
    refine Eq.mp (congrArg (fun v => LinearIndependent K v) ?_) li
    funext e
    simp [coe_basisMonomials, aeval_monomial, Finsupp.prod_fintype, one, ex]

/-- ≥(m+1)^d independent evaluations of homogeneous degree d*m, on any dense set. -/
lemma polys_dense {Y : Sch K} [AlgebraicGeometry.IsIntegral Y.scheme.left]
    [LocallyOfFiniteType Y.scheme.hom] (u : Y ⟶ PS K ι) [Mono u]
    {S : Set (Y.pts K)} (dense : Dense (Y.support '' S)) (m : ℕ) :
    ∃ p : (Fin Y.dim → Fin (m+1)) → MvPolynomial ι K, (∀ e, (p e).IsHomogeneous (Y.dim*m)) ∧
      ∀ c : (Fin Y.dim → Fin (m+1)) → K, (∀ x ∈ S, ∀ z : ι → K,
        PS.Point.Coords (u.app _ x) z → ∑ e, c e * aeval z (p e) = 0) → ∀ e, c e = 0 := by
  obtain ⟨i,h⟩ := PS.Point.exists_inChart (u.app _ Y.eta)
  let z := h.normed
  obtain ⟨s,hs⟩ := enough_coords u z h.coords
  obtain ⟨p,hp,li⟩ := polys z i h.self _ s hs m
  refine ⟨p,hp,fun c hc => Fintype.linearIndependent_iff.mp li c ?_⟩
  let P := ∑ e, c e • p e
  suffices aeval z P = 0 by simpa only [P,map_sum,map_smul] using this
  obtain ⟨U,hU⟩ := opens_nonvan i P
  by_contra ne
  have mem : Y.support Y.eta ∈ u.scheme.left ⁻¹' (U : Set _) := by
    rw [mem_preimage, ← Sch.support_app]
    exact (hU _).mpr ⟨h, ne⟩
  obtain ⟨_,mu,x,hx,rfl⟩ := dense.inter_open_nonempty _
    (U.isOpen.preimage u.scheme.left.continuous) ⟨_,mem⟩
  rw [mem_preimage, ← Sch.support_app] at mu
  obtain ⟨hx',ne'⟩ := (hU _).mp mu
  exact ne' (by simpa only [P,map_sum,map_smul,smul_eq_mul] using hc x hx _ hx'.coords)

end BSD.Common.FullFaith
end

open AlgebraicGeometry CategoryTheory Metric Set Filter Topology MvPolynomial

namespace BSD.Common.FullFaith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type}

/-- A ball where projective coordinates have analytic representatives,
bounded by 2 and normalized by the `i`th. -/
structure Patch (f : E → (PS ℂ ι).pts ℂ) (c : E) where
  i : ι
  r : ℝ
  pos : 0 < r
  z : E → ι → ℂ
  analytic : ∀ x ∈ ball 0 (2*r), ∀ j, AnalyticAt ℂ (fun t => z t j) x
  coords : ∀ x ∈ ball 0 (2*r), PS.Point.Coords (f (c+x)) (z x)
  one : ∀ x ∈ ball 0 (2*r), z x i = 1
  bound : ∀ x ∈ ball 0 (2*r), ∀ j, ‖z x j‖ < 2

lemma evaluate {n : ℕ} {p : MvPolynomial ι ℂ} (hp : p.IsHomogeneous n)
    {x : PS.Point ι ℂ} {v w : ι → ℂ} (hv : x.Coords v) (hw : x.Coords w)
    (i : ι) (hi : w i = 1) :
    aeval v p = v i ^ n * aeval w p := by
  have h (j) : v j = v i * w j := by simpa [hi] using hv.cross hw j i
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [aeval_monomial,aeval_monomial,Finsupp.prod,Finsupp.prod]
  rw [hp.degree_eq_sum_deg_support he, ← Finset.prod_pow_eq_pow_sum,
    mul_left_comm _ (algebraMap ℂ ℂ _), ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl (fun j _ => ?_))
  rw [h j,mul_pow]

lemma max_chart [Finite ι] (x : PS.Point ι ℂ) :
    ∃ i, ∃ h : x.InChart i, ∀ j, ‖h.normed j‖ < 2 := by
  obtain ⟨k,hk⟩ := x.exists_inChart
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => ‖hk.normed j‖)
  have pos : 0 < ‖hk.normed i‖ := lt_of_lt_of_le (by simp) (hi k)
  have h : x.InChart i := (hk.coords.inChart_iff i).mpr (norm_pos_iff.mp pos).isUnit
  refine ⟨i,h,fun j => ?_⟩
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [← norm_mul, hk.coords.cross h.coords i j, h.self, mul_one]
  linarith [hi j]

lemma patch [Finite ι] (f : E → (PS ℂ ι).pts ℂ)
    (an : ∀ t, (PS ℂ ι).AnalyticPtAt f t) (c : E) :
    Nonempty (Patch f c) := by
  let g x := f (c+x)
  have ag x : (PS ℂ ι).AnalyticPtAt g x :=
    (an _).comp (analyticAt_const.add analyticAt_id)
  obtain ⟨i,h,hh⟩ := max_chart (g 0)
  have h0 := (PS.aff_contains ℂ i (g 0)).mpr h
  let z x j := (PS.aff ℂ i).coord ((PS.taut ℂ i).z j) (g x)
  have bd : ∀ᶠ x in 𝓝 (0 : E), ∀ j, ‖z x j‖ < 2 := by
    refine eventually_all.mpr fun j => ?_
    have : ‖z 0 j‖ < 2 := by unfold z; rw [normed_coord i _ h]; exact hh j
    exact ((ag 0).coord _ h0 _).continuousAt.norm.eventually (gt_mem_nhds this)
  obtain ⟨r,rpos,hr⟩ := Metric.mem_nhds_iff.mp ((((PS.aff ℂ i).analyticPtAt_iff h0).mp (ag 0)).1.and bd)
  have hx x (hm : x ∈ ball (0:E) r) : PS.Point.InChart (g x) i :=
    (PS.aff_contains ℂ i (g x)).mp (hr hm).1
  have eq x hm : z x = (hx x hm).normed := funext (normed_coord i _ _)
  refine ⟨⟨i,r/2,half_pos rpos,z,?_,?_,?_,?_⟩⟩ <;> rw [show 2*(r/2)=r by ring]
  · exact fun x hm j => (ag x).coord _ (hr hm).1 _
  · intro x hm; rw [eq x hm]; exact (hx x hm).coords
  · intro x hm; rw [eq x hm]; exact (hx x hm).self
  · exact fun x hm => (hr hm).2

lemma growth (C d n : ℕ) (h : ∀ m : ℕ, (m+1)^d ≤ C*(d*m+1)^n) : d ≤ n := by
  by_contra! hd
  let m := C*d^n
  have : (m+1)^(n+1) < (m+1)^(n+1) := calc
    _ ≤ (m+1)^d := Nat.pow_le_pow_right (by omega) hd
    _ ≤ _ := h m
    _ ≤ C*(d*(m+1))^n := by
      rw [mul_add, mul_one]
      gcongr
      omega
    _ = m*(m+1)^n := by rw [mul_pow,← mul_assoc]
    _ < _ := by rw [pow_succ']; gcongr; omega
  omega

/-- If a Zariski-dense set in a projectively represented integral scheme
is parametrized analytically by a vector space with compact fundamental set,
its dimension is at most the parameter dimension. -/
public theorem dimension [FiniteDimensional ℂ E] [Finite ι]
    {Y : Sch ℂ} [AlgebraicGeometry.IsIntegral Y.scheme.left]
    [LocallyOfFiniteType Y.scheme.hom] (u : Y ⟶ PS ℂ ι) [Mono u]
    (f : E → Y.pts ℂ) (an : ∀ t, Y.AnalyticPtAt f t)
    (dense : Dense (Y.support '' range f))
    {K : Set E} (hc : IsCompact K) (sur : range f ⊆ f '' K) :
    Y.dim ≤ Module.finrank ℂ E := by
  classical
  let g t := u.app _ (f t)
  let b (c : E) := (patch g (fun t => (an t).app u) c).some
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun c => ball c (b c).r)
    (fun _ => isOpen_ball) (fun c _ => mem_iUnion.mpr ⟨c, mem_ball_self (b c).pos⟩)
  have cover : ∀ t, ∃ k : s, ∃ y ∈ closedBall 0 (b k).r, g (k.val + y) = g t := by
    intro t
    obtain ⟨x,hK,e⟩ := sur (mem_range_self t)
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp (hs hK)
    refine ⟨⟨k,hk⟩, x-k, ?_, ?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact (mem_ball_iff_norm.mp hx).le
    · dsimp [g]
      rw [add_sub_cancel,e]
  have sub k : closedBall (0:E) (b k).r ⊆ ball 0 (2*(b k).r) :=
    closedBall_subset_ball (by linarith [(b k).pos])
  apply growth (Fintype.card s)
  intro m
  obtain ⟨p,hp,ind⟩ := polys_dense u dense m
  rw [show (m+1)^Y.dim = Fintype.card (Fin Y.dim → Fin (m+1)) from by simp]
  refine card_bound _ (fun k : s => (b k).r) (fun k => (b k).pos)
    (fun e k x => aeval ((b k).z x) (p e)) ?_ ?_ ?_
  · intro e k x hx
    exact Sch.analyticAt_eval₂ ((b k).analytic x hx) _ _
  · intro i x hx
    obtain ⟨k,y,hy,eq⟩ := cover (i.val+x)
    refine ⟨k,y,hy, (b i).z x (b k).i ^ (Y.dim*m), ?_, ?_⟩
    · rw [norm_pow]
      gcongr
      exact ((b i).bound x hx _).le
    · intro e
      exact evaluate (hp e) ((b i).coords x hx)
        (by rw [← eq]; exact (b k).coords y (sub k hy)) _ ((b k).one y (sub k hy))
  · intro c hc'
    apply ind
    rintro _ ⟨t,rfl⟩ z hz
    obtain ⟨k,y,hy,eq⟩ := cover t
    change PS.Point.Coords (g t) z at hz
    rw [← eq] at hz
    rw [← mul_zero (z (b k).i ^ (Y.dim*m)), ← hc' k y hy, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [evaluate (hp e) hz ((b k).coords y (sub k hy)) _ ((b k).one y (sub k hy)), mul_left_comm]

end BSD.Common.FullFaith

end OAI.NumberTheory.BirchSwinnertonDyer
