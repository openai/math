module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Subst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension

/-!
# Existence of short Weierstrass equations

The curve of an elliptic curve has genus one by `EC.genus_eq_one`.

Use the degree-three embedding based at the point. With sections of powers of
its point line normalized by evaluation at the point in a fixed frame, we get a
Weierstrass equation by expanding one weighted-degree-six section in a basis.
Thus the embedding factors through the plane cubic; it is an isomorphism onto
the cubic since both curves have dimension one and the target is integral.

Pass to short form, verify smooth forces nonzero discriminant in this form,
and upgrade the isomorphism using translation and rigidity.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Cubic.ShortProof

variable {K : Type} [Field K] {C : Sch K} [C.IsCurve] {L : LineBundle C}

open LineBundle Sch

/-! ### Bases by distinct orders, normalized sections -/

private lemma span_at (g : C.genus = 1) (d : L.degree = 1)
    {n : ℕ} (hn : 0 < n) (p : C.pts K)
    (v : Fin n → (L^n).Section) (m : Fin n → ℕ)
    (hi : Function.Injective m) (h : ∀ i, (v i).order p = m i) :
    Submodule.span K (Set.range v) = ⊤ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine LinearIndependent.span_eq_top_of_card_eq_finrank ?_ ?_
  · let t : C.Param p := Classical.ofNonempty
    let e : ((L^n).fiber t.arc).Frame := Classical.ofNonempty
    simp only [fun i => (v i).order_param t e,PowerSeries.order_eq_nat] at h
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    by_contra hx
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image {k | a k ≠ 0} m ⟨i,by simpa⟩
    simp only [Finset.mem_filter, Finset.mem_univ,true_and] at hj hmin
    have hm := congrArg (fun s => (PowerSeries.coeff (m j)) ((L^n).taylor t.arc e s)) ha
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hm
    rw [Finset.sum_eq_single j] at hm
    · exact mul_ne_zero hj (h j).1 hm
    · intro k _ hkj
      by_cases hk : a k = 0
      · simp [hk]
      rw [(h k).2 _ ((hmin k hk).lt_of_ne (hi.ne hkj.symm)),mul_zero]
    · simp
  · rw [Fintype.card_fin]
    have dl : (L^n).degree = n := by rw [degree_pow,d,mul_one]
    have := (L^n).finrank_large (by omega)
    omega

private lemma nonvanishing (h : 2*(C.genus : ℤ) ≤ L.degree) (p : C.pts K) :
    ∃ s : L.Section, s.app p ≠ 0 := by
  let i := algebraMap K (AlgebraicClosure K)
  let q := C.bcPoint i p
  obtain ⟨s,hs⟩ := (L.bc i).exists_order_at q 0 (by simpa [degree_bc,genus_bc])
  rw [Nat.cast_zero,Section.order_eq_zero] at hs
  by_contra! hn
  refine hs ?_
  clear hs
  have hm : s ∈ Submodule.span (AlgebraicClosure K) (Set.range fun s : L.Section => s.bc i) := by
    rw [L.span_bc]
    trivial
  induction hm using Submodule.span_induction with
  | mem s h =>
    obtain ⟨s,rfl⟩ := h
    rw [← Section.one_le_order_iff,Section.order_bc,Section.one_le_order_iff]
    exact hn _
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Section.add_app,ha,hb,add_zero]
  | smul _ _ _ ha => rw [Section.smul_app,ha,smul_zero]

private lemma normalized (g : C.genus = 1) (d : L.degree = 1)
    (u : L.Total (algebraMap K K)) (n : ℕ) (hn : 2 ≤ n) :
    ∃ s : (L^n).Section, s.order u.point = 0 ∧ u.read s = 1 := by
  obtain ⟨s,h⟩ := nonvanishing (L := L^n) (by rw [degree_pow,d,mul_one]; omega) u.point
  have v : u.read s ≠ 0 := (u.pow n).frame.coord.map_ne_zero_iff.mpr h
  refine ⟨(u.read s)⁻¹ • s, ?_, ?_⟩
  · rw [Section.order_eq_zero,Section.smul_app]
    exact smul_ne_zero (inv_ne_zero v) h
  · simp [v]

/-! ### Embedding -/

private lemma order_product {a b c : ℕ} (s : (L^a).Section) (t : (L^b).Section)
    (h : a+b = c) (p : C.pts K) :
    (s.gmul' t h).order p = s.order p + t.order p := by
  subst c
  exact Section.order_gmul s t p

private def triple (s : L.Section) (x : (L^2).Section) (y : (L^3).Section) :
    Fin 3 → (L^3).Section :=
  ![x.gmul' (s.pow 1) rfl, y, s.pow 3]

-- Basis in weighted degree 6.
private def six (s : L.Section) (x : (L^2).Section) (y : (L^3).Section) :
    Fin 6 → (L^6).Section :=
  ![x.gmul' (x.gmul' x (d := 4) rfl) rfl,
    y.gmul' (x.gmul' (s.pow 1) (d := 3) rfl) rfl,
    (x.gmul' x (d := 4) rfl).gmul' (s.pow 2) rfl,
    y.gmul' (s.pow 3) rfl,
    x.gmul' (s.pow 4) rfl,
    s.pow 6]

private lemma span_six (g : C.genus = 1) (d : L.degree = 1)
    {p : C.pts K} {s : L.Section} {x : (L^2).Section} {y : (L^3).Section}
    (hs : s.order p = 1) (hx : x.order p = 0) (hy : y.order p = 0) :
    Submodule.span K (Set.range (six s x y)) = ⊤ := by
  refine span_at g d (by decide) p _ ![0,1,2,3,4,6] (by decide) ?_
  intro i; fin_cases i <;> simp [six,order_product,Section.order_pow,hs,hx,hy]

-- Evaluation of the weighted relation gives the Weierstrass coefficients.
private lemma equation (g : C.genus = 1) (d : L.degree = 1)
    {s : L.Section} {x : (L^2).Section} {y : (L^3).Section}
    (u : L.Total (algebraMap K K))
    (hs : s.order u.point = 1)
    (hx : x.order u.point = 0) (hy : y.order u.point = 0)
    (nx : u.read x = 1) (ny : u.read y = 1) :
    ∃ W : WeierstrassCurve K,
      ∀ {S : Type} [CommRing S] {f : K →+* S} (v : L.Total f),
        (W.map f).toProjective.Equation (fun i => v.read (triple s x y i)) := by
  have mem : y.gmul' y (d := 6) rfl ∈ Submodule.span K (Set.range (six s x y)) := by
    rw [span_six g d hs hx hy]; trivial
  obtain ⟨a,h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
  rw [Fin.sum_univ_six] at h
  have a0 : a 0 = 1 := by
    have ns : u.coord s = 0 := u.frame.coord.map_eq_zero_iff.mpr
      (Section.one_le_order_iff.mp hs.ge)
    simpa [six,ns,nx,ny] using congrArg u.read h
  refine ⟨⟨-a 1, a 2, -a 3, a 4, a 5⟩, ?_⟩
  intro S _ f v
  have e := congrArg v.read h
  simp [six,a0] at e
  rw [WeierstrassCurve.Projective.equation_iff]
  simp [triple,WeierstrassCurve.map]
  linear_combination -(v.coord s ^ 3)*e

private lemma separates (g : C.genus = 1) (d : L.degree = 1)
    {p : C.pts K} {s : L.Section} {x : (L^2).Section} {y : (L^3).Section}
    (hs : s.order p = 1) (hx : x.order p = 0) (hy : y.order p = 0) :
    Separates (triple s x y) := by
  have amp : (L^3).IsVeryAmpleClosed :=
    veryAmple_of_degree (by rw [g,degree_pow,d]; decide)
  apply amp.separates.of_span
  intro z
  rw [span_at g d (by decide) p _ ![1,0,3] (by decide) ?_]
  · trivial
  intro i; fin_cases i <;> simp [triple,order_product,Section.order_pow,hs,hx,hy]

open AlgebraicGeometry CategoryTheory
attribute [local instance] proper_curve integral_curve smooth_dim_curve

private lemma factors {s : Fin 3 → (L^3).Section} (h : Separates s)
    (W : WeierstrassCurve K)
    (hw : ∀ {S : Type} [CommRing S] {f : K →+* S} (v : L.Total f),
      (W.map f).toProjective.Equation (fun i => v.read (s i))) :
    ∃ j : C ⟶ space W, IsClosedImmersion j.scheme.left := by
  have gen : Generated s := h.generated
  obtain ⟨j,hj⟩ := lift_closed (embed W) (Generated.toPS gen) (by
    rintro _ ⟨p,rfl⟩
    obtain ⟨F,_,f,x,rfl⟩ := exists_support_field p
    let v : L.Total f := ⟨x,Classical.ofNonempty⟩
    have hc := Generated.coords_toPS gen (v.pow 3)
    let q : (space W).pt f := ⟨(Generated.toPS gen).app f x, by
      intro S _ g z hz
      obtain ⟨a,ha,rfl⟩ := (hc.map g).smul_eq hz
      exact (WeierstrassCurve.Projective.equation_smul _ ha).mpr ((hw v).map g)⟩
    refine ⟨(space W).support q, ?_⟩
    rw [← support_app, ← support_app]
    rfl)
  refine ⟨j, ?_⟩
  have : IsClosedImmersion (j.scheme.left ≫ (embed W).scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp, hj]
    exact h.closed
  exact IsClosedImmersion.of_comp _ (embed W).scheme.left

private lemma dim_of_space (W : WeierstrassCurve K) :
    (space W).dim = 1 := by
  have := space_integral W
  have := regOpen_integral W
  have := smooth_regOpen W
  have := SmoothOfRelativeDimension.smooth 1 (regOpen W).obj.scheme.hom
  rw [← (regOpen W).ι.dim_eq_iff_dom.mpr
    ⟨(regOpen W).ι.scheme.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩]
  exact (regOpen W).obj.dim_eq 1

private lemma onto_cubic {W : WeierstrassCurve K} (j : C ⟶ space W)
    [IsClosedImmersion j.scheme.left] : IsIso j := by
  have := space_integral W
  have : IsDominant j.scheme.left := j.dim_eq_iff_dom.mp
    ((C.dim_eq 1).trans (dim_of_space W).symm)
  exact (isIso_scheme_iff _).mp (isIso_of_isClosedImmersion_of_surjective _)

/-- A genus-one curve with point is isomorphic to a Weierstrass cubic. -/
private theorem exists_space (g : C.genus = 1) (p : C.pts K) :
    ∃ W : WeierstrassCurve K, Nonempty (C ≅ space W) := by
  let L := pointLine p
  have d : L.degree = 1 := pointLine_degree p
  let u : L.Total (algebraMap K K) := ⟨p,Classical.ofNonempty⟩
  obtain ⟨x,hx,nx⟩ := normalized g d u 2 le_rfl
  obtain ⟨y,hy,ny⟩ := normalized g d u 3 (by decide)
  have hs := pointSection_order p
  obtain ⟨W,hw⟩ := equation g d u hs hx hy nx ny
  obtain ⟨j,hj⟩ := factors (separates g d hs hx hy) W hw
  have := onto_cubic j
  exact ⟨W,⟨asIso j⟩⟩

end BSD.Common.Cubic.ShortProof

namespace BSD.Common.Cubic.ShortProof

open AlgebraicGeometry CategoryTheory Sch

/-! ### A smooth short cubic has nonzero discriminant -/

variable {K : Type} [Field K]

private lemma singular_coeff [CharZero K] (a b : K) (h : 4*a^3 + 27*b^2 = 0) :
    ∃ r : K, a = -3*r^2 ∧ b = 2*r^3 := by
  by_cases ha : a = 0
  · subst a
    have : b = 0 := by simpa [show (27 : K) ≠ 0 from by norm_num] using h
    exact ⟨0, by simp [this]⟩
  let r := -3*b / (2*a)
  have h1 : a = -3*r^2 := by
    dsimp [r]
    field_simp
    linear_combination h
  refine ⟨r, h1, ?_⟩
  have h2 : r*(2*a) = -3*b := div_mul_cancel₀ _ (by simp [ha])
  linear_combination h2/3 - (2*r/3)*h1

private lemma map_affine_iff (W : WeierstrassCurve K)
    {S T : Type} [CommRing S] [CommRing T]
    {f : K →+* S} {g : K →+* T}
    (i : S →+* T) (h : i.comp f = g)
    {x y : S} (e : (W.map f).toAffine.Equation x y)
    {x' y' : T} (e' : (W.map g).toAffine.Equation x' y') :
    (space W).map i h (Point.affine x y e) = Point.affine x' y' e' ↔
      i x = x' ∧ i y = y' := by
  change (Point.affine x y e).map i (map_triangle W h) = _ ↔ _
  rw [Point.map_affine,Point.affine_eq_affine]

-- If disc = 0 then both coordinate tangent vectors lift at (r,0),
-- contradicting dimension of the tangent space there.
private lemma short_smooth [CharZero K] (W : WeierstrassCurve K) [W.IsShortNF]
    [SmoothOfRelativeDimension 1 (space W).scheme.hom] :
    W.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero,W.Δ_of_isShortNF]
  intro hd
  obtain ⟨r,ha,hb⟩ := singular_coeff W.a₄ W.a₆
    ((mul_eq_zero.mp hd).resolve_left (by norm_num))
  have eq {S : Type} [CommRing S] (f : K →+* S) (a b : S)
      (xa : a*a = 0) (yb : b*b = 0) :
      (W.map f).toAffine.Equation (f r + a) b := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [WeierstrassCurve.toAffine,WeierstrassCurve.map,map_ofNat, ha,hb]
    linear_combination yb - (3 * f r + a)*xa
  let p : (space W).pt (.id K) := Point.affine r 0
    (by simpa using eq (.id K) 0 0 (by simp) (by simp))
  let ε : TrivSqZeroExt K K := ⟨0,1⟩
  have sq : ε*ε = 0 := SplitSq.sq_proj rfl rfl
  let f := (SplitSq.incl K K).comp (.id K)
  let t : (space W).Tangent p :=
    ⟨Point.affine _ _ (eq f ε 0 sq (by simp)), by
      apply (map_affine_iff ..).mpr
      exact ⟨add_zero _,rfl⟩⟩
  let v : (space W).Tangent p :=
    ⟨Point.affine _ _ (eq f 0 ε (by simp) sq), by
      apply (map_affine_iff ..).mpr
      exact ⟨add_zero _,rfl⟩⟩
  have ht : t ≠ 0 := by
    intro hz
    have := congrArg Split.val hz.symm
    rw [Split.zero_val] at this
    dsimp only [p,t,Split.val] at this
    have x := ((map_affine_iff ..).mp this).1
    change f r = f r + ε at x
    have := congrArg TrivSqZeroExt.snd (add_eq_left.mp x.symm)
    exact one_ne_zero this
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one ((space W).finrank_tangent 1 p) ht v
  have q := congrArg Split.val hc
  rw [Split.smul_eq_post,Split.post,Split.map_val] at q
  dsimp only [t,v,Split.val] at q
  have y := ((map_affine_iff ..).mp q).2
  rw [map_zero] at y
  exact one_ne_zero (congrArg TrivSqZeroExt.snd y.symm)

/-! ### As group varieties -/

private lemma group_iso {G H : GS K} [G.IsAV] [H.Separated]
    (e : G.space ≅ H.space) : Nonempty (G ≅ H) := by
  let x : H.pts K := GS.spaceApp e.hom (.id K) 0
  let t := e ≪≫ H.translateIso (-x)
  have h : GS.spaceApp t.hom (.id K) 0 = 0 := by
    change x + H.extend K K (-x) = 0
    simp
  let u := GS.homOfZero t.hom h
  have : IsIso u := (GS.isIso_scheme_iff u).mp
    ((isIso_scheme_iff t.hom).mpr inferInstance)
  exact ⟨asIso u⟩

end BSD.Common.Cubic.ShortProof

namespace BSD.Common.EC
open AlgebraicGeometry CategoryTheory

/-- Every elliptic curve in characteristic zero has a short Weierstrass model. -/
public theorem exists_short {K : Type} [Field K] [CharZero K] (E : EC K) :
    ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsShortNF),
      Nonempty (E.toGS ≅ Cubic.grp W) := by
  obtain ⟨W,⟨e⟩⟩ := Cubic.ShortProof.exists_space E.genus_eq_one (0 : E.pts K)
  obtain ⟨c,h⟩ := W.exists_variableChange_isShortNF
  let t : E.space ≅ Cubic.space (c • W) := e ≪≫ (Cubic.Change.spaceIso c rfl).symm
  have := E.space.smooth_dim_curve
  have : IsIso t.inv.scheme.left := (Sch.isIso_scheme_iff t.inv).mpr inferInstance
  have := Sch.smooth_dim_etale (n := 1) t.inv
  have ell := Cubic.ShortProof.short_smooth (c • W)
  exact ⟨_,ell,h,Cubic.ShortProof.group_iso t⟩

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
