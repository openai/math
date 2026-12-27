module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Cartier.Jumps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SectionExtend

/-!
# Degree and Riemann–Roch over AC

Pull back the hyperplane line from P¹ via a finite map to obtain a cofinal
divisor, since the affine opens of the two coordinate sections cover. Thus
the results of `Jumps` apply. We obtain principal divisor degree zero,
Riemann–Roch inequalities and sharp range, and the identification of
`rationalDegree` with the degree of any representative divisor. Pullback
on divisors respects degree up to scaling: the pulled degree is nonnegative
on divisors of high degree (by global generation), which forces it to be
proportional to the original degree.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


namespace Sch.Cartier

open LineBundle

attribute [local instance] proper_curve integral_curve smooth_dim_curve

variable {K : Type} [Field K] [IsAlgClosed K]
variable {X : Sch K} [X.IsCurve]

private theorem exists_affine_section :
    ∃ L : LineBundle X, ∀ x : X.pts K, ∃ s : L.Section,
      s.basicOpen.obj.Aff ∧ s.app x ≠ 0 := by
  obtain ⟨f,hf⟩ := exists_finite_line (X := X)
  refine ⟨(PS.hyperplane K Bool).pull f, fun x => ?_⟩
  obtain ⟨i,h⟩ := PS.Point.exists_inChart (f.onPts K x)
  refine ⟨(PS.coord K i).pull f, ?_, ((PS.coord K i).spansAt_field _).mp h⟩
  rw [aff_iff_model (model _)]
  change IsAffine ((scheme _).left)
  rw [← OpenSub.isAffineOpen_opens,Section.basicOpen_pull,OpenSub.opens_pull,openPS]
  exact (PS.aff K i).isAffineOpen.preimage _

theorem exists_cofinal : ∃ H : X.Cartier, H.Cofinal := by
  obtain ⟨L,h⟩ := exists_affine_section (X := X)
  have := infinite_points_smooth (X := X)
  let x₀ : X.pts K := Classical.ofNonempty
  obtain ⟨s₀,-,a⟩ := h x₀
  have hs : s₀ ≠ 0 := fun e => a (by rw [e]; rfl)
  refine ⟨L.div (s₀.rframe hs), Section.cDiv_nonneg hs, ?_⟩
  intro D x
  obtain ⟨M,t,rfl⟩ := D.exists_div
  obtain ⟨s,b,e⟩ := h x
  obtain ⟨V,k,g⟩ := M.eventual_support s (p := X.support x)
    ((OpenSub.contains_local ..).mp ((s.mem_basicOpen_field x).mpr e))
  filter_upwards [g] with n hn
  obtain ⟨u,hu⟩ := hn
  rw [← LineBundle.div_pow, ← LineBundle.div_mul,jump_div]
  exact ⟨u,(u.mem_basicOpen_field x).mp ((OpenSub.contains_local ..).mpr (hu k))⟩

theorem deg_principal (f : X.ffˣ) : (principal f).deg = 0 :=
  exists_cofinal.choose_spec.deg_principal _

theorem maximum_exists : ∃ D : X.Cartier, ∀ E : X.Cartier, E.deficiency ≤ D.deficiency :=
  exists_cofinal.choose_spec.exists_maximum

def g (X : Sch K) [X.IsCurve] : ℕ := maximum_exists (X := X) |>.choose.deficiency.toNat

theorem g_spec : ∃ D : X.Cartier, D.deficiency = g X ∧
    ∀ E : X.Cartier, E.deficiency ≤ (g X : ℤ) := by
  let D := (maximum_exists (X := X)).choose
  have e : (g X : ℤ) = D.deficiency := Int.toNat_of_nonneg (by
    simpa only [deficiency_zero] using (maximum_exists (X := X)).choose_spec 0)
  rw [e]
  exact ⟨D,rfl,maximum_exists.choose_spec⟩

theorem deficiency_le_g (D : X.Cartier) : D.deficiency ≤ (g X : ℤ) :=
  g_spec.choose_spec.2 D

theorem rr_lower (D : X.Cartier) : D.deg + 1 - g X ≤ D.ell := by
  have := D.deficiency_le_g
  rw [deficiency] at this
  omega

theorem rr_large {D : X.Cartier} (h : 2*(g X : ℤ) - 2 < D.deg) :
    D.ell = D.deg + 1 - g X := by
  obtain ⟨A,a,b⟩ := g_spec (X := X)
  have := maximal_of_large deg_principal b h A
  rw [a,deficiency] at this
  have := D.rr_lower
  omega

end Sch.Cartier

namespace LineBundle

open Sch Cartier

attribute [local instance] proper_curve integral_curve smooth_dim_curve

variable {K : Type} [Field K] [IsAlgClosed K]
variable {X : Sch K} [X.IsCurve] {L M : LineBundle X}

theorem finite_sections_ac (L : LineBundle X) : FiniteDimensional K L.Section := by
  let s : L.RFrame := Classical.ofNonempty
  have := (L.div s).finite_ac
  exact Module.Finite.equiv (sectionsEquiv s).symm

namespace Section

variable {s : L.Section}

omit [IsAlgClosed K] in
theorem order_zeros_curve (hs : s ≠ 0) (x : X.pts K) :
    s.order x = ↑(s.zeros x) := by
  have h : ∃ D : X.pts K →₀ ℕ, ∀ y, s.order y = ↑(D y) := by
    refine ⟨(toWeil (s.cDiv hs)).mapRange Int.toNat rfl, fun y => ?_⟩
    rw [Finsupp.mapRange_apply,toWeil_apply,coeff_cDiv,Int.toNat_natCast,
      _root_.ENat.natCast_toNat (order_ne_top_integral hs y)]
  rw [zeros,_root_.dite_eq_left h]
  exact h.choose_spec _

omit [IsAlgClosed K] in
theorem cDiv_coeff_zeros (hs : s ≠ 0) (x) :
    (s.cDiv hs).coeff x = s.zeros x := by
  rw [coeff_cDiv, order_zeros_curve hs,_root_.ENat.toNat_natCast]

theorem cDiv_deg_zeroCount (hs : s ≠ 0) :
    (s.cDiv hs).deg = s.zeroCount := by
  have : (toWeil (s.cDiv hs)).support = s.zeros.support := by
    ext
    simp [cDiv_coeff_zeros]
  simp [deg,zeroCount,Finsupp.sum,cDiv_coeff_zeros,this]

end Section

theorem exists_zeros_ac (d : X.pts K →₀ ℕ) :
    ∃ (L : LineBundle X) (s : L.Section), s ≠ 0 ∧ s.zeros = d := by
  obtain ⟨D,e⟩ := toWeil_surjective (d.mapRange ((↑) : ℕ → ℤ) rfl)
  have b (x) : D.coeff x = d x := DFunLike.congr_fun e x
  have h : 0 ≤ D := nonneg_coeff.mpr (fun x => by rw [b];positivity)
  refine ⟨_, D.canonical h,D.canonical_ne_zero h, ?_⟩
  ext x
  apply Int.ofNat_inj.mp
  rw [← Section.cDiv_coeff_zeros (D.canonical_ne_zero h),
    Section.cDiv_of_eta (D.canonical_eta h), D.div_ratFrame,b]

theorem deg_div_indep (s t : L.RFrame) :
    (L.div s).deg = (L.div t).deg := by
  conv_lhs => rw [← s.ratio_smul t]
  rw [LineBundle.div_smul, deg_add,deg_principal,zero_add]

/-- Every line has an effective twist with a section. -/
theorem exists_fraction_pair (L : LineBundle X) :
    ∃ (M : LineBundle X) (a : (L*M).Section) (b : M.Section), a ≠ 0 ∧ b ≠ 0 := by
  let s : L.RFrame := Classical.ofNonempty
  obtain ⟨D,h,k⟩ := exists_ge 0 (-L.div s)
  obtain ⟨M,t,rfl⟩ := D.exists_div
  obtain ⟨b,e⟩ := (LineBundle.div_nonneg _).mp h
  obtain ⟨a,f⟩ := (LineBundle.div_nonneg (L := L*M) (s.mul t)).mp
    (by rw [LineBundle.div_mul]; exact neg_le_iff_add_nonneg'.mp k)
  exact ⟨_,a,b,Section.ne_zero_of_eta f,Section.ne_zero_of_eta e⟩

theorem rationalDegree_eq (s : L.RFrame) :
    L.rationalDegree = (L.div s).deg := by
  have h : ∃ (M : LineBundle X) (a : (L*M).Section) (b : M.Section),
      a ≠ 0 ∧ b ≠ 0 ∧ L.rationalDegree = (a.zeroCount : ℤ) - b.zeroCount := by
    refine Classical.epsilon_spec (p := fun d => ∃ (M : LineBundle X) (a : (L*M).Section)
      (b : M.Section), a ≠ 0 ∧ b ≠ 0 ∧ d = (a.zeroCount : ℤ) - b.zeroCount) ?_
    obtain ⟨M,a,b,e,f⟩ := L.exists_fraction_pair
    exact ⟨_,_,a,b,e,f,rfl⟩
  obtain ⟨M,a,b,e,f,g⟩ := h
  rw [g, ← Section.cDiv_deg_zeroCount e, ← Section.cDiv_deg_zeroCount f,
    Section.cDiv, deg_div_indep _ (s.mul (b.rframe f)), LineBundle.div_mul,
    deg_add, Section.cDiv,add_sub_cancel_right]

theorem rationalDegree_mul (L M : LineBundle X) :
    (L*M).rationalDegree = L.rationalDegree + M.rationalDegree := by
  let s : L.RFrame := Classical.ofNonempty
  let t : M.RFrame := Classical.ofNonempty
  rw [rationalDegree_eq (L := L*M) (s.mul t),LineBundle.div_mul, deg_add,
    ← rationalDegree_eq, ← rationalDegree_eq]

theorem Iso.rationalDegree_eq (e : Iso L M) : L.rationalDegree = M.rationalDegree := by
  let s : L.RFrame := Classical.ofNonempty
  rw [LineBundle.rationalDegree_eq s, ← e.div_map, ← LineBundle.rationalDegree_eq]

theorem rationalDegree_section {s : L.Section} (h : s ≠ 0) :
    L.rationalDegree = s.zeroCount :=
  (rationalDegree_eq (s.rframe h)).trans (Section.cDiv_deg_zeroCount h)

theorem Section.divides_ac {s : L.Section} (t : (L*M).Section)
    (h : ∀ x, s.order x ≤ t.order x) : ∃ u : M.Section, t = s.mul u := by
  by_cases ht : t = 0
  · exact ⟨0, by
      rw [ht]; refine ext_eta ?_
      exact (TensorProduct.tmul_zero _ (s.app X.eta)).symm⟩
  have hs : s ≠ 0 := by
    rintro rfl
    have := infinite_points_smooth (X := X)
    let x : X.pts K := Classical.ofNonempty
    exact order_ne_top_integral ht x (top_unique (by simpa using h x))
  obtain ⟨z,e⟩ : ∃ z : M.RFrame, (s.rframe hs).mul z = t.rframe ht := by
    let z : M.RFrame := Classical.ofNonempty
    exact ⟨(t.rframe ht).ratio ((s.rframe hs).mul z) • z, by
      rw [LineMod.Frame.mul_smul,LineMod.Frame.ratio_smul]⟩
  have le : s.cDiv hs ≤ t.cDiv ht := by
    rw [le_coeff]
    intro x
    rw [coeff_cDiv,coeff_cDiv]
    exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (h x) (order_ne_top_integral ht x))
  rw [cDiv,cDiv,← e,LineBundle.div_mul,le_add_iff_nonneg_right] at le
  obtain ⟨u,f⟩ := (LineBundle.div_nonneg _).mp le
  refine ⟨u, ext_eta ?_⟩
  change (t.rframe ht).val = LineMod.tmul _ _
  rw [f, ← e];rfl

end LineBundle

namespace Sch.Cartier

open LineBundle

attribute [local instance] proper_curve integral_curve smooth_dim_curve

variable {K : Type} [Field K] [IsAlgClosed K]
variable {X Y : Sch K} [X.IsCurve] [Y.IsCurve] (f : X ⟶ Y)

theorem degree_line (D : Y.Cartier) : D.line.rationalDegree = D.deg := by
  rw [rationalDegree_eq D.ratFrame, div_ratFrame]

def pullDeg : Y.Cartier →+ ℤ :=
  AddMonoidHom.mk' (fun D => (D.line.pull f).rationalDegree) (fun D E => by
    rw [← ((D.line_add E).some.pull f).rationalDegree_eq]
    exact rationalDegree_mul (D.line.pull f) (E.line.pull f))

theorem pullDeg_div {L : LineBundle Y} (s : L.RFrame) :
    pullDeg f (L.div s) = (L.pull f).rationalDegree :=
  (((iso_line_iff _).mpr ⟨s,rfl⟩).some.pull f).symm.rationalDegree_eq

theorem pullDeg_nonneg_large {D : Y.Cartier} (h : 2*(g Y : ℤ) ≤ D.deg) :
    0 ≤ pullDeg f D := by
  have := infinite_points_smooth (X := X)
  let x : X.pts K := Classical.ofNonempty
  let y := f.onPts K x
  have j := jump_of_large deg_principal deficiency_le_g (D := D - point y)
    (by rw [deg_sub,deg_point];omega) y
  rw [sub_add_cancel] at j
  obtain ⟨L,s,rfl⟩ := D.exists_div
  obtain ⟨t,ht⟩ := (jump_div ..).mp j
  have k : t.pull f ≠ 0 := fun e => ht (congrArg (fun t' => Section.app t' x) e)
  rw [pullDeg_div,rationalDegree_section k]
  positivity

theorem pullDeg_nonneg {D : Y.Cartier} (h : 0 ≤ D.deg) :
    0 ≤ pullDeg f D := by
  have := infinite_points_smooth (X := Y)
  let A := (2*g Y) • point (Classical.ofNonempty : Y.pts K)
  by_contra! e
  obtain ⟨n,hn⟩ := exists_lt_nsmul (neg_pos.mpr e) (pullDeg f A)
  have k : 2*(g Y : ℤ) ≤ (A+n • D).deg := by
    simpa [A] using (mul_nonneg (Int.natCast_nonneg n) h)
  have := pullDeg_nonneg_large f k
  rw [map_add,map_nsmul _ n] at this
  rw [smul_neg] at hn
  omega

theorem pullDeg_eq (D : Y.Cartier) (y : Y.pts K) :
    pullDeg f D = pullDeg f (point y) * D.deg := by
  have k (A B : Y.Cartier) (e : A.deg = B.deg) : pullDeg f A ≤ pullDeg f B := by
    simpa using pullDeg_nonneg f (D := B-A) (by simp [e])
  have e : D.deg = (D.deg • point y).deg := by simp
  rw [le_antisymm (k _ _ e) (k _ _ e.symm), map_zsmul]
  rw [zsmul_eq_mul,Int.cast_id,mul_comm]

private theorem pullDeg_pos_fiber (x : X.pts K) (y : Y.pts K) (h : y ≠ f.onPts K x) :
    0 < pullDeg f (point y) ↔ y ∈ Set.range (f.onPts K) := by
  let s := (point y).canonical (point_nonneg _)
  have z (w : X.pts K) : (s.pull f).app w = 0 ↔ f.onPts K w = y := by
    change s.app (f.onPts K w) = 0 ↔ _
    rw [← not_ne_iff, ← Section.cDiv_coeff_zero ((point y).canonical_ne_zero _),
        Section.cDiv_of_eta ((point y).canonical_eta _),div_ratFrame]
    by_cases e : f.onPts K w = y
    · simp [e]
    · simp [coeff_point_of_ne e,e]
  have k : s.pull f ≠ 0 := fun e => h ((z x).mp (by rw [e]; rfl)).symm
  rw [show pullDeg f (point y) = ((s.pull f).cDiv k).deg from
    rationalDegree_eq ((s.pull f).rframe k)]
  constructor
  · intro hpos
    by_contra a
    have : (s.pull f).cDiv k = 0 := by
      apply ext_coeff
      intro w
      rw [coeff_zero,Section.cDiv_coeff_zero,Ne,z]
      exact fun e => a ⟨_,e⟩
    simp [this] at hpos
  · rintro ⟨w,hw⟩
    apply deg_pos
    refine lt_of_le_of_ne (Section.cDiv_nonneg k) (fun e => ?_)
    exact ((Section.cDiv_coeff_zero k w).mp (by simp [← e])) ((z w).mpr hw)

theorem exists_pull_degree :
    ∃ d : ℕ, (0 < d ↔ IsFinite f.scheme.left) ∧
      ∀ L : LineBundle Y, (L.pull f).rationalDegree = d * L.rationalDegree := by
  have := infinite_points_smooth (X := X)
  have := infinite_points_smooth (X := Y)
  let x : X.pts K := Classical.ofNonempty
  obtain ⟨y,hy⟩ := exists_ne (f.onPts K x)
  let d := (pullDeg f (point y)).toNat
  have e : (d:ℤ) = pullDeg f (point y) := Int.toNat_of_nonneg (pullDeg_nonneg f (by simp))
  refine ⟨d,?_,fun L => ?_⟩
  · rw [← Int.natCast_pos, e,pullDeg_pos_fiber f x y hy]
    constructor
    · rintro ⟨w,rfl⟩;exact f.finite_curve_of_ne hy
    · intro h
      exact (f.finite_curve_iff_onto.mp h y)
  · let s : L.RFrame := Classical.ofNonempty
    rw [← pullDeg_div f s,pullDeg_eq f _ y,e,rationalDegree_eq s]

end Sch.Cartier
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
