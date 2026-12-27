module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Geometry
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous

/-! # Level six modular surface as an arena

The principal congruence subgroup acts freely. Properness via Mathlib.
For the ends, one can avoid a full cusp classification: the high regions
modulo this subgroup directly index the tubes. Above height one, any two
points related by an integral unimodular action are related by a translation.
Compact core obtained from (truncated) level-one fundamental domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Modular
open scoped UpperHalfPlane MatrixGroups

namespace ExistsProof

open UpperHalfPlane ModularGroup CongruenceSubgroup

attribute [local instance] Gamma_normal

variable {g : SL(2,ℤ)}

lemma translation (hg : g ∈ Gamma 6) (hc : g 1 0 = 0) :
    ∃ n : ℤ, g = T ^ (6*n) := by
  obtain ⟨ha,hb,-⟩ := Gamma_mem.mp hg
  obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb
  refine ⟨n,?_⟩
  change _ = 6*n at hn
  have had := g.det_coe
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero, Int.mul_eq_one_iff_eq_one_or_neg_one] at had
  rcases had with ⟨ha',hd⟩|⟨ha',-⟩
  · apply Subtype.ext
    calc
      _ = !![g 0 0,g 0 1;g 1 0,g 1 1] := Matrix.eta_fin_two _
      _ = _ := by rw [ha',hc,hd,hn,coe_T_zpow]
  · rw [ha'] at ha; exact absurd ha (by decide)

lemma im_small (hc : g 1 0 ≠ 0) (z : ℍ) : z.im * (g • z).im ≤ 1 := by
  rw [ModularGroup.im_smul_eq_div_normSq, ← mul_div_assoc, div_le_iff₀
    (normSq_denom_pos _ z.im_pos.ne'), one_mul, ← sq]
  refine le_trans ?_ (c_mul_im_sq_le_normSq_denom ..)
  change _ ≤ ((g 1 0 : ℝ) * z.im)^2
  have h : (1:ℝ) ≤ (g 1 0 : ℝ)^2 := by
    exact_mod_cast (show 1 ≤ (g 1 0)^2 from by have := sq_pos_of_ne_zero hc; omega)
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) h

lemma high {z : ℍ} (hz : 1 < z.im) (hg : 1 < (g • z).im) : g 1 0 = 0 :=
  not_ne_iff.mp fun hc ↦ (one_lt_mul_of_lt_of_le hz hg.le).not_ge (im_small hc z)

lemma preserves (hc : g 1 0 = 0) (z : ℍ) : (g • z).im = z.im := by
  obtain ⟨_,h⟩ := exists_eq_T_zpow_of_c_eq_zero hc
  rw [h, im_T_zpow_smul]

lemma free_fd {z : ℍ} (hz : z ∈ fd) (hg : g ∈ Gamma 6) (he : g • z = z) : g = 1 := by
  have hc := abs_c_le_one hz (g:=g) (by rw [he]; exact hz)
  rw [abs_le] at hc
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma_mem.mp hg).2.2.1
  obtain ⟨n,rfl⟩ := translation hg (by omega)
  have := congrArg UpperHalfPlane.re he
  rw [re_T_zpow_smul] at this
  simp at this
  simp [this]

lemma free (z : ℍ) (γ : group) (he : γ • z = z) : γ = 1 := by
  change γ.val • z = z at he
  obtain ⟨b,hb⟩ := exists_smul_mem_fd z
  have h := free_fd hb ((Gamma_normal _).conj_mem _ γ.prop b) (by
    rw [mul_smul, inv_smul_smul, mul_smul, he])
  rw [mul_inv_eq_one, mul_eq_left] at h
  exact Subtype.ext h

lemma proper (s : Set ℍ) (hs : IsCompact s) :
    {γ : group | ∃ z ∈ s, γ • z ∈ s}.Finite := by
  let f : SL(2,ℤ) →* SL(2,ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
  have hf : Function.Injective f := by
    intro a b h
    ext i k
    exact Int.cast_injective (α:=ℝ) (congrArg (fun g : SL(2,ℝ) ↦ g i k) h)
  let j (γ : group) : f.range := ⟨f γ.val, ⟨_,rfl⟩⟩
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ:=f.range) hs hs).preimage
    hj.injOn).subset ?_
  rintro γ ⟨z,hz,hz'⟩
  exact ⟨_,⟨z,hz,rfl⟩,hz'⟩

/-- Saturated horodisk. -/
def region (A : SL(2,ℤ)) : Set ℍ :=
  {x | ∃ γ : group, ∃ z : ℍ, 1 < z.im ∧ x = γ • A • z}

variable {A B : SL(2,ℤ)}

lemma region_overlap (γ : group) {z w : ℍ} (hz : 1 < z.im) (hw : 1 < w.im)
    (he : γ • A • z = B • w) :
    z.im = w.im ∧ region A ⊆ region B := by
  let b := B⁻¹ * γ.val * A
  have hall x : B • b • x = γ • A • (x : ℍ) := by
    unfold b; rw [mul_smul, mul_smul, smul_inv_smul]; rfl
  obtain rfl : w = b • z := (isometry_SL B).injective (he.symm.trans (hall z).symm)
  have hc := preserves (high hz hw)
  refine ⟨(hc z).symm,?_⟩
  rintro _ ⟨δ,x,hx,rfl⟩
  exact ⟨δ * γ⁻¹,b • x, by rwa [hc], by rw [hall,mul_smul,inv_smul_smul]⟩

lemma region_eq (γ : group) {z w : ℍ} (hz : 1 < z.im) (hw : 1 < w.im)
    (he : γ • A • z = B • w) :
    region A = region B :=
  (region_overlap γ hz hw he).2.antisymm
    (region_overlap γ⁻¹ hw hz (by rw [← he, inv_smul_smul])).2

abbrev Q := SL(2,ℤ) ⧸ Gamma 6

lemma factor (A : SL(2,ℤ)) : ∃ (γ : group) (q : Q), γ.val * A = q.out := by
  let q : Q := QuotientGroup.mk A
  have h : q.out * A⁻¹ ∈ Gamma 6 := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.out_eq', show (QuotientGroup.mk A : Q) = q from rfl, mul_inv_cancel]
  exact ⟨⟨_,h⟩,q, inv_mul_cancel_right ..⟩

instance : Finite (range region) := by
  rw [finite_coe_iff]
  refine ((finite_range (fun q : Q ↦ region q.out)).subset ?_)
  rintro _ ⟨A,rfl⟩
  obtain ⟨γ,q,h⟩ := factor A
  let z : ℍ := ⟨⟨0,2⟩, by change 0 < (2:ℝ); norm_num⟩
  have hz : 1 < z.im := by change 1 < (2:ℝ); norm_num
  exact ⟨q,(region_eq γ hz hz (by rw [← h, mul_smul]; rfl)).symm⟩

def rep (i : range region) : SL(2,ℤ) := i.prop.choose

lemma region_rep (i) : region (rep i) = i.val := i.prop.choose_spec

def loop (i : range region) : group :=
  ⟨rep i * T ^ 6 * (rep i)⁻¹, (Gamma_normal _).conj_mem _
    (ModularGroup_T_pow_mem_Gamma 6 6 dvd_rfl) _⟩

lemma loop_zpow (i) (n : ℤ) :
    (loop i ^ n).val = rep i * T ^ (6*n) * (rep i)⁻¹ := by
  rw [SubgroupClass.coe_zpow, loop, zpow_mul]
  exact conj_zpow ..

lemma tube_eq {z w : ℍ} (hz : 1 < z.im) (hw : 1 < w.im) (i j) (γ : group) :
    γ • rep i • z = rep j • w ↔ i = j ∧ ∃ n : ℤ, (w:ℂ) = z+n*6 ∧ γ=loop i ^ n := by
  constructor
  · intro he
    obtain rfl : i = j := Subtype.ext (by simpa [region_rep] using region_eq γ hz hw he)
    let b := (rep i)⁻¹ * γ.val * rep i
    obtain rfl : w = b • z := by
      unfold b; change γ.val • rep i • z = _ at he
      rw [mul_smul,mul_smul,he,inv_smul_smul]
    have hb : b ∈ Gamma 6 := by simpa [b] using (Gamma_normal _).conj_mem _ γ.prop (rep i)⁻¹
    obtain ⟨n,hn⟩ := translation hb (high hz hw)
    refine ⟨rfl,n,?_,Subtype.ext ?_⟩
    · rw [hn,coe_T_zpow_smul_eq]; push_cast; ring
    · rw [loop_zpow, ← hn]; unfold b; group
  · rintro ⟨rfl,n,hn,rfl⟩
    obtain rfl : w = T ^ (6*n) • z := UpperHalfPlane.ext (by
      rw [hn,coe_T_zpow_smul_eq]; push_cast; ring)
    change (loop i ^ n).val • rep i • z = _
    rw [loop_zpow,mul_smul,inv_smul_smul,mul_smul]

lemma core {h : ℝ} (hh : 1 < h) :
    ∃ s : Set ℍ, IsCompact s ∧ ∀ x : ℍ, ∃ γ : group,
      γ • x ∈ s ∨ ∃ i, ∃ z : ℂ, h < z.im ∧ γ • x = rep i • chart z := by
  refine ⟨⋃ q : Q, (q.out • ·) '' truncatedFundamentalDomain h,
    isCompact_iUnion fun q ↦ (isCompact_truncatedFundamentalDomain h).image
      (isometry_SL q.out).continuous, fun x ↦ ?_⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd x
  rcases le_or_gt (g • x).im h with hz|hz
  · obtain ⟨γ,q,hq⟩ := factor g⁻¹
    exact ⟨γ, .inl (mem_iUnion.mpr ⟨q,g • x,⟨hg,hz⟩,by dsimp only; rw [← hq,mul_smul,inv_smul_smul]; rfl⟩)⟩
  · let i : range region := ⟨_,g⁻¹,rfl⟩
    obtain ⟨γ,w,hw,he⟩ : x ∈ region (rep i) := by
      rw [region_rep]
      exact ⟨1,g • x, hh.trans hz, by rw [one_smul, inv_smul_smul]⟩
    refine ⟨γ⁻¹,.inr ⟨i,w,?_,by rw [chart_coe, he, inv_smul_smul]⟩⟩
    rw [← (region_overlap (A:=rep i) (B:=g⁻¹) γ hw (hh.trans hz) (by rw [inv_smul_smul, ← he])).1] at hz
    exact hz

lemma escape (s : Set ℍ) (hs : IsCompact s) :
    ∃ h > (1:ℝ), ∀ (z : ℍ), h < z.im → ∀ g : SL(2,ℤ), g • z ∉ s := by
  obtain ⟨b,hb⟩ := hs.bddAbove_image
    (continuous_im.max (continuous_im.inv₀ (fun z ↦ z.im_pos.ne'))).continuousOn
  refine ⟨max b 2, lt_max_of_lt_right (by norm_num), fun z hz g hg ↦ ?_⟩
  obtain ⟨hz',-⟩ := max_lt_iff.mp hz
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hb (mem_image_of_mem _ hg))
  rcases eq_or_ne (g 1 0) 0 with hc|hc
  · exact hz'.not_ge (by rwa [← preserves hc])
  · exact (im_small hc z).not_gt (by
      rw [← div_lt_iff₀ (im_pos _), one_div]; exact h₂.trans_lt hz')

def arena : Arena ℍ group where
  hol γ := holAt_SL γ.val
  free := free
  proper := proper
  Cusp := range region
  width _ := 6
  width_pos _ := by norm_num
  bottom := 1
  one_le_bottom := le_rfl
  tube i z := rep i • chart z
  ét_tube i z hz := (étAt_SL _ _).comp
    (chart.étAt (chart_mem.mpr (lt_trans zero_lt_one hz)))
  delta := loop
  core := core
  tube_eq {z w} hz hw i j γ := by
    let x : ℍ := ⟨z,zero_lt_one.trans hz⟩
    let y : ℍ := ⟨w,zero_lt_one.trans hw⟩
    change (γ • rep i • chart (x:ℂ) = rep j • chart (y:ℂ)) ↔ _
    rw [chart_coe,chart_coe, tube_eq (z:=x) (w:=y) hz hw]
    norm_num [x,y]
  escape s hs := by
    obtain ⟨h,hh,H⟩ := escape s hs
    refine ⟨h,hh,fun i z hz γ ↦ ?_⟩
    let x : ℍ := ⟨z,(zero_lt_one.trans hh).trans hz⟩
    change γ.val • rep i • chart (x:ℂ) ∉ s
    rw [chart_coe, ← mul_smul]
    exact H x hz _

lemma result : ∃ (a : Arena ℍ group), ∃ frame, Law a frame :=
  ⟨arena, rep, rfl, fun _ ↦ rfl, fun i z ↦ congrArg (rep i • ·) (chart_coe z), fun _ ↦ rfl⟩

end ExistsProof
end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
