module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Calculus

/-! # Subharmonic maximum principle modulo an arena
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
    (a : Arena R Γ)

lemma harm_height {x : R} (hx : x ∈ a.tail (a.bottom + 1 / 2)) :
    HarmAt a.height x := by
  obtain ⟨i,z,hz,g,rfl⟩ := hx
  apply (a.ét_sheet g i (z:=z) (by linarith)).harmAt_comp_iff.mp
  refine holAt_id.im.congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz]
    with w (hw : a.bottom + 1/2 < w.im)
  rw [Function.comp_apply,a.height_smul,a.height_tube i (by linarith),max_eq_right hw.le]
  rfl

variable {f : R → ℝ} (hi : ∀ g : Γ, ∀ x, f (g • x) = f x)

include a hi

lemma max_of_tail (hc : Continuous f) (x : R)
    {h : ℝ} (hh : a.bottom < h) (hup : ∀ y ∈ a.tail h, f y ≤ f x) :
    ∃ z, ∀ y, f y ≤ f z := by
  obtain ⟨s,hs,h⟩ := a.core hh
  obtain ⟨z,_,hz⟩ := (hs.insert x).exists_isMaxOn (insert_nonempty ..) hc.continuousOn
  refine ⟨z,fun y ↦ ?_⟩
  obtain ⟨g,hg|⟨i,w,hw,e⟩⟩ := h y
  · rw [← hi g]
    exact hz (mem_insert_of_mem _ hg)
  · exact (hup y ⟨i,w,hw,g⁻¹,by rw [← e,inv_smul_smul]⟩).trans (hz (mem_insert ..))

variable [T2Space R]
  (hb : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ h, ∀ z ∈ a.strip i h,
    f (a.tube i z) ≤ ε*z.im)
include hb

lemma max_penalty (hc : Continuous f) (x : R) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, ∀ y, f y - ε*a.height y ≤ f z - ε*a.height z := by
  let v y := f y - ε*a.height y
  have vb (g : Γ) (y) : v (g • y) = v y := by simp [v,hi]
  choose h hh using fun i ↦ hb i (ε/2) (half_pos hε)
  obtain ⟨b,hb⟩ := (finite_range h).bddAbove
  obtain ⟨c,hc'⟩ := exists_gt (max (max b (-(v x)/(ε/2))) a.bottom)
  rw [max_lt_iff,max_lt_iff] at hc'
  refine a.max_of_tail vb (hc.sub (continuous_const.mul a.continuous_height)) x hc'.2
    (fun y hy ↦ ?_)
  obtain ⟨i,z,hz,g,rfl⟩ := a.tail_strip hc'.2.le hy
  have h1 := hh i z ⟨(hb (mem_range_self i)).trans_lt (hc'.1.1.trans hz.1),hz.2⟩
  have h2 := (div_lt_iff₀ (half_pos hε)).mp (hc'.1.2.trans hz.1)
  change v (g • _) ≤ v x
  rw [vb]
  conv_lhs => unfold v; rw [a.height_tube i (hc'.2.trans hz.1)]
  nlinarith [le_max_right (a.bottom+1/2) z.im]

variable [PreconnectedSpace R]

lemma max_sub_tail (hc : Continuous f) {t : ℝ} (ht : a.bottom + 1/2 ≤ t)
    (hf : SubOn f (a.tail t)) (x : R) : ∃ z, ∀ y, f y ≤ f z := by
  obtain ⟨s,hs,h⟩ := a.core (show a.bottom < t by linarith)
  obtain ⟨z,_,hz⟩ := (hs.insert x).exists_isMaxOn (insert_nonempty ..) hc.continuousOn
  refine ⟨z,fun y ↦ ?_⟩
  by_contra! hy
  have hp w : 0 < a.height w := by linarith [a.height_lb w,a.one_le_bottom]
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (sub_pos.mpr hy) (hp y))
  have hy := (lt_div_iff₀ (hp y)).mp hε'
  let v w := f w - ε*a.height w
  have vc : Continuous v := hc.sub (continuous_const.mul a.continuous_height)
  obtain ⟨m,hm : ∀ w, v w ≤ v m⟩ := a.max_penalty hi hb hc x hε
  have hlt (w) (hw : v w = v m) : f z < f w := calc
    _ < v y := by unfold v; linarith
    _ ≤ v w := (hm y).trans_eq hw.symm
    _ ≤ _ := sub_le_self _ (mul_pos hε (hp w)).le
  have hc : IsClopen {w | v w = v m} := by
    refine ⟨isClosed_eq vc continuous_const,isOpen_iff_mem_nhds.mpr ?_⟩
    intro w hw
    have hwt : w ∈ a.tail t := by
      obtain ⟨g,hg|⟨i,z,hz,e⟩⟩ := h w
      · exact ((hlt w hw).not_ge (by rw [← hi g]; exact hz (mem_insert_of_mem _ hg))).elim
      · exact ⟨i,z,hz,g⁻¹,by rw [← e,inv_smul_smul]⟩
    have hv : SubAt v w :=
      (hf _ hwt).sub ((a.harm_height (a.antitone_tail ht hwt)).mul _)
    have hl : IsLocalMax v w := .of_forall fun u ↦ (hm u).trans_eq (show v w = v m from hw).symm
    exact (hv.eq_of_max hl).mono fun _ hu ↦ hu.trans hw
  exact (lt_irrefl _) (hlt z (show z ∈ _ from hc.eq_univ ⟨m,rfl⟩ ▸ mem_univ z))

/-- An invariant subharmonic function with sublinear upper growth on
fundamental end strips is constant. -/
lemma constant_of_sub (hf : SubOn f univ) (x y : R) : f x = f y := by
  obtain ⟨z,hz⟩ := a.max_sub_tail hi hb (continuousOn_univ.mp hf.continuousOn) le_rfl
    (hf.mono (subset_univ _)) x
  exact (hf.const_of_max hz x).trans (hf.const_of_max hz y).symm

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
