module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Stage
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Rescaled slice metric

Some elementary facts for passing CAT(0) arguments to the ultralimit,
working with representatives throughout.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS
open _root_.Filter
open scoped Topology RealInnerProductSpace

variable {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
  {U : UFrame I} {S : I → Slice lam c Lip}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Slice
variable (s : Slice lam c Lip)

/-- Rescaled distance. -/
def sep (x y : s.X) : ℝ := dist x y / s.t

lemma sep_comm (x y) : s.sep x y = s.sep y x := by
  rw [sep, sep, dist_comm]

lemma sep_nonneg (x y) : 0 ≤ s.sep x y := div_nonneg dist_nonneg s.t_pos.le

lemma sep_triangle (x y z) : s.sep x z ≤ s.sep x y + s.sep y z := by
  unfold sep
  rw [← add_div]
  gcongr
  · exact s.t_pos.le
  · exact dist_triangle ..

lemma sep_comp (x y z : s.X) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    s.sep (interp x y r) z ^ 2 ≤
      (1-r) * s.sep x z ^ 2 + r * s.sep y z ^ 2 - r * (1-r) * s.sep x y ^ 2 := by
  unfold sep
  simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  gcongr
  exact dist_interp_sq_le x y z hr hr'

lemma sep_diags (x y z w) :
    s.sep x z ^ 2 + s.sep y w ^ 2 ≤
      s.sep x y ^ 2 + s.sep y z ^ 2 + s.sep z w ^ 2 + s.sep w x ^ 2 := by
  simp only [sep, div_pow, ← add_div]
  exact div_le_div_of_nonneg_right (CAT0.squared_diagonals x y z w) (sq_nonneg _)

lemma sep_interp (x y z w : s.X) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    s.sep (interp x y r) (interp z w r) ≤ (1-r) * s.sep x z + r * s.sep y w := by
  simp only [sep, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (dist_interp_interp_le x y z w hr hr') s.t_pos.le

lemma sep_move {x a} (h : s.good x a) : s.sep x (s.P x) ≤ a := by
  rw [sep, div_le_iff₀ s.t_pos, mul_comm]
  exact s.move_P h

lemma good_out {x a} (h : s.good x a) : s.good (s.P x) a :=
  s.upward (s.good_P x) (s.sep_move h)

lemma sep_P (x y) : s.sep (s.P x) (s.P y) ≤ s.sep x y :=
  div_le_div_of_nonneg_right (s.dist_P x y) s.t_pos.le

lemma sep_move' (x) {y a} (h : s.good y a) :
    s.sep x (s.P x) ≤ 2 * s.sep x y + a := by
  linarith [s.sep_triangle x y (s.P x), s.sep_triangle y (s.P y) (s.P x),
    s.sep_P y x, s.sep_comm x y, s.sep_move h]

abbrev δ (F : s.X → ℝ) (x y : s.X) := (F x - F y)/s.t

lemma gap' (x) {y} (hy : y ∈ s.domain) :
    s.sep (s.P x) x ^ 2 + s.sep (s.P x) y ^ 2 - s.sep x y ^ 2 ≤
      2 * s.δ s.D (s.P x) y := by
  have ht := s.t_pos
  simp only [sep, δ]
  field_simp
  linarith only [s.gap x hy]

lemma h_bound {x a y} (h : s.good x a) (hy : y ∈ s.domain) :
    s.δ s.h y x ≤ |Lip a| * s.sep x y := by
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self (Lip a)) (s.sep_nonneg ..))
  rw [sep, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (s.h_lip h hy) s.t_pos.le

lemma h_abs {x a y} (h : s.good x a) (hy : s.good y a) :
    |s.δ s.h y x| ≤ |Lip a| * s.sep x y := by
  refine abs_le'.mpr ⟨s.h_bound h (s.mem hy), ?_⟩
  rw [s.sep_comm, δ, ← neg_div, neg_sub]
  exact s.h_bound hy (s.mem h)

lemma D_bound {x a y} (h : s.good x a) (hy : y ∈ s.domain) :
    s.δ s.D y x ≤ |Lip a| * s.sep x y := by
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self (Lip a)) (s.sep_nonneg ..))
  rw [sep, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (s.D_lip h hy) s.t_pos.le

end Slice

lemma compact_ultra {X : Type*} [TopologicalSpace X] {f : I → X} {s : Set X}
    (hs : IsCompact s) (hf : ∀ᶠ i in U.f, f i ∈ s) :
    ∃ x ∈ s, Tendsto f U.f (𝓝 x) :=
  hs.ultrafilter_le_nhds' (U.ultra.map f) hf

lemma bounded_ultra {f : I → ℝ} {r : ℝ} (hf : ∀ᶠ i in U.f, |f i| ≤ r) :
    ∃ x, Tendsto f U.f (𝓝 x) := by
  obtain ⟨x,-,hx⟩ := compact_ultra isCompact_Icc (hf.mono fun _ => abs_le.mp)
  exact ⟨x,hx⟩

lemma squeeze_abs {f g : I → ℝ} (hg : Tendsto g U.f (𝓝 0))
    (hb : ∀ᶠ i in U.f, |f i| ≤ g i) :
    Tendsto f U.f (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero.mpr <| by
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hb hg

namespace Flat
variable (v : Flat U S E)

/-- The uniform bound on the flat. -/
def k := v.bound.choose

/-- Points realizing the flat. -/
abbrev pt (x : E) (i : I) := v.f i x

/-- Proximal outputs along the flat. -/
abbrev out (x : E) (i : I) := (S i).P (v.pt x i)

lemma good_pt (x) : ∀ᶠ i in U.f, (S i).good (v.pt x i) v.k :=
  v.bound.choose_spec x

lemma good_out (x) : ∀ᶠ i in U.f, (S i).good (v.out x i) v.k :=
  (v.good_pt x).mono fun _ => (S _).good_out

lemma k_nonneg : 0 ≤ v.k := by
  obtain ⟨i,h⟩ := (v.good_pt 0).exists
  exact ((S i).sep_nonneg ..).trans ((S i).sep_move h)

/-- Convergence of rescaled distances. Parameterize by the flat to facilitate
field notation with several implicit parameters. -/
abbrev Sep (_v : Flat U S E) (x y : ∀ i, (S i).X) (d : ℝ) : Prop :=
  Tendsto (fun i => (S i).sep (x i) (y i)) U.f (𝓝 d)

lemma sep_pt (x y) : v.Sep (v.pt x) (v.pt y) (dist x y) := v.metric x y

variable {x y z : ∀ i, (S i).X}

lemma sep_self (x) : v.Sep x x 0 := by
  simp only [Sep, Slice.sep, dist_self, zero_div]
  exact tendsto_const_nhds

variable {v} {d : ℝ}

lemma Sep.nonneg (h : v.Sep x y d) : 0 ≤ d :=
  ge_of_tendsto' h fun i => (S i).sep_nonneg ..

lemma Sep.symm (h : v.Sep x y d) : v.Sep y x d := h.congr fun i => (S i).sep_comm ..

lemma Sep.of_left (h : v.Sep x y d) (h' : v.Sep x z 0) : v.Sep z y d := by
  have h₁ := h.sub h'
  have h₂ := h'.symm.add h
  rw [sub_zero] at h₁
  rw [zero_add] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
    (fun i => sub_le_iff_le_add'.mpr ((S i).sep_triangle ..))
    (fun i => (S i).sep_triangle ..)

lemma Sep.of_right (h : v.Sep x y d) (h' : v.Sep y z 0) : v.Sep x z d :=
  (h.symm.of_left h').symm

lemma Sep.prox (h : v.Sep x y 0) :
    v.Sep (fun i => (S i).P (x i)) (fun i => (S i).P (y i)) 0 :=
  squeeze_zero (fun i => (S i).sep_nonneg ..) (fun i => (S i).sep_P ..) h

lemma Sep.good_out {y : E} (h : v.Sep x (v.pt y) 0) :
    ∀ᶠ i in U.f, (S i).good ((S i).P (x i)) (v.k+1) := by
  filter_upwards [v.good_pt y, h.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with i h₁ h₂
  refine (S i).upward ((S i).good_P _) (((S i).sep_move' _ h₁).trans ?_)
  linarith [show (S i).sep (x i) (v.pt y i) < 1/2 from h₂]

lemma Sep.h_inc (h : v.Sep x y 0) {a}
    (hx : ∀ᶠ i in U.f, (S i).good (x i) a)
    (hy : ∀ᶠ i in U.f, (S i).good (y i) a) :
    Tendsto (fun i => (S i).δ (S i).h (x i) (y i)) U.f (𝓝 0) := by
  have hb := h.symm.const_mul |Lip a|
  rw [mul_zero] at hb
  refine squeeze_abs hb ?_
  filter_upwards [hx,hy] with i h₁ h₂ using (S i).h_abs h₂ h₁

/-- Vector interpolation, also permitting extrapolation. -/
def mix (x y : E) (r : ℝ) : E := (1-r) • x + r • y

lemma dist_mix (x y z : E) (r : ℝ) :
    dist (mix x y r) z ^ 2 =
      (1-r) * dist x z ^ 2 + r * dist y z ^ 2 - r * (1-r) * dist x y ^ 2 := by
  simp only [mix, dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- In the limit, interpolation in a metric flat is genuine CAT(0) interpolation. -/
lemma sep_mix {a b : E} {r : ℝ}
    (hz : v.Sep x y (dist a b)) (hx : v.Sep x z (dist a (mix a b r)))
    (hy : v.Sep y z (dist b (mix a b r))) {q : I → ℝ}
    (hq : Tendsto q U.f (𝓝 r)) (hc : ∀ᶠ i in U.f, q i ∈ Set.Icc (0:ℝ) 1) :
    v.Sep (fun i => interp (x i) (y i) (q i)) z 0 := by
  have hp := hq.const_sub 1
  have h := ((hp.mul (hx.pow 2)).add (hq.mul (hy.pow 2))).sub
      ((hq.mul hp).mul (hz.pow 2))
  rw [← dist_mix, dist_self, zero_pow (by decide)] at h

  have h' := h.sqrt
  rw [Real.sqrt_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun i => (S i).sep_nonneg ..) ?_ h'
  filter_upwards [hc] with i hi
  exact Real.le_sqrt_of_sq_le ((S i).sep_comp _ _ _ hi.1 hi.2)

lemma geo_mid {P : E → ∀ i, (S i).X}
    (h : ∀ x y, v.Sep (P x) (P y) (dist x y)) (a b) :
    v.Sep (fun i => interp (P a i) (P b i) (1/2)) (P (mix a b (1/2))) 0 :=
  sep_mix (h ..) (h ..) (h ..) tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨by norm_num,by norm_num⟩)

end Flat
end OAI.NumberTheory.Langlands.BlochKato.HS
