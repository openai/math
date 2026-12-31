module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.FormPull
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V} {S : Set (State V)} {s t : State V} {x y : V}

open State

lemma Legal.b_nonpos (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K)
    (h0 : s.r x = 0) : s.b x y ≤ 0 := by
  have he := h.euler hy hx
  rw [s.b.sym] at he
  linarith [h.r_add_flat c hy hx h0]

lemma Legal.r_combo (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K)
    {a : ℝ} (ha : 0 ≤ a) :
    s.r (x + a • y) ≤ (1+a) * (s.r x + a * s.r y) := by
  have ha' : 0 < 1+a := by linarith
  have he := h.convex hx hy (show 0 ≤ (1+a)⁻¹ by positivity)
    (show 0 ≤ (1+a)⁻¹ * a by positivity)
    (by rw [← mul_one_add,inv_mul_cancel₀ ha'.ne'])
  rw [mul_smul, ← smul_add, h.r_smul (c.add hx (c.smul ha hy)) (by positivity),
      mul_assoc _ a, ← mul_add] at he
  field_simp at he
  exact he

lemma Jet.D_touch (j : Jet K s x t) : (t.g - s.g) x x = s.r x := by
  rw [Form.sub_app,j.touch]; rfl

lemma Jet.majorant (j : Jet K s x t) (ε) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, s.r z ≤ (t.g - s.g) z z + ε * ‖z-x‖^2 := by
  filter_upwards [j.localGap ε hε] with z hz
  rw [Form.sub_app]
  unfold r at *
  linarith [j.w_le z]


lemma Jet.tangent (j : Jet K s x t) (h : Legal K s) (c : Cone K)
    (hx : x ∈ interior K) (hy : y ∈ K) :
    2 * (t.g - s.g) x y ≤ s.r x + s.r y := by
  set D := t.g - s.g
  have hz : Tendsto (fun a : ℝ => x - a • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun a : ℝ => x - a • y) by fun_prop).continuousAt
      (x:=0) |>.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  let f a := s.r x + (1+a) * (s.r y - 2*D x y + a*(D y y + ‖y‖^2))
  suffices he : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 ≤ f a by
    have hh := ge_of_tendsto ((show Continuous f by unfold f; fun_prop).continuousAt
      |>.mono_left nhdsWithin_le_nhds) he
    unfold f at hh
    linarith
  filter_upwards [eventually_mem_nhdsWithin, hz (mem_interior_iff_mem_nhds.mp hx),
    hz.eventually (j.majorant 1 zero_lt_one)] with a (ha : 0 < a) (hk : x-a • y ∈ K) he
  have hc := h.r_combo c hk hy ha.le
  rw [sub_add_cancel] at hc
  change _ ≤ D _ _ + _ at he
  rw [show x-a • y-x = -(a • y) by abel, norm_neg,norm_smul,Real.norm_of_nonneg ha.le,
      D.sub1,D.sub2,D.sub2,D.smul2,D.smul1,D.sym y,D.smul1,D.smul2,j.D_touch] at he
  unfold f
  apply nonneg_of_mul_nonneg_right _ ha
  linear_combination hc + (1+a)*he

/-- Cost of a curved direction along which energy does not decrease. -/
lemma Jet.spin [FiniteDimensional ℝ V] {Q : ℝ → V} {q : V}
    (j : Jet K s x t) (hQ : Tendsto Q (𝓝[>] 0) (𝓝 q))
    (h : ∀ᶠ a in 𝓝[>] (0:ℝ),
      s.r x ≤ s.r (x + a • (Q a - a • y)) ∧
      s.r x ≤ s.r (x + a • (-Q a - a • y))) :
    2 * (t.g - s.g) x y ≤ (t.g - s.g) q q := by
  set D := t.g - s.g
  have main (ε : ℝ) (hε : 0 < ε) :
      4 * D x y ≤ (D q q + ε * ‖q‖^2) + (D (-q) (-q) + ε * ‖-q‖^2) := by
    have ta : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ty := ta.smul (tendsto_const_nhds (x:=y))
    rw [zero_smul] at ty
    let f u := D u u + ε * ‖u‖^2
    have helper {p : ℝ → V} {v} (hp : Tendsto p (𝓝[>] 0) (𝓝 v)) :
        Tendsto (f ∘ p) (𝓝[>] 0) (𝓝 (f v)) ∧
        ∀ᶠ a in 𝓝[>] (0:ℝ), s.r (x + a • p a) ≤
          s.r x + 2*a*D x (p a) + a^2*f (p a) := by
      constructor
      · exact (Form.tendsto tendsto_const_nhds hp hp).add
          (tendsto_const_nhds.mul (hp.norm.pow 2))
      · have tt := (tendsto_const_nhds (x:=x)).add (ta.smul hp)
        rw [zero_smul,add_zero] at tt
        filter_upwards [eventually_mem_nhdsWithin, tt.eventually (j.majorant ε hε)]
          with a (ha : 0 < a) hi
        change _ ≤ D _ _ + _ at hi
        rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,
            D.add1,D.add2,D.add2,D.smul2,D.smul1,D.sym (p a),D.smul1,D.smul2,j.D_touch] at hi
        exact hi.trans (by unfold f; exact le_of_eq (by ring))
    have t1 := hQ.sub ty
    have t2 := hQ.neg.sub ty
    rw [sub_zero] at t1 t2
    apply ge_of_tendsto ((helper t1).1.add (helper t2).1)
    filter_upwards [eventually_mem_nhdsWithin,h,(helper t1).2,(helper t2).2]
      with a (ha : 0 < a) h0 h1 h2
    dsimp only [Function.comp_apply]
    rw [D.sub2,D.smul2] at h1
    rw [D.sub2,D.neg2,D.smul2] at h2
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linear_combination (h0.1.trans h1) + (h0.2.trans h2)
  simp only [D.neg1,D.neg2,neg_neg,norm_neg] at main
  have tt : Continuous (fun ε : ℝ => D q q + ε * ‖q‖^2) := by fun_prop
  have hh := ge_of_tendsto ((tt.add tt).continuousAt (x:=0) |>.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))) (eventually_mem_nhdsWithin.mono main)
  rw [Pi.add_apply] at hh
  linarith

/-- Same energy, ignoring the current means. -/
def State.unmarked (s : State V) : State V := State.mk s.w s.e 0 0

@[simp] lemma State.w_unmarked (s : State V) : s.unmarked.w = s.w := rfl
@[simp] lemma State.e_unmarked (s : State V) : s.unmarked.e = s.e := rfl
@[simp] lemma State.g_unmarked (s : State V) : s.unmarked.g = 0 := rfl
@[simp] lemma State.h_unmarked (s : State V) : s.unmarked.h = 0 := rfl
@[simp] lemma State.b_unmarked (s : State V) : s.unmarked.b = s.e := by simp [b]
@[simp] lemma State.r_unmarked (s : State V) (x) : s.unmarked.r x = s.w x := by simp [r]

lemma Legal.unmarked (h : Legal K s) : Legal K s.unmarked where
  off := h.off
  g_pos := by simp
  h_pos := by simp
  w_smul := h.w_smul
  r_pos _ := by simpa using h.w_pos _
  convex {x y a b} hx hy ha hb hab := by
    simp only [r_unmarked]
    have hc := h.convex hx hy ha hb hab
    have hg := mul_nonneg (mul_nonneg ha hb) (h.g_pos (x-y))
    simp only [r, Form.add1,Form.add2,Form.smul1,Form.smul2] at hc
    simp only [Form.sub1,Form.sub2] at hg
    linear_combination hc + hg + (a*s.g x x + b*s.g y y)*hab
  euler hx hy := by
    simpa using (le_add_of_nonneg_right (h.g_pos _)).trans (h.euler_w hx hy)

lemma Legal.w_add (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K) :
    s.w (x+y) ≤ 2 * (s.w x + s.w y) := by simpa using h.unmarked.r_add_bound c hx hy

lemma Legal.w_combo (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K)
    {a : ℝ} (ha : 0 ≤ a) :
    s.w (x + a • y) ≤ (1+a)*(s.w x + a*s.w y) := by
  simpa using h.unmarked.r_combo c hx hy ha

lemma Legal.unmarked_ref (h : Legal K s) : Refines K s.unmarked s where
  e_eq := rfl
  w_le _ := le_rfl
  g_le x := h.g_pos x
  h_le hx hy := h.h_pos hx hy

lemma Jet.unmarked (j : Jet K s x t) (h : Legal K s) : Jet K s.unmarked x t :=
  ⟨h.unmarked_ref.trans j.toRefines,j.touch,j.exact,j.localGap⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
