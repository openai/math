module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Defs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open CategoryTheory Filter Real
open scoped ENNReal Topology
open BSD.P3.Vol BSD.Bound

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C]
  {X Y Z : C}

private theorem add_shift (s : ℝ) :
    exp (-(s + 1)) + exp (-(s + 1)) ≤ exp (-s) := by
  rw [← two_mul, mul_comm]
  calc
    _ ≤ exp (-(s + 1)) * exp 1 := by gcongr; linarith [add_one_le_exp 1]
    _ = _ := by rw [← exp_add]; ring_nf

private theorem exists_ocost_one (f : X ⟶ Y) : ∃ t : ℝ, 0 ≤ t ∧ ocost f t ≤ 1 := by
  exact ((eventually_ge_atTop 0).and ((ocost_tendsto f).eventually (ge_mem_nhds zero_lt_one))).exists

namespace Nuclear

theorem ocost_ne_top {f : X ⟶ Y} (hf : Nuclear f) (t : ℝ) : ocost f t ≠ ⊤ := by
  obtain ⟨q,hq⟩ := hf
  have := (ocost_mono f (show -(max (-t) 0) ≤ t by linarith [le_max_left (-t) (0:ℝ)])).trans
    (hq _ (le_max_right _ _))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

theorem zero : Nuclear (0 : X ⟶ Y) :=
  ⟨0, by simp⟩

theorem neg {f : X ⟶ Y} (hf : Nuclear f) : Nuclear (-f) := by simpa [Nuclear] using hf

theorem add {f g : X ⟶ Y} (hf : Nuclear f) (hg : Nuclear g) : Nuclear (f + g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨(p+q).comp (Growth.id + 1), fun s hs => ?_⟩
  simp only [Growth.comp_apply, Growth.add_apply, Growth.id_apply, Growth.one_apply,
    max_eq_right hs, ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
  refine (ocost_add _ _ ?_).trans (add_le_add (hp _ (by positivity)) (hq _ (by positivity)))
  exact add_shift s

theorem sub {f g : X ⟶ Y} (hf : Nuclear f) (hg : Nuclear g) : Nuclear (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem comp {f : X ⟶ Y} (hf : Nuclear f) (g : Y ⟶ Z) : Nuclear (f ≫ g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨t,ht,hg⟩ := exists_ocost_one g
  refine ⟨(p.comp (Growth.id + Growth.const t)) + 1, fun s hs => ?_⟩
  simp only [Growth.add_apply, Growth.comp_apply, Growth.id_apply, Growth.const_apply,
    Growth.one_apply, max_eq_right hs, abs_of_nonneg ht, ENNReal.ofReal_add (p.nonneg _) zero_le_one,
    ENNReal.ofReal_one]
  have hh := (ocost_comp f g (-(s+t)) t).trans (add_le_add (hp _ (by positivity)) hg)
  simpa only [show -(s+t)+t = -s by ring] using hh

theorem precomp {g : Y ⟶ Z} (hg : Nuclear g) (f : X ⟶ Y) : Nuclear (f ≫ g) := by
  obtain ⟨q,hq⟩ := hg
  obtain ⟨t,ht,hf⟩ := exists_ocost_one f
  refine ⟨1 + q.comp (Growth.id + Growth.const t), fun s hs => ?_⟩
  simp only [Growth.add_apply, Growth.comp_apply, Growth.id_apply, Growth.const_apply,
    Growth.one_apply, max_eq_right hs, abs_of_nonneg ht, ENNReal.ofReal_add zero_le_one (q.nonneg _),
    ENNReal.ofReal_one]
  have hh := (ocost_comp f g t (-(s+t))).trans (add_le_add hf (hq _ (by positivity)))
  simpa only [show t + -(s+t) = -s by ring] using hh

theorem smul {R : Type*} [Semiring R] [Linear R C]
    {f : X ⟶ Y} (hf : Nuclear f) (c : R) : Nuclear (c • f) := by
  simpa only [Linear.comp_smul, Category.comp_id] using hf.comp (c • 𝟙 Y)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → (X ⟶ Y)} (hf : ∀ i ∈ s, Nuclear (f i)) :
    Nuclear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add (hf a (by simp)) (ih (fun i hi => hf i (by simp [hi])))

end Nuclear

namespace Pivot

theorem nuclear {f : X ⟶ X} (hf : Pivot f) : Nuclear (f - 𝟙 X) := hf

theorem id : Pivot (𝟙 X) := by unfold Pivot; rw [sub_self]; exact Nuclear.zero

theorem comp {f g : X ⟶ X} (hf : Pivot f) (hg : Pivot g) : Pivot (f ≫ g) := by
  simpa [Pivot, Preadditive.sub_comp] using (hf.nuclear.comp g).add hg.nuclear

theorem inv {f : X ⟶ X} [IsIso f] (hf : Pivot f) : Pivot (CategoryTheory.inv f) := by
  simpa [Pivot, Preadditive.sub_comp] using (hf.nuclear.comp (CategoryTheory.inv f)).neg

theorem conjugate {f : X ⟶ X} (hf : Pivot f) (e : X ≅ Y) :
    Pivot (e.inv ≫ f ≫ e.hom) := by
  simpa [Pivot, Preadditive.sub_comp, Preadditive.comp_sub] using
    (hf.nuclear.comp e.hom).precomp e.inv

theorem sub {f g : X ⟶ X} (hf : Pivot f) (hg : Pivot g) : Nuclear (f - g) := by
  simpa using hf.nuclear.sub hg.nuclear

end Pivot

theorem pivot_id_add (f : X ⟶ X) : Pivot (𝟙 X + f) ↔ Nuclear f := by simp [Pivot]

/-! ## Nuclear mass bounds -/

local notation:max "E " x:max => ENNReal.ofReal (exp x)

private theorem E_mul (s t : ℝ) : E s * E t = E (s+t) := by
  simp [exp_add, ENNReal.ofReal_mul (exp_pos _).le]

theorem massCost_le_iff {f : X ⟶ Y} {t : ℝ} {M : ℝ≥0∞} :
    massCost f t ≤ M ↔ ∀ s : ℝ, 0 ≤ s → ocost f (-(t+s)) ≤ ENNReal.ofReal (exp (s/4)) * M := by
  simp only [massCost, iSup_le_iff]
  constructor <;> intro h s hs
  · have := mul_le_mul_right (h s hs) (E (s/4))
    rwa [← mul_assoc, E_mul, show s/4 + -s/4 = 0 by ring, exp_zero, ENNReal.ofReal_one, one_mul] at this
  · have := mul_le_mul_right (h s hs) (E (-s/4))
    rwa [← mul_assoc, E_mul, show -s/4 + s/4 = 0 by ring, exp_zero, ENNReal.ofReal_one, one_mul] at this

theorem ocost_le_massCost (f : X ⟶ Y) (t : ℝ) : ocost f (-t) ≤ massCost f t := by
  simpa using massCost_le_iff.mp (le_refl (massCost f t)) 0 le_rfl

@[simp] theorem massCost_zero (t : ℝ) : massCost (0 : X ⟶ Y) t = 0 := by simp [massCost]

@[simp] theorem massCost_neg (f : X ⟶ Y) (t : ℝ) : massCost (-f) t = massCost f t := by simp [massCost]

theorem massCost_mono (f : X ⟶ Y) : Monotone (massCost f) := by
  intro a b hab
  exact massCost_le_iff.mpr (fun s hs => (ocost_mono f (by linarith)).trans
    (massCost_le_iff.mp (le_refl (massCost f b)) s hs))

theorem massCost_shift (f : X ⟶ Y) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    massCost f (t+r) ≤ E (r/4) * massCost f t := by
  apply massCost_le_iff.mpr
  intro s hs
  rw [add_assoc, ← mul_assoc, E_mul, add_comm (s/4), ← add_div]
  exact massCost_le_iff.mp le_rfl _ (add_nonneg hr hs)

theorem massCost_add_shift (f g : X ⟶ Y) (t : ℝ) :
    massCost (f+g) t ≤ massCost f (t+1) + massCost g (t+1) := by
  apply massCost_le_iff.mpr
  intro s hs
  rw [mul_add]
  refine (ocost_add f g ?_).trans (add_le_add
    (massCost_le_iff.mp (le_refl _) s hs) (massCost_le_iff.mp (le_refl _) s hs))
  rw [show t+1+s = (t+s)+1 by ring]
  exact add_shift _

theorem massCost_add (f g : X ⟶ Y) (t : ℝ) :
    massCost (f+g) t ≤ 2 * (massCost f t + massCost g t) := by
  have h : E ((1:ℝ)/4) ≤ 2 := by
    have h₁ := add_one_le_exp (-((1:ℝ)/4))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h₁
    have : exp ((1:ℝ)/4) ≤ 2 := by linarith
    simpa using ENNReal.ofReal_le_ofReal this
  calc
    _ ≤ _ := massCost_add_shift _ _ _
    _ ≤ _ := add_le_add (massCost_shift _ _ zero_le_one) (massCost_shift _ _ zero_le_one)
    _ ≤ _ := by rw [← mul_add]; gcongr

theorem massCost_sub (f g : X ⟶ Y) (t : ℝ) :
    massCost (f-g) t ≤ 2 * (massCost f t + massCost g t) := by
  simpa [sub_eq_add_neg] using massCost_add f (-g) t

theorem massCost_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) (t v : ℝ) :
    massCost (f ≫ g) t ≤ massCost f (t+v) + ocost g v := by
  apply massCost_le_iff.mpr
  intro s hs
  rw [mul_add]
  have h : 1 ≤ E (s/4) := by simpa using ENNReal.ofReal_le_ofReal (one_le_exp (show 0 ≤ s/4 by positivity))
  rw [show -(t+s) = -(t+v+s)+v by ring]
  exact (ocost_comp _ _ _ _).trans (add_le_add
    (massCost_le_iff.mp le_rfl s hs) (le_mul_of_one_le_left' h))

theorem massCost_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) (t v : ℝ) :
    massCost (f ≫ g) t ≤ ocost f v + massCost g (t+v) := by
  apply massCost_le_iff.mpr
  intro s hs
  rw [mul_add]
  have h : 1 ≤ E (s/4) := by simpa using ENNReal.ofReal_le_ofReal (one_le_exp (show 0 ≤ s/4 by positivity))
  rw [show -(t+s) = v + -(t+v+s) by ring]
  exact (ocost_comp _ _ _ _).trans (add_le_add
    (le_mul_of_one_le_left' h) (massCost_le_iff.mp le_rfl s hs))

/-! ## Polynomial estimates -/

/-- Absorb an additional size parameter into a fixed exponential. -/
theorem growth_add_le_exp (q : Growth) {a : ℝ} (ha : 0 < a) :
    ∃ q' : Growth, ∀ t ≥ (0:ℝ), ∀ s ≥ (0:ℝ), q (t+s) ≤ exp (s/a) * q' t := by
  obtain ⟨n,H⟩ := q.power
  let c : ℝ := exp (1/a) * n.factorial * a^n
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨(2 + Growth.id)^n * Growth.const c, ?_⟩
  intro t ht s hs
  have hs' : (1+s)^n ≤ exp (s/a) * c := by
    have hh := pow_div_factorial_le_exp ((1+s)/a) (by positivity) n
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity), add_div, exp_add] at hh
    exact hh.trans_eq (by unfold c; ring)
  simp only [Growth.mul_apply, Growth.pow_apply, Growth.add_apply, Growth.two_apply,
    Growth.id_apply, max_eq_right ht, Growth.const_apply, abs_of_nonneg hc]
  calc
    _ ≤ _ := H (t+s) (by positivity)
    _ ≤ ((2+t)*(1+s))^n := by gcongr; nlinarith
    _ = (2+t)^n * (1+s)^n := mul_pow ..
    _ ≤ (2+t)^n * (exp (s/a) * c) := by gcongr
    _ = _ := by ring

/-- Smooth an allowance in the log shrinking parameter. -/
noncomputable def smooth (q : Growth) : Growth :=
  (growth_add_le_exp q (show (0:ℝ) < 4 by norm_num)).choose

theorem smooth_spec (q : Growth) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    q (t+s) ≤ exp (s/4) * smooth q t :=
  (growth_add_le_exp q (show (0:ℝ) < 4 by norm_num)).choose_spec t ht s hs

/-- Convert a polynomial bound on costs to a bound on nuclear mass with a new
allowance. `M` can absorb the number of summands or weights. -/
theorem massCost_smooth {f : X ⟶ Y} {q : Growth} {M : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s → ocost f (-s) ≤ M * ENNReal.ofReal (q s)) {t : ℝ} (ht : 0 ≤ t) :
    massCost f t ≤ M * ENNReal.ofReal (smooth q t) := by
  apply massCost_le_iff.mpr
  intro s hs
  rw [mul_left_comm, ← ENNReal.ofReal_mul (exp_pos _).le]
  exact (h _ (by positivity)).trans (by gcongr; exact smooth_spec _ ht hs)

theorem massCost_smooth' {f : X ⟶ Y} {q : Growth}
    (h : ∀ s : ℝ, 0 ≤ s → ocost f (-s) ≤ ENNReal.ofReal (q s)) {t : ℝ} (ht : 0 ≤ t) :
    massCost f t ≤ ENNReal.ofReal (smooth q t) := by
  simpa using massCost_smooth (f:=f) (q:=q) (M:=1) (by simpa) ht

theorem Nuclear.massCost_ne_top {f : X ⟶ Y} (hf : Nuclear f) (t : ℝ) : massCost f t ≠ ⊤ := by
  obtain ⟨q,h⟩ := hf
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((massCost_mono f (le_max_right 0 t)).trans (massCost_smooth' h (le_max_left ..)))

theorem tendsto_exp_neg_div_four_mul_growth (q : Growth) :
    Tendsto (fun s : ℝ => E (-s / 4) * ENNReal.ofReal (q s)) atTop (𝓝 0) := by
  obtain ⟨q',h⟩ := growth_add_le_exp q (show (0:ℝ) < 8 by norm_num)
  have h₀ : Tendsto (fun s : ℝ => exp (-(s / 8)) * q' 0) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun s : ℝ => s / 8) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const (q' 0)
  have h₁ : Tendsto (fun s : ℝ => ENNReal.ofReal (exp (-(s / 8)) * q' 0)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  rw [show -(s/8) = -s/4 + s/8 by ring, exp_add, mul_assoc]
  gcongr
  simpa using h 0 le_rfl s hs

variable {ι : Type*} {F : ι → (X ⟶ Y)} {l : Filter ι}

theorem tendsto_massCost_zero
    (uniform : ∃ q : Growth, ∀ᶠ i in l, ∀ s : ℝ, 0 ≤ s → ocost (F i) (-s) ≤ ENNReal.ofReal (q s))
    (h : ∀ t : ℝ, Tendsto (fun i => ocost (F i) t) l (𝓝 0)) :
    Tendsto (fun i => massCost (F i) 0) l (𝓝 0) := by
  obtain ⟨q,hq⟩ := uniform
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (ENNReal.tendsto_nhds_zero.mp (tendsto_exp_neg_div_four_mul_growth q) ε hε)
  filter_upwards [hq, ENNReal.tendsto_nhds_zero.mp (h (-a)) ε hε] with i hi hi'
  unfold massCost
  refine iSup_le (fun s => iSup_le (fun hs => ?_))
  rw [zero_add]
  rcases le_total a s with hle|hle
  · exact le_trans (mul_le_mul_right (hi s hs) _) (ha _ hle)
  · have : E (-s/4) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal
        (exp_le_one_iff.mpr (show -s/4 ≤ 0 by linarith))
    exact (mul_le_of_le_one_left' this).trans ((ocost_mono _ (by linarith)).trans hi')

theorem tendsto_massCost_of_zero
    (h : Tendsto (fun i => massCost (F i) 0) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => massCost (F i) t) l (𝓝 0) := by
  have h' : Tendsto (fun i => E (max t 0 / 4) * massCost (F i) 0) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := E (max t 0 / 4)) h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun i => zero_le) (fun i => ?_)
  exact (massCost_mono _ (show t ≤ 0 + max t 0 by simp)).trans
    (massCost_shift _ _ (le_max_right ..))

theorem tendsto_ocost_of_massCost
    (h : Tendsto (fun i => massCost (F i) 0) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => ocost (F i) t) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_massCost_of_zero h (-t)) (fun i => zero_le) (fun i => ?_)
  simpa using ocost_le_massCost (F i) (-t)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
