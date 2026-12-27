module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


namespace Ban

variable [P.Saturated] {X Y Z : Ban 𝕜 P}

namespace Space

variable (S : X.Space)

omit [P.Saturated] in
/-- A subspace of a subspace is closed in the ambient. -/
theorem closed_push_ι (T : S.obj.Space) :
    X.gauge.IsClosed (T.sub.push S.ι.hom) := by
  rw [Balls.IsClosed, Subobject.part_push]
  apply (Balls.closed_induced_iff (by simpa using S.closed) _).mp
  exact T.closed

omit [P.Saturated] in
theorem sub_push_ι (T : S.obj.Space) :
    (T.push S.ι).sub = T.sub.push S.ι.hom :=
  (S.closed_push_ι T).closure_eq

omit [P.Saturated] in
theorem part_push_ι (T : S.obj.Space) :
    (T.push S.ι).part = T.part.image S.ι.hom := by rw [part, sub_push_ι, Subobject.part_push]

@[simp] theorem pull_push_ι (T : S.obj.Space) : (T.push S.ι).pull S.ι = T := by
  apply ext
  rw [sub_pull, sub_push_ι, Subobject.pull_push_of_mono]

theorem push_pull_ι (R : X.Space) : (R.pull S.ι).push S.ι = S ⊓ R := by
  apply ext
  rw [sub_push_ι, sub_pull, Subobject.push_pull, image_ι, sub_inf]

omit [P.Saturated] in
theorem push_ι_le (T : S.obj.Space) : T.push S.ι ≤ S := by simpa using push_le_range S.ι T

omit [P.Saturated] in
@[simp] theorem push_ι_le_push_ι (T T' : S.obj.Space) :
    T.push S.ι ≤ T'.push S.ι ↔ T ≤ T' := by
  rw [push_le, sub_push_ι, Subobject.push_le_push_iff, sub_le_sub]

/-- Subspace correspondence. -/
def interval : S.obj.Space ≃o Set.Iic S where
  toFun T := ⟨T.push S.ι, S.push_ι_le T⟩
  invFun R := R.1.pull S.ι
  left_inv := pull_push_ι _
  right_inv R := Subtype.ext ((S.push_pull_ι _).trans (inf_eq_right.mpr R.2))
  map_rel_iff' := push_ι_le_push_ι _ _ _

@[simp] theorem interval_apply (T : S.obj.Space) : (S.interval T).1 = T.push S.ι := rfl
@[simp] theorem interval_symm_apply (R) : S.interval.symm R = R.1.pull S.ι := rfl

theorem range_lift (f : Y ⟶ X) (h) :
    range (S.lift f h) = (range f).pull S.ι := by
  rw [← pull_push_ι _ (range _), ← range_comp, lift_ι]

@[simp] theorem pull_self : S.pull S.ι = ⊤ :=
  top_unique (push_le_iff_le_pull.mp (S.push_ι_le _))

end Space

def factorRange (f : X ⟶ Y) : X ⟶ (range f).obj := (range f).lift f le_rfl

omit [P.Saturated] in
@[reassoc (attr := simp)] theorem factorRange_ι (f : X ⟶ Y) :
    factorRange f ≫ (range f).ι = f := Space.lift_ι _ _ _

@[simp] theorem ocost_factorRange (f : X ⟶ Y) (t : ℝ) : ocost (factorRange f) t = ocost f t :=
  Space.ocost_lift ..

@[simp] theorem range_factorRange (f : X ⟶ Y) : range (factorRange f) = ⊤ := by
  rw [factorRange, Space.range_lift, Space.pull_self]

omit [P.Saturated] in
@[simp] theorem range_id (X : Ban 𝕜 P) : range (𝟙 X) = ⊤ := by
  rw [← Space.push_top, Space.push_id]

/-- Rank as the asymptotic slope of the cost. -/
theorem ocost_limit (f : X ⟶ Y) :
    Tendsto (fun t => ocost f (-t) / ENNReal.ofReal t) atTop (𝓝 (rk f)) := by
  simpa only [ocost_factorRange] using! ocost_limit_dense (factorRange f) (by
    rw [← part_range, range_factorRange, Space.part_top])

/-- Shift estimate for operator cost. -/
theorem ocost_shrink (f : X ⟶ Y) (t r : ℝ) :
    ocost f t ≤ ocost f (t+r) + rk f * ENNReal.ofReal (1+r) := by
  have := ocost_comp (factorRange f) (𝟙 _) (t+r) (-r)
  rw [Category.comp_id, add_neg_cancel_right, ocost_factorRange, ocost_factorRange] at this
  exact this.trans (add_le_add le_rfl (ocost_id_shrink _ _))

theorem rk_le_source (f : X ⟶ Y) : rk f ≤ X.rank := by
  rw [← (ocost_limit f).limsup_eq]
  exact limsup_ocost_le_source f

theorem rk_le_of_ocost_le {W : Ban 𝕜 P} {f : X ⟶ Y} {g : Z ⟶ W}
    (h : ∀ t, ocost f t ≤ ocost g t) : rk f ≤ rk g :=
  le_of_tendsto_of_tendsto' (ocost_limit f) (ocost_limit g)
    (fun _ => ENNReal.div_le_div_right (h _) _)

theorem rk_eq_of_ocost_eq {W : Ban 𝕜 P} {f : X ⟶ Y} {g : Z ⟶ W}
    (h : ∀ t, ocost f t = ocost g t) : rk f = rk g :=
  le_antisymm (rk_le_of_ocost_le fun t => (h t).le) (rk_le_of_ocost_le fun t => (h t).ge)

@[simp] theorem rk_id (X : Ban 𝕜 P) : rk (𝟙 X) = X.rank :=
  tendsto_nhds_unique (ocost_limit _) (ocost_limit_dense _ (by
    rw [← part_range, range_id, Space.part_top]))

namespace Space

@[simp] theorem rank_top : (⊤ : X.Space).rank = X.rank := by
  simpa [rk] using rk_id X

@[simp] theorem rk_lift (S : X.Space) (f : Y ⟶ X) (h) :
    rk (S.lift f h) = rk f := rk_eq_of_ocost_eq (S.ocost_lift f h)

@[simp] theorem rk_comp_ι (S : X.Space) (f : Y ⟶ S.obj) :
    rk (f ≫ S.ι) = rk f := rk_eq_of_ocost_eq (S.ocost_comp_ι f)

@[simp] theorem rank_push_ι (S : X.Space) (T : S.obj.Space) :
    (T.push S.ι).rank = T.rank := by
  rw [← range_ι_comp, ← rk, rk_comp_ι, rk_ι]

@[gcongr] theorem rank_mono {S T : X.Space} (h : S ≤ T) : S.rank ≤ T.rank := by
  rw [← rk_ι, ← inclusion_ι h, rk_comp_ι]
  exact rk_le _

theorem rank_push_le (S : X.Space) (f : X ⟶ Y) : (S.push f).rank ≤ S.rank := by
  rw [← range_ι_comp, ← rk]
  exact rk_le_source _

end Space

theorem rk_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) : rk (f ≫ g) ≤ rk f := by
  rw [rk, range_comp]
  exact Space.rank_push_le ..

theorem rk_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) : rk (f ≫ g) ≤ rk g := by
  rw [rk, rk, range_comp]
  exact Space.rank_mono (Space.push_le_range ..)

theorem rk_iso_comp (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) :
    rk (f ≫ g) = rk g :=
  le_antisymm (rk_comp_le_right _ _) (by simpa using rk_comp_le_right (inv f) (f ≫ g))

theorem rk_comp_iso (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    rk (f ≫ g) = rk f :=
  le_antisymm (rk_comp_le_left _ _) (by simpa using rk_comp_le_left (f ≫ g) (inv g))

theorem rk_iso (f : X ⟶ Y) [IsIso f] : rk f = Y.rank := by
  simpa using rk_iso_comp f (𝟙 Y)

theorem rank_iso (e : X ≅ Y) : X.rank = Y.rank := by
  rw [← rk_id, ← rk_comp_iso _ e.hom, Category.id_comp, rk_iso]

theorem rank_iso_hom (e : X.obj ≅ Y.obj) : X.rank = Y.rank :=
  rank_iso (X := X.real) (Y := Y.real) (isoOf e)

omit [P.Saturated] in
theorem isZero_iff (X : Ban 𝕜 P) : IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun h => congrArg Hom.hom h, fun h => hom_ext h⟩

@[simp] theorem rk_zero : rk (0 : X ⟶ Y) = 0 :=
  tendsto_nhds_unique (ocost_limit _) (by simp)

@[simp] theorem rk_neg (f : X ⟶ Y) : rk (-f) = rk f :=
  rk_eq_of_ocost_eq (ocost_neg _)

@[simp] theorem rk_eq_zero {f : X ⟶ Y} : rk f = 0 ↔ f = 0 := by
  refine ⟨fun h => ocost_sep _ fun t => bot_unique ?_, fun h => h ▸ rk_zero⟩
  refine ge_of_tendsto (ocost_tendsto f) (.of_forall fun s => ?_)
  simpa [h] using ocost_shrink f t (s-t)

theorem rank_zero_iff : X.rank = 0 ↔ IsZero X := by rw [← rk_id, rk_eq_zero, IsZero.iff_id_eq_zero]

theorem Space.rank_zero_iff (S : X.Space) : S.rank = 0 ↔ S = ⊥ := by
  rw [← S.rk_ι, rk_eq_zero, ← range_eq_bot_iff, S.range_ι]

@[simp] theorem Space.rank_bot : (⊥ : X.Space).rank = 0 := (rank_zero_iff _).mpr rfl

theorem ocost_limit_shift (f : X ⟶ Y) (c : ℝ) :
    Tendsto (fun t => ocost f (c-t) / ENNReal.ofReal t) atTop (𝓝 (rk f)) := by
  have h : Tendsto (fun t => t - c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h' : Tendsto (fun t => ENNReal.ofReal (1 - c / t)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := c)).div_atTop (tendsto_id (x := atTop))
    simpa using ENNReal.tendsto_ofReal (this.const_sub 1)
  have hh := ENNReal.Tendsto.mul ((ocost_limit f).comp h) (.inr ENNReal.one_ne_top)
    h' (.inl one_ne_zero)
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop c] with t ht hc
  have hp := sub_pos.mpr hc
  rw [Function.comp_apply, neg_sub, show 1 - c/t = (t-c)/t by rw [sub_div, div_self ht.ne'],
      ENNReal.ofReal_div_of_pos ht, ← mul_div_assoc, ENNReal.div_mul_cancel (by positivity)
        ENNReal.ofReal_ne_top]

theorem rk_add_le (f g : X ⟶ Y) : rk (f + g) ≤ rk f + rk g := by
  let c := Real.log (1/2)
  refine le_of_tendsto_of_tendsto' (ocost_limit _) ((ocost_limit_shift f c).add
    (ocost_limit_shift g c)) (fun t => ?_)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right (ocost_add _ _ ?_) _
  dsimp only [c]
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
  exact le_of_eq (by ring)

theorem rk_sub_le (f g : X ⟶ Y) : rk (f - g) ≤ rk f + rk g := by
  simpa [sub_eq_add_neg] using rk_add_le f (-g)

theorem rk_sum_le {I : Type*} (f : I → (X ⟶ Y)) (s : Finset I) :
    rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [hi] using (rk_add_le (f i) (∑ j ∈ s, f j)).trans (add_le_add le_rfl ih)

namespace Space

open Real

private theorem approx_sup {I : Sort*} [Nonempty I] (S : X.Space) (T : I → X.Space)
    {d : ℝ≥0∞} (hd : ∀ i, (T i).rank ≤ d) {t : ℝ} (ht : 0 < t) :
    S.rank * ENNReal.ofReal t ≤
      h (S.part ⊓ X.ball 1) ((⨆ i, (T i).part) + X.ball (exp (-t-1))) +
      d * ENNReal.ofReal (t+3) := by
  have lower : S.rank * ENNReal.ofReal t ≤ h (S.part ⊓ X.ball 1) (X.ball (exp (-t))) := by
    rw [← S.image_ball, h_image]
    simpa using! h_ball_lower S.obj zero_lt_one (exp_pos (-t))
  refine lower.trans ((h_triangle_inf ..).trans (add_le_add le_rfl ?_))
  rw [Part.iSup_add, inf_iSup_eq, h_iSup]
  refine iSup_le fun i => ?_
  let r := exp (-t-1)
  have hr : 0 < r := exp_pos _
  have two : 1+1 ≤ exp 1 := add_one_le_exp _
  have join : X.ball r + X.ball r ≤ X.ball (exp (-t)) := by
    refine (X.gauge.add_ball hr.le hr.le).trans (X.gauge.ball_mono ?_)
    simpa only [r, mul_add, mul_one, ← exp_add, sub_add_cancel] using
      mul_le_mul_of_nonneg_left two hr.le
  have cover : (S.part ⊓ X.ball 1) ⊓ ((T i).part + X.ball r) ≤
      ((T i).part ⊓ X.ball (exp 1)) + X.ball r := by
    intro U x hx
    refine (Part.add_apply ..).mpr (((Part.add_apply ..).mp hx.2).mono ?_)
    rintro V a ⟨y,z,hy,hz,e⟩
    refine ⟨y,z,⟨hy, ?_⟩,hz,e⟩
    have h := X.gauge.sub_mem zero_le_one hr.le ((X.ball 1).res a hx.1.2) hz
    rw [← e, add_sub_cancel_right] at h
    have : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact X.gauge.mono_mem ((add_le_add le_rfl this).trans two) h
  refine (h_mono cover join).trans ((h_add_add_le ..).trans ?_)
  rw [h_self, add_zero, ← image_ball, h_image, ← obj_ball]
  have e : exp (-(t+2)) * exp 1 = r := by rw [← exp_add]; dsimp [r]; congr 1; ring
  have g := ocost_id_shrink (T i).obj (t+2)
  rw [ocost_scaled_preimage _ _ (exp_pos 1), e, show 1+(t+2)=t+3 by ring] at g
  exact g.trans (mul_le_mul_left (hd i) _)

end Space

/-- Comparing slopes with a bounded additive error. -/
theorem slope_le {d e c : ℝ≥0∞} {a : ℝ} (hc : c ≠ ⊤)
    (h : ∀ᶠ t in atTop, d * ENNReal.ofReal t ≤ c + e * ENNReal.ofReal (t+a)) :
    d ≤ e := by
  have h₁ : Tendsto (fun t => ENNReal.ofReal (1 + a / t)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := a)).div_atTop (tendsto_id (x := atTop))
    simpa using ENNReal.tendsto_ofReal (this.const_add 1)
  have h₂ : Tendsto (fun t => c / ENNReal.ofReal t) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div tendsto_const_nhds (.inr ENNReal.top_ne_zero)
      ENNReal.tendsto_ofReal_atTop (.inr hc)
  have hf := h₂.add (ENNReal.Tendsto.const_mul (a := e) h₁ (.inl one_ne_zero))
  rw [mul_one, zero_add] at hf
  refine ge_of_tendsto hf ?_
  filter_upwards [eventually_gt_atTop 0, h] with t ht hh
  rw [show 1 + a/t = (t+a)/t by rw [add_div, div_self ht.ne'],
      ENNReal.ofReal_div_of_pos ht, ← mul_div_assoc, ← ENNReal.add_div,
      ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top)]
  exact hh

namespace Space

/-- Rank continuity on directed joins. -/
theorem rank_iSup {I : Sort*} (T : I → X.Space) (hd : Directed (· ≤ ·) T) :
    (⨆ i, T i).rank = ⨆ i, (T i).rank := by
  cases isEmpty_or_nonempty I
  · rw [iSup_of_empty, iSup_of_empty, rank_bot]; rfl
  refine le_antisymm ?_ (iSup_le fun i => rank_mono (le_iSup T i))
  refine slope_le (a := 3) ENNReal.zero_ne_top ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  refine (approx_sup _ T (fun i => le_iSup (fun i => (T i).rank) i) ht).trans
    (add_le_add (le_of_eq (h_eq_zero.mpr ?_)) le_rfl)
  rw [part_iSup T hd]
  exact inf_le_left.trans (X.gauge.cl_le _ (Real.exp_pos _))

/-- Comparing rank bounds via approximation. It suffices to have
one pair of spaces for each target precision, with the respective bounds. -/
theorem le_of_approx {d e c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hyp : ∀ ε > 0, ∃ S T : X.Space, d ≤ S.rank ∧ T.rank ≤ e ∧
      h (S.part ⊓ X.ball 1) (T.part + X.ball ε) ≤ c) : d ≤ e := by
  refine slope_le (a := 3) hc ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  obtain ⟨S,T,hS,hT,hc⟩ := hyp _ (Real.exp_pos (-t-1))
  have g := approx_sup S (fun _ : Unit => T) (fun _ => hT) ht
  rw [iSup_const] at g
  exact (mul_le_mul_left hS _).trans (g.trans (add_le_add hc le_rfl))

end Space
theorem ocost_lower (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ ε > 0, ∀ᶠ t : ℝ in atTop, ENNReal.ofReal (ε*t) ≤ ocost f (-t) := by
  have h : 0 < rk f := pos_iff_ne_zero.mpr (mt rk_eq_zero.mp hf)
  obtain ⟨ε, hε, hε', hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  refine ⟨ε, ENNReal.ofReal_pos.mp hε', ?_⟩
  filter_upwards [eventually_gt_atTop 0, (ocost_limit f).eventually (lt_mem_nhds hr)] with t ht g
  rw [ENNReal.ofReal_mul hε,
      ← ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top)]
  exact g.le

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
