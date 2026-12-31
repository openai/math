module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Anchor
public import OAI.NumberTheory.Langlands.Profile.Zoom
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Operations on gentle profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open Filter Topology Real

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K]
variable {q : LieQuotient K} {F G : Profile K} {A H L : ℝ}

omit [BorelSpace K] [IsTopologicalGroup K] in
lemma EdgeShape.onLevel (h : EdgeShape q H L F) : OnLevel q F := by
  intro x y hxy
  have h1 : x.1 = y.1 := congrArg (Prod.fst (β := q.G)) hxy
  have h2 : q.proj x.2 = q.proj y.2 := congrArg Prod.snd hxy
  have := h.lip x (x⁻¹ * y) 0 (by simp [h2, LieAlg.exp_zero])
  symm
  simpa [h1, sub_eq_zero] using this

omit [BorelSpace K] in
lemma EdgeShape.continuous (h : EdgeShape q H L F) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let a (y : TimeGroup K) := x⁻¹ * y
  have ha : Tendsto a (𝓝 x) (𝓝 1) := by
    simpa [a] using (show Continuous a by unfold a; fun_prop).tendsto x
  have hb : Tendsto (fun y ↦ q.proj (a y).2) (𝓝 x) (𝓝 1) := by
    have hc : Continuous q.proj := map_continuous _
    simpa [Function.comp_def] using ((hc.tendsto _).comp ((continuous_snd.tendsto _).comp ha))
  have ht : Tendsto (fun y ↦ (a y).1.toAdd) (𝓝 x) (𝓝 0) :=
    (show Continuous (fun z : TimeGroup K ↦ z.1.toAdd) by fun_prop).continuousAt.tendsto.comp ha
  have Ht : Tendsto (fun y ↦ H * exp L * (|(a y).1.toAdd| + ‖LieAlg.log (q.proj (a y).2)‖))
      (𝓝 x) (𝓝 0) := by
    simpa using (ht.abs.add (LieAlg.tendsto_log.comp hb).norm).const_mul (H * exp L)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ Ht)
  filter_upwards [hb.eventually LieAlg.eventually_exp_log] with y hy
  simpa [a] using h.lip x (a y) _ hy.symm

namespace GentleAt

omit [BorelSpace K] [IsTopologicalGroup K] in
lemma onLevel (h : GentleAt q F) : OnLevel q F := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.onLevel

omit [BorelSpace K] in
lemma continuous (h : GentleAt q F) : Continuous F := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.continuous

omit [BorelSpace K] [IsTopologicalGroup K] in
lemma mono (h : GentleAt q F) {r} (le : q ≤ r) : GentleAt r F := by
  obtain ⟨A, H, L, h⟩ := h
  let φ := LieQuotient.projOfLE le
  let f : LieAlg r.G →L[ℝ] LieAlg q.G := ⟨(LieAlg.map φ).toLinearMap, LieAlg.continuous_map φ⟩
  have he : H ≤ H * (1 + ‖f‖) :=
    le_mul_of_one_le_right h.height_nonneg (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨A, _, L, ⟨h.height_nonneg.trans he, h.one_le_lip,
    fun x ↦ (h.height x).trans he, ?_⟩, h.one_le, h.region⟩
  intro x y X hy
  have hh : q.proj y.2 = LieAlg.exp (f X) := by
    change _ = LieAlg.exp (LieAlg.map φ X)
    rw [LieAlg.exp_map, ← hy]
    exact (LieQuotient.projOfLE_proj ..).symm
  refine (h.lip _ _ _ hh).trans ?_
  rw [mul_right_comm H (1 + ‖f‖), mul_assoc (H * exp L)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.height_nonneg (exp_pos _).le)
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) (by simp))
    ((f.le_opNorm _).trans (by gcongr; simp))


section
omit [IsTopologicalGroup K] [BorelSpace K]

lemma zero (q : LieQuotient K) : GentleAt q 0 :=
  (EdgeShape.zero q le_rfl le_rfl).gentleAt

lemma jointly (h : GentleAt q F) (g : GentleAt q G) :
    ∃ A H L, Bound q A H L F ∧ Bound q A H L G := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, g⟩ := g
  exact ⟨_, _, _, h.mono (le_max_left ..) (le_max_left ..) (le_max_left ..),
    g.mono (le_max_right ..) (le_max_right ..) (le_max_right ..)⟩

lemma add (h : GentleAt q F) (g : GentleAt q G) : GentleAt q (F + G) := by
  obtain ⟨_, _, _, h, g⟩ := h.jointly g
  exact (h.add g).gentleAt

lemma sup (h : GentleAt q F) (g : GentleAt q G) : GentleAt q (F ⊔ G) := by
  obtain ⟨_, _, _, h, g⟩ := h.jointly g
  exact (h.sup g).gentleAt

lemma inf (h : GentleAt q F) (g : GentleAt q G) : GentleAt q (F ⊓ G) := by
  obtain ⟨_, _, _, h, g⟩ := h.jointly g
  exact (h.inf g).gentleAt

lemma sub (h : GentleAt q F) (g : GentleAt q G) : GentleAt q (F - G) := by
  obtain ⟨_, _, _, h, g⟩ := h.jointly g
  exact (h.sub g).gentleAt

lemma smul (h : GentleAt q F) (r : ℝ≥0) : GentleAt q (r • F) := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.smul r).gentleAt

end
end GentleAt

lemma EdgeShape.left (h : EdgeShape q H L F) (z : TimeGroup K) : EdgeShape q H L (F.left z) where
  height_nonneg := h.height_nonneg
  one_le_lip := h.one_le_lip
  height _ := h.height _
  lip x y X hh := by simpa [mul_assoc] using h.lip (z⁻¹ * x) y X hh

omit [IsTopologicalGroup K] [BorelSpace K] in
lemma EdgeShape.lip' (h : EdgeShape q H L F) (x y : TimeGroup K) (X : LieAlg q.G)
    (hh : q.proj y.2 = LieAlg.exp X) :
    |F (y * x) - F x| ≤ H * Real.exp L * (|y.1.toAdd| + ‖X‖) := by
  have h' := h.lip x (x⁻¹ * y * x) (LieAlg.Ad (q.proj x.2)⁻¹ X)
    (by simp [LieAlg.exp_Ad, hh])
  have he : (x⁻¹ * (y * x)).1.toAdd = y.1.toAdd := by simp
  simpa only [he, LieAlg.norm_Ad, mul_assoc, mul_inv_cancel_left] using h'

lemma EdgeShape.check (h : EdgeShape q H L F) : EdgeShape q H L F.check where
  height_nonneg := h.height_nonneg
  one_le_lip := h.one_le_lip
  height _ := h.height _
  lip x y X hh := by simpa using h.lip' x⁻¹ y⁻¹ (-X) (by simp [LieAlg.exp_neg, hh])

lemma Bound.check (h : Bound q A H L F) : Bound q A H L F.check where
  toEdgeShape := h.toEdgeShape.check
  one_le := h.one_le
  region x hx := by simpa using h.region x⁻¹ hx

lemma Bound.left (h : Bound q A H L F) (z : TimeGroup K) :
    Bound q (A * exp |z.1.toAdd|) H L (F.left z) where
  toEdgeShape := h.toEdgeShape.left z
  one_le := one_le_mul_of_one_le_of_one_le h.one_le (one_le_exp (abs_nonneg _))
  region x hx := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.region (z⁻¹ * x) hx) (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    exact le_trans (le_of_eq (by simp)) (abs_add_le ..)

private lemma right_eq (F : Profile K) (z : TimeGroup K) :
    F.right z = (F.check.left z⁻¹).check := by ext; simp

lemma EdgeShape.right (h : EdgeShape q H L F) (z : TimeGroup K) : EdgeShape q H L (F.right z) := by
  rw [right_eq]; exact (h.check.left _).check

lemma Bound.right (h : Bound q A H L F) (z : TimeGroup K) :
    Bound q (A * exp |z.1.toAdd|) H L (F.right z) := by
  rw [right_eq]; simpa using (h.check.left z⁻¹).check

private lemma dw (a b : ℝ) : exp a - exp b ≤ exp a * (a - b) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b - a)) (exp_pos a).le
  rw [← exp_add, add_sub_cancel] at h
  linarith

omit [IsTopologicalGroup K] [BorelSpace K] in
private lemma step (h : Bound q A H L F) (x y : TimeGroup K) (s d : ℝ)
    (hs : |s| ≤ 1) (hd : |x.1.toAdd - y.1.toAdd| ≤ d)
    (hxy : F x - F y ≤ H * exp L * d) :
    exp (s * x.1.toAdd) * F x - exp (s * y.1.toAdd) * F y ≤ 2*A*H * exp L * d := by
  have half (t) : s * t ≤ |t| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
  have hA : 0 ≤ A := zero_le_one.trans h.one_le
  have hH := h.height_nonneg
  have hd' : 0 ≤ d := (abs_nonneg _).trans hd
  rcases (F.nonneg_apply x).eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact (sub_nonpos.mpr (mul_nonneg (exp_pos _).le (F.nonneg _))).trans (by positivity)
  have hb := (exp_le_exp.mpr (half _)).trans (h.region x hp)
  calc
    _ = exp (s * x.1.toAdd) * (F x - F y) +
        (exp (s * x.1.toAdd) - exp (s * y.1.toAdd)) * F y := by ring
    _ ≤ A * (H * exp L * d) + (A * d) * (H * exp L) := by
      refine add_le_add (mul_le_mul_of_nonneg hb hxy (by positivity) (by positivity)) ?_
      refine mul_le_mul ((dw ..).trans ?_) ((h.height y).trans (le_mul_of_one_le_right hH
        (one_le_exp (zero_le_one.trans h.one_le_lip)))) (F.nonneg _) (by positivity)
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg hb ((half _).trans hd) (exp_pos _).le hd'
    _ = _ := by ring


omit [IsTopologicalGroup K] in
lemma Bound.weight (h : Bound q A H L F) {s} (hs : |s| ≤ 1) :
    Bound q A (2*A*H) L (F.weight s) := by
  have ha : 0 ≤ A := zero_le_one.trans h.one_le
  have hh := h.height_nonneg
  refine ⟨⟨by positivity, h.one_le_lip, fun x ↦ ?_, ?_⟩, h.one_le, fun x hx ↦
    h.region x (pos_of_mul_pos_right hx (exp_pos _).le)⟩
  · rw [Profile.weight_apply]
    rcases (F.nonneg_apply x).eq_or_lt with he | hp
    · rw [← he, mul_zero]; positivity
    refine mul_le_mul ?_ (h.height _) hp.le (by positivity)
    apply le_trans _ (le_trans (h.region x hp) (by linarith))
    exact exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs))
  · intro x y X he
    have ht : |(x*y).1.toAdd - x.1.toAdd| ≤ |y.1.toAdd| + ‖X‖ := by simp
    have hp := h.lip x y X he
    exact abs_sub_le_iff.mpr ⟨step h _ _ _ _ hs ht (abs_le.mp hp).2,
      step h _ _ _ _ hs (by rwa [abs_sub_comm]) (by linarith [(abs_le.mp hp).1])⟩

lemma Bound.dual (h : Bound q A H L F) : Bound q A (2*A*H) L F.dual :=
  (h.weight (s := 1) (by simp)).check

omit [IsTopologicalGroup K] in
lemma Bound.signal (h : Bound q A H L F) : Bound q A (2*A*H) L F.signal :=
  h.weight (by norm_num)

namespace GentleAt

lemma dual (h : GentleAt q F) : GentleAt q F.dual := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.dual.gentleAt

lemma check (h : GentleAt q F) : GentleAt q F.check := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.check.gentleAt

lemma left (h : GentleAt q F) (z : TimeGroup K) : GentleAt q (F.left z) := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.left z).gentleAt

lemma right (h : GentleAt q F) (z : TimeGroup K) : GentleAt q (F.right z) := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.right z).gentleAt

lemma zoom (h : GentleAt q F) (z : TimeGroup K) : GentleAt q (F.zoom z) :=
  (h.left z).smul _

lemma dual_iff : GentleAt q F.dual ↔ GentleAt q F :=
  ⟨fun h ↦ by simpa using h.dual, dual⟩

end GentleAt

namespace Gentle

omit [BorelSpace K] in
lemma continuous (h : Gentle F) : Continuous F := h.choose_spec.continuous

lemma dual (h : Gentle F) : Gentle F.dual :=
  h.choose_spec.dual.gentle

lemma check (h : Gentle F) : Gentle F.check :=
  h.choose_spec.check.gentle

lemma left (h : Gentle F) (z : TimeGroup K) : Gentle (F.left z) :=
  (h.choose_spec.left z).gentle

lemma right (h : Gentle F) (z : TimeGroup K) : Gentle (F.right z) :=
  (h.choose_spec.right z).gentle

lemma zoom (h : Gentle F) (z : TimeGroup K) : Gentle (F.zoom z) :=
  (h.choose_spec.zoom z).gentle

lemma dual_iff : Gentle F.dual ↔ Gentle F :=
  ⟨fun h ↦ by simpa using h.dual, dual⟩

omit [BorelSpace K]

omit [IsTopologicalGroup K] in
lemma smul (h : Gentle F) (r : ℝ≥0) : Gentle (r • F) := (h.choose_spec.smul r).gentle

variable [CompactSpace K]

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma zero : Gentle (0 : Profile K) := (GentleAt.zero ⊥).gentle

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma eventually (h : Gentle F) : ∀ᶠ q in atTop, GentleAt q F :=
  (eventually_ge_atTop _).mono fun _ hq ↦ h.choose_spec.mono hq

lemma add (h : Gentle F) (g : Gentle G) : Gentle (F + G) := by
  obtain ⟨_, h, g⟩ := (h.eventually.and g.eventually).exists
  exact (h.add g).gentle

lemma sup (h : Gentle F) (g : Gentle G) : Gentle (F ⊔ G) := by
  obtain ⟨_, h, g⟩ := (h.eventually.and g.eventually).exists
  exact (h.sup g).gentle

lemma inf (h : Gentle F) (g : Gentle G) : Gentle (F ⊓ G) := by
  obtain ⟨_, h, g⟩ := (h.eventually.and g.eventually).exists
  exact (h.inf g).gentle

lemma sub (h : Gentle F) (g : Gentle G) : Gentle (F - G) := by
  obtain ⟨_, h, g⟩ := (h.eventually.and g.eventually).exists
  exact (h.sub g).gentle

end Gentle

end OAI.NumberTheory.Langlands.BlochKato.TP
