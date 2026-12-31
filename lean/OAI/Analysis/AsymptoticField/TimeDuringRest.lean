module

public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.Offset

/-!
# Pegging the time during a rest

For a process resting on the interval near endpoints a,b,
extend by clamping the time to [a,b]. The clamp can be smoothed
without changing the extended process. In particular, this preserves
regularity (including joint near-internality).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set Filter
open scoped Topology

variable [Scale] {a b : 𝓡}

/-! ## Smooth clips -/

/-- Smooth rounding at the toe: like `max a`, unchanged outside (a,l). -/
def ctoe (a l t : 𝓡) := a + cramp a (l - a) t * (t - a)

namespace ctoe
variable {l t : 𝓡}

theorem reg (a l) : Regular (ctoe a l) :=
  (RegularOn.const _).add ((cramp.reg _ _).mul (RegularOn.id.sub (.const _)))

theorem left (h : a < l) (ht : t ≤ a) : ctoe a l t = a := by
  rw [ctoe, cramp.left (sub_pos.mpr h) ht, zero_mul, add_zero]

theorem right (h : a < l) (ht : l ≤ t) : ctoe a l t = t := by
  rw [ctoe, cramp.right (sub_pos.mpr h) (by simpa using ht), one_mul, add_sub_cancel]

theorem lower (h : a < l) (t) : a ≤ ctoe a l t := by
  rcases le_total t a with ht | ht
  · exact (left h ht).ge
  · exact le_add_of_nonneg_right (mul_nonneg (cstep_nonneg _) (sub_nonneg.mpr ht))

theorem upper (h : a < l) (t) : ctoe a l t ≤ max a t := by
  rcases le_total t a with ht | ht
  · exact le_max_of_le_left (left h ht).le
  · exact le_max_of_le_right (le_sub_iff_add_le'.mp
      (mul_le_of_le_one_left (sub_nonneg.mpr ht) (cstep_le_one _)))

theorem early (h : a < l) (ht : t ≤ l) : ctoe a l t ∈ Icc a l :=
  ⟨lower h _, (upper h _).trans (max_le h.le ht)⟩

theorem pull (h : a < l) (ht : l ≤ ctoe a l t) : ctoe a l t = t :=
  right h ((le_max_iff.mp (ht.trans (upper h _))).resolve_left h.not_ge)

theorem monotone (h : a < l) : Monotone (ctoe a l) := by
  intro x y hxy
  rcases le_total x a with hx | hx
  · exact (left h hx).trans_le (lower h y)
  exact add_le_add le_rfl (mul_le_mul (cramp.monotone (sub_nonneg.mpr h.le) hxy)
    (sub_le_sub_right hxy a) (sub_nonneg.mpr hx) (cstep_nonneg _))

theorem offset {r : ℝ} (hl : a < l) (hr : 0 < r) (rl : r ≤ ‖l - a‖) :
    CJetOffset {v | ‖v‖ ≤ r} (ctoe a l) t r := by
  rcases lt_or_ge t a with h | h
  · exact ((CJetOffset.const a).mono hr.le).congr
      (eventually_of_mem (ge_mem_nhds h) fun _ hx => left hl hx)
  rcases lt_or_ge l t with g | g
  · exact (CJetOffset.id_box t hr.le).congr
      (eventually_of_mem (le_mem_nhds g) fun _ hx => right hl hx)
  have d := norm_mono (sub_nonneg.mpr h) (sub_le_sub_right g a)
  have j := ((cramp.jetNorm (a := a) le_rfl).mul
    (((CJetOffset.id_box t (hr.le.trans rl)).sub_const a).cjet d)).toOffset
  rw [one_mul] at j
  exact (j.const_add a).narrow hr rl (div_mul_cancel₀ _ (hr.trans_le rl).ne').le

end ctoe

/-- Smooth clip to [a,b], unchanged on [l,u]. -/
def cclip (a l u b t : 𝓡) := -ctoe (-b) (-u) (-(ctoe a l t))

namespace cclip
variable {l u t : 𝓡}

theorem reg (a l u b) : Regular (cclip a l u b) :=
  ((ctoe.reg _ _).after (ctoe.reg _ _).neg).neg

theorem mem (hl : a < l) (hu : u < b) (h : a ≤ b) (t) :
    cclip a l u b t ∈ Icc a b :=
  ⟨le_neg.mpr ((ctoe.upper (neg_lt_neg hu) _).trans
    (max_le (neg_le_neg h) (neg_le_neg (ctoe.lower hl t)))),
    neg_le.mpr (ctoe.lower (neg_lt_neg hu) _)⟩

theorem fix (hl : a < l) (hu : u < b) (ht : t ∈ Icc l u) :
    cclip a l u b t = t := by
  rw [cclip, ctoe.right hl ht.1, ctoe.right (neg_lt_neg hu) (neg_le_neg ht.2), neg_neg]

theorem pull (hl : a < l) (hu : u < b) (ht : cclip a l u b t ∈ Icc l u) :
    cclip a l u b t = t := by
  have e : cclip a l u b t = ctoe a l t := by
    rw [cclip, ctoe.pull (neg_lt_neg hu) (neg_le.mp ht.2), neg_neg]
  rw [e] at ht ⊢
  exact ctoe.pull hl ht.1

theorem monotone (hl : a < l) (hu : u < b) : Monotone (cclip a l u b) :=
  fun _ _ h => neg_le_neg (ctoe.monotone (neg_lt_neg hu) (neg_le_neg (ctoe.monotone hl h)))

theorem le_iff (hl : a < l) (hu : u < b) {z} (hz : z ∈ Icc l u) :
    z ≤ cclip a l u b t ↔ z ≤ t := by
  constructor
  · intro ht
    by_contra! h
    have e := le_antisymm ((monotone hl hu h.le).trans_eq (fix hl hu hz)) ht
    have p := pull hl hu (e.symm ▸ hz)
    exact h.ne (p.symm.trans e)
  · exact fun ht => (fix hl hu hz).symm.trans_le (monotone hl hu ht)

theorem left (hl : a < l) (hu : u < b) (h : a ≤ u) (ht : t ≤ a) :
    cclip a l u b t = a := by
  rw [cclip, ctoe.left hl ht, ctoe.right (neg_lt_neg hu) (neg_le_neg h), neg_neg]

theorem right (hl : a < l) (hu : u < b) (h : l ≤ b) (ht : b ≤ t) :
    cclip a l u b t = b := by
  rw [cclip, ctoe.right hl (h.trans ht), ctoe.left (neg_lt_neg hu) (neg_le_neg ht), neg_neg]

theorem offset {r : ℝ} (hl : a < l) (hu : u < b) (hr : 0 < r)
    (rl : r ≤ ‖l - a‖) (ru : r ≤ ‖b - u‖) :
    CJetOffset {v | ‖v‖ ≤ r} (cclip a l u b) t r :=
  ((ctoe.offset hl hr rl).neg.feedOffset
    (ctoe.offset (neg_lt_neg hu) hr (by rwa [neg_sub_neg]))).neg

theorem jetNorm {r : ℝ} (hl : a < l) (hu : u < b) (h : a ≤ b)
    (hr : 0 < r) (rl : r ≤ ‖l - a‖) (ru : r ≤ ‖b - u‖) (hr' : r ≤ max ‖a‖ ‖b‖) :
    JetBound {v | ‖v‖ ≤ r} (cclip a l u b) t (max ‖a‖ ‖b‖) := by
  obtain ⟨ha, hb⟩ := mem hl hu h t
  exact ((offset hl hu hr rl ru).mono hr').cjet (by
    rcases (le_max_iff.mp (abs_le_max_abs_abs ha hb)) with h | h
    · exact le_max_of_le_left (norm_le_norm_of_abs_le_abs h)
    · exact le_max_of_le_right (norm_le_norm_of_abs_le_abs h))

end cclip

/-- Smoothly clamp into a closed interval while fixing the identity on
a smaller closed interval. -/
theorem exists_smooth_clamp {a l u b : 𝓡} (hl : a < l) (lu : l ≤ u) (hu : u < b) :
    ∃ σ, Regular σ ∧ (∀ t, σ t ∈ Icc a b) ∧
      ∀ t ∈ Icc l u, σ =ᶠ[𝓝 t] id := by
  obtain ⟨r, ar, rl⟩ := exists_between hl
  obtain ⟨s, us, sb⟩ := exists_between hu
  refine ⟨_, cclip.reg _ _ _ _, cclip.mem ar sb (hl.le.trans (lu.trans hu.le)), fun t ht => ?_⟩
  filter_upwards [Ioo_mem_nhds (rl.trans_le ht.1) (ht.2.trans_lt us)] with z hz
  exact cclip.fix ar sb ⟨hz.1.le, hz.2.le⟩

/-! ## Pegging -/

/-- Peg the time to an interval. -/
def peg (a b t : 𝓡) := min b (max a t)

theorem peg_of_le (h : a ≤ b) {t : 𝓡} (ht : t ≤ a) :
    peg a b t = a := by simp [peg, ht, h]

theorem peg_of_ge {t : 𝓡} (ht : b ≤ t) :
    peg a b t = b := min_eq_left (le_max_of_le_right ht)

theorem peg_of_mem {t : 𝓡} (ht : t ∈ Icc a b) :
    peg a b t = t := by simp [peg, ht.1, ht.2]

theorem peg_mem (h : a ≤ b) (t) :
    peg a b t ∈ Icc a b :=
  ⟨le_min h (le_max_left ..), min_le_left ..⟩

theorem peg_nhdsWithin (h : a ≤ b) (t) :
    Tendsto (peg a b) (𝓝 t) (𝓝[Icc a b] (peg a b t)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.min (tendsto_const_nhds.max tendsto_id),
     Eventually.of_forall (peg_mem h)⟩

/-- Resting from within near both ends. -/
structure PegRest {X : Sort*} (a b : 𝓡) (F : 𝓡 → X) : Prop where
  order : a ≤ b
  left : ∀ᶠ t in 𝓝[Icc a b] a, F t = F a
  right : ∀ᶠ t in 𝓝[Icc a b] b, F t = F b

theorem PegRest.rest {X : Sort*} {F : 𝓡 → X} (h : PegRest a b F)
    {t : 𝓡} (ht : t ∉ Ioo a b) :
    ∀ᶠ s in 𝓝 t, F (peg a b s) = F (peg a b t) := by
  suffices H : ∀ᶠ s in 𝓝[Icc a b] (peg a b t), F s = F (peg a b t) from
    (peg_nhdsWithin h.order t).eventually H
  rcases not_and_or.mp ht with l | r
  · rw [peg_of_le h.order (le_of_not_gt l)]; exact h.left
  · rw [peg_of_ge (le_of_not_gt r)]; exact h.right

private theorem round_left {X : Sort*} (G : 𝓡 → X)
    (stay : ∀ t ≤ a, G t = G a)
    (near : ∀ᶠ t in 𝓝 a, G t = G a) :
    ∃ r, a < r ∧ ∀ t, G (ctoe a r t) = G t := by
  obtain ⟨l, r, ⟨hl, hr⟩, rest⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  refine ⟨r, hr, fun t => ?_⟩
  rcases le_total t a with ht | ht
  · rw [ctoe.left hr ht, stay t ht]
  rcases lt_or_ge t r with ht' | ht'
  · have lo := ctoe.lower hr t
    have up : ctoe a r t < r := (ctoe.upper hr t).trans_lt (max_lt hr ht')
    exact (rest ⟨hl.trans_le lo, up⟩).trans (rest ⟨hl.trans_le ht, ht'⟩).symm
  · rw [ctoe.right hr ht']

theorem PegRest.smooth {X : Sort*} {F : 𝓡 → X} (h : PegRest a b F) :
    ∃ σ : 𝓡 → 𝓡, Regular σ ∧ (∀ t, σ t ∈ Icc a b) ∧ (∀ t, F (peg a b t) = F (σ t)) := by
  let G (t : 𝓡) := F (peg a b t)
  obtain ⟨L, rL, hL⟩ := round_left G (a := a)
    (fun t ht => by unfold G; rw [peg_of_le h.order ht, peg_of_le h.order le_rfl])
    (h.rest fun ht => lt_irrefl _ ht.1)
  obtain ⟨U, rU, hU⟩ := round_left (fun t => G (-t)) (a := -b)
    (fun t ht => by unfold G; rw [neg_neg, peg_of_ge (le_neg.mpr ht), peg_of_ge le_rfl])
    (by
      apply (continuousAt_neg (x := -b)).eventually (p := fun t => G t = G (- -b))
      rw [neg_neg]
      exact h.rest fun ht => lt_irrefl _ ht.2)
  have hu : -U < b := neg_lt.mp rU
  refine ⟨_, cclip.reg _ _ _ _, cclip.mem rL hu h.order, fun t => ?_⟩
  rw [← peg_of_mem (cclip.mem rL hu h.order t)]
  rw [cclip, neg_neg]
  change G t = G _
  rw [hU, neg_neg, hL]

end AsymptoticField

end

end OAI.Analysis
