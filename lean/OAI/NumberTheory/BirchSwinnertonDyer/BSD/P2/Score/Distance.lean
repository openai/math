module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer.LayerTail


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open MeasureTheory SharedCat Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {f g h u v : Score L}

omit [CompleteSpace L] in
theorem d₂_nonneg (f g : Score L) : 0 ≤ f.d₂ g := Real.sqrt_nonneg _

omit [CompleteSpace L] in
theorem d₂_sq (f g : Score L) :
    f.d₂ g ^ 2 = ∫ z, (z.1-z.2) ^ 2 ∂(f.pair g) :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem d₂_comm (f g : Score L) : f.d₂ g = g.d₂ f := by
  rw [d₂, d₂, ← pair_swap, integral_map]
  · simp [sub_sq_comm]
  all_goals fun_prop

@[simp] theorem d₂_self (f : Score L) : f.d₂ f = 0 := by
  rw [d₂, pair_self, integral_map]
  · simp
  all_goals fun_prop

theorem d₂_zero_sq (f : Score L) : f.d₂ 0 ^ 2 = f.inner f := by
  rw [d₂_sq, zero_eq, pair_const, integral_map]
  · simp [inner_self]
  all_goals fun_prop

@[simp] theorem d₂_op (f g : Score L) : f.op.d₂ g.op = f.d₂ g := by
  rw [d₂, d₂, pair_op, integral_map]
  · simp [neg_add_eq_sub, sub_sq_comm]
  all_goals fun_prop

/-! ### Tail representation -/

/-- Upper excess of f over g shifted by r. -/
@[expose] def excess (f g : Score L) (r : ℝ) : ℝ :=
  (f ⊔ g.shift r).trace - (g.shift r).trace

theorem excess_nonneg (hf : f.L1) (hg : g.L1) (r) : 0 ≤ f.excess g r :=
  sub_nonneg.mpr (trace_mono (hg.shift _) (hf.sup (hg.shift _)) le_sup_right)

theorem excess_inf (hf : f.L1) (hg : g.L1) (r) :
    f.excess g r = f.trace - (f ⊓ g.shift r).trace := by
  unfold excess
  linarith [trace_sup_add_inf hf (hg.shift r)]

theorem excess_pair (hf : f.L1) (hg : g.L1) (r) :
    f.excess g r = ∫ z, ((z.1 - z.2) - r)⁺ ∂(f.pair g) := by
  have hi : Integrable (fun z => max z.1 z.2) ((g.shift r).pair f) :=
    ((hg.shift r).fst f).sup (hf.snd (g.shift r))
  rw [excess, sup_comm, trace_fst (g.shift r) f, trace, law_sup, integral_map,
    ← integral_sub hi ((hg.shift r).fst f),
    pair_shift, integral_map, ← pair_swap, integral_map]
  · refine integral_congr_ae ?_
    filter_upwards with z
    simp [posPart_def]
    grind
  all_goals fun_prop

private theorem excess_pair' (hf : f.L1) (hg : g.L1) {r} (hr : 0 ≤ r) :
    f.excess g r + g.excess f r = Layer.tail (f.pair g) (fun z => z.1 - z.2) r := by
  rw [excess_pair hf hg, excess_pair hg hf, ← f.pair_swap g, integral_map, ← integral_add,
    Layer.tail]
  · refine integral_congr_ae ?_
    filter_upwards with z
    simp only [Prod.fst_swap, Prod.snd_swap, posPart_def, abs_eq_max_neg]
    grind
  · exact (((hf.fst g).sub (hg.snd f)).sub (integrable_const r)).pos_part
  · exact (((hg.snd f).sub (hf.fst g)).sub (integrable_const r)).pos_part
  · fun_prop
  · fun_prop

private theorem diffLp (hf : f.L2) (hg : g.L2) :
    MemLp (fun z => z.1-z.2) 2 (f.pair g) :=
  (hf.fst g).sub (hg.snd f)

theorem d₂_excess (hf : f.L2) (hg : g.L2) :
    f.d₂ g ^ 2 = 2 * ∫ r in Ioi 0, (f.excess g r + g.excess f r) := by
  rw [d₂_sq, (Layer.tail_sq (diffLp hf hg)).2]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi (fun r hr =>
    (excess_pair' hf.l1 hg.l1 (mem_Ioi.mp hr).le).symm))

theorem integrableOn_excess_add (hf : f.L2) (hg : g.L2) :
    IntegrableOn (fun r => f.excess g r + g.excess f r) (Ioi 0) :=
  (Layer.tail_sq (diffLp hf hg)).1.congr_fun (fun _ hr =>
    (excess_pair' hf.l1 hg.l1 (mem_Ioi.mp hr).le).symm) measurableSet_Ioi

theorem d₁_excess (hf : f.L1) (hg : g.L1) :
    f.d₁ g = f.excess g 0 + g.excess f 0 := by
  rw [excess_pair' hf hg le_rfl, Layer.tail_zero, d₁_pair hf hg]

theorem loss_of_excess_le
    {M : Type*} [CompleteLattice M] [MetricSpace M] [LengthLattice M] [CompleteSpace M]
    {s t : Score M} (hf : f.L2) (hg : g.L2) (hs : s.L2) (ht : t.L2)
    (h : ∀ r, 0 ≤ r → s.excess t r + t.excess s r ≤ f.excess g r + g.excess f r) :
    s.d₂ t ≤ f.d₂ g ∧ s.d₁ t ≤ f.d₁ g ∧
      (f.d₁ g - s.d₁ t) ^ 2 ≤ size (⊤ : L) * (f.d₂ g ^ 2 - s.d₂ t ^ 2) := by
  constructor
  · apply le_of_sq_le_sq _ (d₂_nonneg ..)
    rw [d₂_excess hf hg, d₂_excess hs ht]
    gcongr 1
    exact setIntegral_mono_on (integrableOn_excess_add hs ht) (integrableOn_excess_add hf hg)
      measurableSet_Ioi (fun r hr => h _ (mem_Ioi.mp hr).le)
  rw [d₁_excess hs.l1 ht.l1, d₁_excess hf.l1 hg.l1]
  refine ⟨h _ le_rfl, ?_⟩
  rw [excess_pair' hs.l1 ht.l1 le_rfl, excess_pair' hf.l1 hg.l1 le_rfl,
    ← f.pair_univ g, d₂_sq, d₂_sq]
  exact Layer.tail_loss (diffLp hf hg) (diffLp hs ht) fun r hr => by
    simpa only [excess_pair' hs.l1 ht.l1 hr, excess_pair' hf.l1 hg.l1 hr] using h r hr

theorem excess_eq_zero {r} (h : f ≤ g.shift r) : f.excess g r = 0 := by
  rw [excess, sup_eq_right.mpr h, sub_self]

theorem d₁_sq_le (hf : f.L2) (hg : g.L2) :
    f.d₁ g ^ 2 ≤ size (⊤ : L) * f.d₂ g ^ 2 := by
  simpa using (loss_of_excess_le hf hg hf hf (fun r hr => by
    rw [excess_eq_zero (by simpa using shift_mono (le_refl f) hr), add_zero]
    exact add_nonneg (excess_nonneg hf.l1 hg.l1 _) (excess_nonneg hg.l1 hf.l1 _))).2.2

theorem d₂_eq_zero (hf : f.L2) (hg : g.L2) : f.d₂ g = 0 ↔ f = g := by
  refine ⟨fun h => (d₁_eq_zero hf.l1 hg.l1).mp ?_, by rintro rfl; exact d₂_self _⟩
  have hh := d₁_sq_le hf hg
  rw [h] at hh
  nlinarith

private theorem pair_aele {a} (h : f ≤ g.shift a) :
    ∀ᵐ z ∂(g.pair f), z.2 ≤ z.1 + a := by
  rwa [le_iff_pair, ← pair_swap, pair_shift, Measure.map_map (by fun_prop) (by fun_prop),
    ae_map_iff (by fun_prop) (measurableSet_le measurable_fst measurable_snd)] at h

theorem d₂_sq_le (hf : f.L2) (hg : g.L2) {a} (h : f ≤ g.shift a) (k : g ≤ f.shift a) :
    f.d₂ g ^ 2 ≤ a * f.d₁ g := by
  have hae := pair_aele h
  rw [← pair_swap, ae_map_iff (by fun_prop) (measurableSet_le measurable_snd
    (measurable_fst.add_const _))] at hae
  rw [d₂_sq, d₁_pair hf.l1 hg.l1, ← integral_const_mul]
  apply integral_mono_ae (diffLp hf hg).integrable_sq
    (((hf.l1.fst g).sub (hg.l1.snd f)).abs.const_mul _)
  filter_upwards [hae, pair_aele k] with z hlo hhi
  simp only [Prod.snd_swap, Prod.fst_swap] at hlo
  have hab : |z.1-z.2| ≤ a := abs_le.mpr (by constructor <;> linarith)
  simpa [← sq] using mul_le_mul_of_nonneg_right hab (abs_nonneg (z.1-z.2))

theorem excess_sup_le (hf : f.L1) (hg : g.L1) (hh : h.L1) {r} (hr : 0 ≤ r) :
    (f ⊔ h).excess (g ⊔ h) r ≤ f.excess g r := by
  have hm : h ≤ h.shift r := by simpa using shift_mono (le_refl h) hr
  rw [excess, shift_sup, sup_sup_sup_comm, sup_eq_right.mpr hm, excess]
  linarith [trace_sup_add_inf (hf.sup (hg.shift r)) (hh.shift r),
    trace_sup_add_inf (hg.shift r) (hh.shift r),
    trace_mono ((hg.shift r).inf (hh.shift r)) ((hf.sup (hg.shift r)).inf (hh.shift r))
      (inf_le_inf le_sup_right le_rfl)]

theorem excess_inf_le (hf : f.L1) (hg : g.L1) (hh : h.L1) {r} (hr : 0 ≤ r) :
    (f ⊓ h).excess (g ⊓ h) r ≤ f.excess g r := by
  have hm : h ≤ h.shift r := by simpa using shift_mono (le_refl h) hr
  rw [excess_inf (hf.inf hh) (hg.inf hh), shift_inf, inf_inf_inf_comm, inf_eq_left.mpr hm,
    excess_inf hf hg]
  linarith [trace_sup_add_inf (hf.inf (hg.shift r)) hh,
    trace_sup_add_inf hf hh,
    trace_mono ((hf.inf (hg.shift r)).sup hh) (hf.sup hh) (sup_le_sup inf_le_left le_rfl)]

theorem excess_add_le (hf : f.L1) (hg : g.L1) (hh : h.L1) (r) :
    (f + h).excess (g + h) r ≤ f.excess g r := by
  have hi := trace_mono ((hf.add hh).sup ((hg.shift r).add hh))
    ((hf.sup (hg.shift r)).add hh)
    (sup_le (add_mono le_sup_left le_rfl) (add_mono le_sup_right le_rfl))
  rw [trace_add (hf.sup (hg.shift r)) hh] at hi
  rw [excess, excess, ← shift_add, trace_add (hg.shift r) hh]
  linarith

theorem d₂_sup (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    (f ⊔ h).d₂ (g ⊔ h) ≤ f.d₂ g :=
  (loss_of_excess_le hf hg (hf.sup hh) (hg.sup hh) fun _ hr =>
    add_le_add (excess_sup_le hf.l1 hg.l1 hh.l1 hr)
      (excess_sup_le hg.l1 hf.l1 hh.l1 hr)).1

theorem d₂_inf (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    (f ⊓ h).d₂ (g ⊓ h) ≤ f.d₂ g :=
  (loss_of_excess_le hf hg (hf.inf hh) (hg.inf hh) fun _ hr =>
    add_le_add (excess_inf_le hf.l1 hg.l1 hh.l1 hr)
      (excess_inf_le hg.l1 hf.l1 hh.l1 hr)).1

theorem d₂_add (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    (f + h).d₂ (g + h) ≤ f.d₂ g :=
  (loss_of_excess_le hf hg (hf.add hh) (hg.add hh) fun r _ =>
    add_le_add (excess_add_le hf.l1 hg.l1 hh.l1 r)
      (excess_add_le hg.l1 hf.l1 hh.l1 r)).1

/-! ### Polarization -/

private theorem square (hf : f.L2) (hg : g.L2) (c : ℝ) (hc : c ^ 2 = 1) :
    (∫ z, (z.1 + c * z.2) ^ 2 ∂(f.pair g)) = f.inner f + g.inner g + (2 * c) * f.inner g := by
  rw [inner_self, inner_self, inner, ← f.pair_fst g, ← f.pair_snd g,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    ← integral_const_mul,
    ← integral_add (hf.fst g).integrable_sq (hg.snd f).integrable_sq,
    ← integral_add (f := fun z => z.1 ^ 2 + z.2 ^ 2)
      ((hf.fst g).integrable_sq.add (hg.snd f).integrable_sq)
      ((hf.integrable_mul hg).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  dsimp
  rw [add_sq, mul_pow, hc]
  ring

theorem d₂_sq_inner (hf : f.L2) (hg : g.L2) :
    f.d₂ g ^ 2 = f.inner f + g.inner g - 2 * f.inner g := by
  rw [d₂_sq]
  simpa [sub_eq_add_neg] using square hf hg (-1) (by norm_num)

theorem inner_add_self (hf : f.L2) (hg : g.L2) :
    (f + g).inner (f + g) = f.inner f + g.inner g + 2 * f.inner g := by
  rw [inner_self, law_add, integral_map (by fun_prop) (by fun_prop)]
  simpa using square hf hg 1 (by norm_num)

theorem young (hf : f.L2) (hg : g.L2) :
    2 * f.inner g ≤ f.inner f + g.inner g :=
  sub_nonneg.mp ((d₂_sq_inner hf hg) ▸ sq_nonneg _)

theorem eq_of_inner (hf : f.L2) (hg : g.L2)
    (h : f.inner f + g.inner g ≤ 2 * f.inner g) : f = g := by
  apply (d₂_eq_zero hf hg).mp
  nlinarith [d₂_sq_inner hf hg]

theorem add_eq_iff_inner (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    f + g = h ↔
      f.inner f + g.inner g + 2 * f.inner g + h.inner h ≤ 2 * (f.inner h + g.inner h) := by
  rw [← inner_add_self hf hg]
  refine ⟨?_, fun hi => eq_of_inner (hf.add hg) hh ?_⟩
  · rintro rfl
    linarith [inner_add hf hf hg, inner_add hg hf hg,
      inner_comm f g, inner_add_self hf hg]
  · linarith [add_inner hf hg hh]

theorem inner_add_cancel (hf : f.L2) (hg : g.L2) :
    f.inner (f + g) = f.inner f + f.inner g := by
  linarith [inner_add hf hf hg, inner_add hg hf hg, inner_comm f g,
    add_inner hf hg (hf.add hg), inner_add_self hf hg]

theorem d₂_add_sq (hf : f.L2) (hg : g.L2) (hu : u.L2) (hv : v.L2) :
    (f + v).d₂ (g + u) ^ 2 ≤ f.d₂ g ^ 2 + u.d₂ v ^ 2 -
      2 * ((f.inner u - g.inner u) - (f.inner v - g.inner v)) := by
  rw [d₂_sq_inner (hf.add hv) (hg.add hu), inner_add_self hf hv, inner_add_self hg hu,
    d₂_sq_inner hf hg, d₂_sq_inner hu hv]
  linarith [inner_add hf hg hu, inner_add hv hg hu, add_inner hf hv (hg.add hu),
    inner_comm u v, inner_comm g v]

theorem d₂_scale (hf : f.L2) (hg : g.L2) {a} (ha : 0 ≤ a) :
    (f.scale a).d₂ (g.scale a) = a * f.d₂ g := by
  apply (sq_eq_sq₀ (d₂_nonneg ..) (mul_nonneg ha (d₂_nonneg ..))).mp
  rw [d₂_sq_inner (hf.scale a) (hg.scale a), inner_scale_sq _ ha, inner_scale_sq _ ha,
    scale_inner _ _ ha, inner_scale _ _ ha, mul_pow, d₂_sq_inner hf hg]
  ring

theorem d₂_four_point (hf : f.L2) (hg : g.L2) (hu : u.L2) (hv : v.L2) :
    (f.inner u - g.inner u) - (f.inner v - g.inner v) ≤ f.d₂ g * u.d₂ v := by
  rcases (d₂_nonneg f g).eq_or_lt with e | a
  · cases (d₂_eq_zero hf hg).mp e.symm; simp
  rcases (d₂_nonneg u v).eq_or_lt with e | b
  · cases (d₂_eq_zero hu hv).mp e.symm; simp
  have h := (sq_nonneg _).trans (d₂_add_sq
    (hf.scale (u.d₂ v)) (hg.scale (u.d₂ v)) (hu.scale (f.d₂ g)) (hv.scale (f.d₂ g)))
  rw [d₂_scale hf hg b.le, d₂_scale hu hv a.le] at h
  simp only [scale_inner _ _ b.le, inner_scale _ _ a.le] at h
  apply le_of_mul_le_mul_left _ (mul_pos a b)
  linarith only [h]

theorem d₂_triangle (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    f.d₂ h ≤ f.d₂ g + g.d₂ h := by
  apply le_of_sq_le_sq _ (add_nonneg (d₂_nonneg ..) (d₂_nonneg ..))
  rw [d₂_sq_inner hf hh, add_sq, d₂_sq_inner hf hg, d₂_sq_inner hg hh]
  linarith [d₂_four_point hf hg hg hh]

theorem abs_inner_sub (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    |f.inner h - g.inner h| ≤ f.d₂ g * h.d₂ 0 := by
  have h₁ := d₂_four_point hf hg hh L2.zero
  have h₂ := d₂_four_point hg hf hh L2.zero
  rw [d₂_comm g] at h₂
  simp only [inner_zero] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_inner (hf : f.L2) (hg : g.L2) :
    |f.inner g| ≤ f.d₂ 0 * g.d₂ 0 := by
  simpa using abs_inner_sub hf L2.zero hg

theorem cat (hf : f.L2) (hg : g.L2) (hh : h.L2) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    (f.scale (1-t) + g.scale t).d₂ h ^ 2 ≤
      (1-t) * f.d₂ h ^ 2 + t * g.d₂ h ^ 2 - t * (1-t) * f.d₂ g ^ 2 := by
  have ha : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hi := add_inner (hf.scale (1-t)) (hg.scale t) hh
  rw [scale_inner _ _ ha, scale_inner _ _ ht.1] at hi
  rw [d₂_sq_inner ((hf.scale (1-t)).add (hg.scale t)) hh, d₂_sq_inner hf hh,
    d₂_sq_inner hg hh, d₂_sq_inner hf hg,
    inner_add_self (hf.scale _) (hg.scale _), inner_scale_sq _ ha, inner_scale_sq _ ht.1,
    scale_inner _ _ ha, inner_scale _ _ ht.1]
  linarith only [hi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
