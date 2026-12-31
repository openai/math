module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Latch
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Strip
public import OAI.NumberTheory.Langlands.BlochKato.S7.Suite

/-!
# Prefix sections upper semicontinuity

Only at fixed widths; not for a band (axioms do not give the analogous Gap.Upper
for bands).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Filter Topology Section Fam
open scoped ENNReal RankMetric

variable {D : DivSys} {F : Fam D} (M : F.Model)

theorem pref_fin (x : F.Generic) (w) : M.hilb ⊥ x w ≠ ⊤ := by
  rw [Model.hilb, M.sect_bot]
  exact ((M.small.mono inf_le_left).finite w _).ne

private theorem split (x : F.Generic) (w) :
    (M.hilb ⊥ x w).toReal =
      (F.ell w M.val ⊥).toReal - (F.ell w M.val (F.rep x)).toReal := by
  rw [Model.hilb, M.sect_bot, F.rep_bot, (F.ell w).split M.val (y := F.rep x) bot_le,
    ENNReal.toReal_add (M.small.finite w _).ne ((M.small.mono inf_le_left).finite w _).ne]
  ring

private theorem down {x : F.Generic} {v : ℕ → F.Generic}
    (h : Antitone v) (l : Tendsto v atTop (𝓝 x)) (w) :
    Tendsto (fun n => (M.hilb ⊥ (v n) w).toReal) atTop (𝓝 (M.hilb ⊥ x w).toReal) := by
  have t : Tendsto (fun n => F.ell w M.val (F.rep (v n))) atTop (𝓝 (F.ell w M.val (F.rep x))) := by
    have a : Antitone (fun n => F.rep (v n)) := F.rep_mono.comp_antitone h
    rw [tendsto_nhds_unique l (tendsto_atTop_iInf h), F.gen_gc.u_iInf, F.upper w a.directed_ge]
    exact tendsto_atTop_iSup fun _ _ h => (F.ell w).anti_right (a h)
  simp only [split]
  exact tendsto_const_nhds.sub ((ENNReal.tendsto_toReal (M.small.finite w _).ne).comp t)

theorem persist {x : F.Generic} {u : ℕ → F.Generic}
    (l : Tendsto u atTop (𝓝 x)) {r : ℕ → ℝ} {d : ℝ} (g : Tendsto r atTop (𝓝 d)) (w)
    (h : ∃ᶠ n in atTop, r n ≤ (M.hilb ⊥ (u n) w).toReal) :
    d ≤ (M.hilb ⊥ x w).toReal := by
  choose m ge hm using frequently_atTop.1 h
  have t := tendsto_atTop_mono ge tendsto_id
  obtain ⟨f,s,z⟩ := Model.tails (l.comp t)
  refine le_of_tendsto_of_tendsto' ((g.comp t).comp s) (down M ?_ z w) ?_
  · intro n k hnk
    exact iSup_le fun j => le_iSup_of_le (j + (k - n)) (by
      rw [Nat.add_assoc, Nat.sub_add_cancel hnk])
  · intro n
    refine (hm (f n)).trans (ENNReal.toReal_mono (pref_fin _ _ _) ?_)
    exact (F.ell w).mono_left (Model.sect_mono le_rfl le_rfl
      (le_iSup_of_le 0 (by rw [zero_add]; exact le_rfl)))

end OAI.NumberTheory.Langlands.BlochKato.S7

/-!
## One-sided recovery via orthant residual bounds

Compare end §S7: rather than use a single diagonal and compare the linear
coefficient of the limit there, we maintain the section lower bound on an
orthant, making extraction at the limit simpler.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Filter Topology Section Fam
open scoped ENNReal NNReal RankMetric

variable {D : DivSys} {F : Fam D} {M : F.Model} {a b : ℝ≥0}

/-- Suffix energy controls the **prefix** from below on a whole orthant. -/
def Shield (M : F.Model) (a b : ℝ≥0) : Prop :=
  ∀ U : ℝ≥0, ∃ (k : Width) (C : ℝ), ∀ x : F.Generic,
    F.Good x → suffixEnergy M a b x ≤ U →
    ∀ w, k ≤ w → M.poly ⊥ x w + C ≤ (M.hilb ⊥ x w).toReal

private def coeff (M : F.Model) (i : Bool) (x : F.Generic) : ℝ :=
  (M.charge i x).toReal

private theorem on_ray (x) (i : Bool) (s t : ℝ) :
    M.poly ⊥ x (wp i s t) =
      (rk x * s + coeff M i x) * t + coeff M (!i) x * s := by
  cases i <;>
    simp [Model.poly, Model.chargesOn, quad, polar, coeff, M.charge_bot, wp] <;> ring

private theorem to_band {u : ℕ → F.Generic} {x}
    (hx : Tendsto u atTop (𝓝 x)) {k : Width} {C : ℝ}
    (H : ∀ n w, k ≤ w → M.poly ⊥ (u n) w + C ≤ (M.hilb ⊥ (u n) w).toReal)
    (i : Bool) {r d : ℝ} (lo : ∀ n, r ≤ coeff M (!i) (u n))
    (hi : ∃ᶠ n in atTop, d ≤ coeff M i (u n)) :
    ∀ᶠ s : ℝ in atTop, d ≤ M.ribbon i x s - rk x * s := by
  filter_upwards [eventually_ge_atTop (k i), eventually_ge_atTop 0] with s hs hs0
  have e : Tendsto (fun t => (M.hilb ⊥ x (wp i s t)).toReal / t)
      atTop (𝓝 (M.ribbon i x s)) := by
    simp only [Model.hilb, M.sect_bot, F.rep_bot]
    exact F.tendsto_band i s (M.small.mono inf_le_left) ⊥
  rw [le_sub_iff_add_le, add_comm]
  have l : Tendsto (fun t : ℝ => rk x * s + d + (r * s + C) / t)
      atTop (𝓝 (rk x * s + d)) :=
    by simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := rk x * s + d)).add
        (tendsto_const_nhds.div_atTop tendsto_id (a := r * s + C))
  refine le_of_tendsto_of_tendsto l e ?_
  filter_upwards [eventually_ge_atTop (k (!i)), eventually_gt_atTop 0] with t ht ht0
  rw [le_div_iff₀ ht0, add_mul, div_mul_cancel₀ _ ht0.ne', ← add_assoc]
  have hk : k ≤ wp i s t := by
    intro j
    cases i <;> cases j <;> first | exact hs | exact ht
  refine persist M hx
    (((((((continuous_rk.tendsto x).comp hx).mul_const s).add_const d).mul_const t).add_const
      (r * s)).add_const C) (wp i s t) (hi.mono ?_)
  intro n hn
  refine le_trans ?_ (H n _ hk)
  rw [on_ray]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hn) ht0.le)
    (mul_le_mul_of_nonneg_right (lo n) hs0)) le_rfl

private theorem visible {x} {i} {d : ℝ}
    (h : ∀ᶠ s : ℝ in atTop, d ≤ M.ribbon i x s - rk x * s) :
    F.Actual x := by
  have e : Tendsto (fun s => M.ribbon i x s / s) atTop (𝓝 (rk (F.gen (F.rep x)))) := by
    have l := F.tendsto_gen i (M.small.mono (y := _ ⊓ F.rep x) inf_le_left) ⊥
    rw [gen_inf, F.gen_large M.large, top_inf_eq, gen_bot] at l
    simpa only [Model.ribbon, gap, inf_bot_eq, rk_bot, sub_zero] using l
  have low : rk x ≤ rk (F.gen (F.rep x)) := by
    have g := tendsto_const_nhds.div_atTop tendsto_id (a := d)
    rw [← add_zero (rk x)]
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.add g) e ?_
    filter_upwards [h, eventually_gt_atTop 0] with s hs hs'
    rw [id_eq, le_div_iff₀ hs', add_mul, div_mul_cancel₀ _ hs'.ne']
    linarith
  by_contra he
  exact low.not_gt (rk_strictMono ((F.gen_rep_le x).lt_of_ne he))

theorem Shield.recovery [F.Sound] (h : Shield M a b) : Recovery M a b := by
  rintro u x hx hu ⟨r,hr⟩ ⟨U,hU⟩
  obtain ⟨k,C,G⟩ := h U
  have lo i n : -r ≤ coeff M i (u n) := (abs_le.mp (hr i n)).1
  have claim i {d} := to_band (d := d) hx (fun n => G _ (hu n) (hU n)) i (lo (!i))
  have freq i : ∃ᶠ n in atTop, -r ≤ coeff M i (u n) :=
    (Eventually.of_forall (lo i)).frequently
  have z := visible (claim false (freq false))
  have gain i {d} (hi : ∃ᶠ n in atTop, d ≤ coeff M i (u n)) : (d : EReal) ≤ M.charge i x :=
    ge_of_tendsto (M.tendsto_charge i z)
      ((claim i hi).mono fun _ e => EReal.coe_le_coe_iff.mpr e)
  refine ⟨⟨z, fun i => (M.charge_finite_iff F.free i z).mp
    ((EReal.bot_lt_coe _).trans_le (gain i (freq i))).ne'⟩, fun i => ?_⟩
  by_contra! he
  obtain ⟨d,hi,hd⟩ := EReal.lt_iff_exists_real_btwn.mp he
  refine hi.not_ge (gain i ((frequently_lt_of_lt_limsup (h := hd)).mono ?_))
  intro n hn
  rw [← (hu n).charge] at hn
  exact EReal.coe_le_coe_iff.mp hn.le

end OAI.NumberTheory.Langlands.BlochKato.S7
