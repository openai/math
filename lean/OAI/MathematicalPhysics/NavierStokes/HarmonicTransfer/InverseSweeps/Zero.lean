module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.Coeff
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
import OAI.Analysis.NormEstimates.Absorption

/-!
# Zero-mode sweeps; conclusion

Remain at the symbol rates by differentiating the equation. We bootstrap
the jets in this order:

1. uniform axial scale (improved during the rectification era);
2. uniform temporal scale (loss from time-dependent speed variations occurs
   during the era and so is paid for by the improved axial scale);
3. axial tail scale; for large speeds use the equation itself to express
   axial derivatives via temporal ones; for small speeds use that the rays
   don't move too far.

Interpolation means we don't need separate induction hypotheses for mixed
bounds. Everything is done in `TrigonometricField`, which already has crude caps for all
parameters. Then we can state the full packet results, including some time
weight estimates.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace HarmonicTransfer.InverseSweeps

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame TrigonometricField

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

open scoped FastPack

section
variable {v x : X} {n : ℕ} {M : ℝ} {f g : TrigonometricField b}

/-! ## Differentiating transport -/

private lemma leibniz
    (h : ∀ i j, i + j = n → ‖pdn v i f x‖ * ‖pdn v j g x‖ ≤ M) :
    ‖pdn v n (f * g) x‖ ≤ M := by
  induction n generalizing f g with
  | zero =>
    rw [pdn_zero, TrigonometricField.mul_apply, norm_mul]
    exact h 0 0 rfl
  | succ n ih =>
    rw [pdn_succ, pd_mul, map_add, TrigonometricField.add_apply]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (ih ?_) (ih ?_))
    all_goals
      intro i j e
      rw [← pdn_succ]
      exact h _ _ (by omega)

variable [Frame X] {p d : TrigonometricField b}

lemma commute
    (hf : ‖pdn v n (adv d g) x‖ ≤ M)
    (h : ∀ i j, i + j + 1 = n → ‖pdn v i (pd v d) x‖ * ‖dz (pdn v j g) x‖ ≤ M) :
    ‖adv d (pdn v n g) x‖ ≤ M := by
  induction n generalizing g with
  | zero => exact hf
  | succ n ih =>
    rw [pdn_succ]
    apply ih
    · rw [adv_pd, map_sub, TrigonometricField.sub_apply, sub_eq_add_neg, ← pdn_succ]
      refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le hf ?_)
      rw [norm_neg]
      exact leibniz (fun i j e => by rw [pdn_pd _ _ _ g]; exact h i j (congrArg _ e))
    · intro i j e
      rw [← pdn_succ _ _ g]
      exact h _ _ (by omega)

namespace OK
variable [Panel b] (h : OK p d)
include h

/-! ## Coarse axial rates -/

/-- The basic axial rate, improved at early times. -/
lemma coarse_rate (hf : ZSlow .narrow 0 f) (hg : Still g) (he : adv d g = f) :
    Rate ez (fun x => eraRate .narrow (t x)) g := by
  refine ⟨‖emissionTimescale‖ * ‖f‖, fun a ha n => ?_⟩
  let r := eraRate .narrow (t a)
  have hr : 0 < r := eraRate_pos ..
  have src (y : X) (hy : y ∈ b.dom) (ht : t y ≤ t a) : RateAt ez r f y ‖f‖ := by
    refine ((zSlow_zero.mp hf).rateAt (Panel.rate_eRate _) hy).mono
      (eRate_pos ..).le ((eRate_le_era ..).trans ?_) le_rfl
    unfold r
    by_cases he : Era (t a)
    · rw [he.rate, (he.mono ht).rate]
    · rw [eraRate_of_not .narrow he]
      exact eraRate_le ..

  -- Commute through order n; absorb, since the axial speed gradient
  -- integrates to a small cost.
  have hq : ‖emissionTimescale‖ * (‖U‖ * ‖kd‖ * ‖L‖⁻¹) < 1 := by trop []
  have test : AbsorptionTest (fun A => ∀ k ≤ n, ∀ x ∈ b.dom, t x ≤ t a →
      ‖pdn ez k g x‖ ≤ ‖emissionTimescale‖ * A * r ^ k) :=
    .all fun _ => .all fun _ => .all fun _ => .all fun _ => .all fun _ =>
      .scale (.scaleRight (.bound _) (pow_nonneg hr.le _)) (norm_nonneg _)
  refine test.absorb_max (norm_nonneg f) hq ?_ ?_ n le_rfl a ha le_rfl
  · obtain ⟨A, hA⟩ :=
      ((finite_Iic n).image fun k => ‖pdn ez k g‖ / r ^ k / ‖emissionTimescale‖).bddAbove
    refine ⟨A, fun k hk x _ _ => (norm_apply_le ..).trans ?_⟩
    rw [← div_le_iff₀ (pow_pos hr _), ← div_le_iff₀' (by trop [] : 0 < ‖emissionTimescale‖)]
    exact hA (mem_image_of_mem _ hk)
  · intro A _ hA k hk x hx ht
    rw [mul_assoc]
    apply h.retarded (hg.pdn ez k) hx
      (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (pow_nonneg hr.le _))
    intro y hy hty
    apply commute
    · rw [he]
      exact (src y hy (hty.trans ht) k).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le _))
    · rintro i j rfl
      rw [← pdn_succ']
      have hd := (h.dz_rate hy).mono (norm_nonneg _) (eraRate_lower .narrow (t a)) le_rfl i
      refine (mul_le_mul hd (hA (j + 1) (by omega) y hy (hty.trans ht))
        (norm_nonneg _) ((norm_nonneg _).trans hd)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hr.le _))
      rw [add_assoc, pow_add _ i]
      exact le_of_eq (by dsimp [r]; ac_rfl)

/-! ## Temporal rate -/

lemma temporal_rate (hf : Band .narrow 0 f) (hg : Still g) (he : adv d g = f) :
    Rate et (fun _ => ‖sig‖) g := by
  have src : Rate et (fun _ => ‖sig‖) f := tSlow_zero.mp hf.t
  refine ⟨‖emissionTimescale‖ * ‖f‖, fun x hx n => ?_⟩
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [mul_assoc]
    apply h.retarded (hg.pdn et n) hx
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    intro y hy _
    apply commute (by rw [he]; exact src.rateAt Panel.rate_sig hy n)
    rintro i j rfl
    -- The commutator is off outside the early era. Within that era,
    -- promote our induction estimate to a sharp axial derivative bound.
    by_cases ht : Era (t y)
    · have ok := Panel.rate_eraRate (b := b) .narrow
      have hz := h.coarse_rate hf.z hg he
      have hb := ((hz.pdn ok et j).promote ok hy (fun _ _ ha => ih j (by omega) _ ha)).pd.val
      rw [ht.rate] at hb
      have hd := h.dt_rate hy i
      refine (mul_le_mul hd hb (norm_nonneg _) ((norm_nonneg _).trans hd)).trans ?_
      rw [pow_succ, pow_add]
      trop [pow_nonneg (norm_nonneg sig) i, pow_nonneg (norm_nonneg sig) j]
    · rw [pdn_congr_of_eventuallyEq hy hy (h.dt_late hy ht), map_zero, TrigonometricField.zero_apply,
        norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

lemma zero_pdz (hf : Band .narrow 0 f) :
    ‖p * dz (fld d f)‖ ≤ (‖emissionTimescale‖ * ‖sig‖) * ‖f‖ := by
  let g := fld d f
  have hs := h.solves
  have he : adv d g = f := hs.adv_apply hf.pre.still
  have ht := h.temporal_rate hf (hs.still hf.pre.still) he
  rw [adv_eq, add_comm, ← eq_sub_iff_add_eq] at he
  have hn : ‖g‖ ≤ ‖emissionTimescale‖ * ‖f‖ := hs.norm f
  change ‖p * dz g‖ ≤ _
  refine TrigonometricField.norm_le fun x hx => ?_
  have hb : ‖p x * dz g x‖ ≤ ‖d x * dz g x‖ := by trop [h.norm_le hx]
  rw [← TrigonometricField.mul_apply, ← TrigonometricField.mul_apply,
    he, TrigonometricField.sub_apply] at hb
  have hdt : ‖dt g x‖ ≤ ‖g‖ * ‖sig‖ := (ht.rateAt Panel.rate_sig hx).pd.val
  trop [hn, hb, hdt, norm_apply_le f x]

/-! ## Tail scale -/

omit [Panel b] in
lemma exterior_eq (he : adv d g = f) (n : ℕ) (hx : x ∈ b.dom) (hz : ‖B‖ < ‖z x‖) :
    adv p (pdn ez n g) x = pdn ez n f x := by
  have hn : adv p g =ᶠ[𝓝 x] f := by
    rw [← he]
    filter_upwards [h.exterior hx hz] with y he
    rw [adv_eq, adv_eq, TrigonometricField.add_apply, TrigonometricField.add_apply,
      TrigonometricField.mul_apply, TrigonometricField.mul_apply, he]
  have hc : adv p (pdn ez n g) = pdn ez n (adv p g) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pdn_succ', pdn_succ', adv_pd, h.dz, zero_mul, sub_zero, ih]
  rw [hc]
  exact pdn_congr_of_eventuallyEq hx hx hn ez n

omit h in
lemma ray_far (hx : x ∈ b.dom) (hz : ‖B‖ < ‖z x‖)
    (hp : ‖p x‖ * zRate .narrow (z x) < ‖sig‖) {s : 𝓡} (hs : s ∈ timeTile.dom) :
    ‖z (ray p x s)‖ = ‖z x‖ := by
  rw [zRate, Width.zMax_narrow, Width.zNum, Width.zFar] at hp
  have he : ‖(s - t x) * cre (p x)‖ < ‖z x‖ := by
    trop [hz, hp, norm_cre_le (p x), Time.norm_le hs, Time.norm_le (Panel.t_dom hx)]
  rw [z_ray, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he.ne', max_eq_left he.le]

lemma exterior_rate (hf : Band .narrow 0 f) (hg : Still g) (he : adv d g = f)
    (hx : x ∈ b.dom) (hz : ‖B‖ < ‖z x‖) :
    RateAt ez (zRate .narrow (z x)) g x (‖emissionTimescale‖ * ‖f‖) := by
  have hfz (y : X) (hy : y ∈ b.dom) : RateAt ez (zRate .narrow (z y)) f y ‖f‖ := by
    simpa only [zenv_zero] using hf.z.rateAt hy
  intro n
  induction n generalizing x with
  | zero =>
    have hb := h.solves.bound hg
    rw [he] at hb
    simpa using (norm_apply_le g x).trans hb
  | succ n ih =>
    have hr := zRate_pos .narrow (z x)
    by_cases hfar : ‖p x‖ * zRate .narrow (z x) < ‖sig‖
    · -- Slow sweep: estimate along the ray.
      rw [mul_assoc]
      apply h.toFlat.sweep_bound (hg.pdn ez _) hx
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
      intro s hs
      have hs' := Time.ordConnected.out Time.start_mem (Panel.t_dom hx) hs
      have hy := ray_mem p hx hs'
      have hyz := ray_far hx hz hfar hs'
      rw [h.exterior_eq he _ hy (by rwa [hyz])]
      have hb := hfz _ hy (n + 1)
      simpa only [zRate, Width.zNum, hyz] using hb
    · -- Fast sweep: pay via a time derivative in the PDE.
      have ht := (h.temporal_rate hf hg he).pdn Panel.rate_sig ez n
      have hb : RateAt et ‖sig‖ (pdn ez n g) x
        (‖emissionTimescale‖ * ‖f‖ * zRate .narrow (z x) ^ n) := by
        refine ht.promote Panel.rate_sig hx fun s _ hy => ?_
        simpa using ih hy (by simpa using hz)
      have hd : p x * pdn ez (n + 1) g x = pdn ez n f x - dt (pdn ez n g) x := by
        rw [← h.exterior_eq he n hx hz, adv_eq,
          TrigonometricField.add_apply, TrigonometricField.mul_apply,
          add_sub_cancel_left, pdn_succ']
      have hbt := hb.pd.val
      change ‖dt (pdn ez n g) x‖ ≤ _ at hbt
      rw [pow_succ]
      trop [congrArg Norm.norm hd, hfz x hx n, hbt, hr, le_of_not_gt hfar,
        pow_nonneg hr.le n]

lemma zero_band (hf : Band .narrow 0 f) : Band .narrow 0 (fld d f) := by
  have hs := h.solves
  have hg := hs.still hf.pre.still
  have he := hs.adv_apply hf.pre.still
  refine ⟨tSlow_zero.mpr (h.temporal_rate hf hg he), zSlow_zero.mpr ?_, hs.pre hf.pre, ?_⟩
  · have hc := h.coarse_rate hf.z hg he
    refine ⟨‖emissionTimescale‖ * ‖f‖, fun x hx => ?_⟩
    dsimp only
    have hb := (hc.rateAt (Panel.rate_eraRate _) hx).mono_amp (eraRate_pos ..).le (hs.norm f)
    rcases le_or_gt ‖z x‖ ‖B‖ with hz | hz
    · rwa [eRate_eq _ _ hz]
    · rw [eRate]
      rcases min_choice (zRate .narrow (z x)) (eraRate .narrow (t x)) with hm | hm
      · rw [hm]
        exact h.exterior_rate hf hg he hx hz
      · rwa [hm]
  · intro x hx hz
    rw [mem_ofPred_eq, map_zero, norm_zero, mul_zero] at hz
    exact (hz.not_ge (norm_nonneg _)).elim

end OK

end

/-! ## Packets -/

variable [Frame X] [Panel b] {p d : TrigonometricField b} {f : Packet b}

namespace OK
variable (h : OK p d)
include h

omit h in
private lemma nonzero_κ {i : Label} (hi : i ≠ 0) : Width.narrow.κ i ≠ 0 :=
  fun he => hi (Label.k_eq_zero.mp he)

/-- The differentiated bounds only cost `‖T‖ * ‖sig‖`. What's more, on
nonzero labels they are local in time. -/
lemma spatial (hf : f.Macro .narrow) (hs : f.Silent)
    {x : X} (hx : x ∈ b.dom) {i : Label} {M : ℝ}
    (hb : ∀ y ∈ b.dom, (i ≠ 0 → ‖t y - t x‖ < ‖sig‖⁻¹) → ‖f i y‖ ≤ M) :
    ‖(Pack.single 0 p * Packet.dz (op d f) : Packet b) i x‖ ≤ ‖emissionTimescale‖ * ‖sig‖ * M ∧
    ‖(Pack.single 0 p * Packet.da (op d f) : Packet b) i x‖ ≤ ‖emissionTimescale‖ * ‖sig‖ * M := by
  rw [Pack.single_mul_apply, Pack.single_mul_apply, sub_zero, Packet.da_apply, op_apply,
    mul_smul_comm, TrigonometricField.smul_apply]
  have hi := all_band.mpr ⟨hf, hs⟩ i
  by_cases hz : i = 0
  · subst i
    rw [map_zero Label.im, zero_smul, norm_zero]
    have hM : ‖f 0‖ ≤ M := TrigonometricField.norm_le fun _ hy => hb _ hy (by simp)
    exact ⟨(norm_apply_le _ _).trans ((h.zero_pdz hi).trans
      (mul_le_mul_of_nonneg_left hM (by trop []))), by trop [hM]⟩
  · obtain ⟨ha, hz⟩ := h.carrier_local (nonzero_κ hz) hi hx
      (fun _ hy ht => hb _ hy (fun _ => ht))
    have hm : M ≤ ‖emissionTimescale‖ * ‖sig‖ * M := by trop [ha]
    exact ⟨hz.trans hm, (Label.norm_im_smul_le ..).trans (ha.trans hm)⟩

/-- On temporally high packets (either symbolic width), no big time cost. -/
lemma high_op {w : Width} (hf : f.Macro w) (hs : f.Silent)
    (hl : ∀ i, Label.low i → f i = 0) :
    ‖op d f‖ ≤ ‖f‖ ∧ ‖Packet.dz (op d f)‖ ≤ ‖f‖ := by
  have hb (i : Label) :
      ‖fld d (f i)‖ ≤ ‖f i‖ ∧ ‖dz (fld d (f i))‖ ≤ ‖f i‖ := by
    by_cases hi : i.low
    · simp [hl i hi]
    · exact h.fld_high (all_band.mpr ⟨hf, hs⟩ i) hi
  exact ⟨Pack.norm_le fun i => (hb i).1.trans (f.norm_apply_le i),
    Pack.norm_le fun i => (hb i).2.trans (f.norm_apply_le i)⟩

lemma law : OKLaw p d where
  toLaw := h.solves.law h.dz_small
  good {f} hf := by
    have hb (i : Label) : Band .narrow i (op d f i) := by
      rw [op_apply]
      have hi := all_band.mpr ⟨hf.macro, hf.silent⟩ i
      by_cases hz : i = 0
      · subst i
        exact h.zero_band hi
      · exact h.fld_band (nonzero_κ hz) hi
    obtain ⟨hm, hs⟩ := all_band.mp hb
    exact ⟨hm, hs, by rw [(h.solves.law h.dz_small).star_eq, hf.real]⟩
  pdz {f} hf hs := Pack.norm_le fun i => TrigonometricField.norm_le fun _ hx =>
    (h.spatial hf hs hx (fun _ _ _ => (norm_apply_le ..).trans (f.norm_apply_le i))).1
  pda {f} hf hs := Pack.norm_le fun i => TrigonometricField.norm_le fun _ hx =>
    (h.spatial hf hs hx (fun _ _ _ => (norm_apply_le ..).trans (f.norm_apply_le i))).2
  high hf hs hl := (h.high_op hf hs hl).1
  high_dz hf hs hl := (h.high_op hf hs hl).2

/-! ## Startup time weights -/

variable {c : Cost}

lemma op_wOver (hs : f.Silent) (ho : f.WOver tWeight univ c) :
    (op d f).WOver tWeight univ (‖emissionTimescale‖ • c) := by
  intro x hx hu i
  rw [Cost.eval_smul, mul_left_comm, op_apply]
  have hi := (hs i).still
  apply h.retarded (h.solves.still hi) hx ((norm_nonneg _).trans (ho x hx hu i))
  intro y hy ht
  rw [h.solves.adv_apply hi]
  exact (ho y hy trivial).mono_weight (rampWeight_mono ht) i

omit h [Panel b] in
private lemma time_local (ho : f.WOver tWeight univ c) (x : X) (i : Label)
    (y) (hy : y ∈ b.dom) (ht : i ≠ 0 → ‖t y - t x‖ < ‖sig‖⁻¹) :
    ‖f i y‖ ≤ (tWeight x).eval i * c.eval i := by
  by_cases hi : i = 0
  · rw [hi, Wt.zero_label, one_mul]
    exact (ho y hy trivial).plain 0
  · have he : tWeight y = tWeight x := rampWeight_eq ((ht hi).trans_le (by
      trop [Time.rise_rate, Time.norm_rise_pos]))
    rw [← he]
    exact ho y hy trivial i

lemma pdz_wOver (hf : f.Macro .narrow) (hs : f.Silent) (ho : f.WOver tWeight univ c) :
    Packet.WOver (Pack.single 0 p * Packet.dz (op d f)) tWeight univ
      ((‖emissionTimescale‖ * ‖sig‖) • c) := by
  intro x hx _ i
  rw [Cost.eval_smul, mul_left_comm]
  exact (h.spatial hf hs hx (time_local ho x i)).1

lemma pda_wOver (hf : f.Macro .narrow) (hs : f.Silent) (ho : f.WOver tWeight univ c) :
    Packet.WOver (Pack.single 0 p * Packet.da (op d f)) tWeight univ
      ((‖emissionTimescale‖ * ‖sig‖) • c) := by
  intro x hx _ i
  rw [Cost.eval_smul, mul_left_comm]
  exact (h.spatial hf hs hx (time_local ho x i)).2

end OK
end HarmonicTransfer.InverseSweeps

end

end OAI.MathematicalPhysics.NavierStokes
