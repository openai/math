module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Wings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}


variable {a s w δ : ℝ}

private lemma another (v : Place F) : ∃ u : Place F, u ≠ v := by
  have : ∃ p : Nat.Primes, v.below ℚ ≠ .finite p := by
    obtain ⟨p, q, h⟩ := exists_pair_ne Nat.Primes
    by_contra! g
    exact h (Place.finite.inj ((g p).symm.trans (g q)))
  obtain ⟨p,h⟩ := this
  let i : F →ₐ[ℚ] AlgebraicClosure ℚ := F.field.toIntermediateField.val
  exact ⟨(Place.finite p).over i, fun e => h (e ▸ Place.below_over _ i)⟩

private abbrev wave (C : FreqBox) (F : Level) (y : TimeAxis) :=
  (C.pulse F 1).right y

private abbrev m (C : FreqBox) (F : Level) := (C.pulse F 1).mu

private lemma wave_eq (C : FreqBox) (F : Level) (y : TimeAxis) :
    wave C F y = (C.trans y.t).pulse F (F.res y.g) := by rw [wave, C.right_pulse, one_mul]

private lemma mu_wave (C : FreqBox) (F : Level) (y : TimeAxis) : (wave C F y).mu = m C F := by
  simp [wave_eq, FreqBox.mu_pulse, m]

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] {B : ℕ → FreqBox}

private lemma mono_eval {C : FreqBox} {P : Pole} (h : P.Drop (m C F) w)
    {i : T.obj (m C F) ⟶ T.obj w} (hi : pushCut i ⊤ = T.cut w P) (y : TimeAxis) :
    Mono (i ≫ T.eval w (wave C F y)) := by
  rw [wave_eq]
  refine T.mono_wing h ?_ ?_ ?_ _ ?_ hi _ (((T.spoken_pulse ..).pull_eval_bot _).trans
    (T.kernel_pulse ..))
  · apply FreqBox.pole_nonneg
  · simp [FreqBox.width_pole_single, m, FreqBox.mu_pulse]
  · exact h.inf_anchor (FreqBox.pole_nonneg _ _) (FreqBox.isAnchor_pole _ _)
  · rw [T.mass_obj, posPart_of_nonneg (C.mu_pulse_pos F 1).le]

private lemma thinY (h : ThinBox 0 B) (y : TimeAxis) :
    ThinBox y.t (fun n => (B n).trans y.t) := by simpa using h.trans y.t

private lemma slot_bound (F : Level) (h : ThinBox 0 B) (w : ℝ) (hd : 0 < δ) (y : TimeAxis) :
    ∀ᶠ n in atTop, deg (T.slot w (wave (B n) F y)) ≤ y.R * (w + δ) * m (B n) F := by
  have b := thinY h y
  have r := (b.tendsto_nu_div_mu_pulse F (F.res y.g)).mul
    ((b.tendsto_ratio.const_mul (T.rates (some F))).const_add w)
  rw [mul_zero, add_zero] at r
  filter_upwards [r.eventually (ge_mem_nhds (show Real.exp y.t * w < y.R * (w + δ) from
    mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hd) y.R_pos))] with n hn
  rw [← mu_wave _ _ y, wave_eq]
  apply (T.deg_slot_pulse_le ..).trans
  rw [← div_le_iff₀ (FreqBox.mu_pulse_pos ..), ← div_mul_eq_mul_div]
  simpa only [div_eq_mul_inv, mul_assoc] using hn

variable [T.Detection]

omit [H.Good A] in
private lemma fill_wing (D : Finset TimeAxis) (v : Place F) (hs : 0 < s) (hd : 0 < δ)
    (hw : w = F.mass v * s + 2*δ) (h : ThinBox 0 B) :
    ∀ᶠ n in atTop, ∃ P : Pole, P.Drop (m (B n) F) w ∧
      ∀ i : T.obj (m (B n) F) ⟶ T.obj w, pushCut i ⊤ = T.cut w P → ∀ y ∈ D,
        dgap (imageSubobject (i ≫ T.eval w (wave (B n) F y)))
          ((wind A F v s y).down _) ≤ y.R * (3*δ) * m (B n) F := by
  have mb := F.mass_pos v
  have wp : 0 < w := by rw [hw]; positivity
  obtain ⟨e,en,eb,ed⟩ : ∃ e : ℝ, 0 ≤ e ∧ e ≤ δ ∧ (0 < e ∨ e = 0 ∧ ∃ z, v = Place.finite z) := by
    by_cases g : ∃ z, v = Place.finite z
    · exact ⟨0,le_rfl,hd.le,Or.inr ⟨rfl,g⟩⟩
    · exact ⟨δ,hd.le,le_rfl,Or.inl hd⟩
  let U := (Cell.place F v).pole
  let Q := s • U + e • Pole.H
  have q : 0 ≤ Q := add_nonneg (smul_nonneg hs.le (Cell.pole_nonneg _))
    (smul_nonneg en Pole.H_nonneg)
  have uq : U.IsPin := Cell.isPin_place F v
  have qp : Q.IsPin := (uq.smul _).add (Pole.isPin_H.smul _)
  have step : ∀ᶠ n in atTop, ∀ y ∈ D,
      dgap ((sat (T.cut w Q)).push (T.eval w (wave (B n) F y)))
        ((wind A F v s y).down _) ≤ y.R * (3*δ) * m (B n) F := by
    rw [eventually_all_finset]
    intro y _
    filter_upwards [T.sense_le v (F.res y.g) hs wp ed (thinY h y)
      (mul_pos y.R_pos (by positivity : 0 < 3*δ))] with n z
    rw [← mu_wave _ _ y, wave_eq]
    exact z
  filter_upwards [step, (h.tendsto_mu_pulse F 1).eventually (ge_mem_nhds hd)] with n hn mn
  let r := (w - m (B n) F - Q.width) / F.mass v
  have uw : U.width = F.mass v := (Cell.width_pole _)
  have rn : 0 ≤ r := by
    refine div_nonneg ?_ mb.le
    rw [Pole.width_add, Pole.width_smul, Pole.width_smul, Pole.width_H, uw]
    linarith only [hw, eb, show m (B n) F ≤ δ from mn]
  let P := Q + r • U
  have pq : Q ≤ P := le_add_of_nonneg_right (smul_nonneg rn (Cell.pole_nonneg _))
  refine ⟨P, ⟨q.trans pq, qp.add (uq.smul _), ?_⟩, fun i hi y hy => ?_⟩
  · rw [Pole.width_add, Pole.width_smul, uw, div_mul_cancel₀ _ mb.ne']
    abel
  rw [← Subobject.push_top, Subobject.push_comp]
  refine (dgap_mono (by simp) (Subobject.push_mono _ ?_) le_rfl).trans (hn y hy)
  have c := (T.clear_cut_pin w q qp).rational
  rw [c.saturated.le_iff, c.liftCut_sat, liftCut_push, liftCut_top, hi]
  exact T.cut_antitone w q pq

private lemma little_wave (D : Finset TimeAxis) (v : Place F) (hs : 0 < s) (hd : 0 < δ)
    (h : ThinBox 0 B) :
    ∀ᶠ n in atTop, ∃ P : T.Shuttle F (T.obj (m (B n) F)), P.Paired ∧ ∀ y ∈ D,
      DNear (P.thread y) ((wind A F v s y).down _) (4 * (y.R * (3*δ) * m (B n) F)) := by
  obtain ⟨u,hu⟩ := another v
  let t := F.mass v * s / F.mass u
  have ht := div_pos (mul_pos (F.mass_pos v) hs) (F.mass_pos u)
  have te : F.mass u * t = F.mass v * s := mul_div_cancel₀ _ (F.mass_pos u).ne'
  let w := F.mass v * s + 2*δ
  filter_upwards [T.fill_wing D u ht hd (show w = _ from by rw [te]) h,
    T.fill_wing (w := w) D v hs hd rfl h,
    (eventually_all_finset D).mpr (fun y _ => T.slot_bound F h w hd y)] with
      n ⟨P,hP,lP⟩ ⟨Q,hQ,lQ⟩ cost
  have hm := ((B n).mu_pulse_pos F 1).le
  obtain ⟨i,j,hi,hj⟩ := T.wings hP hQ hm
  have hb := (B n).pulse_nonneg F 1
  have mj := T.mono_eval hQ hj 1
  rw [wave, Profile.right_one] at mj
  obtain ⟨L,a,b⟩ := stitch (T.core_kernel w hb ((B n).atLevel_pulse F 1))
    i j _ ((T.spoken_pulse ..).pull_eval_bot _)
  refine ⟨L,a, fun y hy => ?_⟩
  have sY : T.Spoken (wave (B n) F y) := by rw [wave_eq]; apply T.spoken_pulse
  rw [b y _ (T.eval _ (wave (B n) F y)) (by rw [sY.pull_eval_bot, T.tr_kernel w hb])]
  have := T.mono_eval hP hi y
  have := T.mono_eval hQ hj y
  refine pair_near (d := wind A F u t y) ?_ ?_ ?_ ?_ ?_ _ _ (lP i hi y hy) (lQ j hj y hy)
  · exact A.shiftAt_coprm F ((MulAction.injective _).ne hu) _ _
  · rw [cost_wind hs.le, cost_wind ht.le, te]
  · exact mul_nonneg (mul_nonneg y.R_pos.le (by positivity)) hm
  · rw [sY.mass_slot, mu_wave, T.mass_obj, posPart_of_nonneg hm]
  · refine (cost y hy).trans ?_
    rw [cost_wind ht.le, te, T.mass_obj, posPart_of_nonneg hm]
    unfold w
    exact le_of_eq (by ring)

/-- Approximate a shift, on the same unit-mass tape as target for every
accuracy and translate. -/
lemma amphitheater (v : Place F) {s : ℝ} (hs : 0 < s) (D : Finset TimeAxis)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : T.Shuttle F (T.obj 1), P.Paired ∧ ∀ y ∈ D,
      DNear (P.thread y) ((wind A F v s y).down _) ε := by
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ y ∈ D, y.R * (12*δ) ≤ ε := by
    rw [eventually_all_finset D]
    intro y _
    have t := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul 12 |>.const_mul y.R
    rw [mul_zero, mul_zero] at t
    exact t.eventually (ge_mem_nhds he)
  obtain ⟨δ,d,hd⟩ := (small.and self_mem_nhdsWithin).exists
  obtain ⟨B,h,k⟩ := T.dyadic F
  obtain ⟨n,P,p,b⟩ := (T.little_wave D v hs hd h).exists
  obtain ⟨Y,_,a,⟨e⟩⟩ := k n
  refine ⟨_, Shuttle.paired_adjust (Shuttle.paired_amplify Y p) e, fun y hy =>
    (amplify_near (b y hy) Y e).weaken (le_trans ?_ (d y hy))⟩
  change mass Y * m (B n) F = 1 at a
  exact le_of_eq (by linear_combination y.R * (12*δ) * a)

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
