module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Desk.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Arc

/-! Combining the estimates with the literal list criterion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Filter Real
open scoped Classical

namespace BSD.P2.Collision
open Desk

def proxy {F : Level} (h : ℝ) (s : Finset (Columns F)) :=
  (meet s fun c => (atX c.x).add (atX c.y)).scale h

variable {F : Level}

lemma proxy_here (h : ℝ) {s : Finset (Columns F)} (hne : s.Nonempty) :
    Here F (proxy h s) :=
  (Uses.meet hne (fun _ _ => (here_atX _).add (here_atX _))).scale _

lemma jets_proxy (h : ℝ) {s : Finset (Columns F)} (hne : s.Nonempty) :
    Uses JetOnly (proxy h s) := by
  have good (x) : Uses JetOnly (atX x) := by simp [Uses,atX,JetOnly]
  exact (Uses.meet hne (fun _ _ => (good _).add (good _))).scale _

abbrev board (u : Factorial) (F : Level) {a : ℚ} (ha : 0 < a) :=
  (⟨u,F,a,ha⟩ : Desk)

lemma tax_small (B τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ h : ℝ in atTop, B*tax h ≤ τ*h := by
  have t := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 20).add
    ((tendsto_const_nhds (x := 100)).div_atTop (tendsto_id (α := ℝ)))).const_mul B
  rw [mul_zero,add_zero,mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds hτ),eventually_gt_atTop 0] with h ht hh
  rw [← div_le_iff₀ hh]
  simpa only [tax,mul_div_assoc, add_div,id_eq] using ht

variable (v : IPlace F) {a : ℚ} (ha : 0 < a) {B ε : ℝ} (hε : 0 < ε)

include hε

lemma interp :
    ∀ᶠ h : ℝ in atTop, ∀ (u : Factorial) (w : ℝ), ∀ c, Outline v h c →
      ∀ s t : ℝ, 0 < s → 0 < t →
      let D := board u F ha
      let d := h*(s+t)
      d ≤ B → (d+ε)*(sun F v).width < w →
        D.cut (w • Pole.H) (pin (sun F v)) (d+ε) ≤
          D.cut (w • Pole.H) (atX c.x) s ⊔ D.cut (w • Pole.H) (atX c.y) t := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  let τ := ε*(sun F v).width
  have hτ := mul_pos hε (sun_width F v)
  filter_upwards [local_splits v ha' (B := B) hε,tax_small B τ hτ,eventually_ge_atTop 8,
    eventually_ge_atTop (B/(a:ℝ))] with h hl ht hh hba u w c hc s t hs₁ ht₁
  intro D d hd hw
  have hd₀ : 0 < d := mul_pos (by linarith) (by linarith)
  have total : s+t ≤ (a:ℝ) := le_of_mul_le_mul_left
    (hd.trans ((div_le_iff₀ ha').mp hba)) (by linarith)
  have paid : (s+t)*tax h ≤ τ := by
    apply le_of_mul_le_mul_left (a := h) _ (by linarith)
    rw [← mul_assoc,mul_comm h τ]
    exact le_trans (mul_le_mul_of_nonneg_right hd
      (show 0 ≤ tax h by unfold tax; linarith [log_nonneg (show 1 ≤ h by linarith)])) ht
  let q := w • Pole.H
  have hq : q.Valid D.F := Pole.Valid.H.smul _
  rw [cut_pin hq (sun_valid _ _) (Cell.pole_pos _) (by positivity)]
  refine drop_jets hq (hq.sub ((sun_valid _ _).smul _)) (sub_le_self _
    (smul_nonneg (by positivity) (Cell.pole_pos _).le)) c.x c.y s t 3 ?_
  let p := (w-τ) • Pole.H - d • sun F v
  have hp : p.Valid F := (Pole.Valid.H.smul _).sub ((sun_valid _ _).smul _)
  have hpw : 0 < p.width := by
    rw [Pole.width_sub,Pole.width_smul,Pole.width_smul,Pole.width_H]
    dsimp [τ]; linarith
  have hf (z) : p.down F (.finite z) = 0 := by
    simp [p,Pole.down_sub,Pole.down_smul,down_H,sun,Pole.down_place]
  filter_upwards [hl,c.global hp hpw hf w] with K hs hg n hn x hx
  let k := count s K
  let l := count t K
  have kk : k+(l:ℝ) ≤ K*(s+t) := by
    rw [mul_add]; exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
  have kln : k+l ≤ n := by
    have h := kk.trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))
    rw [← hn] at h
    exact_mod_cast h
  have kkd : h*(k+(l:ℝ)) ≤ K*d := by
    unfold d
    rw [mul_left_comm (K:ℝ)]
    gcongr
  have kkt : (k+(l:ℝ))*tax h ≤ K*τ := by
    have hlog := log_nonneg (show 1 ≤ h by linarith)
    refine (mul_le_mul_of_nonneg_right kk (show 0 ≤ tax h by unfold tax; positivity)).trans ?_
    rw [mul_assoc]; gcongr
  refine (hg n k l kln ?_ x hx.deg ?_ ?_).imp (fun g h => ⟨h.2,h.1.2⟩)
  · intro z
    refine (hc.fee hh z k l).mono ?_
    rw [Pole.down_sub,Pole.down_smul,Pole.down_smul, down_H,gauge_infinite,sun_down,mul_one]
    split
    · linarith [mul_nonneg (show 0 ≤ h by linarith) (Nat.cast_nonneg (α := ℝ) k)]
    · simpa using kkt
  · intro z
    refine Gauge.of_ultra _ (gauge_finite _) (fun i => ?_)
    simpa [q,Pole.down_sub,Pole.down_smul,down_H,sun,Pole.down_place] using hx.paid' (.finite z) i
  · intro z
    refine hs n k l _ hn hd kkd kln c hc z x hx.deg w (fun i => ?_)
    simpa [q,Pole.down_sub,Pole.down_smul,down_H,sun_down,mul_ite] using hx.paid' (.infinite z) i

lemma recover :
    ∀ᶠ h : ℝ in atTop, ∀ (u : Factorial) (w : ℝ), ∀ s, Mesh v h s →
      ∀ d ∈ Set.Icc (0:ℝ) B,
      let cut := (board u F ha).cut (w • Pole.H)
      (⨅ c ∈ s, cut (atX c.x) (h^2)⁻¹ ⊔ cut (atX c.y) ((d+ε/2)/h)) ≤
        cut (pin (sun F v)) d := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  filter_upwards [local_recover v (B := B) ha' hε] with h hl u w s hm d hd
  let D := board u F ha
  let p := w • Pole.H
  have hp : p.Valid D.F := Pole.Valid.H.smul _
  dsimp only
  rw [cut_pin hp (sun_valid F v) (Cell.pole_pos _) hd.1]
  refine splits_drop hp (hp.sub ((sun_valid F v).smul _))
    (sub_le_self _ (smul_nonneg hd.1 (Cell.pole_pos _).le)) s Columns.x Columns.y
    (h^2)⁻¹ ((d+ε/2)/h) (fun i hi => iInf₂_le i hi) ?_
  filter_upwards [hl] with K hr n hn x hx H
  have hv := hr n d hn hd s hm x hx.deg w (fun c hc => by
    obtain ⟨y,hy,vx,vy⟩ := H c hc
    refine ⟨_,⟨hy.deg,vx,vy⟩,fun i => ?_⟩
    simpa [p,Pole.down_smul,down_H] using hy.paid' (.infinite v) i)
  refine ⟨hx.deg,fun z i => ?_⟩
  rw [zero_mul,add_zero,Pole.down_sub,Pole.down_smul,Pole.down_smul]
  rw [sun,Pole.down_place]
  split
  · rename_i hz
    subst z
    simpa [down_H] using hv i
  · simpa [p,Pole.down_smul] using hx.paid' z i

include ha

lemma approximate (W : ℝ) :
    ∀ᶠ h : ℝ in atTop, ∃ s : Finset (Columns F), Mesh v h s ∧
      ∀ (u : Factorial) (w), w ≤ W → ∀ t,
        LevelLe u a w (pin (sun F v)) (t+ε) (proxy h s) t ∧
          LevelLe u a w (proxy h s) t (pin (sun F v)) (t-ε) := by
  let B := max 1 (W / (sun F v).width)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [mesh F v, interp v ha (B := B) hε,recover v (B := B) ha hε,
    eventually_gt_atTop 0, eventually_gt_atTop (2/ε)] with h hm hi hr hh hh'
  obtain ⟨s,hm⟩ := hm
  refine ⟨_,hm,fun u w hw t => ?_⟩
  let D := board u F ha
  let p := w • Pole.H
  let q := sun F v
  have hp : p.Valid D.F := Pole.Valid.H.smul _
  have hq : q.Valid D.F := sun_valid F v
  have cap : w ≤ B*q.width := hw.trans ((div_le_iff₀ (sun_width F v)).mp (le_max_right ..))
  have bot (d) (hd : 0 ≤ d) (h : w ≤ d*q.width) : D.cut p (pin q) d = ⊥ :=
    pin_bot hp hq (Cell.pole_pos _) hd (by simpa [p])
  have qpos := sun_width F v
  constructor
  · refine D.report (here_pin hq) (proxy_here _ hm.nonempty) ?_
    rw [proxy,scale hh]
    refine (meet_iff hm.nonempty).mpr fun c hc =>
      add_least (atX_zero hp c.x) (atX_zero hp c.y) (fun r s' hr hs hlt => ?_)
    rw [lt_div_iff₀' hh] at hlt
    refine (lower (add_le_add hlt.le (le_refl ε))).trans ?_
    rcases le_or_gt w ((h*(r+s')+ε)*q.width) with le|lt
    · rw [bot _ (by positivity) le]
      exact bot_le
    · have hB' := lt_of_mul_lt_mul_right (lt.trans_le cap) qpos.le
      exact hi u w _ (hm.outline _ hc) r s' hr hs (by linarith only [hB',hε]) lt
  · refine D.report (proxy_here _ hm.nonempty) (here_pin hq) ?_
    rcases le_or_gt (t-ε) 0 with le|lt
    · refine le_trans ?_ (lower le)
      rw [pin_zero hp hq (Cell.pole_pos _)]
      exact le_top
    let d := min (t-ε) B
    refine le_trans ?_ ((hr u w _ hm d ⟨le_min lt.le hB.le,min_le_right ..⟩).trans ?_)
    · rw [proxy,scale hh]
      refine le_iInf₂ fun c hc => ?_
      refine add_iff.mp ((meet_iff hm.nonempty).mp le_rfl c hc) _ _ ?_
      have le : d+ε ≤ t := by rw [← le_sub_iff_add_le]; exact min_le_left ..
      field_simp
      linarith only [mul_le_mul_of_nonneg_right le hh.le,(div_lt_iff₀ hε).mp hh']
    · rcases min_choice (t-ε) B with h|h
      · rw [show d = _ from h]
      · rw [show d = _ from h,bot B hB.le cap]
        exact bot_le

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
