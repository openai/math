module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Window
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Resetting a wave over a single slab

Using the slab estimate, damp the state with a smooth control.
The `Reset` rule, derived at the end, is what we'll iterate to get
feedback (see `Feedback`). Lose only subpowers in between resets, and
in all fixed orders of derivatives of the control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

open scoped Accelerate FastAdditive

set_option autoImplicit false

noncomputable section

open scoped Price VDom

open Wave Set Filter Topology
open Fourth.Twin (single single_congr single_eq_zero)

variable {ι : Type}
local notation "Zone" => (Set (X 4))
variable [Fintype ι]
  {j k n : ℕ}

variable {K : Scale}

/-! ### The reset rule -/

/-- Budget for derivatives of controls. -/
@[expose] public def Jets (n : ℕ) (γ B : ℝ) (g : Field ι) :=
  ∀ x : X 4, ∀ w : List (Fin 4), w.length ≤ n →
    ‖pds w g x‖ ≤ Real.exp (γ * x 0) * B

/-- Given initial budget `P`, the control `g` on the slab

* costs at most `M P` in derivatives up to `n`, after weighting,
* ensures the new solution costs the same in energy,
* gets a factor 1/2 at the end.

`M` will be a large subpower, `n` escaping.
-/
@[expose] public def Reset (D : Zone) (A : LinearEq ι) (j : ℕ) (γ W M : ℝ) (n : ℕ) : Prop :=
  ∀ (F : Field ι) (S s P : ℝ), Source D F S → S ≤ s → 0 < P →
    y D j (ret D A F) s ≤ Real.exp (γ*s) * P →
    (∀ t ∈ Icc s (s+W), M * h D (j-1) F t ≤ Real.exp (γ*t) * P) →
    ∃ g : Field ι, Source univ g (s+1) ∧ Ends univ g (s+W) ∧
      Jets n γ (M*P) g ∧
      (∀ t ∈ Icc s (s+W), y D j (ret D A (F-g)) t ≤ Real.exp (γ*t) * (M*P)) ∧
      y D j (ret D A (F-g)) (s+W) ≤ Real.exp (γ*(s+W)) * (P/2)

-- Thus enough to prove the rule for any fixed n and M = K^ε.

lemma reset_sat {R : ℋ (ℝ → ℕ → Prop)}
    (h : ∀ ε : ℝ, 0 < ε → ∀ n, Ev (R (K.val ^ ε) n)) :
    ∃ (M : ℋ ℝ) (n : ℋ ℕ), K.Bd 0 M ∧ (∀ i, Ev (i ≤ n)) ∧ Ev (1 ≤ M ∧ R M n) := by
  have test : ∀ᶠ p : ℝ × ℕ in 𝓝[>] 0 ×ˢ atTop, Ev (R (K.val ^ p.1) p.2) :=
    (tendsto_fst.eventually eventually_mem_nhdsWithin).mono fun p hp => h _ hp _
  obtain ⟨p, hp, good⟩ := Spillover.extract _ (fun p : ℝ × ℕ => R (K.val ^ p.1) p.2) test.frequently
  obtain ⟨(cv : Cv p.1 0), (pos : Ev (0 < p.1))⟩ := tendsto_nhdsWithin_iff.mp hp.fst
  exact ⟨_, _, (cv.mag_rpow K).bd, fun i => hp.snd.eventually (eventually_ge_atTop i),
    (pos.mono fun h => Real.one_le_rpow K.one_lt.le h.le).and good⟩

/-! ### Extending and smoothing a control -/

def flat (K : Scale) (D : ℋ Zone) (V : ℋ ℝ) :=
  (View.of K D).weigh (fun _ => V)

lemma blur_ext_zero [Cur] {H : Harbor 4} {r : ℝ} {F : Field ι} {x : X 4}
    (hv : H.Valid) (hr : r ∈ Icc (0:ℝ) 1)
    (h : ∀ z ∈ H.D, |z 0 - x 0| ≤ 2 → F z = 0) :
    K.blur .omni r (H.extend F) x = 0 := by
  refine (K.blur_congr (g := 0) BlurWindow.omni_valid ?_).trans ?_
  · rw [BlurWindow.omni_reads hr.1]
    intro y hy
    apply hv.extend_zero_if
    intro z hz
    have zy := (clock_dist z y).trans (hz.2.1.trans hv.le_one)
    have yx := (clock_dist y x).trans ((Metric.mem_closedBall.mp hy).trans hr.2)
    exact h z hz.1 (by price only [zy, yx])
  · rw [K.blur_zero]; rfl

/-- Given a pulse, smooth it into an admissible control `g`.
`flat` is the view weighted by a single size factor `V`, because
the exponential varies little across a slab. -/
lemma smooth_control {H : ℋ (Harbor 4)} {V s : ℋ ℝ}
    {g₀ : ℋ (Field ι)} {η : ℝ}
    (hs : K.Safe H) (hj : 1 ≤ j) (hp : 0 < η)
    (hl : (flat K H.D V).Low j (4*η) g₀)
    (hz : Ev (Quiet H.D g₀ (s+4) ∧ Ends H.D g₀ (s+6))) :
    ∃ g : ℋ (Field ι),
      Ev (Source univ g (s+1) ∧ Ends univ g (s+8)) ∧
      (flat K univ V).Band j (5*η) (4*η) g ∧
      (flat K H.D V).Low (j-1) (-η) (g-g₀) := by
  have ext : (flat K univ V).Low j (4*η) (H.extend g₀) :=
    hl.ck_extend hs fun _ _ _ hy => ⟨hy.mono fun h => h.1, .refl⟩
  let r : ℋ ℝ := K.val ^ (-(5*η))
  have mag : K.Mag (-(5*η)) r := by unfold r; vdom
  have rp : Ev (0 < r) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  have hr : Ev (r ∈ Icc (0:ℝ) 1) := by
    exact rp.mono fun rp =>
      ⟨rp.le, Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (by price only [hp])⟩
  refine ⟨K.blur .omni r (H.extend g₀), ?_, ?_, ?_⟩
  · have sm := ext.blur_smooth K.blurry_omni rp
      (fun _ _ _ _ => ⟨Ev.all (mem_univ _), .refl⟩)
    evt [hz, sm, hs.1, hr] with hz sm hv hr
    refine ⟨⟨fun _ _ => sm.contDiffAt, ?_⟩, ?_⟩
    · exact fun _ _ hx => blur_ext_zero hv hr (fun _ h d => hz.1 _ h (by price! only [d, hx]))
    · exact fun _ _ hx => blur_ext_zero hv hr (fun _ h d => hz.2 _ h (by price! only [d, hx]))
  · exact ext.blur_band K.blurry_omni rp mag.lo
      (fun _ _ _ _ => ⟨Ev.all (mem_univ _), .refl⟩)
  · have err := ext.blur_error K.blurry_omni rp (by positivity : 0 ≤ 5*η) mag.bd
      (U := flat K H.D V) (fun _ _ _ _ => ⟨Ev.all (mem_univ _), .refl⟩)
      (Nat.sub_le j 1)
    rw [show 4*η - ((j : ℝ) - ↑(j-1 : ℕ)) * (5*η) = -η by
      rw [Nat.cast_sub hj, Nat.cast_one]; ring] at err
    have delta : (flat K H.D V).Low (j-1) (-η) (H.extend g₀ - g₀) :=
      (hl.lower (Nat.sub_le j 1)).ck_extend_error hs
        (fun _ _ _ hy => ⟨hy.mono fun h => h.1, .refl⟩) (fun _ h => h)
    exact (err.add delta).congr (Ev.all (sub_add_sub_cancel ..))

/-! ### Bounded-slab estimates -/

-- Keep the hypotheses together.

structure Medium (K : Scale) (D : ℋ Zone) (A : ℋ (LinearEq ι)) (j : ℕ)
    (γ : ℋ ℝ) (W : ℝ) [DecidableEq ι] : Prop where
  stable : Stable D A j γ
  low : (View.of K D).Low (j+5) 0 A
  width : 10 ≤ W

variable {D : ℋ Zone} {A : ℋ (LinearEq ι)}
  {V s γ : ℋ ℝ} {W a η : ℝ}

private lemma absorb_six {Y I F C L δ : ℝ} (hc : 0 < C) (hy : 0 ≤ Y) (hf : 0 ≤ F)
    (d1 : δ ≤ 1) (d2 : δ * (C * (1+L)) ≤ 1/4)
    (est : Y ≤ C * (I + δ * (F + (1+L)*(2*Y)))) :
    2*Y ≤ 4*C * (I + F) := by
  linear_combination 4*est + (4*C*F)*d1 + (8*Y)*d2

-- Same peak argument as `maximum`, but absorbing the cost's lower energy
-- term via small duration rather than via thin support.

private lemma six_step [DecidableEq ι] (hs : Stable D A j γ) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, Ev (
      ∀ (u f : Field ι), Solves D A u f →
      ∀ s t, s ≤ t → t-s ≤ δ →
      ∃ r ∈ Icc s t, y D 6 u t ≤ C * (y D 6 u s + h D 5 f r)) := by
  obtain ⟨L, hL, hb⟩ := hs.coeff5
  obtain ⟨C, hC, step⟩ := hs.short (le_refl 6) 1
  let δ := min 1 (1/4 / (C * (1+L)))
  have hd : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1 := min_le_left ..
  have d2 : δ * (C * (1+L)) ≤ 1/4 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨δ, hd, 4*C, ?_⟩
  evt [hb, step, hs.domain] with hb step hD
  intro u f hu s t hst hδ
  obtain ⟨p, hp, near⟩ := peak (nonempty_Icc.mpr hst) (fun _ => y_nn)
    (y_compact hD (c_past hu.smooth) s 6)
  have hd' : p - s ≤ δ := (sub_le_sub_right hp.2 _).trans hδ
  obtain ⟨r, hr, hr'⟩ := step t u f hu.past s p hp.1 hp.2 (hd'.trans d1)
  have hr : r ∈ Icc s t := ⟨hr.1, hr.2.trans hp.2⟩
  refine ⟨r, hr, (near t ⟨hst, le_rfl⟩).trans ?_⟩
  have hc : cost D A 6 u f r ≤ h D 5 f r + (1+L)*(2*y D 6 u p) := by
    have hy := (y_lower (by decide : 5 ≤ 6)).trans (near r hr)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (add_le_add hy (mul_le_mul (hb r) hy y_nn hL.le))
  have he := mul_le_mul hd' hc cost_nn hd.le
  exact absorb_six hC y_nn h_nn d1 d2
    (hr'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hC.le))

section
variable [DecidableEq ι] (m : Medium K D A j γ W)
include m

variable {u f : ℋ (Field ι)}

/-- Lower energy and slice source control cost (same budget). -/
lemma Medium.cost_dom {t : ℋ ℝ} (hk : k ∈ Icc 6 (j+4))
    (hf : K.g.Dom (h D (k-1) f t) V) (hy : K.g.Dom (y D (k-1) u t) V) :
    K.g.Dom (cost D A k u f t) V := by
  obtain ⟨lo, hi⟩ := hk
  have h5 := y_lower_dom (by omega : 5 ≤ k-1) hy
  have ha := h_unweighted m.stable.sub (m.low.lower (by omega : k-1 ≤ j+5)) (t := t)
  exact hf.add (hy.add (by simpa only [Real.rpow_zero, one_mul] using ha.mul h5))

/-- Local propagation of energy on bounded slabs.

Base at order six: uniform coefficient bounds, iterate the short-duration
estimate with absorption. Then higher orders can see subpower coefficients;
propagate across whole slab at once using lower-order energies. -/
lemma Medium.bound (hu : Ev (Solves D A u f))
    (hk : k ∈ Icc 6 (j+4))
    (hi : K.g.Dom (y D k u s) V)
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc s (s+W)) → K.g.Dom (h D (k-1) f t) V) :
    ∀ t : ℋ ℝ, Ev (t ∈ Icc s (s+W)) → K.g.Dom (y D k u t) V := by
  obtain ⟨lo, up⟩ := hk
  induction k, lo using Nat.le_induction with
  | base =>
    obtain ⟨δ, hd, C, step⟩ := six_step m.stable
    intro t ht
    let b (w : ℝ) : ℋ ℝ := min (s+w) t
    suffices K.g.Dom (y D 6 u (b W)) V from
      this.congr (ht.mono fun h => by unfold b; rw [min_eq_right h.2])
    refine arch_up (fun w => K.g.Dom (y D 6 u (b w)) V)
      (by price only [m.width] : 0 ≤ W) hd ?_ ?_
    · exact hi.congr (ht.mono fun h => by unfold b; rw [add_zero, min_eq_left h.1])
    intro x w hx le _ short prev
    obtain ⟨r, hr⟩ := Ev.exists_iff.mp ((step.and hu).mono fun h => h.1 u f h.2 (b x) (b w)
      (by unfold b; price only [le]) (by unfold b; price! only [short, hd]))
    obtain ⟨hr, est⟩ := Ev.and_iff.mp hr
    have hr : Ev (r ∈ Icc s (s+W)) := by
      evt [hr, ht]
      unfold b at hr
      price only [hr, ht, hx]
    exact (y_of_le est).trans ((prev.add (hf r hr)).const_mul C)
  | succ k lo ih =>
    specialize ih (y_lower_dom (by omega) hi)
      (fun t ht => h_lower_dom (by omega) (hf t ht)) (by omega)
    obtain ⟨C, _, step⟩ := m.stable.short (by omega : 6 ≤ k+1) W
    intro t ht
    obtain ⟨r, hr⟩ := Ev.exists_iff.mp (((step.and hu).and ht).mono fun h =>
      h.1.1 t u f h.1.2.past s t h.2.1 le_rfl (by price only [h.2.2]))
    obtain ⟨hr, est⟩ := Ev.and_iff.mp hr
    have hr := (hr.and ht).mono fun h => Icc_subset_Icc_right h.2.2 h.1
    have paid := m.cost_dom ⟨by omega, up⟩ (hf r hr) (ih r hr)
    refine (y_of_le est).trans ((hi.add ?_).const_mul C)
    vdom [ht, paid]

end

lemma h_flat {f : ℋ (Field ι)}
    (hd : Ev (D ⊆ Cyl.tube 1)) (hl : (flat K D V).Low k a f) (t : ℋ ℝ) :
    K.g.Dom (h D k f t) (V * K.val ^ a) :=
  h_low_of hd hl (fun _ hx => ⟨hx.mono fun h => h.1, Ev.all rfl⟩)

lemma h_diff {f g u : ℋ (Field ι)} {t : ℋ ℝ}
    (hd : Ev (Domain D)) (hf : Ev (COn ⊤ f D)) (hu : Ev (Solves D A u (f-g)))
    (df : K.g.Dom (h D k f t) V) (dg : K.g.Dom (h D k g t) V) :
    K.g.Dom (h D k (f-g) t) V :=
  .trans (h_of_le (by
    evt [hd, hf, hu]
    have hg := c_sub hf hu.source
    rw [sub_sub_cancel] at hg
    exact h_sub_le hd hf hg)) (df.add dg)

/-! ### Building the control -/

/-- Given homogeneous `v`, the ideal control (in our sign convention:
subtract it from the forcing). The homogeneous wave becomes the cut
wave, zero at the end of the slab. -/
def pulse (A : LinearEq ι) (s : ℝ) (v : Field ι) :=
  -single A (cut (s+4) 1 v)

section
variable {D : Zone} {A : LinearEq ι} {s : ℝ}
  {u v f g : Field ι}

omit [Fintype ι] in
lemma cut6 {x : X 4} (le : s+6 ≤ x 0) (v : Field ι) :
    cut (s+4) 1 v =ᶠ[𝓝 x] 0 :=
  cut_after zero_lt_one (by price only [le]) v

lemma pulse_support (hv : Solves D A v 0) :
    Quiet D (pulse A s v) (s+4) ∧ Ends univ (pulse A s v) (s+6) := by
  constructor
  · intro x hx le
    change - _ = _
    rw [single_congr A (cut_before zero_lt_one le v), hv.eqn hx, Pi.zero_apply, neg_zero]
  · intro x _ le
    change - _ = _
    rw [single_eq_zero A (cut6 le v), neg_zero]

lemma single_solve (ha : Regular D A) (hv : COn ⊤ v D) :
    Solves D A v (single A v) :=
  ⟨hv, fun _ hx => (ha.smooth _ hx).single ((hv _ hx).lower le_top), fun _ _ => rfl⟩

lemma pulse_c (ha : Regular D A) (hv : COn ⊤ v D) :
    COn ⊤ (pulse A s v) D :=
  fun _ hx => ((single_solve ha (cut_c zero_lt_one hv)).source _ hx).neg

-- The excess after removing the cut field sees only the actual forcing
-- and the control approximation error.

lemma diff_cut (ha : Regular D A) (hu : Solves D A u (f-g)) (hv : COn ⊤ v D) :
    Solves D A (u - cut (s+4) 1 v) (f - (g - pulse A s v)) := by
  rw [pulse, sub_neg_eq_add, ← sub_sub]
  exact hu.sub (single_solve ha (cut_c zero_lt_one hv))

end

variable {v : ℋ (Field ι)}

/-- From initial energy at j+4: propagate on slab, recover two fewer
derivatives pointwise, then spend another two on the pulse. -/
lemma pulse_low [DecidableEq ι] (m : Medium K D A j γ W)
    (hv : Ev (Solves D A v 0))
    (hi : K.g.Dom (y D (j+4) v s) (V * K.val ^ a)) :
    (flat K D V).Low j a (pulse A s v) := by
  let d := (flat K D V).restrict (fun x => Ev (x 0 ∈ Icc s (s+W)))
  have ha : d.bare.Low j 0 A :=
    (m.low.lower (by omega)).restrict (fun _ hx => ⟨hx.1, .refl⟩)
  have l : d.Low (j+2) a v := by
    have hj := m.stable.order
    have hy := m.bound hv ⟨by omega, le_rfl⟩ hi
      (fun t _ => h_flat m.stable.sub .zero t)
    refine recover_low m.stable.geom
      (T := s+W) (hv.mono fun h => h.past)
      (ha.lower (by omega)) .zero ?_
    rintro x ⟨(hx : Ev (x ∈ D)), ht⟩
    exact ⟨hx.and (ht.mono fun h => h.2), hy (x 0) ht⟩
  have p : d.Low j a (pulse A s v) := by
    simpa only [max_self, add_zero] using! ((cut_low zero_lt_one l (s+4)).single ha).neg
  intro x (hx : Ev (x ∈ D))
  rcases Ev.or_iff.mp (Ev.all (le_or_gt s (x 0))) with ge | lt
  · rcases Ev.or_iff.mp (Ev.all (le_or_gt (x 0) (s+W))) with le | gt
    · exact p x ⟨hx, ge.and le⟩
    · apply Gauge.Sym.zero.congr
      have hw := m.width
      evt [hv, gt]
      exact (pulse_support hv).2.after (by price only [gt, hw])
  · refine ⟨.of_ev ?_, fun w _ _ => ?_⟩
    · evt [m.stable.reg, hv, hx] with ha hv hx
      exact ((pulse_c ha hv.smooth) x hx).lower le_top
    · apply Gauge.Dom.zero.congr
      evt [m.stable.reg, hv, hx, lt] with ha hv hx lt
      symm
      exact (pulse_support hv).1.pds_zero ha.domain (pulse_c ha hv.smooth)
        ⟨hx, lt.le.trans (le_add_of_nonneg_right (by norm_num))⟩ w

/-! ### Weight conversions -/

lemma exp_swap {t : ℋ ℝ} (hg : ordinary.Dom γ 1)
    (ht : Ev (t ∈ Icc s (s+W))) :
    ordinary.Dom (Real.exp (γ*s)) (Real.exp (γ*t)) ∧
    ordinary.Dom (Real.exp (γ*t)) (Real.exp (γ*s)) := by
  constructor <;> apply shift_dom hg <;> vdom [ht]

variable {P : ℋ ℝ} {ε : ℝ}

lemma exp_slack {t : ℋ ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℋ E} (hg : ordinary.Dom γ 1)
    (hp : Ev (0 < P)) (ht : Ev (t ∈ Icc s (s+W))) (he : a < ε)
    (hz : K.g.Dom z (Real.exp (γ*s) * P * K.val ^ a)) :
    Ev (‖z‖ ≤ Real.exp (γ*t) * (K.val ^ ε * P)) := by
  vdom [(exp_swap hg ht).1, he, hz, hp]

lemma jets_bound {g : ℋ (Field ι)}
    (hg : ordinary.Dom γ 1) (hp : Ev (0 < P)) (he : a < ε)
    (hz : Ev (Quiet univ g s ∧ Ends univ g (s+W)))
    (hl : (flat K univ (Real.exp (γ*s)*P)).Low n a g) :
    Ev (Jets n γ (K.val ^ ε * P) g) := by
  apply Ev.forall_iff.mpr
  intro x
  apply Ev.forall_words
  intro w hw
  by_cases h : Ev (x 0 ∈ Icc s (s+W))
  · exact exp_slack hg hp h he (hl.jet w hw x (Ev.all (mem_univ _)))
  evt [Ev.not_iff.mpr h, hz, hp] with h hz hp
  have he : g =ᶠ[𝓝 x] 0 := by
    rcases lt_or_ge (x 0) s with lt | ge
    · exact hz.1.before lt
    · exact hz.2.after (lt_of_not_ge fun le => h ⟨ge, le⟩)
  rw [(pds_congr w he).trans (pds_zero _), norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg K.pos.le _) hp.le)

/-! ### Fixing constants -/

variable [DecidableEq ι]

/-- Damping condition for width `W` and highpass cost `C`.
Formulated on the waveform to which the slab estimate will be applied
(later, the actual solution minus the cut field).

The initial energy can be large, but must be small one derivative lower.
The forcing must be small. -/
def Damps (K : Scale) (D : ℋ Zone) (A : ℋ (LinearEq ι))
    (j : ℕ) (γ : ℋ ℝ) (W C : ℝ) :=
  ∀ (u f : ℋ (Field ι)) (s P : ℋ ℝ) (η : ℝ),
    Ev (Solves D A u f) → Ev (0 < P) → 0 < η →
    Ev (y D j u s ≤ C * (Real.exp (γ*s) * P)) →
    K.g.Dom (y D (j-1) u s) (Real.exp (γ*s)*P * K.val ^ (-η)) →
    (∀ t : ℋ ℝ, Ev (t ∈ Icc s (s+W)) →
      K.g.Dom (h D (j-1) f t) (Real.exp (γ*s)*P * K.val ^ (-η))) →
    Ev (y D j u (s+W) ≤ Real.exp (γ*(s+W)) * (P/2))

variable {C : ℝ}

lemma get_width (hs : Stable D A j γ)
    (ha : (View.of K D).Low (j+5) 0 A) (hC : 0 < C) :
    ∃ W, Medium K D A j γ W ∧ Damps K D A j γ W C := by
  obtain ⟨W, hW, L, _, h⟩ := ((eventually_ge_atTop (10 : ℝ)).and
    (hs.long (by positivity : 0 < 1/(4*C)))).exists
  have m : Medium K D A j γ W := ⟨hs, ha, hW⟩
  refine ⟨W, m, ?_⟩
  intro u f s P η hu hp hη hi hlo hf
  obtain ⟨r, hr⟩ := Ev.exists_iff.mp ((h.and hu).mono fun h =>
    h.1 _ _ _ h.2.past s (s+W) le_rfl (add_sub_cancel_left ..))
  obtain ⟨hr, est⟩ := Ev.and_iff.mp hr
  -- High-frequency gain will leave a quarter of the endpoint
  -- budget. Can cheaply pay the cost since a lower-order energy
  -- propagates across this fixed slab.
  have hj := hs.order
  have hy := m.bound hu ⟨by omega, by omega⟩ hlo
    (fun t ht => h_lower_dom (Nat.sub_le _ _) (hf t ht))
  have paid := m.cost_dom ⟨by omega, by omega⟩ (hf r hr) (hy r hr)
  have ht : Ev (s+W ∈ Icc s (s+W)) :=
    Ev.all ⟨by price only [hW], le_rfl⟩
  have slip := exp_slack (K := K) hs.gamma hp ht (neg_neg_of_pos hη)
    (z := 4 * (L * cost D A j u f r)) (by vdom [paid])
  evt [est, hi, slip]
  rw [Real.rpow_zero, one_mul, Real.norm_eq_abs] at slip
  refine est.trans ?_
  have first : _ ≤ Real.exp (γ * (s+W)) * P / 4 :=
    calc 1/(4*C) * Real.exp (γ*W) * y D j u s
      _ ≤ 1/(4*C) * Real.exp (γ*W) * (C * (Real.exp (γ*s) * P)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by rw [mul_add, Real.exp_add]; field_simp
  linear_combination first + (abs_le.mp slip).2 / 4

/-! ### Compare initial and updated waves -/

section
variable {D : Zone} {A : LinearEq ι} {F g : Field ι} {S s : ℝ}

omit [DecidableEq ι] in
public lemma delayed (ha : Regular D A) (hF : Source D F S) (hle : S ≤ s)
    (hg : Source univ g (s+1)) :
    Solves D A (ret D A (F-g)) (F-g) ∧
    EqOn (ret D A (F-g)) (ret D A F) (past D s) ∧
    (∀ t ≤ s, ∀ k, y D k (ret D A (F-g)) t = y D k (ret D A F) t) := by
  have le : s ≤ s+1 := le_add_of_nonneg_right zero_le_one
  have hu := hF.sub_global hg (hle.trans le)
  have eq := ret_eq ha hu hF (t := s) (by
    intro x hx
    rw [Pi.sub_apply, hg.quiet _ trivial (hx.2.trans le), sub_zero])
  exact ⟨hu.solves ha, eq, fun _ ht _ =>
    y_congr ha.domain (c_past (hu.solves ha).smooth) (c_past (hF.solves ha).smooth) eq ht⟩

end

/-! ### Putting the single-slab result together -/

lemma pick {p : ℝ} (pn : 0 ≤ p) (he : 0 < ε) :
    ∃ η > (0:ℝ), 4*η < ε ∧ 4*η + p * max (5*η) 0 < ε := by
  let η := ε / (5 + 5*p)
  have hη : 0 < η := by unfold η; positivity
  have gap : 4*η + p * max (5*η) 0 < ε := by
    rw [max_eq_left (by positivity : 0 ≤ 5*η)]
    have e : η * (5 + 5*p) = ε := div_mul_cancel₀ _ (by positivity)
    linear_combination e + hη
  have gap₀ : 4*η < ε := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) gap
  exact ⟨η, hη, gap₀, gap⟩

/-- Reset with access to the coefficients five derivatives beyond `j`. -/
public theorem Stable.reset (hs : Stable D A j γ)
    (ha : (View.of K D).Low (j+5) 0 A) :
    ∃ W : ℝ, 10 ≤ W ∧ ∃ (M : ℋ ℝ) (n : ℋ ℕ),
      K.Bd 0 M ∧ (∀ i, Ev (i ≤ n)) ∧ Ev (1 ≤ M ∧ Reset D A j γ W M n) := by
  obtain ⟨C, hC, lift⟩ := hs.lowpass
  obtain ⟨W, m, hd⟩ := get_width hs ha hC
  obtain ⟨δ, safe, _⟩ := hs.safe K
  have hj := hs.order
  have width := m.width
  refine ⟨W, width, reset_sat ?_⟩
  intro ε he n
  -- Use a small enough scale exponent that even the cost of
  -- n derivatives can fit.
  obtain ⟨η, hη, gap₀, gap⟩ := pick (Nat.cast_nonneg (n-j)) he

  unfold Reset
  refine Ev.forall_iff.mpr fun F => Ev.forall_iff.mpr fun S =>
    Ev.forall_iff.mpr fun s => Ev.forall_iff.mpr fun P =>
    Ev.imp_iff.mpr fun hF => Ev.imp_iff.mpr fun hle =>
    Ev.imp_iff.mpr fun hp => Ev.imp_iff.mpr fun hi => Ev.imp_iff.mpr fun hf => ?_

  -- Low pass v of the initial wave, leaving a cheap tail.
  let V : ℋ ℝ := Real.exp (γ*s)*P
  let u₀ : ℋ (Field ι) := ret D A F
  have init : K.g.Dom (y D j u₀ s) V := y_of_le hi
  have smooth := (hs.reg.and hF).mono fun h => (h.2.solves h.1).smooth
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp ((lift.and smooth).mono fun h =>
    h.1 u₀ h.2 s (K.val ^ η) (Real.rpow_pos_of_pos K.pos _))
  rw [Ev.and_iff, Ev.and_iff, Ev.and_iff] at hv
  obtain ⟨hv, tail, down, up⟩ := hv
  have tiny : K.g.Dom (y D (j-1) (u₀-v) s) (V*K.val^(-η)) :=
    (y_of_le down).trans (by vdom [init])
  have high : K.g.Dom (y D (j+4) v s) (V*K.val^(4*η)) :=
    (y_of_le up).trans (by vdom +npow [init])

  -- Smooth the pulse and submit it.
  obtain ⟨g, hg, band, err⟩ := smooth_control safe (by omega : 1 ≤ j) hη
    (pulse_low m hv high) (hv.mono fun h =>
      ⟨(pulse_support h).1, fun x _ => (pulse_support h).2 x trivial⟩)
  have src := hg.mono fun h => h.1
  have ends : Ev (Ends univ g (s+W)) :=
    hg.mono fun h => h.2.later (by price only [width])
  refine Ev.exists_iff.mpr ⟨g, src.and (ends.and (Ev.and ?_ ?_))⟩
  · exact jets_bound (W := W) hs.gamma hp gap
      ((src.mono fun h => h.quiet.earlier (lt_add_one _).le).and ends) (band n)

  -- Energy budget for the new solve u. Up to time s, it matches u₀.
  let u : ℋ (Field ι) := ret D A (F-g)
  have fac := ((hs.reg.and hF).and (hle.and src)).mono fun ⟨⟨ha, hF⟩, le, src⟩ =>
    delayed ha hF le src
  rw [Ev.and_iff, Ev.and_iff] at fac
  obtain ⟨(hu : Ev (Solves D A u (F-g))), eq, same⟩ := fac
  have cF := hF.mono fun h => h.smooth
  have feed (t : ℋ ℝ) (ht : Ev (t ∈ Icc s (s+W))) :
      K.g.Dom (h D (j-1) F t) (V*K.val^(-η)) := by
    have b := (hf.and ht).mono fun h => h.1 t h.2
    unfold V
    vdom [b, Ev.all (show 0 ≤ h D (j-1) F t from h_nn), (exp_swap hs.gamma ht).2, gap₀, hη]

  apply Ev.and
  · -- Across the slab: bound u directly.
    have low : (flat K D V).Low (j-1) (4*η) g :=
      (band.low.lower (Nat.sub_le j 1)).restrict (fun _ _ => ⟨Ev.all (mem_univ _), .refl⟩)
    have init : K.g.Dom (y D j u s) V := init.congr (same.mono fun h => (h s le_rfl j).symm)
    have yb := m.bound hu (k := j) ⟨by omega, by omega⟩ (s := s)
      (by vdom [init, hη])
      (fun t ht => h_diff hs.domain cF hu (by vdom [feed t ht, hη]) (h_flat hs.sub low t))
    refine Ev.forall_imp.mpr fun t ht => ?_
    exact (exp_slack hs.gamma hp ht gap₀ (yb t ht)).mono fun h => (le_abs_self _).trans h

  · -- Endpoint: subtract the cut wave and apply the damping.
    let w : ℋ (Field ι) := u - cut (s+4) 1 v
    have hw : Ev (Solves D A w (F - (g - pulse A s v))) := by
      evt [hs.reg, hu, hv] with ha hu hv
      exact diff_cut ha hu hv.smooth
    have start (k : ℕ) : Ev (y D k (u₀ - v) s = y D k w s) := by
      evt [hs.reg, smooth, hv, hw, eq] with ha smooth hv hw eq
      refine y_congr ha.domain (c_past (c_sub smooth hv.smooth))
        (c_past hw.smooth) ?_ le_rfl
      intro x hx
      have le : x 0 ≤ s+4 := hx.2.trans (le_add_of_nonneg_right (by norm_num))
      exact congrArg₂ (· - ·) (eq hx).symm (cut_before zero_lt_one le v).self_of_nhds.symm
    have endpt := hd _ _ s P η hw hp hη
      (by
        evt [tail, hi, start j] with tail hi start
        exact start.ge.trans (tail.trans (mul_le_mul_of_nonneg_left hi hC.le)))
      (tiny.congr (start _))
      (fun t ht => h_diff hs.domain cF hw (feed t ht) (h_flat hs.sub err t))
    evt [hs.domain, hu, endpt] with ha hu endpt
    refine le_trans (le_of_eq (y_germ ha hu.smooth ?_)) endpt
    intro x _ hx
    have le : s+6 ≤ x 0 := by rw [hx]; price only [width]
    exact (cut6 le v).mono fun _ h => (sub_eq_self.mpr h).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
