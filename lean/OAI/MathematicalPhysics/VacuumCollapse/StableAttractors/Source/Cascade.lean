module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.ODE.Gronwall

/-!
# One-step lower triangular propagator estimate

Bound the full propagator on given data by approximating the evolution
modulo a subspace and telescoping errors over a mesh of steps ≤1. A
strict exponential gap on **either** level gives a uniform bound, not
losing any exponent on the other level. Used for uniform voice stability
and indicial estimates. Operated on Current sequences of intervals, so all
continuity assumptions and propagator identities are ordinary-real.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cascade

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Gauge

variable {E : Type} [NormedAddCommGroup E]

/-- Ordered subinterval of length at most one. -/
structure Tiny (s t a b : ℝ) : Prop where
  lo : s ≤ a
  le : a ≤ b
  hi : b ≤ t
  len : b-a ≤ 1

private lemma telescope {s t d c : ℝ} (hst : s ≤ t) (hd : 0 < d) (hc : 0 ≤ c) (f : ℝ → E)
    (h : ∀ a b, Tiny s t a b →
      ‖f b - f a‖ ≤ c * Real.exp (-d*(a-s))) :
    ‖f t - f s‖ ≤ (1-Real.exp (-d))⁻¹ * c := by
  have pos : 0 < 1-Real.exp (-d) := by simp [hd]
  rw [← div_eq_inv_mul, le_div_iff₀ pos]
  suffices ∀ (n : ℕ) a, s ≤ a → a ≤ t → t-a ≤ n →
      ‖f t - f a‖ * (1-Real.exp (-d)) ≤ c * Real.exp (-d*(a-s)) by
    simpa using this _ s le_rfl hst (Nat.le_ceil _)
  intro n
  induction n with
  | zero =>
    intro a ha hat hlen
    simp only [Nat.cast_zero, sub_nonpos] at hlen
    rw [le_antisymm hat hlen, sub_self, norm_zero, zero_mul]
    exact mul_nonneg hc (Real.exp_pos _).le
  | succ n ih =>
    intro a ha hat hlen
    by_cases e : t-a ≤ 1
    · exact (mul_le_of_le_one_right (norm_nonneg _) (by simp [Real.exp_nonneg])).trans
        (h a t ⟨ha, hat, le_rfl, e⟩)
    push_cast at hlen
    have ab : a ≤ a+1 := le_add_of_nonneg_right zero_le_one
    have bt : a+1 ≤ t := by linarith only [e]
    have hi := ih (a+1) (ha.trans ab) bt (by linarith only [hlen])
    have hj := h a (a+1) ⟨ha, ab, bt, by simp⟩
    rw [show -d*(a+1-s) = -d*(a-s) + -d by ring, Real.exp_add, ← mul_assoc] at hi
    refine (mul_le_mul_of_nonneg_right
      (norm_sub_le_norm_sub_add_norm_sub _ (f (a+1)) _) pos.le).trans ?_
    rw [add_mul]
    refine (add_le_add hi (mul_le_mul_of_nonneg_right hj pos.le)).trans ?_
    exact le_of_eq (by ring)

lemma Tiny.left {s t a b} (h : Tiny s t a b) : a ∈ Icc s t :=
  ⟨h.lo, h.le.trans h.hi⟩

lemma Tiny.right {s t a b} (h : Tiny s t a b) : b ∈ Icc s t :=
  ⟨h.lo.trans h.le, h.hi⟩

variable {G : Gauge} {s t d k : ℋ ℝ}

lemma telescope_left (hst : Ev (s ≤ t)) (hd : G.Safe (Ioi 0) d) (f : ℋ (ℝ → E))
    (h : ∀ a b : ℋ ℝ, Ev (Tiny s t a b) →
      G.Dom (f b - f a) (k * Real.exp (-d*(a-s)))) :
    G.Dom (f t - f s) k := by
  obtain ⟨c, hc, w⟩ := Dom.uniform
    (x := fun p : ℝ × ℝ => f p.2 - f p.1) (a := fun p => k * Real.exp (-d*(p.1-s)))
    (p := fun p => Tiny s t p.1 p.2) (fun p => h _ _)
  have ds : G.Dom (1-Real.exp (-d))⁻¹ 1 := hd.dom_of_continuousOn
    (f := fun d => (1-Real.exp (-d))⁻¹)
    ((continuousOn_const.sub (Real.continuous_exp.comp continuous_id.neg).continuousOn).inv₀
      (fun d hd => (show 0 < 1 - Real.exp (-d) by simp [show 0 < d from hd]).ne'))
  have cs := (ds.mul hc).congr_right (Ev.all (one_mul _))
  apply cs.apply
  evt [hst, w, hd.mem]
  rw [mul_assoc]
  refine telescope hst ‹d ∈ Ioi 0› (mul_nonneg (zero_le_one.trans w.1) (abs_nonneg _)) f ?_
  intro a b hab
  simpa [abs_mul, mul_assoc] using w.2 (a, b) hab

lemma telescope_right (hst : Ev (s ≤ t)) (hd : G.Safe (Ioi 0) d) (f : ℋ (ℝ → E))
    (h : ∀ a b : ℋ ℝ, Ev (Tiny s t a b) →
      G.Dom (f b - f a) (k * Real.exp (-d*(t-b)))) :
    G.Dom (f t - f s) k := by
  have w := telescope_left (hst.mono fun _h => neg_le_neg _h) hd (fun u => f (-u)) (k := k)
  refine (w ?_).neg.congr (by evt []; simp)
  intro a b hab
  have hn : Ev (Tiny s t (-b) (-a)) := by
    evt [hab]
    rcases hab with ⟨_, _, _, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  exact ((h _ _ hn).neg.congr (by evt []; simp)).congr_right
    (by evt []; rw [sub_neg_eq_add, sub_neg_eq_add, add_comm t])

open Ode

def decay (d a b : ℝ) := Real.exp (-d*(b-a))

lemma decay_pos (d a b : ℝ) : 0 < decay d a b := Real.exp_pos _

lemma decay_rate {d d' a b : ℝ} (hab : a ≤ b) (h : d ≤ d') :
    decay d' a b ≤ decay d a b :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sub_nonneg.mpr hab))

lemma decay_mono {d a b c : ℝ} (hd : 0 ≤ d) (h : b ≤ c) :
    decay d a c ≤ decay d a b :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hd))

lemma decay_dom {r p : ℋ ℝ} (hst : Ev (s ≤ t)) (hp : Ev (r ≤ p)) :
    G.Dom (decay p s t) (decay r s t) :=
  Dom.of_le (by
    evt [hst, hp]
    simpa only [Real.norm_eq_abs, abs_of_pos (decay_pos ..)] using decay_rate hst hp)

lemma decay_extra {r p : ℋ ℝ} (hst : Ev (s ≤ t)) (hp : Ev (r ≤ p)) :
    G.Dom (decay (p-r) s t) 1 :=
  (decay_dom hst (hp.mono fun e => sub_nonneg.mpr e)).congr_right (by evt []; simp [decay])

/-- Exponential rates permitting lossless convolution: requested decay r, shadow rate p,
error rate q. Strict gap on either side (strict at the Safe scale). -/
structure Gap (G : Gauge) (r p q : ℋ ℝ) : Prop where
  safe : G.Safe (Ici 0) r
  left : Ev (r ≤ p)
  right : Ev (r ≤ q)
  strict : G.Safe (Ioi 0) (p-r) ∨ G.Safe (Ioi 0) (q-r)

/-- Telescope increments controlled by a convolution. -/
lemma Gap.sum {r p q : ℋ ℝ} (H : Gap G r p q) (hst : Ev (s ≤ t)) (f : ℋ (ℝ → E))
    (h : ∀ a b : ℋ ℝ, Ev (Tiny s t a b) →
      G.Dom (f b - f a) (decay q b t * (decay p s a * k))) :
    G.Dom (f t - f s) (decay r s t * k) := by
  have both (a b : ℋ ℝ) (hab : Ev (Tiny s t a b)) :
      G.Dom (f b - f a) ((decay r s t * k) * (decay (p-r) s a * decay (q-r) b t)) := by
    have extra : G.Dom (Real.exp (r*(b-a))) 1 := by
      refine (H.safe.dom_of_continuousOn Real.continuous_exp.continuousOn).mono_left ?_
      evt [H.safe.mem, hab]
      simpa using (mul_le_of_le_one_right ‹r ∈ Ici 0› hab.len)
    refine (h a b hab).trans (((extra.mul_right _).congr_right (Ev.all (one_mul _))).congr ?_)
    evt []
    unfold decay
    conv_rhs => rw [← mul_assoc, ← Real.exp_add]
    rw [mul_right_comm _ k, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rcases H.strict with gap|gap
  · refine telescope_left hst gap f (fun a b hab => (both a b hab).trans (Dom.mul_left ?_ _))
    exact ((decay_extra (hab.mono Tiny.hi) H.right).mul_left _).congr_right
      (Ev.all (mul_one _))
  · refine telescope_right hst gap f (fun a b hab => (both a b hab).trans (Dom.mul_left ?_ _))
    exact ((decay_extra (hab.mono Tiny.lo) H.left).mul_right _).congr_right
      (Ev.all (one_mul _))

variable [NormedSpace ℝ E]

/-- Upgrade a bound modulo faster modes (or a strictly faster bound modulo modes),
possibly projecting at the final time. `residue`: `m` approximates the trajectory
modulo `error`; `advance`: closure in the error spaces, including flow invariance.
We only need short-time estimates on the quotient problem's ambient propagator.

Apply also with `Q` the identity. -/
theorem estimate [CompleteSpace E] {A : ℋ (ℝ → E →L[ℝ] E)} {y : ℋ E} {r p q : ℋ ℝ}
    (gap : Gap G r p q) (hst : Ev (s ≤ t)) (hc : Ev (Coeff A s t))
    (short : ∀ a b : ℋ ℝ, Ev (Tiny s t a b) → ∀ x : ℋ E, G.Dom (prop A a b x) ‖x‖)
    (m : ℋ (ℝ → E))
    (hm : ∀ a : ℋ ℝ, Ev (a ∈ Icc s t) → G.Dom (m a) (decay p s a * ‖y‖))
    (error : ℋ (ℝ → E → Prop))
    (residue : ∀ a : ℋ ℝ, Ev (a ∈ Icc s t) → Ev (error a (prop A s a y - m a)))
    (advance : ∀ a b : ℋ ℝ, Ev (Tiny s t a b) →
      Ev (∀ x z, error a x → error b z → error b (prop A a b x - z)))
    (Q : ℋ (E →ₗ[ℝ] E)) (hQ : ∀ x : ℋ E, G.Dom (Q x) ‖x‖)
    (tail : ∀ a : ℋ ℝ, Ev (a ∈ Icc s t) → ∀ x : ℋ E, Ev (error a x) →
      G.Dom (Q (prop A a t x)) (decay q a t * ‖x‖)) :
    G.Dom (Q (prop A s t y)) (decay r s t * ‖y‖) := by
  let f : ℋ (ℝ → E) := fun a => Q (prop A a t (m a))
  have diff : G.Dom (f t - f s) (decay r s t * ‖y‖) := by
    refine gap.sum hst f ?_
    intro a b hab
    have ha := hab.mono Tiny.left
    have hb := hab.mono Tiny.right
    -- e is an impulse in the error space: subtract successive residues.
    let e : ℋ E := m b - prop A a b (m a)
    have facts : Ev (error b e ∧ Q (prop A b t e) = f b - f a) := by
      have step := advance a b hab
      have ea := residue a ha
      have eb := residue b hb
      evt [step, ea, eb, hc, ha, hb]
      have ha := Icc_subset_uIcc ha
      have hb := Icc_subset_uIcc hb
      have ab := hc.mono ha hb
      constructor
      · have d := step _ _ ea eb
        have tr : prop A a b (prop A s a y) = prop A s b y :=
          DFunLike.congr_fun ((hc.mono left_mem_uIcc ha).prop_trans ab) _
        rw [map_sub, tr, sub_sub_sub_cancel_left] at d
        exact d
      · have tr : prop A b t (prop A a b (m a)) = prop A a t (m a) :=
          DFunLike.congr_fun (ab.prop_trans (hc.mono hb right_mem_uIcc)) _
        dsimp only [e]
        rw [map_sub, tr, map_sub]

    -- Short-time control yields p-decay for e; then apply the tail bound.
    have db : G.Dom (m b) (decay p s a * ‖y‖) := by
      refine (hm b hb).mono ?_
      have hp := gap.left
      evt [hab, hp, gap.safe.mem]
      simp only [abs_mul, abs_of_pos (decay_pos ..), abs_norm]
      exact mul_le_mul_of_nonneg_right
        (decay_mono (le_trans ‹r ∈ Ici 0› hp) hab.le) (norm_nonneg _)
    have err := db.sub ((short _ _ hab _).trans (hm a ha).norm)
    exact ((tail b hb e (facts.mono And.left)).congr (facts.mono And.right)).trans
      (err.norm.mul_left _)

  -- It remains to account for the last shadow and the first residue.
  have ft : G.Dom (f t) (decay r s t * ‖y‖) :=
    (((hQ _).trans (hm t (hst.mono right_mem_Icc.mpr)).norm).trans
      ((decay_dom hst gap.left).mul_right _)).congr (by evt []; simp [f])
  have fs := (ft.sub diff).congr (Ev.all (sub_sub_cancel _ _))
  have hs := hst.mono left_mem_Icc.mpr
  have ms : G.Dom (m s) ‖y‖ := (hm s hs).congr_right (by evt []; simp [decay])
  have rem : Ev (error s (y - m s)) := (residue s hs).mono fun h => by simpa using h
  have last := (tail s hs _ rem).trans ((Dom.self_norm.sub ms).norm.mul_left _)
  exact ((last.trans ((decay_dom hst gap.right).mul_right _)).add fs).congr
    (by evt []; simp [f])

/-! ### Helpers for Current bounds -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma op {A : ℋ (E →L[ℝ] F)}
    (h : ∀ x : ℋ E, G.Dom (A x) (k * ‖x‖)) : G.Dom A k := by
  obtain ⟨c, hc, hx⟩ := Dom.uniform (x := fun x => A x) (a := fun x => k * ‖x‖)
    (p := fun _ => True) (fun x _ => h x)
  apply hc.apply
  evt [hx]
  exact A.opNorm_le_bound (mul_nonneg (zero_le_one.trans hx.1) (abs_nonneg _))
    (fun x => by simpa [mul_assoc] using hx.2 x trivial)

lemma eval {A : ℋ (E →L[ℝ] F)}
    (h : G.Dom A k) (x : ℋ E) : G.Dom (A x) (k * ‖x‖) :=
  (h.norm.mul_right _).mono_left (by evt []; simpa using A.le_opNorm x)

variable [FiniteDimensional ℝ E]

lemma norm_safe (x : ℋ E) : G.Safe univ (NormedSpace.normalize x) :=
  (Safe.of_compact (isCompact_closedBall (0 : E) 1) (by
    evt []
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_ne x 0 with e | e
    · simp [e]
    exact (NormedSpace.norm_normalize e).le)).univ

lemma linear_est {f : ℋ (E → F)} (hl : Ev (IsLinearMap ℝ f))
    (hb : ∀ x : ℋ E, G.Safe univ x → G.Dom (f x) 1) (x : ℋ E) :
    G.Dom (f x) ‖x‖ := by
  have h := hb _ (norm_safe x)
  have eq : Ev (‖x‖ • f (NormedSpace.normalize x) = f x) := by
    evt [hl]
    rw [← hl.map_smul, NormedSpace.norm_smul_normalize]
  exact ((Dom.refl.smul h).congr eq).congr_right (Ev.all (mul_one _))

/-- Short-time control from a Safe generator. Use safety even after exponentiating,
so we can afford the Gronwall factor. -/
theorem short_path (hst : Ev (s ≤ t)) (len : Ev (t-s ≤ 1))
    {f : ℋ (ℝ → E)} (b : ℋ (ℝ → E → E))
    (hf : Ev (∀ u ∈ Icc s t,
      HasDerivAt f (b u (f u)) u ∧ IsLinearMap ℝ (b u)))
    (hb : ∀ u : ℋ ℝ, Ev (u ∈ Icc s t) →
      ∀ x : ℋ E, G.Safe univ x → G.Safe univ (b u x)) :
    G.Dom (f t) ‖f s‖ := by
  obtain ⟨c, hc, hw⟩ := Dom.uniform (x := fun u => Real.exp ‖b u (NormedSpace.normalize (f u))‖)
    (a := fun _ => 1) (p := fun u => u ∈ Icc s t)
    (fun u hu => (hb u hu _ (norm_safe (f u))).dom_of_continuousOn
      ((Real.continuous_exp.comp continuous_norm).continuousOn))
  apply hc.apply
  evt [hf, hw, hst, len]
  have pos : 0 < c := lt_of_lt_of_le zero_lt_one hw.1
  have der (u) (hu : u ∈ Icc s t) : ‖b u (f u)‖ ≤ Real.log c * ‖f u‖ := by
    have le : ‖b u (NormedSpace.normalize (f u))‖ ≤ Real.log c :=
      Real.exp_le_exp.mp (by rw [Real.exp_log pos]; simpa using hw.2 u hu)
    conv_lhs =>
      rw [← NormedSpace.norm_smul_normalize (f u), (hf u hu).2.map_smul, norm_smul, norm_norm]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu => (hf u hu).1.continuousAt.continuousWithinAt)
    (f' := fun u => b u (f u))
    (fun u hu => (hf u (Ico_subset_Icc_self hu)).1.hasDerivWithinAt)
    le_rfl (K := Real.log c) (ε := 0)
    (fun u hu => by simpa using der u (Ico_subset_Icc_self hu))
    t (right_mem_Icc.mpr hst)
  rw [gronwallBound_ε0] at h
  rw [mul_comm, abs_norm]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (Real.exp_le_exp.mpr (mul_le_of_le_one_right (Real.log_nonneg hw.1) len)).trans
    (Real.exp_log pos).le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cascade
