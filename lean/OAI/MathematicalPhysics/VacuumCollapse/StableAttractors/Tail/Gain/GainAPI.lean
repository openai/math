module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Gain.Gain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Ext -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntHOnSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Gen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.WaveEvolutionTorusExtension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestPoly -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Wedge tail spatial gain

Upgrade on a moving domain over a past interval, by high frequency contraction.
Results: `Setup.linear` and `Setup.nonlinear`, at end of file.

First we prove propagation under a splitting estimate on the para source, via
a block defect argument (`Flow`). Then we obtain that splitting on a slice
(`Model`), applying a paralinearization theorem and using one-sided extensions.
Lastly, we apply this to a local equation as in the upgrade hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Gain

noncomputable section
open scoped Dominance

set_option autoImplicit false
open scoped Accelerate FastAdditive

-- begin internal

section

open Set Wave HFMax Filter Topology

/-!
## Propagation

### Two-level iteration

First a purely internal recurrence. Assume decay at both low and high levels
for each step, more than countering growth of the envelope to the past.
Then: **solution bounds low, defect bounds high ⇒ solution bounds high**.
Iterating, the initial term becomes negligible (low); use Fatou (high).
-/

section Iteration

variable {E : Type} [AddCommGroup E] [Module ℂ E]

lemma iterate {S : HScale E} {j j' B T rate v : ℝ} (hj : j ≤ j') (hB : 0 ≤ B)
    {u : ℝ → E} {A : ℝ → E → E}
    (h : ∀ t ≤ T,
      S.Op j S j (A t) (Real.exp (-rate * B) / 2) ∧
      S.Op j' S j' (A t) (Real.exp (-rate * B) / 2) ∧
      S.Bd j (u t) (v * Real.exp (rate * (T - t))) ∧
      S.Bd j' (u t - A t (u (t-B))) (v * Real.exp (rate * (T - t)))) :
    S.Bd j' (u T) (2 * v) := by
  let w t := v * Real.exp (rate * (T - t))
  have weq t : Real.exp (-rate * B) * w (t - B) = w t := by
    dsimp only [w]
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have bd t (ht : t ≤ T) : S.Bd j (u t) (w t) := (h t ht).2.2.1
  have aux (n : ℕ) (t : ℝ) (ht : t ≤ T) : ∃ y,
      S.Bd j (y - u t) ((1/2)^n * w t) ∧ S.Bd j' y (2 * w t) := by
    induction n generalizing t with
    | zero =>
      have hw := (bd t ht).nonneg
      rw [pow_zero, one_mul]
      exact ⟨0, by rw [zero_sub]; exact (bd t ht).neg, (S.bd_zero _).mono (by positivity)⟩
    | succ n ih =>
      obtain ⟨a, b, _, hu⟩ := h t ht
      have earlier := (sub_le_self t hB).trans ht
      obtain ⟨y, close, hy⟩ := ih _ earlier
      change S.Bd _ _ (w t) at hu
      refine ⟨_, ?_, ((b.bd hy).add hu).mono ?_⟩
      · rw [add_sub_right_comm, sub_add_sub_cancel,
          ← a.sub (hy.lower hj).has (bd _ earlier).has, ← weq t]
        exact (a.bd close).mono (le_of_eq (by ring))
      · rw [← weq t]; exact le_of_eq (by ring)
  choose y close hy using fun n => aux n T le_rfl
  rw [show v = w T by simp [w]]
  have : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim : S.Lim j y atTop (u T) :=
    (bd T le_rfl).has.lim_const.of_close (.of_forall close) (by simpa using this.mul_const (w T))
  exact HScale.bd_of_tendsto (.of_forall hy) lim.read

variable {S : HScale E} {G : Gauge}

lemma of_big {j : ℝ} {x : ℋ E} {v : ℋ ℝ} {C : ℝ}
    (h : ∀ m : ℋ ℝ, ¬G.Dom m 1 → Ev (1 ≤ m) → Ev (S.Bd j x (C * (m * v)))) :
    G.Control S j x v := by
  obtain ⟨m, hm, hx⟩ := Gauge.Dom.underspill (p := fun m => S.Bd j x (C * (m * v))) h
  exact .of_bd (hx.mono And.right) (by dominance only [hm])

lemma big {j : ℝ} {x : ℋ E} {v m : ℋ ℝ} (h : G.Control S j x v) (hv : Ev (0 ≤ v))
    (hm : ¬G.Dom m 1) (hm1 : Ev (1 ≤ m)) : Ev (S.Bd j x (m * v)) := by
  evt [h.bd, h.dom.factor_big hm, hv, hm1] with hx h hv hm1
  refine hx.mono ((le_abs_self _).trans (h.trans ?_))
  rw [abs_of_nonneg hv, abs_of_nonneg (zero_le_one.trans hm1)]

/-- Iteration with a gauge envelope. Internalize using any «overlarge»
constant; underspill at the end. -/
lemma iteration {j j' B rate : ℝ} (hj : j ≤ j') (hB : 0 ≤ B)
    {I : ℋ (Set ℝ)} (hI : Ev (IsLowerSet I)) {v : ℋ (ℝ → ℝ)} (hv : Envelope G rate I v)
    {u : ℋ (ℝ → E)} {A : ℋ (ℝ → E → E)}
    (hA : Ev (∀ t ∈ I,
      S.Op j S j (A t) (Real.exp (-rate * B) / 2) ∧
      S.Op j' S j' (A t) (Real.exp (-rate * B) / 2)))
    (hu : ∀ t : ℋ ℝ, Ev (t ∈ I) →
      G.Control S j (u t) (v t) ∧ G.Control S j' (u t - A t (u (t-B))) (v t))
    (T : ℋ ℝ) (hT : Ev (T ∈ I)) :
    G.Control S j' (u T) (v T) := by
  apply of_big (C := 2)
  intro m hm hm1
  refine Ev.mono ?_ (fun h => iterate (A := A) (rate := rate) hj hB h)
  refine Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  have htI : Ev (t ∈ I) := by evt [hI, ht, hT]; exact hI ht hT
  have d := hv.past (ht.and hT)
  have v0 : Ev (0 ≤ v T * Real.exp (rate * (T - t))) := by
    evt [hv.nonneg, hT] with h hT
    exact mul_nonneg (h T hT) (by positivity)
  obtain ⟨hl, hr⟩ := hu t htI
  evt [hA, htI, big (hl.mono d) v0 hm hm1, big (hr.mono d) v0 hm hm1] with h ht a b
  rw [mul_assoc]
  exact ⟨(h t ht).1, (h t ht).2, a, b⟩

end Iteration

/-! ### Envelope bookkeeping -/

section

variable {G : Gauge} {I : ℋ (Set ℝ)} {w L : ℋ (ℝ → ℝ)} {κ : ℝ}

lemma env_pow (hw : Envelope G κ I w) (hL : Envelope G κ I L) (p : ℕ) :
    Envelope G ((1+p) * κ) I (fun t => w t * L t ^ p) where
  nonneg := by
    evt [hw.nonneg, hL.nonneg] with hw hL
    exact fun t ht => mul_nonneg (hw t ht) (pow_nonneg (hL t ht) _)
  past {s t} h := by
    have e : Ev (Real.exp ((1+p)*κ*(t-s)) =
        Real.exp (κ*(t-s)) * Real.exp (κ*(t-s)) ^ p) := Ev.all (by
      intro
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf)
    dominance only [e, hw.past h, hL.past h]

lemma env_short (hw : Envelope G κ I w) (hk : 0 ≤ κ) {B : ℝ}
    {s t : ℋ ℝ} (h : Ev (s ∈ Icc (t-B) t)) (ht : Ev (t ∈ I)) :
    G.Dom (w s) (w t) := by
  refine (hw.past ((h.mono And.right).and ht)).trans ?_
  have e : Ev (Real.exp (κ*(t-s)) ≤ Real.exp (κ*B)) := by
    evt [h]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_comm.mp h.1) hk)
  dominance only [e]

lemma env_nn (hw : Envelope G κ I w) {t : ℋ ℝ} (ht : Ev (t ∈ I)) :
    Ev (0 ≤ w t) := by evt [hw.nonneg, ht] with h ht; exact h _ ht

end

/-! ### Block defect in gauge bounds -/

variable {ι : Type} [Fintype ι]
  {G : Gauge} {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)}
  {A : ℋ (LinearEq ι)} {h : ℋ (HFMax.Field ι)}
  {c : Cover}

/-- Split into piece controlled at j, and piece controlled (typically much
more crudely) at a much higher level l, modulo agreement on d. -/
def Split (G : Gauge) (d : ℋ (Set (X 3))) (j l : ℝ)
    (x : ℋ (State ι)) (R S : ℋ ℝ) : Prop :=
  ∃ p q : ℋ (State ι), Ev (x.EqIn (p + q) d) ∧
    G.Control (Y ι) j p R ∧ G.Control (Y ι) l q S

/-- High-pass estimate for propagation defect if the para source always
admits such a split: the second piece gets a cutoff gain factor. -/
lemma defect_hi (hr : Ready c D I A)
    (reg : Ev (COn 6 h univ ∧ ∀ τ, Torus.Per (slice h τ)))
    {j l : ℝ} (hj : 3 ≤ j) (hl : j ≤ l)
    {B : ℝ} {t s : ℋ ℝ} (hst : Ev (s ≤ t ∧ t - s = B ∧ Icc s t ⊆ I))
    {R S : ℋ ℝ} (hR : Ev (0 ≤ R)) (hS : Ev (0 ≤ S))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Icc s t) →
      Split G (cross D r) j l (forcing c A r h) R S)
    {M : ℋ ℝ} (hM : Ev (1 ≤ M)) :
    G.Control (Y ι) j (hi M (defect c D A t s h)) (R + S * M^(j-l)) := by
  obtain ⟨C, -, hc⟩ := hr.defect_hi B hj hl
  apply of_big (C := C * B)
  intro m hm hm1
  have hf' : Ev (∀ r ∈ Icc s t, ∃ p q, (forcing c A r h).EqIn (p + q) (cross D r) ∧
      (Y ι).Bd j p (m * R) ∧ (Y ι).Bd l q (m * S)) := by
    refine Ev.forall_dep.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
    obtain ⟨p, q, he, hp, hq⟩ := hf r hr
    evt [he, big hp hR hm hm1, big hq hS hm hm1] with e a b
    exact ⟨_, _, e, a, b⟩
  evt [hc, hf', reg, hst, hM]
  obtain ⟨a, b, i⟩ := hst
  have := hc s t a b.le i h reg.1 reg.2 _ _ hf' M hM
  rwa [b, mul_assoc m, ← mul_add] at this

/-! ### Hypotheses of propagation -/

section

variable [DecidableEq ι]

/-- `τ` is the subtracted tail state; `u` the remaining projected data.
At this stage all equations are folded into `force`, a conditional bound
on the para source expressed in terms of the data at a single slice. -/
structure Flow (G : Gauge) (k : ℕ) (κ : ℝ)
    (D : ℋ (Set (X 4))) (I : ℋ (Set ℝ))
    (c : Cover) (A : ℋ (LinearEq ι)) (h : ℋ (HFMax.Field ι))
    (L w : ℋ (ℝ → ℝ)) (p : ℕ) (τ u : ℋ (ℝ → State ι)) : Prop where
  lower : Ev (IsLowerSet I)
  pos : 0 < κ
  ready : Ready c D I A
  ref : ∃ R : LinearEq ι, TracksThrough D I A R ∧
    ∀ j : ℕ, k + 50 ≤ j → UpperRate R j ((k + 10 - (j : ℝ)) * κ)
  reg : Ev (COn 6 h univ ∧ ∀ t, Torus.Per (slice h t))
  cost : Envelope G κ I L
  cost_large : Ev (∀ t ∈ I, 1 ≤ L t)
  size : Envelope G κ I w
  eqn (t : ℋ ℝ) : Ev (t ∈ I) → Ev (projects c D t (state h t) = u t + τ t)
  low (t : ℋ ℝ) : Ev (t ∈ I) → G.Control (Y ι) (k+50) (u t) (w t)
  tail (t : ℋ ℝ) : Ev (t ∈ I) → ∀ N : ℕ, k + 50 ≤ N →
    G.Control (Y ι) N (τ t) (w t * L t ^ (N+p))
  force (t : ℋ ℝ) : Ev (t ∈ I) → ∀ i N : ℕ, k+50+i+1 ≤ N →
    G.Control (Y ι) (k+50+i) (u t) (w t * L t ^ (i+1)) →
    Split G (cross D t) (k+50+i+1) N (forcing c A t h)
      (w t * L t ^ (i+2)) (w t * L t ^ (N+p))

end

/-! ### Defect interpolation -/

lemma low_op {k j : ℝ} (hk : k ≤ j) {M : ℋ ℝ} (hm : Ev (0 ≤ M)) :
    G.Op (Y ι) k (Y ι) j ((Y ι).cut M) (M ^ (j-k)) :=
  .of_ev (hm.mono fun h => (Y ι).op_cut_up h hk) (by dominance only)

/-- Improve x from k to j: use the better bound available after a high pass,
ignoring a very regular term there. -/
lemma combine {k j l : ℝ} (hk : k ≤ j) (hl : j ≤ l)
    {M R S w : ℋ ℝ} (hm : Ev (1 ≤ M))
    {x y : ℋ (State ι)}
    (hx : G.Control (Y ι) k x w)
    (hy : G.Control (Y ι) l y S)
    (h : G.Control (Y ι) j (hi M (x+y)) (R + S * M^(j-l)))
    (hlo : G.Dom (M^(j-k) * w) R)
    (hhi : G.Dom (M^(j-l) * S) R) :
    G.Control (Y ι) j x R := by
  have op : G.Op (Y ι) l (Y ι) j (hi M) (M ^ (j-l)) :=
    .of_ev (hm.mono fun h => op_hi_down (zero_lt_one.trans_le h) hl) .refl
  have hc := ((low_op hk (hm.mono fun h => zero_le_one.trans h)).control hx).mono hlo
  have h' := h.mono (.add .refl (hhi.congr (Ev.all (mul_comm _ _))))
  refine (hc.add (h'.sub ((op.control hy).mono hhi))).congr ?_
  evt [hx.has, (hy.lower (hk.trans hl)).has] with x' y'
  rw [(op_hi _ _).add x' y', add_sub_cancel_right, hi, add_sub_cancel]

/-- Match cutoff to low-level slack; take N sufficiently high to absorb p as well. -/
lemma cutoff (k i p : ℕ) (w L : ℋ ℝ) (hL : Ev (1 ≤ L)) :
    ∃ (N : ℕ) (M : ℋ ℝ), k+50+i+1 ≤ N ∧ Ev (1 ≤ M) ∧
      G.Dom (M ^ (k+50+i+1-(k+50) : ℝ) * w) (w * L^(i+2)) ∧
      G.Dom (M ^ (k+50+i+1-N : ℝ) * (w * L^(N+p))) (w * L^(i+2)) := by
  let a : ℝ := (i+2) / (i+1)
  set N := k+50 + (i+1)*(k+50+p) with e
  have value : a * (i+1) = i+2 := div_mul_cancel₀ _ (by positivity)
  have lo : a * (k+50+i+1-(k+50)) = i+2 := by linear_combination value
  have hi : a * (k+50+i+1-N) + (N+p) = i+2 := by
    rw [e]
    push_cast
    linear_combination (1-(k+50+p : ℝ)) * value
  refine ⟨N, L^a, ?_, hL.mono fun h => Real.one_le_rpow h (by positivity), ?_, ?_⟩
  · rw [e]
    rw [add_assoc]
    exact Nat.add_le_add (le_refl _) (Nat.le_mul_of_pos_right _ (by omega))
  · dominance only [lo, hL]
  · dominance only [hi, hL]

lemma short_block (hr : Ready c D I A) (B : ℝ) (t : ℋ ℝ) (j : ℝ) :
    ∃ C : ℝ, Ev ((Y ι).Op j (Y ι) j (block c D A t (t-B)) C) := by
  obtain ⟨C, _, h⟩ := hr.blocks |B| j
  exact ⟨C, h.mono fun h => h _ _ (by rw [sub_sub_cancel])⟩

lemma short_control (hr : Ready c D I A) (B : ℝ) (t : ℋ ℝ)
    {j : ℝ} {x : ℋ (State ι)} {R : ℋ ℝ} (hx : G.Control (Y ι) j x R) :
    G.Control (Y ι) j (block c D A t (t-B) x) R := by
  obtain ⟨C, h⟩ := short_block hr B t j
  exact ((Gauge.Op.of_ev h .refl).control hx).mono (by dominance only)

namespace Flow

variable [DecidableEq ι]
  {k : ℕ} {κ : ℝ} {L w : ℋ (ℝ → ℝ)} {p : ℕ}
  {τ u : ℋ (ℝ → State ι)}
  (F : Flow G k κ D I c A h L w p τ u)
include F

lemma large {t : ℋ ℝ} (ht : Ev (t ∈ I)) : Ev (1 ≤ L t) := by
  evt [F.cost_large, ht] with a b; exact a _ b

/-- Defect at one higher level. Carry forward only the high input modes
(`H` fixed and arbitrary here; convenient degree of freedom). -/
lemma improved (i : ℕ)
    (ih : ∀ r : ℋ ℝ, Ev (r ∈ I) → G.Control (Y ι) (k+50+i) (u r) (w r * L r ^ (i+1)))
    (t : ℋ ℝ) (ht : Ev (t ∈ I)) {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) :
    G.Control (Y ι) (k+50+i+1)
      (u t - block c D A t (t-B) (hi H (u (t-B)))) (w t * L t ^ (i+2)) := by
  -- Cutoff and costs.
  obtain ⟨N, M, ni, m1, below, above⟩ := cutoff (G := G) k i p (w t) (L t) (F.large ht)
  have ij : (k : ℝ)+50 ≤ k+50+i+1 := by linarith only [Nat.cast_nonneg (α := ℝ) i]
  have jn : (k : ℝ)+50+i+1 ≤ N := by exact_mod_cast ni
  let s : ℋ ℝ := t-B
  have left : Ev (s ∈ Icc s t) := Ev.all ⟨le_rfl, sub_le_self _ hB⟩
  have slab : Ev (s ≤ t ∧ t-s = B ∧ Icc s t ⊆ I) := by
    evt [F.lower, ht] with lo ht
    exact ⟨sub_le_self _ hB, sub_sub_cancel .., fun _ hr => lo hr.2 ht⟩
  have sub {r : ℋ ℝ} (hr : Ev (r ∈ Icc s t)) : Ev (r ∈ I) :=
    (slab.and hr).mono fun h => h.1.2.2 h.2
  have hs := sub left
  have env := env_pow F.size F.cost
  have shift (e : ℕ) {r : ℋ ℝ} (hr : Ev (r ∈ Icc s t)) :
      G.Dom (w r * L r ^ e) (w t * L t ^ e) :=
    env_short (env e) (mul_nonneg (by positivity) F.pos.le) hr ht

  -- Balance input: absorb fixed low pass into the tail at s.
  have low := (F.low s hs).mono (env_short F.size F.pos.le left ht)
  have high : G.Control (Y ι) (k+50) (hi H (u s)) (w t) :=
    ((Gauge.Op.of_ev (Ev.all (op_hi _ _)) .refl).control low).mono (by dominance only)
  have very := (F.tail s hs N (by omega)).mono (shift _ left)
  have cut := (low_op (ij.trans jn) (Ev.all hH)).control low
  have full := (cut.mono (by dominance only [F.large ht])).add very
  refine combine ij jn m1 ((F.low t ht).sub (short_control F.ready B t high))
    ((F.tail t ht N (by omega)).sub (short_control F.ready B t full)) ?_ below above

  -- Sum of the two differences is the projected propagation defect.
  have hj : (3 : ℝ) ≤ k+50+i+1 := le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) k]) ij
  refine (defect_hi F.ready F.reg hj jn slab (env_nn (env _) ht)
    (env_nn (env _) ht) ?_ m1).congr ?_
  · intro r hr
    obtain ⟨x, y, e, a, b⟩ := F.force r (sub hr) i N ni (ih r (sub hr))
    exact ⟨x, y, e, a.mono (shift _ hr), b.mono (shift _ hr)⟩
  · obtain ⟨_, hb⟩ := short_block F.ready B t (k+50)
    evt [F.eqn t ht, F.eqn s hs, hb, high.has, (full.lower (ij.trans jn)).has] with et es op x y
    rw [defect, et, es, sub_add_sub_comm, ← op.add x y, ← add_assoc (hi H _),
      show hi H (u s) + (Y ι).cut H (u s) = u s from sub_add_cancel ..]

/-! ### Contraction and induction -/

lemma contract (i : ℕ) (hi' : k+50 ≤ i) (rate : ℝ)
    (hrate : (k + 10 - (i : ℝ)) * κ ≤ -rate) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
      Ev (∀ t ∈ I, (Y ι).Op i (Y ι) i (block c D A t (t-B) ∘ hi M)
        (Real.exp (-rate*B) / 2)) := by
  obtain ⟨R, ht, rates⟩ := F.ref
  obtain ⟨r, hr, h⟩ := rates i hi'
  filter_upwards [F.ready.block_hi ht ⟨r, hr.trans_le hrate, h⟩
    (by norm_num : (0 : ℝ) < 1/2)] with B ⟨m, hm⟩
  filter_upwards [eventually_ge_atTop m] with M hM
  evt [F.lower, hm] with hl hm
  intro t ht
  rw [← one_div_mul_eq_div]
  exact hm M hM (t-B) t (sub_sub_cancel ..) fun _ hx => hl hx.2 ht

/-- Induct at levels `k+50+i`. -/
theorem propagate (i : ℕ) :
    ∀ t : ℋ ℝ, Ev (t ∈ I) → G.Control (Y ι) (k+50+i) (u t) (w t * L t ^ (i+1)) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact fun t ht => (F.low t ht).mono (by dominance only [F.large ht])
  | succ i ih =>
    let rate := (1 + ((i+2 : ℕ) : ℝ)) * κ
    have c₁ := F.contract (k+50+i) (by omega) rate
      (by unfold rate; push_cast; linarith only [F.pos])
    have c₂ := F.contract (k+50+i+1) (by omega) rate
      (by unfold rate; push_cast; linarith only [F.pos])
    push_cast at c₁ c₂
    rw [Nat.cast_succ, ← add_assoc]
    obtain ⟨B, ⟨c₁, c₂⟩, hB⟩ := ((c₁.and c₂).and (eventually_ge_atTop 0)).exists
    obtain ⟨H, ⟨c₁, c₂⟩, hH⟩ := ((c₁.and c₂).and (eventually_ge_atTop 0)).exists
    refine iteration (le_add_of_nonneg_right zero_le_one) hB F.lower
      (env_pow F.size F.cost (i+2)) (A := fun t => block c D A t (t-B) ∘ hi H) ?_ ?_
    · evt [c₁, c₂]
      exact fun t ht => ⟨c₁ t ht, c₂ t ht⟩
    · intro t ht
      exact ⟨(ih t ht).mono (by dominance only [F.large ht]), F.improved i ih t ht hB hH⟩

end Flow

end

/-! ## The single-slice model -/

section

open Set Wave HFMax Filter Torus

variable {G : Gauge}

/-! ### Spatial extensions and estimates -/

section Extension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (X 3 → E)} {s : ℝ} {L w v : ℋ ℝ}

/-- Like Gauge.Control, for torus fields. -/
structure TC (G : Gauge) (s : ℝ) (f : ℋ (X 3 → E)) (v : ℋ ℝ) : Prop where
  has : Ev (Has s f)
  dom : G.Dom (hnorm s f) v

lemma TC.of_bd (h : Ev (Bd s f w)) (hw : G.Dom w v) : TC G s f v :=
  ⟨h.mono And.left, hw.mono_left (h.mono fun hf => by
    rw [Real.norm_of_nonneg (hnorm_nonneg ..)]
    exact hf.2.trans (le_abs_self _))⟩

lemma TC.lower (h : TC G s f v) {t : ℝ} (ht : t ≤ s) : TC G t f v :=
  .of_bd (h.has.mono fun hf => hf.bd.lower ht) h.dom

structure Geom (d : ℋ (Set (X 3))) (a : ℝ) : Prop where
  sub : Ev (d ⊆ Metric.closedBall 0 1)
  good : Ev (HGeom (interior d) a)

variable {d : ℋ (Set (X 3))} {a : ℝ}

/-- `Bounds` at one time slice. -/
def Slice (G : Gauge) (d : ℋ (Set (X 3))) (k : ℕ∞) (f : ℋ (X 3 → E))
    (L w : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X 3), Ev (x ∈ interior d) → G.Sym k f x (fun _ => L) w

variable [FiniteDimensional ℝ E]

lemma Geom.extend (g : Geom d a) {k : ℕ∞} {n : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (hf : Slice G d k f L w) (hL : Ev (1 ≤ L)) :
    Ev (EqOn (hExtend (interior d) a f) f (interior d)) ∧
      TC G n (hExtend (interior d) a f) (w * L ^ n) := by
  have sub := g.sub.mono fun h => interior_subset.trans h
  obtain ⟨hm, hr⟩ := hOn_sym (v := w * L ^ n) (isCompact_closedBall ..) sub
    fun x hx => (hf x hx).decost hk (fun j hj => by dominance only [hL, hj])
  obtain ⟨C, _, he⟩ := hExtend_bound E a (show 3 < 2*n by omega)
  have h := (g.good.and (sub.and hm)).mono fun h => he _ h.1 h.2.1 f h.2.2
  exact ⟨h.mono And.left, TC.of_bd (h.mono And.right) (by dominance only [hr])⟩

lemma Geom.low (g : Geom d a) {k : ℕ∞} {n : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (hf : Slice G d k f 1 w) :
    Ev (EqOn (hExtend (interior d) a f) f (interior d)) ∧
      TC G n (hExtend (interior d) a f) w := by
  simpa only [one_pow, mul_one] using g.extend hn hk hf (Ev.all le_rfl)

/-- Interpolate one tenth of the way from low to high. -/
lemma Geom.middle (g : Geom d a) {n : ℕ} (hn : 2 ≤ n)
    (low : Slice G d n f 1 w) (high : Slice G d ⊤ f L w)
    (hL : Ev (1 ≤ L)) (i : ℕ) :
    TC G (0.9*n+i+2) (hExtend (interior d) a f) (w * L^(i+2)) := by
  let m := 10 * (i+2)
  have l := (g.low hn le_rfl low).2
  have h := (g.extend (show 2 ≤ m by omega) le_top high hL).2
  rw [show (0.9 : ℝ)*n+i+2 = (1-0.1)*n + 0.1*m by unfold m; push_cast; ring]
  refine TC.of_bd ((l.has.and h.has).mono fun h =>
    h.1.bd.interp h.2.bd (by norm_num) (by norm_num)) ?_
  have nn (j : ℝ) : Ev (0 ≤ hnorm j (hExtend (interior d) a f)) :=
    Ev.all (hnorm_nonneg ..)
  dominance only [nn n, nn m, l.dom, h.dom, show m = 10 * (i+2) from rfl]

end Extension

/-! ### Torus fields and wave states -/

variable {ι : Type} [Fintype ι]

def encode (f : X 3 → Pair ι ℝ) : State ι :=
  YData.realState (fun x => (f x).1, fun x => (f x).2)

def decode (x : State ι) (y : X 3) : Pair ι ℝ :=
  (x.phys.1 y, x.phys.2 y)

/-- Projected encoding of a pair of fields on the torus. -/
def up (c : Cover) (d : Set (X 3)) (f : X 3 → Pair ι ℝ) : State ι :=
  Boundary.out.proj c d (encode f)

section

variable {s : ℝ}

def enc (ι : Type) [Fintype ι] (s : ℝ) : Fld 3 s (Pair ι ℝ) →L[ℝ] (Y ι).Space s :=
  Y.ofPhys.comp ((Fld.map (.fst ℝ _ _)).prod
    ((Fld.lower (sub_le_self _ zero_le_one)).comp (Fld.map (.snd ℝ _ _))))

def dec (ι : Type) [Fintype ι] (hs : 2.5 < s) : (Y ι).Space s →L[ℝ] Fld 3 (s-1) (Pair ι ℝ) :=
  Fld.pair.comp (((Fld.lower (sub_le_self _ zero_le_one)).prodMap (.id ℝ _)).comp (Y.toPhys hs))

variable {f g : X 3 → Pair ι ℝ}

lemma encode_has (hf : Has s f) : (Y ι).Has s (encode f) :=
  (enc ι s ⟨f, hf⟩).property

lemma encode_add (hf : Has s f) (hg : Has s g) : encode (f+g) = encode f + encode g :=
  congrArg HScale.Space.val ((enc ι s).map_add ⟨f, hf⟩ ⟨g, hg⟩)

variable {d : Set (X 3)} {c : Cover}

lemma eq_encode {t : ℝ} (hf : Has s f) (hg : Has t g) :
    (encode f).EqIn (encode g) d ↔ EqOn f g (interior d) := by
  have row (l : Pair ι ℝ →L[ℝ] (ι → ℝ)) :=
    eqIn_fcr_pi_iff (s := d) (hf.clm l).per (hf.clm l).cont (hg.clm l).per (hg.clm l).cont
  refine (and_congr (row (.fst ..)) (row (.snd ..))).trans ?_
  exact ⟨fun h _ hx => Prod.ext (h.1 hx) (h.2 hx),
    fun e => ⟨fun _ hx => congrArg Prod.fst (e hx), fun _ hx => congrArg Prod.snd (e hx)⟩⟩

lemma real_up (hc : c.Valid d) (hf : Has s f) : (Y ι).bar (up c d f) = up c d f := by
  have h : (Y ι).bar (encode f) = encode f := YData.bar_realState _
  rw [up, (Boundary.isProj ι .out hc).real (encode_has hf).reg, h]

lemma decode_up (hs : 2.5 < s) (hc : c.Valid d) (hf : Has s f) :
    EqOn (decode (up c d f)) f (interior d) := by
  obtain ⟨_, op⟩ := (Boundary.isProj ι .out hc).bounded s
  have hx : (Y ι).Has s (up c d f) := op.has (encode_has hf)
  refine (eq_encode (dec ι hs ⟨_, hx⟩).has hf).mp ?_
  change (up c d f).phys.realState.EqIn (encode f) d
  rw [State.realState_phys hx hs, HScale.re_of_bar (real_up hc hf)]
  exact Boundary.eqIn_out hc (encode_has hf).reg

lemma up_split (hc : c.Valid d) {u : X 3 → Pair ι ℝ}
    (hu : Has s u) (hf : Has s f) (hg : Has s g) (he : EqOn u (f+g) (interior d)) :
    up c d u = up c d f + up c d g := by
  obtain ⟨_, op⟩ := (Boundary.isProj ι .out hc).bounded s
  have hfg := hf.add hg
  unfold up
  rw [(Boundary.out_eq_iff hc (encode_has hu).reg (encode_has hfg).reg).mpr
    ((eq_encode hu hfg).mpr he), encode_add hf hg, op.add (encode_has hf) (encode_has hg)]

end

lemma TC.up {s : ℝ} {f : ℋ (X 3 → Pair ι ℝ)} {v : ℋ ℝ} (hf : TC G s f v)
    {c : Cover} {d : ℋ (Set (X 3))} (hc : Ev (c.Valid d)) :
    G.Control (Y ι) s (up c d f) v := by
  obtain ⟨_, _, _, ho⟩ := Boundary.op_proj ι s
  have he : G.Control (Y ι) s (encode f) v := by
    apply Gauge.Control.of_bd (M := ‖enc ι s‖ * hnorm s f) _ (by dominance only [hf.dom])
    evt [hf.has] with h
    exact (encode_has h).bd.mono ((enc ι s).le_opNorm ⟨f, h⟩)
  exact ((Gauge.Op.of_ev (hc.mono (ho .out)) .refl).control he).mono (by dominance only)

lemma decode_TC {s : ℝ} (hs : 2.5 < s) {x : ℋ (State ι)} {v : ℋ ℝ}
    (hx : G.Control (Y ι) s x v) :
    TC G (s-1) (decode x) v := by
  apply TC.of_bd (w := ‖dec ι hs‖ * (Y ι).norm s x) _ (by dominance only [hx.dom])
  evt [hx.has] with h
  exact (dec ι hs ⟨x, h⟩).bd.mono ((dec ι hs).le_opNorm ⟨x, h⟩)

/-- Recover all spatial derivative bounds from propagated estimates, via embedding. -/
lemma decode_sym {k : ℕ} {x : ℋ (State ι)} {w L : ℋ ℝ}
    (low : G.Control (Y ι) (k+50) x w)
    (high : ∀ i : ℕ, G.Control (Y ι) (k+50+i) x (w * L ^ (i+1)))
    (y : ℋ (X 3)) :
    G.Sym ⊤ (decode x) y (fun _ => L) w := by
  have tc (n : ℕ) : TC G (n+3) (decode x) (w * L^n) := by
    rw [show (n : ℝ)+3 = n+4-1 by ring]
    refine decode_TC (by linarith only [Nat.cast_nonneg (α := ℝ) n]) ?_
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]
      exact low.lower (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k])
    | succ n =>
      exact (high n).lower (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k])
  constructor
  · intro n _
    evt [(tc n).has] with h
    exact (h.contDiff (by push_cast; linarith only)).contDiffAt
  · intro u _ _
    simp only [List.map_const', List.prod_replicate]
    let c := embedCost 3 u.length (u.length+3)
    refine (show G.Dom (c * hnorm (u.length+3) (decode x)) (w * L^u.length) by
      dominance only [(tc u.length).dom]).mono_left ?_
    evt [(tc u.length).has] with h
    exact ((h.bd.embed (by push_cast; linarith only)).bound u le_rfl y).trans (le_abs_self _)

/-! ### Local equation -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def accel (h : HFMax.Field ι) (t : ℝ) := slice (pd 0 (pd 0 h)) t

/-- Equation on a slice, testing at rescaled wave slots (see `Equation`). -/
structure Law (d : Set (X 3)) (A : LinearEq ι) (h : HFMax.Field ι) (t w : ℝ)
    (Q : QSym ι P) (e : X 3 → P) (f : X 3 → ι → ℝ) : Prop where
  coeff : Has 5 (slice A t)
  solution : Has 5 (pair h t)
  accelHas : Has 5 (accel h t)
  eqn (x) : x ∈ interior d → ∀ z, w • z = (ydata h t).slots x →
    accel h t x = w • Q.rhs (e x) z + f x ∧ slice A t x = Q.coeff (e x) z

section

open scoped Topology

lemma slots_eq {p q : YData (ι → ℝ)} {d : Set (X 3)}
    (h : ∀ x ∈ interior d, (p.1 x, p.2 x) = (q.1 x, q.2 x)) :
    EqOn p.slots q.slots (interior d) := by
  intro x hx
  have hx' : ∀ᶠ y in 𝓝 x, y ∈ interior d := isOpen_interior.mem_nhds hx
  have e : p.1 =ᶠ[𝓝 x] q.1 := hx'.mono fun _ hy => congrArg Prod.fst (h _ hy)
  have e' : p.2 =ᶠ[𝓝 x] q.2 := hx'.mono fun _ hy => congrArg Prod.snd (h _ hy)
  rw [YData.slots, YData.slots, YData.jet_congr e e'.eq_of_nhds]
  congr 1
  funext i j
  cases j using Fin.cases with
  | zero => exact pd_congr i e'
  | succ j => exact pds_congr [i, j] e

lemma slots_up {h : HFMax.Field ι} {t : ℝ} (hh : Has 5 (pair h t))
    {c : Cover} {d : Set (X 3)} (hc : c.Valid d)
    {y : State ι} (hy : (Y ι).Has 7 y)
    {w : ℝ} (eqn : (w : ℂ) • y = up c d (pair h t)) :
    EqOn (w • y.phys.slots) (ydata h t).slots (interior d) := by
  have e : ((w : ℂ) • y).phys.slots = w • y.phys.slots := by
    have h := (Y.slots (by norm_num) le_rfl).map_smul w ⟨y, hy⟩
    rw [← Complex.coe_smul (E := (Y ι).Space 7)] at h
    exact congrArg Fld.val h
  rw [← e, eqn]
  exact slots_eq fun _ hx => decode_up (by norm_num) hc hh hx

lemma fc_linear {p q : X 3 → ι → ℝ} (hp : Has 5 p) (hq : Has 5 q) (w : ℝ) :
    fcrPi (w • p + q) = (w : ℂ) • fcrPi p + fcrPi q := by
  let u : Fld 3 5 _ := ⟨p, hp⟩
  let v : Fld 3 5 _ := ⟨q, hq⟩
  have he : fcrPiCLM (w • u + v) = (w : ℂ) • fcrPiCLM u + fcrPiCLM v := by
    rw [map_add, map_smul, Complex.coe_smul]
  exact congrArg HScale.Space.val he

/-- Rewrite the para source in terms of any good torus extensions e', f' and
the projected state (normalized by w). The identity need only hold inside d. -/
lemma forcing_local {d : Set (X 3)} {c : Cover} (hc : c.Valid d)
    {A : LinearEq ι} {h : HFMax.Field ι} {t w : ℝ}
    {Q : QSym ι P} (nice : Q.Nice)
    {e e' : X 3 → P} {f f' : X 3 → ι → ℝ}
    (law : Law d A h t w Q e f)
    (he : Has 5 e') (heq : EqOn e' e (interior d))
    (hf : Has 5 f') (hfq : EqOn f' f (interior d))
    {y : State ι} (hy : (Y ι).Has 7 y)
    (hyq : (w : ℂ) • y = up c d (pair h t)) :
    (forcing c A t h).EqIn (0, (w : ℂ) • Q.rest c 0 e' y + fcrPi f') d := by
  have level : QSym.Level 5 7 5 := ⟨le_rfl, le_rfl, by norm_num⟩
  have act := nice.has_act level he hy
  have lin := nice.has_lin level he hy
  have eqn x hx := law.eqn x hx _ (slots_up law.solution hc hy hyq hx)
  have eqn' : EqOn (accel h t) (w • Q.act e' y + f') (interior d) := by
    intro x hx
    rw [(eqn x hx).1, Pi.add_apply, Pi.smul_apply, QSym.act, heq hx, hfq hx]
  have coeff' : EqOn (slice A t) (Q.lin e' y) (cell d) := by
    rintro x ⟨k, hk⟩
    rw [← law.coeff.per x k, ← lin.per x k, (eqn _ hk).2, QSym.lin, heq hk]

  have real : (w : ℂ) • (Y ι).re y = up c d (pair h t) := by
    have e : (w : ℂ) • (Y ι).re y = (Y ι).re ((w : ℂ) • y) := by
      rw [HScale.re, HScale.re, HScale.bar_smul, Complex.conj_ofReal, smul_comm, smul_add]
    rw [e, hyq, HScale.re_of_bar (real_up hc law.solution)]
  obtain ⟨_, _, _, op⟩ := Gen.op_acc ι 5 5 (by norm_num)
  have orig := op (.para c 0) (by simp) law.coeff.bd
  have ext := op (.para c 0) (by simp) lin.bd
  rw [QSym.rest, smul_sub, ← ext.smul _ (hy.re.lower (by norm_num)), real,
    sub_add_eq_add_sub, ← fc_linear act hf]
  constructor
  · intro i
    change EqIn ((state h t).2 i - (state h t).2 i) 0 d
    rw [sub_self]
    exact .refl _ _
  intro i
  -- Compare acceleration and generator on d.
  have hs := encode_has law.solution
  have hu : (Y ι).Has 5 (up c d (pair h t)) := by
    rw [← hyq]
    exact (hy.lower (by norm_num)).smul _
  have ha := (act.smul w).add hf
  have e₁ := (eqIn_fcr_pi_iff law.accelHas.per law.accelHas.cont ha.per ha.cont).mpr eqn' i
  have e₂ := Mode.acc_local 0 hc.samples_self law.coeff lin coeff' hs hu
    (Boundary.eqIn_out hc hs.reg).symm i
  exact e₁.sub e₂ (law.accelHas.fcrPi.eval i).slow (ha.fcrPi.eval i).slow
    ((orig.has hs).eval i).slow ((ext.has hu).eval i).slow

end

/-! ### Slice model -/

/-- Lift a pair on the domain to a projected wave state.
We'll use this on both remainder and tail. -/
def lift (a : ℝ) (c : Cover) (d : Set (X 3)) (v : X 3 → Pair ι ℝ) : State ι :=
  up c d (hExtend (interior d) a v)

/-- Hypotheses on a time slice. Spacetime solution h and coefficients A
have already been extended, but only need the equation on the domain.
`T` (tail), `e` (environment) and `f` (external source) need not have been
extended beforehand. -/
structure Model (G : Gauge) (k n p : ℕ) (a : ℝ) (c : Cover)
    (d : ℋ (Set (X 3))) (A : ℋ (LinearEq ι)) (h : ℋ (HFMax.Field ι))
    (t L w : ℋ ℝ) (Q : QSym ι P)
    (e : ℋ (X 3 → P)) (f : ℋ (X 3 → ι → ℝ)) (T : ℋ (X 3 → Pair ι ℝ)) : Prop where
  geom : Geom d a
  valid : Ev (c.Valid d)
  large : 2000 ≤ k
  range : 2*k ≤ 3*n ∧ n ≤ k
  cost : Ev (1 ≤ L)
  tail : Slice G d n T 1 w
  tailHigh : Slice G d ⊤ T L w
  remainder : Slice G d (k+100) (pair h t - T) 1 w
  source : Slice G d ⊤ f L (w * L^p)
  env : Slice G d n e 1 1
  envHigh : Slice G d ⊤ e L 1
  nice : Q.Nice
  law : Ev (Law d A h t w Q e f)

lemma TC.fourier {s : ℝ} {f : ℋ (X 3 → ι → ℝ)} {v : ℋ ℝ} (hf : TC G s f v) :
    G.Control (Wave.Acc ι) s (fcrPi f) v := by
  let C := ‖fcrPiCLM (d := 3) (ι := ι) (s := s)‖
  apply Gauge.Control.of_bd (M := C * hnorm s f) _ (by dominance only [hf.dom])
  evt [hf.has] with h
  exact h.fcrPi.bd.mono (fcrPiCLM.le_opNorm ⟨f, h⟩)

lemma in_velocity {s : ℝ} {p : ℋ (ι → Torus.D 3)} {v : ℋ ℝ}
    (hp : G.Control (Wave.Acc ι) s p v) :
    G.Control (Y ι) s (0, p) v := by
  refine .of_bd ?_ hp.dom
  evt [hp.bd] with h
  simpa only [zero_add] using
    Y.bdPair ((Wave.Acc ι).bd_zero s) (h.lower (sub_le_self _ zero_le_one))

def normalize (w : ℝ) (x : State ι) : State ι :=
  ((w⁻¹ : ℝ) : ℂ) • x

section

variable {s : ℝ} {x : ℋ (State ι)} {w v : ℋ ℝ}

lemma normalize_control (hx : G.Control (Y ι) s x (w*v)) :
    G.Control (Y ι) s (normalize w x) v :=
  (hx.smul (.of_le (a := w⁻¹) (Ev.all (by intro; simp)))).mono (by dominance only)

lemma normalize_cancel (hx : G.Control (Y ι) s x (w*v)) :
    Ev ((w : ℂ) • normalize w x = x) := by
  obtain ⟨m, _, hm⟩ := hx.dom.factor
  evt [hm, hx.has] with m' hx
  by_cases h : w = 0
  · rw [h, Complex.ofReal_zero, zero_smul]
    exact (hx.norm_eq_zero.mp (by simpa [h] using m'.2)).symm
  simp [normalize, smul_smul, h]

end

namespace Model

variable {k n p : ℕ} {a : ℝ} {c : Cover} {d : ℋ (Set (X 3))}
  {A : ℋ (LinearEq ι)} {h : ℋ (HFMax.Field ι)} {t L w : ℋ ℝ} {Q : QSym ι P}
  {e : ℋ (X 3 → P)} {f : ℋ (X 3 → ι → ℝ)} {T : ℋ (X 3 → Pair ι ℝ)}
  (m : Model G k n p a c d A h t L w Q e f T)
include m

local notation "u" => lift a c d (pair h t - T)
local notation "τ" => lift a c d T

section
omit [FiniteDimensional ℝ P]

lemma nlarge : 5 ≤ n := by have := m.range; have := m.large; omega

lemma low : G.Control (Y ι) (k+50) u w := by
  have := (m.geom.low (show 2 ≤ k+50 by omega)
    (by exact_mod_cast show k+50 ≤ k+100 by omega) m.remainder).2.up m.valid
  push_cast at this
  exact this

lemma tail_low : G.Control (Y ι) n τ w :=
  (m.geom.low (by have := m.nlarge; omega) le_rfl m.tail).2.up m.valid

lemma tail_cost {N : ℕ} (hN : k + 50 ≤ N) :
    G.Control (Y ι) N τ (w * L ^ (N+p)) :=
  ((m.geom.extend (by omega) le_top m.tailHigh m.cost).2.up m.valid).mono
    (by dominance only [m.cost])

lemma relate :
    Ev (up c d (pair h t) = u + τ ∧
      EqOn (decode u) (pair h t - T) (interior d)) := by
  obtain ⟨r, hr⟩ := m.geom.low (show 2 ≤ 5 by decide)
    (by exact_mod_cast show 5 ≤ k+100 by omega) m.remainder
  obtain ⟨q, hq⟩ := m.geom.low (show 2 ≤ 5 by decide)
    (by exact_mod_cast m.nlarge) m.tail
  push_cast at hr hq
  evt [m.law, m.valid, r, q, hr.has, hq.has] with law v r q hr hq
  refine ⟨up_split v law.solution hr hq ?_, (decode_up (by norm_num) v hr).trans r⟩
  intro x hx; rw [Pi.add_apply, r hx, q hx, Pi.sub_apply, sub_add_cancel]

lemma finish (hu : ∀ i : ℕ, G.Control (Y ι) (k+50+i) u (w * L^(i+1))) :
    Slice G d ⊤ (pair h t) L w := by
  intro x hx
  refine ((decode_sym m.low hu x).add (m.tailHigh x hx)).congr ?_
  evt [m.relate, hx] with hrel hx
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [hrel.2 hy, Pi.sub_apply, sub_add_cancel]

end

/-- The para source split, conditional only on the data bound from the
induction. Estimate at k+50+i+1 plus a crude estimate at arbitrary N. -/
lemma force (i N : ℕ) (hN : k+50+i+1 ≤ N)
    (ih : G.Control (Y ι) (k+50+i) u (w * L^(i+1))) :
    Split G d (k+50+i+1) N (forcing c A t h)
      (w * L^(i+2)) (w * L^(N+p)) := by
  have hk : 2000 ≤ (k : ℝ) := by exact_mod_cast m.large
  have hn : 2*(k : ℝ) ≤ 3*n := by exact_mod_cast m.range.1
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast m.range.2
  have jN : (k : ℝ)+50+i+1 ≤ N := by exact_mod_cast hN
  let r : ℝ := 0.9*n
  have hs : r ≤ r+i := le_add_of_nonneg_right (by positivity)
  have hl : 5 ≤ r := by unfold r; linarith only [hk, hn]
  have hr : r+2 ≤ n := by unfold r; linarith only [hk, hn]
  have sj : r+i+2 ≤ k+50+i := by linarith only [hr, hn']
  have gain : k+50+i+1 ≤ r+i + 0.8*r - 3 := by unfold r; linarith only [hk, hn]

  -- Environment bounds at low, middle, arbitrary high levels;
  -- external source at high only.
  have n2 : 2 ≤ n := by have := m.nlarge; omega
  have N2 : 2 ≤ N := by omega
  have er := (m.geom.low n2 le_rfl m.env).2.lower (show r ≤ n by linarith only [hr])
  have es := (m.geom.middle n2 m.env m.envHigh m.cost i).lower
    (show r+i ≤ r+i+2 by linarith only)
  obtain ⟨ee, eN⟩ := m.geom.extend N2 le_top m.envHigh m.cost
  obtain ⟨ef, fN⟩ := m.geom.extend N2 le_top m.source m.cost

  -- Projected state, normalized.
  have raw : G.Control (Y ι) (r+2) (u + τ) (w * 1) :=
    ((m.low.lower (by linarith only [hr, hn'])).add (m.tail_low.lower hr)).mono (by dominance only)
  have yr := normalize_control raw
  have ys : G.Control (Y ι) (r+i+2) (normalize w (u + τ)) (L^(i+2)) :=
    normalize_control (((ih.lower sj).mono (by dominance only [m.cost])).add
      ((m.geom.middle n2 m.tail m.tailHigh m.cost i).up m.valid))

  -- Local acceleration defect.
  have loc : Ev ((forcing c A t h).EqIn
      (0, (w : ℂ) • Q.rest c 0 (hExtend (interior d) a e) (normalize w (u + τ)) +
        fcrPi (hExtend (interior d) a f)) d) := by
    evt [m.valid, m.law, ee, ef, er.has, fN.has, yr.has, m.relate, normalize_cancel raw] with
      v law ee ef he hf hy rel cancel
    exact forcing_local v m.nice law (he.lower hl) ee
      (hf.lower (by linarith only [hl, hs, sj, jN])) ef
      (hy.lower (by linarith only [hl])) (cancel.trans rel.1.symm)

  -- Split the paralinearization remainder.
  obtain ⟨x, y, eqn, hx, hy⟩ := m.nice.split G (c := c) (b := 0)
    (by intro; dominance only) (by dominance only)
    hl hs (by linarith only [sj, jN]) gain eN.has ys.has er.dom yr.dom
  have xval : G.Control (Wave.Acc ι) (k+50+i+1) x.val (L^(i+2)) := by
    refine ⟨Ev.all x.property, ?_⟩
    change G.Dom ‖x‖ _
    dominance only [hx, es.dom, ys.dom, m.cost]
  have yval : G.Control (Wave.Acc ι) N y.val (L^(N+p)) := by
    refine ⟨Ev.all y.property, ?_⟩
    change G.Dom ‖y‖ _
    dominance only [hy, eN.dom, m.cost]
  have wc : G.Dom (Complex.ofReal w) w := .of_le (Ev.all (by intro; simp))
  refine ⟨_, _, ?_, in_velocity (xval.smul wc), in_velocity
    ((yval.smul wc).add (fN.fourier.mono (by dominance only)))⟩
  evt [loc, eqn]
  rw [eqn, smul_add, add_assoc] at loc
  simpa only [Prod.mk_add_mk, add_zero] using loc

end Model

/-! ## Passage to the torus -/

/-- Pointwise equation and linearization. The condition on the arbitrary
slot `z` allows normalization to zero size too; harmless because for our
nonlinear use the weight is always one, while in linear uses Q is linear
in the slot variable. -/
def Equation (Q : QSym ι P) (e : X 4 → P)
    (D : Set (X 4)) (I : Set ℝ) (A : LinearEq ι)
    (h f : HFMax.Field ι) (w : ℝ → ℝ) : Prop :=
  ∀ x ∈ interior D, x 0 ∈ I → ∀ z, w (x 0) • z = slots h (pd 0 h) x →
    pd 0 (pd 0 h) x = w (x 0) • Q.rhs (e x) z + f x ∧ A x = Q.coeff (e x) z

section Pointwise

lemma regular_pair {h : HFMax.Field ι} (hh : COn 10 h univ)
    (hp : ∀ t, Per (slice h t)) (t : ℝ) :
    Has 5 (pair h t) ∧ Has 5 (accel h t) := by
  have h₀ : COn 10 h (slab univ) := fun x _ => hh x trivial
  have h₁ := h₀.pd 0 (l := 9) (by decide)
  have h₂ := h₁.pd 0 (l := 8) (by decide)
  have p := per_slice_pd uniqueDiffOn_univ (h₀.lower (by decide)) (fun t _ => hp t) 0
  have q := per_slice_pd uniqueDiffOn_univ (h₁.lower (by decide)) p 0
  have a : Has 5 (slice h t) :=
    (hPath_slice (n := 5) (h₀.lower (by decide)) (fun t _ => hp t)).has t trivial
  have b : Has 5 (slice (pd 0 h) t) :=
    (hPath_slice (n := 5) (h₁.lower (by decide)) p).has t trivial
  exact ⟨(Fld.pair (⟨_, a⟩, ⟨_, b⟩)).has,
    (hPath_slice (n := 5) (h₂.lower (by decide)) q).has t trivial⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The equation on a slice after passage to torus extensions. -/
lemma transfer {D : Set (X 4)} (hd : Domain D) {I : Set ℝ} (hI : IsLowerSet I)
    {Q : QSym ι P} {e : X 4 → P} {w : ℝ → ℝ}
    {A A' : LinearEq ι} {h h' f : HFMax.Field ι}
    (eqn : Equation Q e D I A h f w)
    (ha : EqOn A' A (through D I)) (hh : COn 10 h (through D I))
    (he : COn 10 h' univ ∧ (∀ t, Per (slice h' t)) ∧ EqOn h' h (through D I))
    (t : ℝ) (ht : t ∈ I) (hA : Has 5 (slice A' t)) :
    EqOn (pair h' t) (pair h t) (interior (cross D t)) ∧
      Law (cross D t) A' h' t (w t) Q (slice e t) (slice f t) := by
  obtain ⟨δ, hδ, hc⟩ := hd.cones
  obtain ⟨reg, per, he⟩ := he
  have sl {x} (hx : x ∈ interior (cross D t)) : X.cons t x ∈ through D I :=
    ⟨show x ∈ cross D t from interior_subset hx, by rwa [X.cons_zero]⟩
  have diff (u : List (Fin 4)) (hu : (u.length : ℕ∞) ≤ 10) :
      EqOn (pds u h') (pds u h) (through D I) := fun x hx =>
    pds_eq_boundary (Ext.dense hd hI hx) he.eventuallyEq_nhdsWithin u
      ((reg x trivial).lower hu) ((hh x hx).lower hu)
  have pe : EqOn (pair h' t) (pair h t) (interior (cross D t)) := fun x hx =>
    Prod.ext (he (sl hx)) (diff [0] (by decide) (sl hx))
  obtain ⟨sol, ac⟩ := regular_pair reg per t
  refine ⟨pe, hA, sol, ac, ?_⟩
  intro x hx z hz
  have hx' : X.cons t x ∈ interior D := by
    rw [cross, hc.interior_slice hδ t] at hx
    exact hx
  have step := eqn _ hx' (sl hx).2 z
  rw [X.cons_zero, ← slot_slice ((hh _ (sl hx)).lower (by decide))] at step
  have eqs : (ydata h' t).slots x = (ydata h t).slots x := slots_eq (fun _ hy => pe hy) hx
  obtain ⟨a, b⟩ := step (hz.trans eqs)
  exact ⟨(diff [0, 0] (by decide) (sl hx)).trans a, (ha (sl hx)).trans b⟩

end Pointwise

lemma Slice.congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℋ (Set (X 3))} {k : ℕ∞} {f g : ℋ (X 3 → E)} {L w : ℋ ℝ}
    (hf : Slice G d k f L w) (he : Ev (EqOn g f (interior d))) :
    Slice G d k g L w := by
  intro x hx
  refine (hf x hx).congr ?_
  evt [hx, he]
  exact mem_of_superset (isOpen_interior.mem_nhds hx) he

variable [DecidableEq ι]
variable {k n : ℕ} {κ : ℝ} {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)}
  {A : ℋ (LinearEq ι)} {h f : ℋ (HFMax.Field ι)} {L w : ℋ (ℝ → ℝ)}

/-- Apply propagation to the torus-extended solution. -/
theorem upgrade (s : Setup G k n κ D I A h f L w)
    {Q : QSym ι P} (nice : Q.Nice) {e : ℋ (X 4 → P)}
    (low : Bounds G D I n (slice e) 1 1)
    (high : Bounds G D I ⊤ (slice e) L 1)
    (eqn : Ev (Equation Q e D I A h f w)) :
    Bounds G D I ⊤ (pair h) L w := by
  obtain ⟨δ, hδ, hc⟩ := s.cones
  obtain ⟨M, hb⟩ := s.bare
  obtain ⟨R, track, rate⟩ := s.ref
  obtain ⟨T, tail, tailHigh, rem⟩ := s.split
  obtain ⟨p, src⟩ := s.source

  -- Set up the torus and transfer the equation.
  obtain ⟨c, A', hr, hA, tr⟩ := build hδ hc hb
  obtain ⟨M', hr'⟩ := hr
  have ext : Ev (∃ h', COn 10 h' univ ∧ (∀ t, Per (slice h' t)) ∧
      EqOn h' h (through D I)) := by
    evt [hb, s.smooth] with b smooth
    exact b.domain.extend b.closed b.lower smooth
  obtain ⟨h', he⟩ := Ev.exists_dep.mp ext
  have transferred (t : ℋ ℝ) (ht : Ev (t ∈ I)) :
      Ev (EqOn (pair h' t) (pair h t) (interior (cross D t)) ∧
        Law (cross D t) A' h' t (w t) Q (slice e t) (slice f t)) := by
    evt [hb, s.smooth, eqn, hA, he, ht, hr'] with b sm eqn a ex hi r
    exact transfer b.domain b.lower eqn a sm ex t hi (r.low.bd t trivial).1

  -- Verify the slice model.
  let a := max 1 δ⁻¹
  have model (t : ℋ ℝ) (ht : Ev (t ∈ I)) :
      Model G k n p a c (cross D t) A' h' t (L t) (w t) Q (slice e t) (slice f t) (T t) := by
    refine ⟨⟨?_, ?_⟩, hr'.mono fun r => r.valid t, s.large, s.range, ?_, tail t ht, tailHigh t ht,
      ?_, src t ht, low t ht, high t ht, nice, (transferred t ht).mono And.right⟩
    · evt [hb]
      exact fun _ hx => mem_closedBall_zero_iff.mpr (Aug.norm_slice hb.domain.sub hx)
    · evt [hc, hb]
      exact (hc.hGeom_slice hδ hb.domain.sub _).interior_domain
    · evt [s.cost_large, ht] with hl hi
      exact hl t hi
    · refine Slice.congr (f := pair h t - T t) (rem t ht) ?_
      evt [transferred t ht] with r
      intro x hx; rw [Pi.sub_apply, Pi.sub_apply, r.1 hx]

  -- Propagate, read back to spatial fields.
  have F : Flow G k κ D I c A' h' L w p
      (fun t => lift a c (cross D t) (T t))
      (fun t => lift a c (cross D t) (pair h' t - T t)) := {
    lower := hb.mono fun b => b.lower
    pos := s.pos
    ready := ⟨M', hr'⟩
    ref := ⟨R, tr R track, rate⟩
    reg := he.mono fun h => ⟨h.1.lower (by decide), h.2.1⟩
    cost := s.cost
    cost_large := s.cost_large
    size := s.size
    eqn t ht := (model t ht).relate.mono And.left
    low := fun t ht => (model t ht).low
    tail := fun t ht _ => (model t ht).tail_cost
    force := fun t ht => (model t ht).force
  }
  intro t ht
  exact ((model t ht).finish (fun i => F.propagate i t ht)).congr
    ((transferred t ht).mono fun h => h.1.symm)

end

-- end internal

/-! ## Upgrade theorems -/

open Set Wave HFMax

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Gauge} {k n : ℕ} {κ : ℝ} {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)}
  {A : ℋ (LinearEq ι)} {h f : ℋ (HFMax.Field ι)} {L w : ℋ (ℝ → ℝ)}

/-- All-orders spatial upgrade on a past interval, for a linear wave. -/
public theorem Setup.linear (s : Setup G k n κ D I A h f L w)
    (low : Bounds G D I n (slice A) 1 1)
    (high : Bounds G D I ⊤ (slice A) L 1)
    (eqn : Ev (∀ x ∈ interior D, x 0 ∈ I →
      pd 0 (pd 0 h) x = (A x).acc h x + f x)) :
    Bounds G D I ⊤ (pair h) L w := /-impl-/ by
  apply upgrade s (QSym.nice_ofCoeff ι) low high
  evt [eqn]
  intro x hx ht z hz
  rw [eqn _ hx ht, QSym.coeff_ofCoeff, QSym.rhs_ofCoeff,
    ← (A x).linear_rhs.map_smul, hz, Coeff.rhs_slots]
  exact ⟨rfl, rfl⟩

/-- All-orders spatial upgrade on a past interval, for a quasilinear wave
(writing A for the linearization with environment frozen). -/
public theorem Setup.nonlinear (s : Setup G k n κ D I A h f L 1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {Q : QSym ι P} (nice : Q.Nice)
    {e : ℋ (X 4 → P)}
    (low : Bounds G D I n (slice e) 1 1)
    (high : Bounds G D I ⊤ (slice e) L 1)
    (eqn : Ev (∀ x ∈ interior D, x 0 ∈ I →
      pd 0 (pd 0 h) x = (Q.rebase e).acc h x + f x))
    (lin : Ev (∀ x ∈ interior D, x 0 ∈ I →
      A x = (Q.rebase e).linear h x)) :
    Bounds G D I ⊤ (pair h) L 1 := /-impl-/ by
  apply upgrade s nice low high
  evt [eqn, lin]
  intro x hx ht z hz
  rw [Pi.one_apply, one_smul] at hz ⊢
  rw [hz, eqn _ hx ht, lin _ hx ht]
  exact ⟨congrArg (· + f x) ((Q.rebase e).rhs_slots h (pd 0 h) x).symm,
    congrFun (Q.coeff_rebase e x) _⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Gain
