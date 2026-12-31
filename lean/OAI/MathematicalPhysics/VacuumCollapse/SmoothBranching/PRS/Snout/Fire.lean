module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout.OutwardEmitSnout

/-!
# Nonlinear turn-on in a single chamber

The local ancient solve in our variant of PRS VI.D.1.
The snout is the seam at t=0. As in the linear theory we
go through time 2 (open), using the same per-slab weight.
We work on a fixed baseline and solve the reduced equation
with prescribed reading (a vector in a finite-dimensional ball).
The baseline is not required to be vacuum (the application to
actual emissions over vacuum is separate).

* `Press`: a chart of a given radius is possible, with uniform
  bound in the weighted gauge. Also: difference estimate (with loss) for
  small solutions at full order, tangent estimate, and vanishing
  for the auxiliary equation.
* `Track`: good slow variation of a baseline.
* `FireAPI`: from this tracking hypothesis, get charts, uniform
  positive radius and uniform estimates.
* `PreparedAPI`: the same in the setting of the response theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ha Ground Ultra Set Topology

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Speaker EAlg Filter WJ

variable {k n : ℕ} {P : ℝ} {S : Speaker} {w : ℤ → ℝ} {R C : ℝ}

/-- Price: global bound on jets in the arena, refined by the
weight on past slabs. -/
structure Price {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (P : ℝ) (w : ℤ → ℝ) (u : Ground E) (A : ℝ) : Prop where
  global : ∀ z : V 4, z 0 ∈ arena → jnorm k u.uncurry z ≤ A
  slabs : ∀ i < 0, ∀ z : V 4, z 0 ∈ slab P i → jnorm k u.uncurry z ≤ A * w i

/-- Chart solve and bounds.

No compatibility required between solutions at different levels;
use the estimate again at a lower level for that. -/
structure Press (k : ℕ) (P : ℝ) (S : Speaker) (w : ℤ → ℝ)
    (L : Reading SymIx n) (R C : ℝ) : Prop where
  solve (y : V n) : ‖y‖ ≤ R →
    ∃ d, S.Plays (k - 100) arena d ∧ L (d.pair 0) = y ∧
      Price (k - 100) P w d (C * ‖y‖)
  estimate {d e} : S.Plays k arena d → S.Plays k arena e →
    Price k P w d R → Price k P w e R →
    Price (k - 100) P w (d - e) (C * ‖L ((d - e).pair 0)‖)
  tangent {d c : Delta} {A : ℝ} :
    S.Plays k arena d → Price k P w d R →
    c.Class k arena → c.Per arena → Supported arena c → Price k P w c A →
    (∀ z : V 4, z 0 ∈ arena →
      ((S.plus d).band.lc.uncurry z).resid (j2 c.uncurry z) = 0) →
    Price (k - 100) P w c (C * ‖L (c.pair 0)‖)
  silent {d} {c : Ground (Ix → ℝ)} {A : ℝ} :
    S.Plays k arena d → Price k P w d R →
    c.Class 100 arena → c.Per arena → Supported arena c → Price 100 P w c A →
    (∀ z : V 4, z 0 ∈ arena →
      ((S.plus d).cb.lc.uncurry z).resid (j2 c.uncurry z) = 0) →
    EqOn c 0 arena

/-- A local station at center i. -/
structure Signal (k : ℕ) (P : ℝ) (S : Hy Speaker) (w : Hy (ℤ → ℝ))
    (i : Hy ℤ) (W : Speaker) (β : ℝ) : Prop where
  station : W.Station k P β
  converge : Converge k uf (fun _ => S.advance (i * P)) W univ
  rate : Rate P w i β

/-- Tracking hypothesis. We can find a station
at center zero and at every infinitely negative center;
at the former the reading is compatible, at the latter
the rank is right. -/
structure Track (k : ℕ) (P : ℝ) (S : Hy Speaker) (w : Hy (ℤ → ℝ))
    (L : Reading SymIx n) : Prop where
  level : 600000 ≤ k
  per : 1 ≤ P
  valid : Ev (S.Valid k (Iio 3))
  weight : Ev (Weight w)
  head : ∃ W β, Signal k P S w 0 W β ∧
    ∃ m : Cold.Mic (W.Fast P β) n, m.read = L
  tail : ∀ i : Hy ℤ, Deep i → ∃ W β, Signal k P S w i W β ∧ W.rank P β = n

class FireAPI : Prop where
  fire {k n : ℕ} {P : ℝ} {S : Hy Speaker} {w : Hy (ℤ → ℝ)}
      {L : Reading SymIx n} (h : Track k P S w L) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ Ev (Press k P S w L R C)

/-! ## Prepared solves for swaps -/

/-- Weight in a slow schedule, relative to the terminal seam j.
Only its values at nonpositive integers matter. -/
def meter (P : ℝ) (β : unitInterval → ℝ)
    (σ : ℕ → ℤ → unitInterval) (i : ℕ) (j ℓ : ℤ) : ℝ :=
  Real.exp (β 0 * (ℓ * P) +
    ∑ a ∈ Finset.Ico ℓ 0, (β 0 - β (σ i (j + a))) * P)

class PreparedAPI : Prop where
  prepare {H k n : ℕ} {P T : ℝ} {W : unitInterval → Speaker}
      {β : unitInterval → ℝ} {S : Speaker} {A : ℕ → Speaker}
      {σ : ℕ → ℤ → unitInterval}
      (m : Cold.Mic ((W 0).Fast P (β 0)) n) :
    Score H P W β → Swap H P T W S A σ → (W 0).rank P (β 0) = n →
    600000 ≤ k → k ≤ H →
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ j : ℤ in atBot, ∀ᶠ i in atTop,
      Press k P ((A i).advance (j * P)) (meter P β σ i j) m.read R C

/-! ## Elementary -/

section Price
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : Ground E} {A B : ℝ}

theorem Price.of_le {k' : ℕ} (h : Price k P w u A) (hle : k' ≤ k) :
    Price k' P w u A :=
  ⟨fun z hz => (jnorm_mono hle).trans (h.global z hz),
   fun i hi z hz => (jnorm_mono hle).trans (h.slabs i hi z hz)⟩

theorem Price.eval (h : Price k P w u A) {t : ℝ} (ht : t ∈ arena) (x : V 3) :
    ‖u t x‖ ≤ A := by
  rw [← u.uncurry_tx, ← jnorm_zero]
  exact (h.of_le k.zero_le).global _ ht

theorem Price.nonneg (h : Price k P w u A) : 0 ≤ A :=
  (norm_nonneg _).trans (h.eval (t := 0) (show (0 : ℝ) < 2 by norm_num) 0)

theorem Price.mono_price (h : Price k P w u A) (hw : Weight w) (hle : A ≤ B) :
    Price k P w u B :=
  ⟨fun z hz => (h.global z hz).trans hle,
   fun i hi z hz => (h.slabs i hi z hz).trans
     (mul_le_mul_of_nonneg_right hle (hw.pos i hi.le).le)⟩

theorem Price.zero : Price k P w (0 : Ground E) 0 :=
  ⟨fun _ _ => jnorm_zero_fun.le,
   fun _ _ _ _ => by rw [zero_mul]; exact jnorm_zero_fun.le⟩

theorem Price.zero_eq (h : Price k P w u 0) : EqOn u 0 arena :=
  fun _ ht => funext fun x => norm_le_zero_iff.mp (h.eval ht x)

theorem Price.smul (h : Price k P w u A) (hu : u.Class k arena)
    (hp : 0 < P) (d : ℝ) : Price k P w (d • u) (‖d‖ * A) := by
  have b (z) (hz : z 0 ∈ arena) :
      jnorm k (d • u).uncurry z ≤ ‖d‖ * jnorm k u.uncurry z :=
    (jnorm_const_smul d (hu.at hz)).le
  refine ⟨fun z hz => (b z hz).trans
    (mul_le_mul_of_nonneg_left (h.global z hz) (norm_nonneg _)), fun i hi z hz => ?_⟩
  rw [mul_assoc]
  exact (b z (slab_arena hp hi hz)).trans
    (mul_le_mul_of_nonneg_left (h.slabs i hi z hz) (norm_nonneg _))

end Price

theorem Press.weaken {R' C' : ℝ} {L : Reading SymIx n}
    (h : Press k P S w L R C) (hw : Weight w) (hr : R' ≤ R) (hc : C ≤ C') :
    Press k P S w L R' C' where
  solve y hy := by
    obtain ⟨d, hd, hdy, hp⟩ := h.solve y (hy.trans hr)
    exact ⟨d, hd, hdy, hp.mono_price hw (by gcongr)⟩
  estimate hd he hpd hpe :=
    (h.estimate hd he (hpd.mono_price hw hr) (hpe.mono_price hw hr)).mono_price hw (by gcongr)
  tangent hd hp cd per supp pc eqn :=
    (h.tangent hd (hp.mono_price hw hr) cd per supp pc eqn).mono_price hw (by gcongr)
  silent hd hp := h.silent hd (hp.mono_price hw hr)

/-! ## Weight lemmas -/

section Meter
variable {W : unitInterval → Speaker} {β : unitInterval → ℝ}
variable {T : ℝ} {A : ℕ → Speaker}

theorem weight_constant (hp : 0 ≤ P) {b : ℝ} (hb : 0 ≤ b) :
    Weight (fun ℓ : ℤ => Real.exp (b * (ℓ * P))) :=
  ⟨by simp, fun _ _ => Real.exp_pos _, fun _ _ _ _ h => by gcongr⟩

variable (σ : ℕ → ℤ → unitInterval) (i : ℕ) (j : ℤ)

theorem meter_constant (b : ℝ) :
    meter P (fun _ => b) σ i j = fun ℓ : ℤ => Real.exp (b * (ℓ * P)) := by
  funext ℓ
  simp [meter]

theorem meter_pos (ℓ : ℤ) : 0 < meter P β σ i j ℓ := Real.exp_pos _

theorem meter_zero : meter P β σ i j 0 = 1 := by simp [meter]

theorem meter_step {ℓ : ℤ} (h : ℓ < 0) :
    meter P β σ i j (ℓ + 1) = meter P β σ i j ℓ * Real.exp (β (σ i (j + ℓ)) * P) := by
  have hs : insert ℓ (Finset.Ico (ℓ + 1) 0) = Finset.Ico ℓ 0 :=
    Finset.insert_Ico_succ_left_eq_Ico h
  unfold meter
  rw [← Real.exp_add, ← hs, Finset.sum_insert (by simp), Int.cast_add, Int.cast_one]
  congr 1
  ring

theorem weight_meter (h : Score k P W β) : Weight (meter P β σ i j) := by
  refine ⟨meter_zero σ i j, fun ℓ _ => meter_pos σ i j ℓ, ?_⟩
  intro a _ b hb hab
  change b ≤ 0 at hb
  induction b, hab using Int.leInduction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [meter_step _ _ _ (by omega)]
    apply (ih (by omega)).trans
    exact le_mul_of_one_le_right (meter_pos _ _ _ _).le
      (Real.one_le_exp (mul_nonneg (h.station _).pos.le
        (zero_le_one.trans (h.station 0).period_ge)))

variable {σ i j}

theorem meter_bound (σ : ℕ → ℤ → unitInterval) (h : Score k P W β) :
    ∃ b : ℝ, 0 < b ∧ ∀ i j ℓ, ℓ ≤ 0 → meter P β σ i j ℓ ≤ Real.exp (b * (ℓ * P)) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.tempo.continuousOn
  refine ⟨β x, (h.station x).pos, fun i j ℓ hℓ => ?_⟩
  induction ℓ, hℓ using Int.leInductionDown with
  | base => simp [meter_zero]
  | pred ℓ hℓ ih =>
    apply le_of_mul_le_mul_right _ (Real.exp_pos (β x * P))
    calc
      _ ≤ meter P β σ i j (ℓ - 1) * Real.exp (β (σ i (j + (ℓ - 1))) * P) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (hx (mem_univ _)) (zero_le_one.trans (h.station x).period_ge)))
          (meter_pos _ _ _ _).le
      _ = meter P β σ i j ℓ := by rw [← meter_step _ _ _ (by omega), sub_add_cancel]
      _ ≤ _ := ih
      _ = _ := by rw [← Real.exp_add, Int.cast_sub, Int.cast_one]; congr 1; ring

theorem meter_fixed (h : Score k P W β) (hs : Swap k P T W S A σ) (j ℓ : ℤ) :
    Tendsto (fun i => meter P β σ i j ℓ) atTop (𝓝 (Real.exp (β 0 * (ℓ * P)))) := by
  have ha (a : ℤ) :
      Tendsto (fun i => (β 0 - β (σ i (j + a))) * P) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using!
      (tendsto_const_nhds (x := β 0) |>.sub
        ((h.tempo.tendsto 0).comp (hs.fixed (j + a)))).mul_const P
  simpa only [Finset.sum_const_zero, add_zero] using!
    ((tendsto_finsetSum (Finset.Ico ℓ 0) (fun a _ => ha a)).const_add
     (β 0 * (ℓ * P))).rexp

theorem meter_tail (β : unitInterval → ℝ) (hs : Swap k P T W S A σ) (i : ℕ) (j : ℤ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ℓ in atBot,
      meter P β σ i j ℓ = D * Real.exp (β 1 * (ℓ * P)) := by
  obtain ⟨m, hm⟩ := eventually_atBot.mp (hs.tail i)
  let q := min (m - j) 0
  let D := meter P β σ i j q / Real.exp (β 1 * (q * P))
  refine ⟨D, div_pos (meter_pos _ _ _ _) (Real.exp_pos _), ?_⟩
  filter_upwards [eventually_le_atBot q] with ℓ hℓ
  induction ℓ, hℓ using Int.leInductionDown with
  | base => exact (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
  | pred ℓ hℓ ih =>
    have st := meter_step (P := P) (β := β) σ i j (show ℓ - 1 < 0 by omega)
    rw [sub_add_cancel, hm _ (by omega)] at st
    apply mul_right_cancel₀ (Real.exp_pos (β 1 * P)).ne'
    rw [← st, ih, mul_assoc, ← Real.exp_add, Int.cast_sub, Int.cast_one]
    ring_nf

end Meter

theorem PreparedAPI.still [PreparedAPI] {H : ℕ} {T β : ℝ} {W : Speaker}
    (m : Cold.Mic (W.Fast P β) n)
    (hw : W.Station H P β) (hs : S.Baseline H T) (ha : S.Asym H P W)
    (hr : W.rank P β = n) (hk : 600000 ≤ k) (hk' : k ≤ H) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ j : ℤ in atBot,
      Press k P (S.advance (j * P)) (fun ℓ => Real.exp (β * (ℓ * P))) m.read R C := by
  obtain ⟨σ, hσ⟩ := hs.swap ha
  obtain ⟨R, C, hR, hC, h⟩ := prepare (β := fun _ => β) (W := fun _ => W)
    m hw.score hσ hr hk hk'
  refine ⟨R, C, hR, hC, h.mono fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := hj.exists
  rw [meter_constant] at hi
  exact hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout
