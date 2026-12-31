module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design.Relay
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park

open Stabilization

/-!
# Assigning a semisimple cluster: point-loop contract

Scalar design for Hk of paper IV,
also usable for the original forward objective by setting `n=0`.

This is the last **scalar** layer of controller design. Ordinary
finite transfer matrices after mixed sky testing; present the system
by variables and equations, not bundled inverses. Border and passive
scores are normalized by real constants at the individual nodes. The
conclusions are a robust no-kernel test and a *prediction* for the
responses in bordered games; eventual exact assignment is downstream.
Also compactness and basic estimates for the test sets.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching

open Filter Set
open SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control.Design SmoothBranching.Stab.Pole
open scoped Topology

section

variable {n : ℕ}

/-- Passive input/output format. -/
abbrev Ports (n : ℕ) := (Fin n → ℂ) × (Fin n × Fin n → ℂ)

/-- Passive sends before applying the physical scale factors.
`x.1` is sensor data, not a send; `y.1` is actuator response. -/
def emit (x y : Ports n) : Passive n → ℂ
  | .sensor _ => 0
  | .act i => y.1 i
  | .win p => x.2 p

/-- Border equations and window observations, using normalized passive
readings. Window readings aren't physically needed during window sends;
that component can just be kept as an auxiliary number. -/
structure Observe (b : Bool) (x y : Ports n) (r : Passive n → ℂ) : Prop where
  unbordered : b = false → x = 0 ∧ y.1 = 0
  sensors : b = true → ∀ i, r (.sensor i) = x.1 i
  windows (p) : r (.win p) = y.2 p

/-- Small coefficient for matrix control on the pole ball. -/
def eps (n : ℕ) : ℝ := 1 / (10^6 * (n+1 : ℝ))

abbrev Trial (n : ℕ) := Pot n × ℂ -- gain and reciprocal twist

/-- Target obstruction applied to a normalization vector. Compare
`Pole.ideal` (unit column, complexification presentation). -/
def dream (P ε : ℝ) (z : ℂ) (m : Pole.Mat n) (v : Fin n → ℂ) :=
  fun i => (z / sun P - 1) * v i + ε * ∑ j, (m i j : ℂ) * v j

variable [Rig]

/-- Prediction on the normalized outputs in bordered games. Read i,
send j at window (i,j). -/
def prediction (P : ℕ) (t : Trial n) (x : Ports n) : Ports n :=
  (dream (period P) (eps n) t.2⁻¹ t.1.2 x.1 + (fun j => ∑ i, x.2 (i,j)),
    fun p => x.1 p.1)

/-- Strict error criterion (so the zero tuple is treated separately). -/
def Goal (P : ℕ) (η : ℝ) (b : Bool) (t : Trial n) (x y : Ports n) :=
  b = true ∧ ‖y - prediction P t x‖ < η * ‖x‖

/-- Twist requirement. -/
def Zone (P : ℕ) (b : Bool) : Set (Trial n) :=
  match b with
  | true => {t | n ≠ 0 ∧ t.1.1 = 1 ∧ Window (period P) t.2⁻¹}
  | false => {t | n ≠ 0 → sun (period P)/8 ≤ ‖t.2⁻¹ - sun (period P)‖}

def Box (P : ℕ) (b : Bool) : Set (Trial n) :=
  ((Icc (0 : ℝ) 1 ×ˢ {m | ‖m‖ ≤ 6}) ×ˢ {q | Disk P q}) ∩ Zone P b

/-- Scalar tests. `r` is the radius in **twist**, not reciprocal.
We test all the way to reciprocal zero. -/
def Tests (P : ℕ) (r : ℝ) (b : Bool) : Set (Trial n) :=
  Box P b ∩ {t | t.1.1 = 1 ∨ ‖t.2‖ ≤ r⁻¹}

variable {I : Type}

/-- Gain settings and per-probe normalization. Active indices `I`. -/
structure Knurl (I : Type) (n : ℕ) where
  base : I → ℝ
  intensity : I → Pot n →L[ℝ] ℝ
  readScale : Passive n → ℝ
  sendScale : Passive n → ℝ

def Knurl.gain (k : Knurl I n) (t : Pot n) (i : I) : ℝ :=
  (k.intensity i t) ^ 4 * k.base i

variable [Fintype I]

/-- Equations written on the physical nodes. `s` is *current* unstable
state as at the end of Relay; `u` are sends. Active gains are multiplicatively
disturbed (`w`). No self term in `level`, hence the margin is important. -/
structure Plays (P : ℕ) (a : I ⊕ Passive n → Node) (k : Knurl I n)
    (b : Bool) (t : Trial n) (w : I → ℂ)
    (s : State) (u : I ⊕ Passive n → ℂ) (x y : Ports n) : Prop where
  state : debt P t.2 a s u = 0
  active (i) : u (.inl i) = w i * k.gain t.1 i * level P t.2 a s u (.inl i)
  passive (p) : u (.inr p) = k.sendScale p * emit x y p
  observe : Observe b x y fun p => k.readScale p * level P t.2 a s u (.inr p)

structure Works (P : ℕ) (a : I ⊕ Passive n → Node) (k : Knurl I n)
    (r ε η : ℝ) : Prop where
  pos : 0 < P
  radius : 1 ≤ r
  margin : 0 < ε
  le : ε ≤ 1
  ready : GroupReady Rig.shell Rig.O P a
  sign (i) : k.base i ≤ 0
  intensity_le (i) : ‖k.intensity i‖ ≤ 1/6
  read_ne (p) : k.readScale p ≠ 0
  send_ne (p) : k.sendScale p ≠ 0
  mild (i) : Mild ε (a (.inl i)) (k.base i)
  wins {b} {t : Trial n} : t ∈ Tests P r b →
    ∀ {w : I → ℂ}, (∀ i, ‖w i - 1‖ ≤ ε) →
    ∀ {s u x y}, Plays P a k b t w s u x y →
      (s = 0 ∧ u = 0 ∧ x = 0 ∧ y = 0) ∨ Goal P η b t x y

end

class API : Prop where
  design [Rig] [OK] [Node.Theory] (h : Rig.O.Nonempty) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ P in atTop, ∃ (m : ℕ) (a : Fin m ⊕ Passive n → Node), ∃ k r ε,
      ∀ᶠ z in 𝓝 a, Works P z k r ε η

/-!
## Compactness of the test sets

Also prediction continuity and gain bounds.
-/

variable {n : ℕ}

variable [Rig] {P : ℕ} {r : ℝ} {b : Bool} {t : Trial n}

omit [Rig] in
private theorem mul_gap {q : ℂ} (ne : q ≠ 0) (z : ℂ) :
    ‖q‖ * ‖q⁻¹ - z‖ = ‖1 - q*z‖ := by
  rw [← norm_mul, mul_sub, mul_inv_cancel₀ ne]

omit [Rig] in
lemma inWindow (p : ℝ) (q : ℂ) :
    Window p q⁻¹ ↔ ‖1 - q * sun p‖ ≤ ‖q‖ * (sun p / 4) := by
  by_cases e : q = 0
  · have h : 0 < sun p := Real.exp_pos _
    have : ¬sun p ≤ sun p / 4 := not_le_of_gt (div_lt_self h (by norm_num))
    simp [Window, e, abs_of_pos h, this]
  · rw [← mul_gap e, mul_le_mul_iff_right₀ (norm_pos_iff.mpr e)]
    rfl

omit [Rig] in
lemma outside (p : ℝ) (q : ℂ) :
    sun p / 8 ≤ ‖q⁻¹ - sun p‖ ↔ ‖q‖ * (sun p / 8) ≤ ‖1 - q * sun p‖ := by
  by_cases e : q = 0
  · have h : 0 < sun p := Real.exp_pos _
    simpa [e, abs_of_pos h] using (div_lt_self h (by norm_num : (1 : ℝ)<8)).le
  · rw [← mul_gap e, mul_le_mul_iff_right₀ (norm_pos_iff.mpr e)]

theorem closed_zone : IsClosed (Zone P b : Set (Trial n)) := by
  cases b
  · simp_rw [Zone, outside, Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_le (continuous_snd.norm.mul continuous_const)
        (continuous_const.sub (continuous_snd.mul continuous_const)).norm
  · simp_rw [Zone, inWindow, Set.ofPred_and]
    exact isClosed_const.inter ((isClosed_eq continuous_fst.fst continuous_const).inter
      (isClosed_le (continuous_const.sub (continuous_snd.mul continuous_const)).norm
        (continuous_snd.norm.mul continuous_const)))

theorem reciprocal_ne (h : t ∈ Box P true) : t.2 ≠ 0 := by
  intro he
  have := (inWindow _ _).mp h.2.2.2
  norm_num [he] at this

theorem compact_box : IsCompact (Box P b : Set (Trial n)) := by
  have c : IsCompact {m : Pole.Mat n | ‖m‖ ≤ 6} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : Pole.Mat n) 6
  exact ((isCompact_Icc.prod c).prod (compact_disk _)).inter_right closed_zone

theorem compact_tests (P : ℕ) (r : ℝ) (b : Bool) :
    IsCompact (Tests P r b : Set (Trial n)) :=
  compact_box.inter_right ((isClosed_eq continuous_fst.fst continuous_const).union
    (isClosed_le continuous_snd.norm continuous_const))

def Inner (P : ℕ) (b : Bool) : Set (Trial n) := Box P b ∩ {t | t.1.1 = 1}

theorem compact_inner : IsCompact (Inner P b : Set (Trial n)) :=
  compact_box.inter_right (isClosed_eq continuous_fst.fst continuous_const)

theorem pot_bound (h : t ∈ Box P b) : ‖t.1‖ ≤ 6 :=
  max_le (by rw [Real.norm_of_nonneg h.1.1.1.1]; exact h.1.1.1.2.trans (by norm_num)) h.1.1.2

theorem level_bound (L : Pot n →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1/6)
    (h : t ∈ Box P b) : |L t.1| ≤ 1 :=
  calc
    _ ≤ ‖L‖ * ‖t.1‖ := L.le_opNorm _
    _ ≤ 1/6*6 := mul_le_mul hL (pot_bound h) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

section Forecast

lemma prediction_smul (c : ℂ) (x : Ports n) :
    prediction P t (c • x) = c • prediction P t x := by
  have e : dream (period P) (eps n) t.2⁻¹ t.1.2 (c • x.1) =
      c • dream (period P) (eps n) t.2⁻¹ t.1.2 x.1 := by
    funext i
    simp only [dream, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm _ c,
      ← Finset.mul_sum]
  apply Prod.ext
  · unfold prediction
    funext j
    simp only [e, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.mul_sum]
  · rfl

theorem prediction_at {X : Type*} [TopologicalSpace X] {z : X}
    {f : X → Trial n} {x : X → Ports n}
    (hf : ContinuousAt f z) (hx : ContinuousAt x z) (ne : (f z).2 ≠ 0) :
    ContinuousAt (fun w => prediction P (f w) (x w)) z := by
  have ct := hf.snd.inv₀ ne
  have cnn (i) := continuousAt_pi.mp hx.fst i
  refine ContinuousAt.prodMk (ContinuousAt.add ?_ ?_)
    (continuousAt_pi.mpr fun _ => cnn _)
  · refine continuousAt_pi.mpr fun i => ContinuousAt.add
      (((ct.div_const _).sub continuousAt_const).mul (cnn i))
      (continuousAt_const.mul (tendsto_finsetSum _ fun j _ => ?_))
    exact ((continuousAt_pi.mp (continuousAt_pi.mp hf.fst.snd i) j).ofReal).mul (cnn j)
  · exact continuousAt_pi.mpr fun j =>
      tendsto_finsetSum _ fun i _ => continuousAt_pi.mp hx.snd _

end Forecast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park
