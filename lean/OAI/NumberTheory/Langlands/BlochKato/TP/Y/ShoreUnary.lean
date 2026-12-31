module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.River
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carillon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Hymn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Acoustic
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Upgrading the cost of unary operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

omit [Division] [TorsionData] [Quartic] [Package] [Code.Phases] in
private theorem unary_log (m : ℕ) [NeZero m] {b H : ℝ} (hb : 1 ≤ b) (hh : 2 ≤ H) :
    unaryCost * b / H ≤ unaryCost * b * (1+Real.log m) / H := by
  have h₀ : 0 ≤ H := by linarith
  have b₀ : 0 ≤ b := by linarith
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast NeZero.pos m)))) h₀

variable [ActorLaws] [RadAPI]

def Carillon.run (C : Carillon W z) (m : ℕ) [NeZero m] :
    ℕ → (d → GaussRat) → ℕ → Place ℚ → ℝ → stage W m :=
  if hm : 2 ≤ m then (C.car hm).Z else fun _ _ _ _ _ => 0

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Quartic] [Package]
  [Code.Phases] [ActorLaws] [RadAPI] in
private theorem one_tiny (x y : Pulse W.B (J 1)) : x = y := by
  obtain ⟨p,rfl⟩ := Color.of_surjective _ x
  obtain ⟨q,rfl⟩ := Color.of_surjective _ y
  congr 1
  ext
  all_goals exact Subsingleton.elim _ _

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Code.Phases] [ActorLaws] in
private theorem upgrade [W.B.Scalar] (cur : Current W)
    [NeZero m] (f : ∀ n [NeZero n], dial W n → Pulse W.B (J n))
    {k : ℕ} (hk : 0 < k) {b} (hb : 1 ≤ b) {T} (hT : 1 ≤ T)
    {l : dial W m} (hl : W.B.Bounded 0 T l.val) {H} (hh : 2 ≤ H)
    {D} (base : Floor D)
    (red : ∀ n [NeZero n] (e : m ∣ n) t, spill W e (f n t) = f m (dripDial W e t))
    (good : ∀ n [NeZero n], 2 ≤ n → ∀ t : dial W n, W.B.Bounded 0 T t.val →
      f n t ∈ queue W n D ∧ W.E.Force (unaryCost*b/H)
        (fun g => W.B.Gauge D (T*k*H^unaryCost/2) (g • f n t))) :
    W.E.Force (unaryCost*b/H) (fun g => g • f m l ∈ river W m D.1 (T*k*H^unaryCost)) := by
  have high : 1 ≤ T*k*H^unaryCost/2 := fee_large hT (by exact_mod_cast hk) hh (by decide)
  refine river_hit cur base high ?_
  intro n _ e
  obtain ⟨t,ht,et⟩ := dial_lift e hl
  have both : f n t ∈ queue W n D ∧ W.E.Force (unaryCost*b/H)
      (fun g => W.B.Gauge D (T*k*H^unaryCost/2) (g • f n t)) := by
    by_cases hn : 2 ≤ n
    · exact good n hn t ht
    obtain rfl : n = 1 := by have := NeZero.pos n; omega
    rw [one_tiny (f 1 t) 0]
    have h₀ : 0 ≤ H := by linarith
    have b₀ : 0 ≤ b := by linarith
    refine ⟨zero_mem _,(Point.Force.zero ?_).mono (by positivity)⟩
    intro g
    rw [smul_zero]
    exact Budget.Gauge.zero W.excellent.radial.closed (zero_le_one.trans high)
  exact ⟨_, both.1, by rw [red n e, et], both.2⟩

namespace Scene

variable (h : Scene R W) (over : Overtone W) (cur : Current W)
  (C : Carillon W z) [NeZero m]
include h over

theorem run_red [NeZero n] (e : m ∣ n)
    {x} (hx : Singing w z x) {u} (hu : χ.weight u = 1) (a v) {b} (hb : 1 ≤ b) (l) :
    spill W e (C.run n x u a v b l) =
      C.run m x u a v b (dripDial W e l) := by
  by_cases hm : 2 ≤ m
  · have hn := hm.trans (Nat.le_of_dvd (NeZero.pos n) e)
    rw [Carillon.run, dite_eq_left hn, Carillon.run, dite_eq_left hm]
    exact h.Z_up over C hm hn e hx hu a v hb l
  · obtain rfl : m = 1 := by have := NeZero.pos m; omega
    exact one_tiny _ _

variable [W.B.Scalar]
include cur

private theorem fee {x} (hx : Singing w z x) {u} (hu : χ.weight u = 1)
    {a : ℕ} (ha : 0 < a) (v) {b} (hb : 1 ≤ b) {T} (hT : 1 ≤ T)
    {l : dial W m} (hl : W.B.Bounded 0 T l.val) {H} (hh : 2 ≤ H) :
    W.E.Force (unaryCost*b/H) fun g =>
      g • C.run m x u a v b l ∈ river W m (perch K x v b).1 (T*a*H^unaryCost) := by
  refine upgrade cur (fun n _ t => C.run n x u a v b t)
    ha hb hT hl hh (.price ..) (fun n _ e => h.run_red over C e hx hu _ v hb) ?_
  intro n _ hn t ht
  rw [Carillon.run,dite_eq_left hn]
  exact ⟨(C.car hn).Z_mem hx hu hb _ _ _,
    (C.car hn).acoustic_uniform (h.assembly.market n).ward hx hu ha v hb hT hh ht⟩

private theorem fee_diff {x} (hx : Singing w z x) {u} (hu : χ.weight u = 1)
    (a : ℕ) {k : ℕ} (hk : 0 < k) (v) {b} (hb : 1 ≤ b) {T} (hT : 1 ≤ T)
    {l : dial W m} (hl : W.B.Bounded 0 T l.val) {H} (hh : 2 ≤ H) :
    W.E.Force (unaryCost*b/H) fun g =>
      g • (C.run m x u (k*a) v b l - k • C.run m x u a v b l) ∈
        river W m (perch K x v b).1 (T*k*H^unaryCost) := by
  refine upgrade cur (fun n _ t => C.run n x u (k*a) v b t - k • C.run n x u a v b t)
    hk hb hT hl hh (.price ..) ?_ ?_
  · intro n _ e t
    rw [map_sub, map_nsmul]
    exact congrArg₂ (· - ·) (h.run_red over C e hx hu _ v hb t)
      (congrArg (k • ·) (h.run_red over C e hx hu _ v hb t))
  · intro n _ hn t ht
    simp only [Carillon.run,dite_eq_left hn]
    exact ⟨sub_mem ((C.car hn).Z_mem hx hu hb _ _ _)
        (nsmul_mem ((C.car hn).Z_mem hx hu hb _ _ _) _),
      (C.car hn).acoustic_diff (h.assembly.market n).ward hx hu a hk v hb hT hh ht⟩

theorem run_smooth (m : ℕ) [NeZero m] :
    (tinted R z (river W m)).Smooth unaryCost (C.run m) where
  mem {x} hx _ hu _ _ v {b} hb _ := by
    change _ ∈ queue W m (bench (perch K x v b).1)
    rw [(Floor.price ..).eq,Carillon.run]
    split
    · exact (C.car _).Z_mem hx hu hb _ _ _
    · exact zero_mem _
  compat {x} hx _ _ _ _ v {b} {b'} hb le _ := by
    change _ ∈ queue W m (bench (perch K x v b' - b • tack K x v).1)
    rw [((Floor.price ..).sub (.toll ..)).eq,Carillon.run]
    split
    · exact (C.car _).Z_compat hx hb le _ _ _ _
    · simp
  radius hx _ hu _ ha v _ hb _ hT _ hl _ hh :=
    (h.fee over cur C hx hu ha v hb hT hl hh).mono (unary_log m hb hh)
  radius_no_log hx _ hu _ ha v _ hb _ hT _ hl _ hh :=
    h.fee over cur C hx hu ha v hb hT hl hh
  diff hx _ hu a _ _ hk v _ hb _ hT _ hl _ hh :=
    h.fee_diff over cur C hx hu a hk v hb hT hl hh

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
