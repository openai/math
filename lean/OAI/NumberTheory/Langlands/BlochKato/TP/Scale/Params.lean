module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Growth
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Carrier moduli for the lower-bound argument

Highly divisible auxiliary modulus mg. Intended entropy unit: log q.
Denominators: a multiplicatively closed set (all divide mg).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open scoped _root_.OAI.Analysis.Langlands

open Filter

/-- The precision target. -/
def q (n : ℕ) : ℕ := 2 ^ (n + 1)

/-- Very large but quasipolynomial. -/
def roof (n : ℕ) : ℕ :=
  n + 2 + ⌈Real.exp (Real.log (n + 2) ^ ((10:ℝ)^8))⌉₊

theorem le_roof (n : ℕ) : n + 2 ≤ roof n := Nat.le_add_right ..

def dg (n : ℕ) : ℕ := (roof n).factorial ^ roof n

/-- Auxiliary modulus. -/
def mg (n : ℕ) : ℕ := dg n ^ (n + 1)

abbrev Q : HZ := uf.cls fun n => (q n : ℤ)

abbrev D : HZ := uf.cls fun n => (dg n : ℤ)

abbrev M : HZ := uf.cls fun n => (mg n : ℤ)

/-- The cutoff for the scale window: R=Q exp(−√N). -/
abbrev topCut : HR := Q.intReal * (-N.sqrt).exp

def Den (d : HZ) : Prop := 0 < d ∧ ∃ k : ℕ, d ∣ D ^ k

theorem q_gt_one (n : ℕ) : 1 < q n := by
  unfold q
  exact one_lt_pow₀ (by norm_num) (by omega)

theorem dg_pos (n : ℕ) : 0 < dg n := by
  exact pow_pos (Nat.factorial_pos _) _

theorem mg_pos (n : ℕ) : 0 < mg n := pow_pos (dg_pos _) _

instance (n : ℕ) : NeZero (mg n) := ⟨(mg_pos n).ne'⟩

theorem Q_pos : 0 < Q := by growth unfold [q] [huge_N]

theorem Q_log : Q.intReal.log = (N + 1) * uf.std (Real.log 2) := by
  unfold Q N
  ultra with i
  simp [q, Real.log_pow]

theorem topCut_ge : 1 ≤ topCut := by growth unfold [q] [huge_N]

theorem Q_space {x : HR} (hx : QP x) : x * topCut ≺ₙ Q.intReal := by
  growth +allPairs [hx, Q_pos, huge_N]

theorem D_pos : 0 < D := by
  unfold D; ultra with i
  exact_mod_cast dg_pos i

theorem M_pos : 0 < M := by
  unfold M; ultra with i
  exact_mod_cast mg_pos i

theorem Den.pos {d : HZ} (hd : Den d) : 0 < d := hd.1

theorem Den.one_le {d : HZ} (hd : Den d) : 1 ≤ d.intReal := by growth [hd.pos]

theorem Den.one : Den 1 := ⟨one_pos, 0, one_dvd _⟩

theorem Den.mul {a b : HZ} (ha : Den a) (hb : Den b) : Den (a*b) := by
  obtain ⟨ha, k, hk⟩ := ha
  obtain ⟨hb, j, hj⟩ := hb
  exact ⟨mul_pos ha hb, k+j, by rw [pow_add]; exact mul_dvd_mul hk hj⟩

theorem Den.of_dvd {a b : HZ} (hb : Den b) (ha : 0 < a) (h : a ∣ b) : Den a := by
  obtain ⟨-, k, hk⟩ := hb
  exact ⟨ha, k, h.trans hk⟩

theorem den_D : Den D := ⟨D_pos, 1, by simp⟩

theorem cls_dvd (x y : ℕ → ℤ) :
    uf.cls x ∣ uf.cls y ↔ ∀ᶠ i in uf.f, x i ∣ y i := by
  change (∃ k : HZ, uf.cls y = uf.cls x * k) ↔ _
  ultra with i
  rfl

theorem pow_dvd_dg (i : ℕ) {p k : ℕ}
    (hp : 0 < p) (hu : p ≤ roof i) (hk : k ≤ roof i) :
    p ^ k ∣ dg i :=
  (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp hu) k).trans (pow_dvd_pow _ hk)

theorem den_Q : Den Q := by
  apply den_D.of_dvd Q_pos
  apply (cls_dvd _ _).2
  apply Eventually.of_forall
  intro i
  apply Int.ofNat_dvd.mpr
  have := le_roof i
  exact pow_dvd_dg _ (by omega) (by omega) (by omega)

theorem Den.dvd_M {d : HZ} (hd : Den d) : d ∣ M := by
  obtain ⟨-, k, hk⟩ := hd
  apply hk.trans
  have : D ^ k = uf.cls (fun i => (dg i : ℤ) ^ k) := by
    unfold D; ultra with i; rfl
  rw [this]
  apply (cls_dvd _ _).2
  filter_upwards [uf_le (eventually_ge_atTop k)] with i hi
  simpa [mg] using pow_dvd_pow (dg i : ℤ) (hi.trans (Nat.le_succ _))

theorem qp_roof : QP' (fun i => roof i) := by
  growth unfold [roof] [huge_N]

theorem qp_logM : QP M.intReal.log := by
  growth unfold [mg, dg] [huge_N, qp_roof,
    Eventually.of_forall (f := uf.f) (fun i => Nat.factorial_pos (roof i)),
    Eventually.of_forall (f := uf.f) (fun i => Nat.factorial_le_pow (roof i))]

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
