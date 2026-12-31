module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-! # Spreading to room ice -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale
open scoped TargetRingTC

namespace TanShift

variable {E : Point} (T : TanShift E) (U : Zoom T.target)
variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
variable (I : Batch)
variable (A : ∀ n, ProLattice E (X n))

local notation "Z" => TanShift.zoom T U
local notation "cold" => Zoom.ice U (tray I (fun n => ProLattice.cloud (A n) T))

lemma entries_assocPi (p : ∀ n, I n → Set (X n)) (x : (Z).Obj (fun n => I n → X n)) :
    (∀ᶠ ω in (Z).env, ∀ i, (Z).rep x ω i ∈ p ((Z).idx ω) i) ↔
    ∀ᶠ ω in U.env, ∀ i, U.rep (T.assocPi U I X x) ω i ∈ T.cset (p (U.idx ω) i) := by
  rw [eventually_zoom]
  refine eventually_congr ?_
  filter_upwards [T.rep_assocPi U x] with ω h
  simp only [T.mem_cset]
  rw [← eventually_all]
  refine eventually_congr ?_
  filter_upwards [h] with σ e
  simp only [e]
  rfl

variable {C : ℕ} (fixed : ∀ n, (A n).C = C)
include fixed

lemma spread_ice {r : HR} (hr : 1 ≤ r) (x) :
    T.spread U I A x ∈ cold r ↔
    (Z).Low (fun n s => {y | ∀ i, y i ∈ (A n).ball s}) r x := by
  have c1 := (A 0).C_one
  rw [fixed] at c1
  have rp := zero_lt_one.trans_le hr
  constructor
  · rintro ⟨b,bp,q,h⟩
    let s := (b+1)*r
    have s1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left bp.le) hr
    have h := U.floe_mono _ (show b*r ≤ s from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) rp.le) h
    have hs : ∀ᶠ n in uf.f, 1 ≤ s.rep n := by
      ultra [s1]; simp
    have c5 : (0 : HR) ≤ uf.std ((C:ℝ)^5) := by ultra; exact Eventually.of_forall fun _ => by positivity
    refine ⟨fun n => (C:ℝ)^5*s.rep n, uf.std ((C:ℝ)^5)*(b+1),
      hs.mono fun _ => one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1),
      mul_nonneg c5 (by positivity), (qp_std _).mul (q.add qp_one), ?_, ?_⟩
    · change uf.std _ * uf.cls s.rep ≤ _
      rw [s.cls_rep,mul_assoc]
    rw [(Z).mem_set]
    refine (T.entries_assocPi U I (fun n _ => (A n).ball ((C:ℝ)^5*s.rep n)) x).mpr ?_
    filter_upwards [U.eventually hs,(U.mem_floe _).mp h,T.rep_spread U I A x] with ω hs' hω g i
    rw [mem_tray_ball] at hω
    specialize hω i
    rw [g,ProLattice.cloud_ball _ T (by positivity)] at hω
    rw [← fixed (U.idx ω)]
    exact (A _).lat_backward T hs' hω
  · rintro ⟨s,b,hs,bp,q,le,h⟩
    let L := uf.std ((C:ℝ)^3)
    have p : (0:HR) < L := by unfold L; ultra; exact Eventually.of_forall fun _ => by positivity
    refine ⟨L*(b+1),by positivity,(qp_std _).mul (q.add qp_one), ?_⟩
    have le' : uf.cls (fun n => (C:ℝ)^3*s n) ≤ L*(b+1)*r := by
      change L*uf.cls s ≤ _
      rw [mul_assoc]
      gcongr
      exact le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) rp.le)
    refine U.floe_mono _ le' ?_
    rw [U.floe_cls,U.mem_set]
    have h' := (T.entries_assocPi U I (fun n _ => (A n).ball (s n)) x).mp ((Z).mem_set.mp h)
    filter_upwards [U.eventually hs,h',T.rep_spread U I A x] with ω hs' hω g
    rw [mem_tray_ball]
    intro i
    rw [g,ProLattice.cloud_ball _ T (by positivity), ← fixed (U.idx ω)]
    exact (A _).lat_forward T hs' (hω i)

end TanShift
end OAI.NumberTheory.Langlands.BlochKato.TP
