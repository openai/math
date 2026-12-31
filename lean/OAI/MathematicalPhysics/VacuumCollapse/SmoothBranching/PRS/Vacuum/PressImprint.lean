module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI

/-!
# Imprints

A periodic root used as a station for paths of vacuum solutions.
We record a criterion involving only the station data and correction,
not the auxiliary choices of the solve. This file also compares
the criterion at neighboring frequencies: we can afford bounded
factors at fixed regularity and slot tests are nested in the right direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Render.ModuleShortcut
open Cyl Set Filter

local notation "Tune" => D.Tune

/-- A cost between the one achieved by the central solution at a
station and the one allowed in the component comparison argument. -/
def salary (n : ℝ) (t : Tune) := radius n t.δ * n^(-t.beta/6)

/-- Station root criterion. The solution need not be the one obtained
by our particular Picard solve. Importantly this only uses the station
data, including the wave recipe `X`, and involves no witness choices. -/
def Imprint (n : ℝ) (t : Tune) (l : ℕ) (d : Core) (P : ℕ) (X : Y → Tensor) (y : Y) : Prop :=
  vacuum d (X y) y = 0 ∧ Loops P y ∧
  yG n ⟨2, 0, l, ∅⟩ t.beta d t.k y (salary n t)

/-- Read off the metric from a station root. -/
def readPrint (d : Core) (X : Y → Tensor) (y : Y) : Tensor :=
  d.g + pert (X y) y

/-! ## Frequency comparison -/

namespace Press

private theorem slots_transfer {n m β r : ℝ} {d : Core} {v : Tensor}
    (hn : 0 < n) (hle : n ≤ m) (hb : 0 ≤ β)
    (hv : slotsG m d (fun j => clip (cropFreq m β) j v) r) :
    slotsG n d (fun j => clip (cropFreq n β) j v) r := by
  have hlast : lastBlock n ≤ lastBlock m := by
    unfold lastBlock
    gcongr
    norm_num
  refine slotsG_ball.mpr fun j hj => ?_
  have hj' : j ∈ blocks m := Finset.mem_range.mpr <|
    (Finset.mem_range.mp hj).trans_le (Nat.add_le_add_right hlast 1)
  by_cases h : dyFreq j ≤ cropFreq n β
  · have h' : dyFreq j ≤ cropFreq m β := h.trans (Real.rpow_le_rpow hn.le hle (by positivity))
    simpa only [clip, ite_eq_left h, ite_eq_left h'] using slotsG_ball.mp hv j hj'
  · simp only [clip, ite_eq_right h, LinearMap.zero_apply]
    exact slotG_valid.zero_of_nonneg (slotsG_valid.nonneg hv)

variable [Freq] {n m r : Hy ℝ} {i : ℕ} {v : Hy Tensor}

section
variable (hn : Ev (0 < n)) (hm : Ev (0 < m)) (h : n ≐ₛ m)
include hn hm h

private theorem power (a : ℝ) : m ^ a ≲ₛ n ^ a :=
  (h.rpow (Budget.subpow_powers ..) (.const a) hn hm).2

private theorem two {a b : ℝ} (hv : v ≲g[subpow, twoG m a b] r) :
    v ≲g[subpow, twoG n a b] r :=
  let ⟨hv, hv'⟩ := (gbound_twoG hm).mp hv
  (gbound_twoG hn).mpr ⟨hv, hv'.trans ((power hn hm h _).mul (.refl _))⟩

private theorem sup (hv : v ≲g[subpow, scC m i] r) :
    v ≲g[subpow, scC n i] r :=
  (gbound_scC hn).mpr fun j hj =>
    ((gbound_scC hm).mp hv j hj).trans ((h.2.pow j).mul (.refl _))

/-- Comparison at two frequencies, using only ordering of the slot ranges. -/
theorem pass {C : Hy Calendar} {d : Hy Core} {β : ℝ} {y : Hy Y}
    (hle : Ev (n ≤ m)) (hb : 0 ≤ β)
    (hy : y ≲g[subpow, yG m C β d i] r) :
    y ≲g[subpow, yG n C β d i] r := by
  rw [gbound_yG, gbound_vG hm, gbound_wG hm] at hy
  rw [gbound_yG, gbound_vG hn, gbound_wG hn]
  rcases hy with ⟨⟨hv, hs, hg⟩, ⟨hw, h₁, h₂⟩, hc, hg', hl⟩
  have price (a : ℝ) : m^a*r ≲ₛ n^a*r := (power hn hm h a).mul (.refl _)
  exact ⟨⟨sup hn hm h hv, hs.map ((hn.and hle).mono fun s _ => slots_transfer s.1 s.2 hb),
      (two hn hm h hg).trans (price _)⟩,
    ⟨sup hn hm h hw, (two hn hm h h₁).trans (price _), (two hn hm h h₂).trans (price _)⟩,
    hc, two hn hm h hg', hl⟩

end

/-! ## Working in a calendar -/

local notation "N" => Freq.N

omit [Freq] in
theorem printed {C : Calendar} {n : ℝ} {t : Tune} {d : Core} {P : ℕ}
    {X : Y → Tensor} {y : Y} (ha : C.α = 2) :
    Imprint n t C.l d P X y ↔
      vacuum d (X y) y = 0 ∧ Loops P y ∧ yG n C t.beta d t.k y (salary n t) := by
  cases C
  cases ha
  rfl

/-- The slightly larger zone of roots needed for joins over different frequencies. -/
structure Loose (C : Hy Calendar) (t : Tune) (d : Hy Core) (P : Hy ℕ)
    (X : Hy (Y → Tensor)) (y : Hy Y) : Prop where
  vac : Ev (vacuum d (X y) y = 0)
  loops : Ev (Loops P y)
  fee : y ≲g[subpow, yG N C t.beta d t.k] salary N t

variable {C : Hy Calendar} {t : Tune} {d : Hy Core} {P P' : Hy ℕ}
    {X : Hy (Y → Tensor)} {y : Hy Y}

theorem loose_across (ha : Ev (C.α = 2)) (ht : t.Good) (hl : Ev (N ≤ m)) (h : N ≐ₛ m)
    (hy : Ev (Imprint m t C.l d P X y)) : Loose C t d P X y := by
  have hm := (Freq.huge.pos.and hl).mono fun s => s.1.trans_le s.2
  have hs := power Freq.huge.pos hm h
  have hf : Ev (yG m C t.beta d t.k y (salary m t)) :=
    (ha.and hy).mono fun s => ((printed s.1).mp s.2).2.2
  exact ⟨hy.mono fun s => s.1, hy.mono fun s => s.2.1,
    (pass Freq.huge.pos hm h hl ht.beta_pos.le (.of_ball hf)).trans ((hs _).mul (hs _))⟩

theorem loose (ha : Ev (C.α = 2)) (hy : Ev (Imprint N t C.l d P X y)) :
    Loose C t d P X y :=
  ⟨hy.mono fun s => s.1, hy.mono fun s => s.2.1,
   .of_ball ((ha.and hy).mono fun s => ((printed s.1).mp s.2).2.2)⟩

theorem Loose.dvd (hy : Loose C t d P X y) (he : Ev (P ∣ P')) : Loose C t d P' X y :=
  ⟨hy.vac, (hy.loops.and he).mono fun s => s.1.of_dvd s.2, hy.fee⟩

theorem salary_pos : Ev (0 < salary N t) :=
  (Freq.huge.pos.and (radius_pos t.δ)).mono fun s => mul_pos s.2 (Real.rpow_pos_of_pos s.1 _)

theorem Loose.ball (hy : Loose C t d P X y) (ht : t.Good) :
    Ev (yG N C t.beta d t.k y (radius N t.δ)) := by
  have hs : salary N t ≺ₛ radius N t.δ := by
    dgrow [ht.powers] unfolding [salary]
  have hb := yG_evValid.little_iff.mp
    ((hy.fee.trans_rel hs.little).little_mono (Budget.base_le _)) 1 zero_lt_one
  filter_upwards [hb, radius_pos t.δ] with _ h hp
  simpa only [abs_of_pos hp, one_mul] using h

theorem Loose.budget (hy : Loose C t d P X y) (ht : t.Good) :
    BudgetY C t d t.k y :=
  .of_ev (hy.ball ht)

end Press

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
