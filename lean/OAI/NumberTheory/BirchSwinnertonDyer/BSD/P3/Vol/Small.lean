module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict

/-!
# Finite entropy and the unit gauge

A reduced sheaf is locally compact for the unit (all-or-nothing)
gauge if and only if its entropy is finite. In this case it meets
both the compactness and discreteness criteria, and together with
the zero map to the zero object gives an integral form.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {X Y : P.RAb}

namespace LCFinite

theorem entropy_ne_top (h : LCFinite X) : X.entropy ≠ ⊤ := h

theorem h_ne_top (hf : LCFinite X) (A B : X.Part) : h A B ≠ ⊤ :=
  ne_top_of_le_ne_top hf.entropy_ne_top (h_le_entropy A B)

theorem of_isZero (h : IsZero X) : LCFinite X := by
  show X.entropy ≠ ⊤
  rw [entropy_eq_zero.mpr h]
  exact ENNReal.zero_ne_top

theorem iso (h : LCFinite X) (e : X ≅ Y) : LCFinite Y :=
  ne_top_of_le_ne_top h.entropy_ne_top (entropy_iso e).ge

theorem of_mono (h : LCFinite Y) (f : X ⟶ Y) [Mono f] : LCFinite X := by
  show X.entropy ≠ ⊤
  rw [entropy, ← h_image_of_mono _ _ f]
  exact h.h_ne_top _ _

theorem of_epi (h : LCFinite X) (f : X ⟶ Y) [Epi f] : LCFinite Y := by
  show Y.entropy ≠ ⊤
  rw [entropy, ← h_preimage_of_epi _ _ f]
  exact h.h_ne_top _ _

end LCFinite

namespace Balls

/-- Unit balls, giving every nonzero section size 1. -/
def unit (X : P.RAb) : Balls X where
  ball r := if r < 1 then ⊥ else ⊤
  ball_nonpos h := _root_.ite_eq_left (h.trans_lt zero_lt_one)
  neg_ball r := by split <;> simp
  add_ball {r s} hr hs := by
    by_cases h : r + s < 1
    · simp [h, show r < 1 by linarith, show s < 1 by linarith]
    simp [h]
  sep := by
    refine bot_unique (iInf₂_le_of_le (1/2) (by norm_num) ?_)
    norm_num
  exhaust := top_unique (le_iSup_of_le 1 (by simp))

theorem unit_ball (X : P.RAb) (r) : (unit X).ball r = if r < 1 then ⊥ else ⊤ := rfl

theorem unit_rightCont : (unit X).RightCont := by
  intro r
  refine le_antisymm ?_ (le_iInf₂ fun _ h => (unit X).ball_mono h.le)
  rw [unit_ball X r]
  split
  · rename_i h
    obtain ⟨s, hs, hs'⟩ := exists_between h
    exact iInf₂_le_of_le _ hs (by rw [unit_ball, _root_.ite_eq_left hs'])
  · exact le_top

theorem unit_complete : (unit X).Complete := by
  intro U x r hr hs hx
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one))
  refine ⟨x n, HasLim.bounds ?_ hr hs hx⟩
  intro t _
  filter_upwards [eventually_ge_atTop n] with m hm
  have he : x n = x m := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have step := hx m
      rw [unit_ball, _root_.ite_eq_left (hn _ hm), Part.bot_apply, sub_eq_zero] at step
      exact ih.trans step.symm
  simp [he]

end Balls

namespace Gauge

def unit (X : P.RAb) : Gauge X := ⟨.unit X, Balls.unit_complete⟩

theorem unit_ball (X : P.RAb) (r) : (unit X).ball r = if r < 1 then ⊥ else ⊤ := rfl

theorem isLC_of_finite (B : Gauge X) (hf : LCFinite X) : B.IsLC := by
  intro _ _ ε hε
  filter_upwards [eventually_ge_atTop (X.entropy.toReal / ε)] with t ht
  exact (h_le_entropy ..).trans
    ((ENNReal.ofReal_toReal hf.entropy_ne_top).symm.trans_le
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀' hε).mp ht)))

theorem unit_isLC : (unit X).IsLC ↔ LCFinite X := by
  refine ⟨fun h => ?_, isLC_of_finite _⟩
  obtain ⟨t, ht, ht'⟩ := ((h (1/2) (by norm_num) 1 zero_lt_one).and
    (eventually_ge_atTop 1)).exists
  rw [unit_ball, _root_.ite_eq_right ht'.not_gt, unit_ball, _root_.ite_eq_left (by norm_num)] at ht
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht

end Gauge

namespace LCFinite

theorem lc (hf : LCFinite X) : LC X :=
  (Gauge.unit_isLC.mpr hf).lc

theorem compact (hf : LCFinite X) : LCCompact X :=
  ⟨.unit X, Gauge.unit_isLC.mpr hf, hf.h_ne_top _ _⟩

theorem discrete (hf : LCFinite X) : LCDiscrete X :=
  ⟨hf.lc, fun _ _ => ne_top_of_le_ne_top (hf.h_ne_top ⊤ _) (cost_le_h _ trivial)⟩

end LCFinite

def Banach.ofIsZero (𝕜 : Type) [RCLike 𝕜] (h : IsZero X) : Banach 𝕜 X where
  toGauge := .unit X
  rightCont := Balls.unit_rightCont
  scalar :=
    { toFun := fun _ => 0
      zero' := rfl
      one' := h.eq_of_src _ _
      add' := fun _ _ => h.eq_of_src _ _
      mul' := fun _ _ => h.eq_of_src _ _ }
  scalar_ball _ _ := by
    intro U x _
    rw [Part.preimage_apply]
    exact Part.zero _

theorem FiniteBan.of_isZero (h : IsZero X) : FiniteBan X :=
  ⟨(LCFinite.of_isZero h).lc, ⟨Banach.ofIsZero ℝ h⟩⟩

theorem LCFinite.isForm_of_isZero (hf : LCFinite X) (h : IsZero Y) (f : X ⟶ Y) :
    IsForm f where
  src := hf.discrete
  tgt := .of_isZero h
  kernel' s hs :=
    have : Mono s.ι := mono_of_isLimit_fork hs
    hf.of_mono s.ι
  cokernel' s hs :=
    have : Epi s.π := epi_of_isColimit_cofork hs
    ((of_isZero h).of_epi s.π).compact

open scoped ZeroObject in
theorem LCFinite.isForm (hf : LCFinite X) : IsForm (0 : X ⟶ 0) :=
  hf.isForm_of_isZero (isZero_zero _) _

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
