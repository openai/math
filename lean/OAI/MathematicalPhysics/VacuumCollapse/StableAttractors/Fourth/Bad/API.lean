module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Spec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Depth.Deep -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Macro -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Cove -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Release -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.MildAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Lift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Safety -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Reduction to clear sources

Assembly (`reduces`, EBad.1). Core state and transition system in
`Register`; erasure stages in `Deep`, `Mild` and `Macro`; final harvest here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

open scoped Accelerate FastAdditive

set_option autoImplicit false

noncomputable section

open scoped Price Sat.Tactic Tactic.Generic

open I

-- begin internal

open Ep (K levN levEv)
open Set

section

variable {j : Job} {s : Session j} {x b : ℝ} {f v : ℋ j.Pair}

variable [Epoch]

/-- Active points in wedge 40. -/
def active [Cur] (v : j.Pair) : Set (X 4) := {p ∈ Ep.wedge 40 | v p ≠ 0}

/-- Final cutoff of the remaining forcing. -/
def trim [Cur] (v : j.Pair) (r : ℝ) : j.Pair :=
  fun p => fog (active v) r p • v p

def Good (v : ℋ j.Pair) (r : ℋ ℝ) : Prop :=
  ∀ p : ℋ (X 4), Ev (p ∈ tsupport (trim v r)) → Ev (p ∈ Ep.wedge 43) ∧ Ep.Clear p

lemma clearance (geo : Ep.Wedges) (h : Blank haze v) :
    ∃ r : ℋ ℝ, Room r ∧ Good v r := by
  refine Room.spill (Good v) (by sati) ?_
  intro r pos tiny p hp
  -- p is near an active q.
  obtain ⟨q, hq⟩ := Ev.exists_iff.mp (show Ev (∃ q ∈ active v, dist p q < 2*r) by
    evt [pos, hp]
    exact near_of_mem_tsupport_fog pos (tsupport_smul_subset_left (fog (active v) r) v hp))
  obtain ⟨hq, d⟩ := Ev.and_iff.mp hq
  obtain ⟨w, nz⟩ := Ev.and_iff.mp hq
  have near : Tiny (q-p) := by
    apply (tiny.mul (K.const_bd (2 : ℝ))).mono
    evt [d]
    rw [← dist_eq_norm_sub, dist_comm]
    price! only [d]
  -- q clear by `Blank`, hence p clear too and in the larger wedge.
  have clear : Ep.Clear q := by
    by_contra no
    refine Ev.not_iff.mp nz (h q ⟨?_, no⟩)
    evt [w, wedge_sub geo (levN 40) (levN 43) (by norm_num)] with w sub
    exact sub w
  have off := (geo.axis_clear_iff q).mp clear.axis
  exact ⟨(tiny_move geo (levN 40) (levN 43) (by norm_num) w off near).2,
    clear.move (tiny_iff_dist.mp near)⟩

/-- From the last register state, cut off so the remaining forcing is smooth
and globally supported clear of the rulings. -/
lemma harvest (geo : Ep.Wedges) (wt : Ep.Weight s.γ)
    (saved : s.Holds 43 x b 0.3 f v) (blank : Blank haze v) :
    ∃ u g z : ℋ j.Pair, Reduction j s.γ s.C x b s.o s.a s.G f u g z := by
  have hv := saved.load
  obtain ⟨r, hr, clear⟩ := clearance geo blank
  let S : ℋ (Set (X 4)) := active v
  let z : ℋ j.Pair := trim v r
  have inside : Ev (tsupport z ⊆ Ep.wedge 43) := Ev.forall_imp.mpr fun p hp => (clear p hp).1
  have gate : Ev (tsupport z ⊆ s.gate 0.3) := by
    evt [hv.supp] with supp
    exact (tsupport_smul_subset_right (fog S r) v).trans supp
  have B : (wed 43 s.γ).bare.Band j.order x 0 (fog S r) := by
    have h := fog_band (K := K) (a := 0) hr.1 (by rw [neg_zero]; exact hr.2) S
    exact (h.restrict View.bare_sub_all).of_slow
  have band : (Ep.globalV s.γ).Band j.order x b z := by
    refine .of_support (((hv.band.smul_left B).grow (zero_add _).le).restrict ?_)
    exact fun p hp => ⟨(clear p hp.2).1, .refl⟩
  obtain ⟨u, g, done⟩ := saved.weaken (wedge_sub geo (levN 40) (levN 43) (by norm_num))
    le_rfl le_rfl le_rfl
  -- Equal values on wedge 40 suffice for equality in view.
  have null : (wed 40 s.γ).Null (z - v) := by
    apply (geo.wed_reg (levEv 40) wt.bd).null_of_eq
      ((band.restrict wed_global).sub done.load.band).cap
    intro p hp
    change Ev (p ∈ Ep.wedge 40) at hp
    evt [hp, hr.1] with hp pos
    apply sub_eq_zero.mpr
    change fog S r p • v p = v p
    by_cases h : v p = 0
    · rw [h, smul_zero]
    · rw [fog_of_mem pos (show p ∈ S from ⟨hp, h⟩), one_smul]
  refine ⟨u, g, z, {
    reply := done.reply
    source := ⟨band, ?_, s.gate_time gate⟩
    clear := fun p hp => (clear p hp).2
    goal := ?_
    equation := (done.equation.add null).congr ?_
  }⟩
  · evt [inside, hr.1, hv.smooth] with inside pos sm
    exact contDiff_of_tsupport fun p hp => (fog_cAt pos S p).smul (sm p (inside hp))
  · evt [gate, inside]
    exact fun _ hp => (gate hp).2 (inside hp)
  · evt []
    change (s.op.act u + g + v - f) + (z - v) = s.op.act u + g + z - f
    abel

variable [Ladder]

/-- Use deep and mild to prepare for macro. In the special branch we can skip
both: we already have clearance from the axis. -/
lemma throughMiddle (geo : Ep.Wedges) (valid : s.Valid)
    (first : First s) (mid : Middle s) (hx : Ep.eps0 ≤ x)
    (hf : Source j s.γ x b 0.2 s.o s.a f)
    (h : Case j s.C s.G f) :
    ∃ v : ℋ j.Pair, s.Holds 47 (x + Ep.p) (b + 2 * fee x + fee x) 0.27 f v ∧
      Blank (axis 43) v ∧ Admits (tsupport v) s.G := by
  rcases h with plain | ⟨_, start, adm⟩
  · obtain ⟨v, hv, blank⟩ := first plain _ _ hx f hf
    have step := mid plain _ _ hx v hv.load blank
    have sub := wedge_sub geo (levN 47) (levN 50) (by norm_num)
    obtain ⟨v', done, blank'⟩ := hv.update valid sub sub (by norm_num)
      hx (by price only) le_rfl step
    have goal : Ev (∀ p, p ∈ s.G) := by evt [plain]; rw [plain.2]; exact fun _ => trivial
    refine ⟨v', done, ?_, ⟨?_, ?_⟩⟩
    · intro p hp
      refine blank' p ⟨?_, hp.2⟩
      evt [hp.1, wedge_sub geo (levN 43) (levN 47) (by norm_num)] with pm sub
      exact sub pm
    · exact goal.mono fun h _ _ => h _
    · exact fun _ q _ _ _ _ _ _ _ _ => goal.mono fun h => h q
  · refine ⟨f, (s.start hf adm.input).weaken wedge_refl (by price only)
      (by price only [hx]) (by norm_num), ?_, adm⟩
    rintro p ⟨pm, no⟩
    by_contra nz
    obtain ⟨δ, room, ball⟩ := start p (by
      evt [Ev.not_iff.mpr nz, pm] with nz pm
      exact ⟨subset_tsupport _ nz, pm⟩)
    exact no ((geo.axis_clear_iff p).mpr (geo.off_of_ball (levEv 46) room.1 room.2 ball))

lemma enough {cost : ℝ} (toll : j.Toll x cost) :
    b + 2 * fee x + fee x + fee (x + Ep.p) ≤ b + cost := by
  rcases toll with ⟨hi, lo⟩ | ⟨_, hi, lo⟩ <;>
    price only [mul_le_mul_of_nonneg_left hi (Epoch.big_pos 1_850_000).le, lo]

end

lemma assembly [Epoch] [Ladder] [Gale.Air] [Cove.Ready]
    {A : ℝ} (D : DeepInputs Ep.chart A) (j : Job) (γ : ℋ ℝ) (rate : j.Rate γ A) :
    Reduces j γ := by
  have geo := Gale.Air.geo
  intro C x b cost hx toll o a G f hf hcase
  -- Saturation supplies an internal family from a solution for each i.
  obtain ⟨out, h⟩ := Sat.selector
    (R := fun (i : ℋ ℤ) (z : ℋ (j.Pair × j.Pair × j.Pair)) =>
      Reduction j γ C (x + Ep.χ/10) (b + cost) (o i) (a i) (G i)
        (f i) z.1 z.2.1 z.2.2) (by sati)
  refine ⟨fun i => (out i).1, fun i => (out i).2.1, fun i => (out i).2.2, fun i => h i ?_⟩

  -- Deep and mild (unless special); macro; harvest.
  let s : Session j := ⟨γ, o i, a i, C, G i⟩
  have valid : s.Valid := Session.valid_of_case D rate.toWeight (hcase i)
  obtain ⟨v, hv, blank, adm⟩ := throughMiddle geo valid
    (Depth.first geo Cove.Ready.rate D rate valid) (Cove.middle_pass j s valid)
    hx (hf i) (hcase i)
  have hx' : Ep.eps0 ≤ x + Ep.p := by price only [hx]
  obtain ⟨v', done, blank'⟩ := hv.update valid
    (wedge_sub geo (levN 43) (levN 47) (by norm_num))
    (wedge_sub geo (levN 43) (levN 50) (by norm_num))
    (by norm_num) hx' (by price only) le_rfl
    (Gale.macro_pass s valid _ _ hx' v hv.load blank adm)
  obtain ⟨u, g, z, red⟩ := harvest (x := x + Ep.χ/10) geo valid.weight
    (done.weaken wedge_refl (by price only) (enough toll) le_rfl) blank'
  exact ⟨(u, g, z), red⟩

-- end internal

/-- Reduction to clear sources in all local jobs at allowed growth. -/
public theorem reduces :
    Usually (∃ A : ℝ, ∀ (j : Job) (γ : ℋ ℝ), j.Rate γ A → Reduces j γ) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    obtain ⟨A, D⟩ := demand% Ep.Fill.deep
    have geo := demand% Ep.wedges
    have cost := demand% ((Early.big (by decide : 47_800_000 < 48_000_000)).map
      (fun a => a ^ Rough.budget)).lt_big
    have small := demand% (Early.const 10000 (Rough.budget : ℝ)).lt_big
    have h := ((demand% Ep.Fill.climate).temper .interior).actual
    have : Cove.Ready :=
      ⟨geo, demand% Ep.rates_κ, demand% Opt.Mild.both Rough.probes,
        h, demand% Ep.Fill.climate_vac, cost.le, small.le⟩
    have rel := demand% release
    have : Gale.Air :=
      ⟨geo, demand% Kit.spacing, (demand% Ep.flatStation_roomy).tube.time, by
        evt [h.smooth, h.temporal] with s t
        exact chron_of s t,
      fun _ _ _ _ _ => rel .interior _ haze _ _ _ _⟩
    exact ⟨A, assembly D⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
