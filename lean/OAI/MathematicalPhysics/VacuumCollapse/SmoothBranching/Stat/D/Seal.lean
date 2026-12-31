module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Catalog
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Prox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts

/-!
# Making the vacuum solve intrinsic

At a fixed parameter. See V.D12. We use `Prox`: to test intrinsic
solvability, vary the request on the gauged system. Picard solvability
and the gap estimate give nearby solutions; this Lipschitz-scale result
survives returning to physical variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

noncomputable section

section
namespace Page
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl
open scoped Render.ModuleShortcut

variable [Freq]
    {C : Hy Calendar} {t : Tune} {p : Hy Proposal} {pipe : Hy Pipe}
    {D : Hy Page} {z : Hy Y} {i : ℕ} {a : Hy Pair} {q : Hy Force}

local notation "N" => Freq.N
local notation "g" => D.d.g
local notation "b" => D.d.block
local notation "h(" y ")" => pert (D.X y) y
local notation "cap(" y ")" => newCap D.d (D.X y) y

namespace Solved

variable (ha : Solved C t p pipe D (.flat z) i q a)
include ha

private theorem base_mem (k : ℕ) :
    Ev ((cdGauge k).mem g ∧ (cdGauge k).mem b ∧ (cdGauge k).mem a.1.a) := by
  have v := ha.cal.val ha.mem
  refine (ha.cal.g_lower v k).mem.and ((ha.cal.block_lower v k).mem.and ?_)
  filter_upwards [ha.cal.budget k, (gbound_yG.mp ha.inside.y).2.2.2.2.1.mem]
    with _ hk hm using (cdGauge_drop hk).mem hm

private theorem h_cost : h(a.1) ≲g[subpow, scC N 100] N⁻¹ := by
  have u := peak_of_y ha.inside.y.soft
  exact scC_evValid.add
    ((u.map (.of_forall fun _ => scC_mono (Nat.le_add_right ..))).trans (by dgrow [ha.tune.powers]))
    (ha.wave.nice.scC (Freq.huge.one_lt.mono fun h => h.le) _)

private theorem h_val : h(a.1) ≲g[subpow, cdGauge 0] N⁻¹ := by
  simpa only [pow_zero, one_mul] using scC_at Freq.huge.pos ha.h_cost
    (j := 0) (.of_forall (Nat.zero_le _))

private theorem sliced [Later] : Ev (Cyl.Good (D.metric a.1)) := by
  simp only [Cyl.Good, ev_forall, ev_imp]
  intro x hx
  refine (Halo.perturb_norm ((ha.cal.bg ha.mem).metric hx) ?_).mem Wave.open_metric
  simp only [metric, Pi.add_apply, add_sub_cancel_left]
  intro he
  exact (show N⁻¹ ≺ₛ 1 by dgrow [freq_hints])
    ((he.mono sharp_le).trans (Vague.Duo.val_bound ha.h_val x))

private theorem cap_in [Gravity.StressAPI] : Ev (Render.Cap C.α cap(a.1)) := by
  filter_upwards [ha.cal.cap ha.mem, (gbound_yG.mp ha.inside.y).2.2.1] with _ hs hc x hx
  simp only [newCap, impost, Pi.add_apply, hs x hx, hc x hx, add_zero, zero_add]
  by_cases hx' : x = 0
  · subst x; simp
  rw [puncture_eq _ hx']
  rw [hs x hx, (Gravity.StressAPI.stressJ_linear _).map_zero, Matrix.zero_mulVec]

omit [Freq] ha in
private theorem unshift {d : Core} {k σ : Tensor}
    (hd : Cyl.Good d.g) (hk : Cyl.Good k) (h : shiftDiv d k σ = 0) :
    divert k σ = 0 := by
  funext x
  change _ = 0
  by_cases hx : x = 0
  · subst x; simp
  have hu {m : Tensor} (hm : Cyl.Good m) : IsUnit (EAlg.mat (m x)).det := by
    by_contra h0
    have hn := (hm _ hx).inv_neg
    change (EAlg.mat (m x))⁻¹ 0 0 < 0 at hn
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h0] at hn
    simp at hn
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (hu hk))
  apply Matrix.mulVec_injective_of_isUnit (A := (EAlg.mat (d.g x))⁻¹)
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    rw [Ring.inverse_eq_inv']
    exact (hu hd).inv
  rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact congrFun h x

private theorem gauged [Later] [Gravity.StressAPI] (hq : Ev (q.2 = 0)) :
    Ev (Gauged C.α g b h(a.1) cap(a.1) a.1.a q.1) := by
  filter_upwards [ha.sliced, ha.cap_in, ha.equation, hq, ha.cal.base ha.mem]
    with _ hk hs he hq hm
  change vacuum .. = q at he
  rw [vacuum] at he
  exact ⟨hk, hs, congrArg Prod.fst he,
    unshift hm.good hk ((congrArg Prod.snd he).trans hq)⟩

private def margin (K : Calendar) (e : ℝ) :=
  0 < e ∧ ∀ d ∈ K.K, ∀ z δ m, cdGauge 0 z δ → cdGauge 1 z m →
    δ ≤ e → δ*m ≤ e → Triker (d.g + z) d.block

private theorem triker [Later] [Cap.DZAPI] (hc : Calendar.Classic C) : Ev (Triker (D.metric a.1) b) := by
  have ex : Ev (∃ e, margin C e) := by
    filter_upwards [hc.setup, hc.stationed] with _ hs ht
    exact compact_triker hs fun d hd => (ht d hd) ▸ canonical_adapted _
  obtain ⟨e,se,he⟩ := (ha.cal.old'.map margin).ev_exists.mp ex
  have hp := he.mono And.left
  have hr : 1 ≲ₛ e := by dgrow [hp,(se.map Inv.inv).level_bound.mono sharp_le]
  obtain ⟨δ,hδ,hδ'⟩ := ha.h_val
  obtain ⟨m,hm,hm'⟩ := scC_at Freq.huge.pos ha.h_cost (j := 1)
    (.of_forall (show 1 ≤ (100 : ℕ) from by decide))
  have hd : δ ≺ₛ e := by dgrow [freq_hints,hδ',hr]
  have hmul : δ*m ≺ₛ e := by dgrow [freq_hints,hδ',hm',hr]
  filter_upwards [he, ha.mem, hδ, hm, hd.strict.lt, hmul.strict.lt] with _ h u a r i j
  rw [abs_of_pos h.1] at i j
  exact h.2 _ u _ _ _ a r ((le_abs_self _).trans i.le) ((le_abs_self _).trans j.le)

end Solved

namespace Solved

variable [Later] [ModelAPI] [CrudeAPI] [CageAPI] [Gravity.StressAPI]
    [SpaceHAPI] [Gravity.API] [Cap.DZAPI] [CapSupAPI]

local notation "S" => demand N t

theorem finished {P : Hy ℕ} (hc : Calendar.Classic C)
    (ha : Solved C t p pipe D (.flat z) i 0 a)
    (hi : auxLevel ≤ i) (hd : Ev (C.p ∣ P))
    (hz : Ev (Loops P z)) (hc0 : Ev (z.c = (0 : Tensor)))
    (hl : ReadyLoops C t D.d P D.X D.V) : Finished C D P i a.1 := by
  have hym := ha.inside.y
  have hy := hym.bot ha.level
  have he := ha.inherit_loops hc hz (bottom_lt_aux.trans_le hi)
    hd hl (.of_forall .zero)
  have he' : Ev (Loops P a.1) := he.mono fun h => h.fst
  have hm : Ev (Loops P (D.metric a.1)) :=
    ((ha.loops_d hd).and ((hl _ hy he').and he')).mono fun h =>
      h.1.fst.fst.add (pert_loops h.2.1.1 h.2.2)
  have hg := ha.gauged (.of_forall rfl)
  have post : Ev (grav (D.metric a.1) = cap(a.1) ∧ Vac C.α (D.metric a.1) ∧
      ∀ q, 0 < q → P ∣ q → Intrinsic C.α q (D.metric a.1)) := by
    have hx := ha.prox (P := fun r y => Gauged C.α g b h(y) cap(y) y.a r) hi
      (fun _ _ h => h.gauged (.of_forall rfl))
    filter_upwards [hg, ha.triker hc, hm, hx, ha.base_mem 6,
      (scC_at Freq.huge.pos ha.h_cost (j := 6)
        (.of_forall (show (6:ℕ) ≤ 100 by decide))).mem]
      with _ hg ht he hx hd hm
    have hv := close_vacuum hd.1 hd.2.1 hm hd.2.2 hg ht
    refine ⟨hv.2.1, hv.2.2, fun q hq hp =>
      close_intrinsic hd.1 hd.2.1 hm hd.2.2 hg ht hq (he.of_dvd hp) ?_⟩
    intro r hr
    obtain ⟨_,he,_,hH,h⟩ := hx r ((cdGauge_drop (by rw [auxLevel]; omega)).mem hr)
    refine ⟨_,he,_,hH, fun t ht ht' => ?_⟩
    obtain ⟨_,hg',hh,hc⟩ := h t ht ht'
    exact ⟨_,_,_,hg',hh,CdBall.lower hc (by rw [densityLevel_eq]; omega)⟩
  refine ⟨ha.sliced, ?_, post.mono fun h => h.2.1, post.mono fun h => h.2.2,
    post.mono And.left, ?_, ?_⟩
  · exact hm.mono fun h => h.echo
  · have hSR : S ≲ₛ radius N t.δ :=
      (slack ha.tune).2.2.1.bound.trans (slack ha.tune).2.2.2.bound
    have hf := (ha.inside.weaken ha.tune.bot_run.pos ha.level.1).f
    refine (CapSupAPI.bound ha.cal ha.tune ha.mem hy ha.wave.nice (hg.mono fun h => h.div)
      ha.prop.old ha.prop.shape ((ha.pipe_err hc0).trans hSR) ((GBound.of_ball hf).trans hSR)).congr ?_
    exact post.mono fun h => by rw [h.1]
  · intro k hk
    filter_upwards [ha.base_mem k, (nice_cost ha.wave.nice k).mem,
      (Vague.u (show k+4 ≤ i by omega) (hym.soft.mono subpow_le_poly)).mem]
      with _ hm hx hu
    exact (cdGauge_valid _).add_mem hm.1 ((cdGauge_valid _).add_mem hu hx)

end Solved

end Page
end

section

open Render Page

public theorem mkSeal [SpaceHAPI] [Gravity.API] [Gravity.StressAPI] [Cap.DZAPI]
    [ModelAPI] [CrudeAPI] [CageAPI] [CapSupAPI] :
    SealAPI :=
  ⟨Solved.finished⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.mkSeal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
