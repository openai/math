module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorSweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Patchwork estimates

The two milestones in assembling interior/exterior solutions:

* `Patch`: have the filled interior through a collar.
* `Quilt`: also have the exterior solution, hence obtain metrics by
  gluing (`glue`).

We prove basic comparison with base metrics, temporality, hence the
equations and agreement throughout the wedge (`Seam`, `Audit`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Surgery
open scoped Source.Config

open Set Filter
open scoped Topology

open Cyl ER Focus Aug Wedge

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {a p : ℋ (Play c)} {x : ℋ (X 4)}
variable {η : ℝ} {r : Rim} {f e : ℋ TenF}
local notation "gm" => (r.metric j.root.toCoreModel)
local notation "allg" => (r.glue f e)
local notation "gi" => (allg Side.inner)
local notation "go" => (allg Side.outer)
local notation "g0" => (j.root.g)
local notation "gi0" => (g0 Side.inner)
local notation "go0" => (g0 Side.outer)

/-- The guaranteed gain in the cavity (core outside wedge). -/
@[expose] def reserve (j : Job c) : ℝ := if j.order = 1 then 0.5 else 2.25

/-- Add to Provision a filled collar. -/
structure Patch (j : Job c) (v : j.Venue) (K : Scale)
    (a p : ℋ (Play c)) (η : ℝ) (r : Rim) (f : ℋ TenF) : Prop extends
    Provision j v K a p, Collar j.root j.D K (reserve j) η p r f

/-- Add to Patch a matching exterior. -/
structure Quilt (j : Job c) (v : j.Venue) (K : Scale)
    (a p : ℋ (Play c)) (η : ℝ) (r : Rim) (f e : ℋ TenF) : Prop extends
    Patch j v K a p η r f, Addon j.root r K (r.trace f) e

namespace Patch

variable (h : Patch j v K a p η r f)
include h

omit [c.Ready] in
lemma atlas : r.Atlas j.root := ⟨h.good, h.deck.good⟩

lemma cavity (hx : Ev (x ∈ r.core \ p.domain)) :
    Slow K (-reserve j) (mid c - 1) (f-gi0) x := by
  apply Slow.sub_of
  · evt [h.filled, hx] with hf hx
    exact (hf.reg _ hx.1).lower (by norm_cast; omega)
  · evt [hx]; exact (h.deck.good.mid .inner _ hx.1.1).lower (by norm_cast; omega)
  · exact fun w hw => h.gain w (by budget c [hw]) _ hx

omit [c.Ready] in
lemma fits (hx : Ev (x ∈ r.core)) (hd : Ev (x ∈ p.domain)) :
    Ev (JEq x (mid c) f p.g) := by
  evt [h.audit, h.filled, hx, hd] with ha hf hx hd
  exact ha.jets hd (hf.reg _ hx) (hf.agree _ hx)

/-- Order zero control throughout core. -/
lemma core (hx : Ev (x ∈ r.core)) : Slow K (-1/4) 0 (f-gi0) x := by
  by_cases hd : Ev (x ∈ p.domain)
  · apply Slow.sub_of
    · evt [h.filled, hx] with hf hx; exact (hf.reg _ hx).lower (by simp)
    · evt [hx]; exact (h.deck.good.mid .inner _ hx.1).lower (by simp)
    · rintro (_ | _)
      · intro _
        apply (h.g hd).congr
        evt [h.fits hx hd] with he
        exact congrArg₂ (· - ·) he.value.symm rfl
      · simp
  · exact ((h.cavity (hx.and (Ev.not_iff.mpr hd))).lower (Nat.zero_le _)).mono
      (by unfold reserve; split <;> norm_num)

lemma trace_low (hx : Ev (x ∈ r.collar)) :
    K.Bd (-1/4) (r.trace f x - gm x) := by
  have hz := h.core (x := r.back x) (by evt [hx]; exact h.good.collar_core hx)
  have hy : Ev (x ∈ r.backSet) := by evt [hx]; exact h.good.collar_backSet hx
  apply (Slow.of_sym (sym_sub_pull (h.atlas.back_drift hy) hz.sym)).val.congr
  evt [hy]; rw [h.atlas.g_new hy]; rfl

end Patch

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.PeriodCompact.temporal {L : ℝ} {D : Set (X 4)} (s : PeriodCompact L D)
    {g : TenF} (hp : Periodic g L)
    (hc : ∀ y ∈ D, ContinuousAt g y) (ht : ∀ y ∈ D, Temporal (tensor g y))
    {b : ℝ} (hb : b < 0)
    (hd : ∀ z : ℋ (X 4), Ev (z ∈ D) → K.Bd b (f z - g z)) :
    Ev (∀ x ∈ D, Temporal (tensor f x)) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro z hz
  obtain ⟨y, hy, hc⟩ := s.cv hp hc hz
  exact (hc.perturb_bd (hd z hz) hb).ev (temporal_eventually (ht y hy))

/-- Exact solution on the collar in enlarged exterior coordinates. -/
lemma Patch.trace (h : Patch j v K a p η r f) :
    Ev (CollarTrace j.root r (r.trace f)) := by
  have temp := h.atlas.collar_periodCompact.temporal h.atlas.g_per
    (fun _ hy => (h.atlas.g_reg _ (h.good.collar_backSet hy).1).continuousAt)
    (fun _ hy => h.atlas.g_temporal (h.good.collar_backSet hy).1)
    (by norm_num) (fun _ => h.trace_low)
  evt [h.filled, h.avoid h.atlas, temp] with hf ha ht
  exact hf.trace h.atlas ha ht

lemma Patch.prepare (h : Patch j v K a p η r f) (hr : r.Rigged j.root) :
    Prepared j K (reserve j) η p r f :=
  ⟨h.toCollar, hr, h.trace, fun _ => h.away h.atlas⟩

namespace Quilt

variable (h : Quilt j v K a p η r f e)
include h

omit [c.Ready] in
lemma seam : Ev (Seam j.root j.D η p r f e) := by
  evt [h.filled, h.annex] with hf he
  exact ⟨h.atlas, hf, he⟩

lemma allReg (n : ℕ∞) (hn : n ≤ (5*c.M : ℕ)) :
    Ev (∀ i, COn n (allg i) (tube 1)) := by
  evt [h.seam] with s; exact s.low n hn

lemma add_small (hx : Ev (x ∈ tube r.R)) : Slow K (-0.1) 1 (e-gm) x := by
  apply Slow.sub_of
  · evt [h.annex, hx] with he hx; exact (he.reg _ hx).lower (by budget c [])
  · evt [hx]; exact (h.atlas.g_reg _ (le_trans hx h.good.buffer.le)).lower (by budget c [])
  · exact fun w hw => h.small w hw _ hx

/-- Matching base metrics also across the cut. -/
lemma base_outer {z : X 4} (hz : z ∈ tube 1) : JEq z (mid c) go0 gm :=
  match_jets (tube_thick zero_lt_one hz) (h.deck.good.mid _ _ hz)
    (h.atlas.g_reg _ (h.atlas.tube_sub hz)) (.of_forall fun _ hy => (h.atlas.g_old hy).symm)

lemma base_fore {z : X 4} (hz : z ∈ r.fore) : JEq z (mid c) gi0 (pullTen r.out gm) := by
  have a := h.atlas
  have hn := a.fore_near hz
  refine match_jets (tube_thick zero_lt_one hz.1) (h.deck.good.mid _ _ hz.1)
    (cAt_pullTen ((a.reg_out _ hn).lower le_top) (a.g_reg _ (a.maps_out hn).1)) ?_
  filter_upwards [(a.reg _ hz.1).continuousAt.eventually
    (gt_mem_nhds (hz.2.trans_lt a.buffer))] with y hy hu
  exact a.g_inner ⟨hu, hy.le⟩

/-! Thus the glued metrics inherit the symbol bounds for differences,
also on pulling to the original cylinders. We will use this also at
second order with possibly large envelope (Carve). -/

section
variable {G : Gauge} {u : ℋ ℝ} {n : ℕ∞}

lemma sym_outer (hn : n ≤ (5*c.M : ℕ)) (hx : Ev (x ∈ tube 1))
    (hs : Ev (x ∈ tube r.R) → G.Sym n (e-gm) x 1 u) : G.Sym n (go-go0) x 1 u := by
  refine sym_of_jeq (hs (hx.mono fun hx => le_trans hx h.good.one.le)) ?_
  evt [h.allReg n hn, h.seam, hx] with reg s hx
  exact ((JEq.of_eq (reg .outer _ hx) (s.outer hx)).sub ((h.base_outer hx).lower
    (hn.trans (by budget c [])))).symm

lemma sym_fore (hn : n ≤ (5*c.M : ℕ)) (hx : Ev (x ∈ r.fore))
    (hs : Ev (r.out x ∈ tube r.R) → G.Sym n (e-gm) (r.out x) 1 u) :
    G.Sym n (gi-gi0) x 1 u := by
  refine sym_of_jeq (sym_sub_pull (h.atlas.out_drift (hx.mono fun hx => h.good.fore_near hx))
    (hs (hx.mono fun hx => (h.good.out_skirt hx).2))) ?_
  evt [h.allReg n hn, h.seam, hx] with reg s hx
  exact ((JEq.of_eq (reg .inner _ hx.1) (s.fore hx)).sub ((h.base_fore hx).lower
    (hn.trans (by budget c [])))).symm

end

lemma outer (hx : Ev (x ∈ tube 1)) : Slow K (-0.1) 1 (go-go0) x :=
  .of_sym (h.sym_outer (by budget c []) hx fun hy => (h.add_small hy).sym)

lemma fore (hx : Ev (x ∈ r.fore)) : Slow K (-0.1) 1 (gi-gi0) x :=
  .of_sym (h.sym_fore (by budget c []) hx fun hy => (h.add_small hy).sym)

omit h [c.Ready] in
lemma split (hx : Ev (x ∈ tube 1)) : Ev (x ∈ r.enclosed) ∨ Ev (x ∈ r.fore) := by
  apply Ev.or_iff.mp; evt [hx]; exact Seam.split hx

/-- Order zero smallness everywhere. -/
lemma value (i : Side) (hx : Ev (x ∈ tube 1)) : K.Bd (-0.1) (allg i x - g0 i x) := by
  cases i with
  | outer => exact (h.outer hx).val
  | inner =>
    rcases split (r := r) hx with hen | hf
    · apply ((h.core (hen.mono fun h' => h.good.enclosed_core h')).val.mono
        (show (-1:ℝ)/4 ≤ -0.1 by norm_num)).congr
      evt [hen, h.seam] with hen s
      exact congrArg₂ (· - ·) (s.enclosed hen).eq_of_nhds.symm rfl
    · exact (h.fore hf).val

lemma temporal : Ev (∀ i x, x ∈ tube 1 → Temporal (tensor (allg i) x)) := by
  have hi (i) := (PeriodCompact.tube h.atlas.pos 1).temporal
    (h.deck.good.bg.geometry.periodic i)
    (fun _ hy => (h.deck.good.mid i _ hy).continuousAt)
    (fun _ hy => (h.deck.good.bg.geometry.geo.good.good i _ hy).eventually_temporal.self_of_nhds)
    (by norm_num) (fun _ => h.value i)
  evt [hi .inner, hi .outer] with ti to'
  rintro (_ | _)
  · exact ti
  · exact to'

lemma add_temporal : Ev (∀ x ∈ tube r.R, Temporal (tensor e x)) :=
  (PeriodCompact.tube h.atlas.pos _).temporal h.atlas.g_per
    (fun _ hx => (h.atlas.g_reg _ (le_trans hx h.good.buffer.le)).continuousAt)
    (fun _ hx => h.atlas.g_temporal (le_trans hx h.good.buffer.le))
    (by norm_num) (fun _ hx => (h.add_small hx).val)

lemma wave : Ev (∀ i x, x ∈ tube 1 → (j.root.law i).F (allg i) x = 0) := by
  evt [h.seam, h.temporal, h.add_temporal] with s ht he
  rintro (_ | _) _ hx
  · exact s.innerWave (ht .inner) he hx
  · exact s.outerWave hx

lemma accord : Ev (EqOn gi p.g p.domain) := by
  evt [h.seam, h.audit, h.temporal, h.add_temporal, h.clock h.atlas, h.past h.atlas]
    with s a ht he hc hp
  exact s.accord a (ht .inner) he hc hp

lemma jeq_domain {k : ℕ∞} (hk : k ≤ (5*c.M : ℕ)) :
    Ev (∀ x ∈ p.domain, JEq x k gi p.g) := by
  evt [h.audit, h.allReg k hk, h.accord] with a hr he
  intro x hx
  exact match_jets (a.thick hx) (hr _ _ (a.domain_subset a.valid hx))
    ((a.reg _ hx).lower (hk.trans (by budget c []))) (.of_forall fun _ hy => he hy)

lemma cavity (hx : Ev (x ∈ r.enclosed \ p.domain)) :
    Slow K (-reserve j) (mid c - 1) (gi-gi0) x := by
  have h' : Ev (x ∈ r.core \ p.domain) := by
    evt [hx]; exact ⟨h.good.enclosed_core hx.1, hx.2⟩
  apply (h.toPatch.cavity h').congr
  evt [h.seam, hx] with s hx
  exact (s.enclosed hx.1).symm.sub Filter.EventuallyEq.rfl

/-- First order smallness outside wedge. -/
lemma off (hx : Ev (x ∈ tube 1 \ p.domain)) :
    Slow K (-0.1) 1 (gi-gi0) x := by
  rcases split (r := r) (x := x) (hx.mono fun hx => hx.1) with hen | hf
  · have h' : Ev (x ∈ r.enclosed \ p.domain) := hen.and (hx.mono fun hx => hx.2)
    exact ((h.cavity h').lower (by budget c [])).mono (by unfold reserve; split_ifs <;> norm_num)
  · exact h.fore hf

lemma add_poly (hx : Ev (x ∈ tube r.R)) :
    ∃ b, Slow K b 100 e x := by
  apply Slow.of_poly
  · evt [h.annex, hx] with he hx; exact (he.reg _ hx).lower (by budget c [])
  · exact fun w hw => h.poly w hw _ hx

end Quilt
end Surgery

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
