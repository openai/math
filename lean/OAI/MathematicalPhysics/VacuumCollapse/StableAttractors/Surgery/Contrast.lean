module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RayDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Constraint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Constraint contrast after surgery

Show stability of the inner C-wave by applying the robustness result
`dies_constraint`. Main ingredient: metric contrast control. Outside
the wedge even first-order closeness holds; within, have the contrast
control of the inserted play by `accord`. We also obtain polynomial
jet bounds and smallness at the boundary.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Robust Focus Aug

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Scale} {x : ℋ (X 4)} {b : ℝ}

lemma jeq_derivative {f g : X 4 → E} {y} (h : JEq y 1 f g) :
    fderiv ℝ f y = fderiv ℝ g y := by
  ext v
  rw [fderiv_eq_sum, fderiv_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show pd i f y = pd i g y from h.jets [i] le_rfl]

lemma Slow.grad_sub {f g : ℋ (X 4 → E)} (h : Slow K b 1 (f-g) x)
    (hf : Ev (CAt 1 f x)) (hg : Ev (CAt 1 g x)) :
    K.Bd b (grad4 f x - grad4 g x) :=
  Scale.Bd.pi fun i => h.sub_bd hf hg [i] le_rfl

public lemma sym_tensor {G : Gauge} {k : ℕ∞} {f g : ℋ TenF} {s : ℋ ℝ}
    (h : G.Sym k (f-g) x 1 s) : G.Sym k (tensor f - tensor g) x 1 s :=
  h.clm unpackCLM

lemma Slow.d_tensor {f g : ℋ TenF} (h : Slow K b 1 (f-g) x)
    (hf : Ev (CAt 1 f x)) (hg : Ev (CAt 1 g x)) :
    K.Bd b (fderiv ℝ (ER.tensor f) x - fderiv ℝ (ER.tensor g) x) := by
  apply (Scale.Bd.of_dom ((sym_tensor h.sym).drift.d1_one le_rfl)).congr
  evt [hf, hg]; exact fderiv_sub hf.tensor.diff1 hg.tensor.diff1

end

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {a p : ℋ (Play c)} {x : ℋ (X 4)}
variable {η : ℝ} {r : Rim} {f e : ℋ TenF}
local notation "allg" => (r.glue f e)
local notation "gi" => (allg Side.inner)
local notation "g0" => (j.root.g)
local notation "gi0" => (g0 Side.inner)

namespace Quilt
open scoped Dominance Source.Config

variable (h : Quilt j v K a p η r f e)
include h

public lemma reg {i : Side} {k : ℕ∞} (hx : Ev (x ∈ tube 1)) (hk : k ≤ (5*c.M : ℕ)) :
    Ev (CAt k (allg i) x) := by
  evt [hx, h.allReg k hk] with hx hr
  exact hr _ _ hx

public lemma reg0 {i : Side} {k : ℕ∞} (hx : Ev (x ∈ tube 1)) (hk : k ≤ mid c) :
    Ev (CAt k (g0 i) x) := by
  evt [hx]
  exact (h.deck.good.mid _ _ hx).lower hk

/-- Contrast control passes from wedge to inner cylinder. -/
public lemma contrast : MetricContrast K (tube 1) (tensor gi) (tensor gi0) := by
  constructor
  · intro X₀ x hx _
    have : K.Bd (-0.1) (tensor gi x - tensor gi0 x) :=
      .of_dom ((h.value .inner hx).dom.clm unpackCLM)
    dominance
  · intro X₀
    obtain ⟨z, hz, H⟩ := h.companion.contrast_lab.node X₀
    refine ⟨z, hz, fun x hx hc => ?_⟩
    change ¬K.Lo 0 (wrad K.val z x • (fderiv ℝ (tensor gi) x - fderiv ℝ (tensor gi0) x))
    by_cases hd : Ev (x ∈ p.domain)
    · intro hj
      apply H x hd hc
      apply hj.congr
      evt [h.jeq_domain (k := 1) (by budget c []), hd] with he hd
      have je : JEq x 1 (tensor gi) (tensor p.g) :=
        (he _ hd).post (p := unpackCLM) unpackCLM.contDiff.contDiffAt
      rw [jeq_derivative je]
      rfl
    · have hx' : Ev (x ∈ tube 1 \ p.domain) := hx.and (Ev.not_iff.mpr hd)
      have hw := hz.bounded hc K
      have hb := (h.off hx').d_tensor (h.reg hx (by budget c [])) (h.reg0 hx (by budget c []))
      dominance

lemma boundary (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) (hc : Cv (rad x) 1) :
    ¬ K.Lo 0 (grad4 gi x - grad4 gi0 x) := by
  have hf : Ev (x ∈ r.fore) := by
    evt [hx, hc.ev (le_mem_nhds (show (0.5:ℝ)<1 by norm_num))] with hx hl
    exact ⟨hx, ((h.good.over x hx).mp ⟨hl, hx⟩).trans h.good.one.le⟩
  have := (h.fore hf).grad_sub (h.reg hx (by budget c [])) (h.reg0 hx (by budget c []))
  dominance

lemma base_slow (hx : Ev (x ∈ tube 1)) : Slow K 0 100 gi0 x := by
  apply Slow.of_sym
  simp only [Real.rpow_zero]
  exact (PeriodCompact.tube h.atlas.pos 1).sym (h.deck.good.bg.geometry.periodic _)
    ((h.deck.good.mid _).lower (by budget c [])) hx

/-- Polynomial bound on inner metric jets. -/
lemma modt (hx : Ev (x ∈ tube 1)) : ∃ b, Slow K b 100 gi x := by
  by_cases hd : Ev (x ∈ p.domain)
  · apply Slow.of_poly (h.reg hx (by budget c []))
    intro w hw
    apply (h.companion.poly_g (h.psi_domain hd) w (hw.trans (by budget c []))).congr
    evt [h.jeq_domain (k := 100) (by budget c []), hd, h.audit] with he hd a
    rw [a.phi_psi]
    exact ((he _ hd).jets w (by exact_mod_cast hw)).symm
  rcases split (r := r) hx with hen | hf
  · refine ⟨0, Slow.plus ?_ (h.base_slow hx)⟩
    have w := h.cavity (hen.and (Ev.not_iff.mpr hd))
    exact (w.lower (by budget c [])).mono (by unfold reserve; split <;> norm_num)
  · obtain ⟨b, hb⟩ := h.add_poly (hf.mono fun hx => (h.good.out_skirt hx).2)
    have dr := h.atlas.out_drift (hf.mono fun hx => h.good.fore_near hx)
    refine ⟨b, (Slow.of_sym (hb.sym.along_pull (.of_ordinary dr) le_top)).congr ?_⟩
    evt [h.seam, hf] with s hf
    exact (s.fore hf).symm

/-- Inner C-wave stability for the assembled metric. -/
public lemma constraint :
    Ev (Wave.Dies ((j.root.law .inner).cF gi) 30 .out (ball 1) 0 j.root.L) := by
  refine dies_constraint K h.deck.good.bg gi ?_ ?_ ?_ h.contrast h.boundary
  · evt [h.allReg 250 (by budget c [])] with hr; exact hr _
  · evt [h.seam] with s; exact s.gluePeriodic _
  · intro x hx w hw
    obtain ⟨b, hb⟩ := h.modt hx
    exact ⟨_, hb.bd w (by omega)⟩

end Quilt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
