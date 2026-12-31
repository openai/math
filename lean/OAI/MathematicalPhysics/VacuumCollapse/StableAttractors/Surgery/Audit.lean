module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Intake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowEscape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStowBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

/-!
# Agreement on the wedge

The fill step aims to extend the inserted solution through the core.
Here: input to this step that it's enough to solve a local wave outside
the wedge (`finish`). Conversely after adding the exterior, agreement
on the wedge in the core already implies agreement on the whole wedge
(`accord`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open scoped Source.Config

open Set Filter
open scoped Topology

open Cyl ER Wedge

variable {c : Source.Config} {s : Station c} {D : Drum} {η : ℝ}
  {p : Aug.Play c} {r : Rim} {f e : TenF} {x : X 4}

lemma match_jets {D : Set (X 4)} {n : ℕ∞} (hx : x ∈ closure (interior D))
    (hf : CAt n f x) (he : CAt n e x)
    (h : ∀ᶠ y in 𝓝 x, y ∈ D → f y = e y) : JEq x n f e := by
  apply JEq.of_closure hf he
  obtain ⟨S, hs, ho, hxS⟩ := mem_nhds_iff.mp h
  apply closure_mono _ (ho.inter_closure ⟨hxS, hx⟩)
  exact interior_maximal (fun _ hy => hs hy.1 (interior_subset hy.2)) (ho.inter isOpen_interior)

/-- Basic checks with the original and inserted plays. -/
structure Audit (s : Station c) (D : Drum) (p : Aug.Play c) : Prop extends
    Fits s D p, p.Charts (Aug.mid c) where
  valid : p.Valid
  good : s.Good

namespace Audit

variable (a : Audit s D p)
include a

lemma law : s.law .inner = p.law := by
  unfold Background.law Aug.Stage.law
  rw [a.par, a.period]

lemma thick : p.domain ⊆ closure (interior p.domain) := by
  change a.homeo '' p.D ⊆ closure (interior (a.homeo '' p.D))
  rw [← a.homeo.image_interior, ← a.homeo.image_closure, a.valid.lip.closure_interior]
  exact image_mono subset_closure

omit a in
lemma lab (hx : x ∈ p.domain) : x ∈ p.lab univ :=
  (Aug.Play.Charts.lab _).mpr ⟨hx, trivial⟩

lemma reg : COn (Aug.mid c) p.g p.domain := fun _ hx => a.solves.reg.g _ (lab hx)

lemma wave (hx : x ∈ p.domain) : (s.law .inner).F p.g x = 0 := by
  rw [a.law, a.solves.sol.wave (lab hx), a.free]; rfl

lemma temporal (hx : x ∈ p.domain) : Temporal (tensor p.g x) :=
  a.solves.sol.ok.temporal _ (lab hx)

local notation "R" => (room 0 s.L (s.H Side.inner))
local notation "W" => (R ∩ p.inside)

lemma contact : Contact (s.par .inner) s.L (W) := by
  obtain ⟨_, _, h⟩ := a.settings.channels
  rw [a.par] at h
  exact (Contact.inner a.good.bg.setup.inner (a.period ▸ a.valid.pos)).inter h

lemma contact_domain (hx : x ∈ repeatSet s.L (W)) : x ∈ interior p.domain := by
  obtain ⟨n, y, hy, rfl⟩ := hx
  rw [← a.period]
  let t := Homeomorph.addRight (X.cons (n*p.L) (0 : X 3))
  change y ∈ t ⁻¹' interior p.domain
  rw [t.preimage_interior]
  exact interior_mono (fun _ hz =>
    (a.domain_shift a.valid n).mpr ((Aug.Play.Charts.lab _).mp hz).1) hy.2.1

lemma freeze_eq (b : r.Atlas s)
    (he : ∀ x ∈ r.core, ∀ᶠ y in 𝓝 x, y ∈ p.domain → f y = p.g y) :
    (s.law .inner).freeze f = (s.law .inner).freeze p.g := by
  apply a.contact.freeze_eq
  intro x hx
  have h : x ∈ repeatSet s.L R := by
    obtain ⟨n, y, hy, rfl⟩ := hx
    exact ⟨n, y, hy.1, rfl⟩
  have hc := b.enclosed_core (interior_subset (b.room_enclosed (b.gap_in_repeat h)))
  filter_upwards [he x hc, mem_interior_iff_mem_nhds.mp (a.contact_domain hx)]
    with y h1 h2 using h1 h2

lemma jets (hx : x ∈ p.domain) (hf : CAt (Aug.mid c) f x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ p.domain → f y = p.g y) :
    JEq x (Aug.mid c) f p.g :=
  match_jets (a.thick hx) hf (a.reg _ hx) he

variable [c.Ready]

lemma frozen_wave (hx : x ∈ p.domain) (hf : CAt (Aug.mid c) f x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ p.domain → f y = p.g y) :
    ((s.law .inner).freeze p.g).F f x = 0 := by
  have h : JEq x 2 f p.g := (a.jets hx hf he).lower (by budget c [])
  exact (Frozen.F_eq_of_input (Frozen.input_eq_of_jets h.jets rfl)).trans (a.wave hx)

/-- Additional equation needed only outside the wedge: feedback
freezes compatibly on channel supports, which are away from both
boundaries. -/
lemma finish : Finish s p := by
  intro r hr f hf he hg x hx
  by_cases hd : x ∈ p.domain
  · rw [Law.F, a.freeze_eq ⟨hr, a.good⟩ he]
    exact a.frozen_wave hd (hf _ hx) (he _ hx)
  · have hw : x ∉ repeatSet s.L (W) :=
      fun h => hd (interior_subset (a.contact_domain h))
    exact ((a.contact.bare hw f).trans
      (a.contact.bare_any hw (s.g .inner) f).symm).trans (hg x ⟨hx, hd⟩)

end Audit

open Wave hiding tube

namespace Seam

variable [c.Ready] (h : Seam s D η p r f e)
include h

local notation "gi" => (r.inner f e)

omit [c.Ready] in
private lemma bad_per (a : Audit s D p) :
    Periodic (fun x => x ∈ bad (p.g - gi) p.domain) s.L := by
  have upr : Periodic (p.g - gi) s.L := by
    have e := a.solves.periodic.g
    rw [a.period] at e
    exact fun _ => congrArg₂ (· - ·) (e _) (h.innerPeriodic _)
  have dpr (x) : x + X.cons s.L 0 ∈ p.domain ↔ x ∈ p.domain := by
    rw [← a.period]
    simpa using (a.domain_shift (x := x) a.valid 1)
  let t := Homeomorph.addRight (X.cons s.L (0 : X 3))
  suffices t ⁻¹' bad (p.g - gi) p.domain = bad (p.g - gi) p.domain from congrFun this
  rw [bad, t.preimage_closure]
  congr 1
  ext x
  exact and_congr (dpr x) (not_congr (eq_iff_eq_cancel_right.mpr (upr x)))

/-- Agreement on the wedge follows from agreement through the core, by
outflow with a radial clock. -/
lemma accord (a : Audit s D p)
    (hi : ∀ x ∈ tube 1, Temporal (tensor gi x))
    (he : ∀ x ∈ tube r.R, Temporal (tensor e x))
    (ht : ∀ x ∈ p.domain ∩ r.near, ClockAt (tensor p.g x) (-r.ρ) x)
    (hp : ∀ x ∈ p.domain ∩ r.near, PastFace (tensor p.g x) p.domain x) :
    EqOn gi p.g p.domain := by
  let u := p.g - gi
  let B := bad u p.domain
  have hs := a.domain_subset a.valid
  have bd : B ⊆ p.domain := bad_subset (a.domain_closed a.valid)
  suffices B = ∅ from fun _ hx =>
    (sub_eq_zero.mp (show u _ = 0 from zero_not_bad hx (show _ ∉ B by simp [this]))).symm
  let Q := p.domain ∩ r.near
  -- Support is strictly beyond rim, so in a neighborhood of each
  -- support point we can use Q as the domain.
  have far {x} (hx : x ∈ B) : r.ρ x < r.R := by
    by_contra! hg
    have hxe : x ∈ r.enclosed := ⟨hs (bd hx), hg⟩
    have hb : x ∉ B := not_bad.mpr (by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [h.enclosed hxe, h.filled.agree x (h.enclosed_core hxe)] with y he ha hy
      exact sub_eq_zero.mpr (he.trans (ha hy)).symm)
    exact hb hx
  have bq : B ⊆ Q := fun _ hx => ⟨bd hx, h.fore_near ⟨hs (bd hx), (far hx).le⟩⟩
  -- In Q the difference solves a homogeneous wave.
  have quiet : HomOn p.g u Q := by
    have reg : (s.par .inner).base.RegOn p.g Q :=
      ((h.smooth .inner).mono (inter_subset_left.trans hs)).regOn le_top
        (fun _ hy => (a.reg _ hy.1).lower (by budget c [])) (fun _ hy => a.temporal hy.1)
    apply reg.sub_hom (fun _ hy => h.low 2 (by budget c []) .inner _ hy.2.1)
      (fun _ hy => hi _ hy.2.1)
    intro y hy
    have con := Contact.inner h.bg.setup.inner h.pos
    have hy' : y ∉ repeatSet s.L (room 0 s.L (s.H .inner)) :=
      fun e => (h.room _ hy.2).not_gt (h.gap_in_repeat e)
    exact (con.bare hy' p.g).symm.trans ((a.wave hy.1).trans
      ((con.bare hy' gi).symm.trans (h.innerWave hi he hy.2.1)).symm)
  refine empty_of_height h.pos ?_ (h.bad_per a) (fun _ => congrArg Neg.neg (h.periodic _))
    (fun _ hx => ht _ (bq hx)) ?_
  · refine (cyl_compact 1 0 s.L).of_isClosed_subset
      (bad_closed.inter (isClosed_Icc.preimage (continuous_apply 0))) ?_
    exact fun _ hx => ⟨hx.2, hs (bd hx.1)⟩
  · intro x hx
    have hn : Q ∈ 𝓝[p.domain] x := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_, (h.reg _ (hs (bd hx))).continuousAt.eventually (gt_mem_nhds (far hx)), fun _ hy =>
        ⟨hy.2, h.fore_near ⟨hs hy.2, le_of_lt hy.1⟩⟩⟩
    exact (HomOn.descends_local (bd hx) hx hn quiet (hp _ (bq hx))).noTop

end Seam

/-- Transfer outflow faces from aligned coordinates to lab. -/
lemma Audit.past [c.Ready] (a : Audit s D p) (x : X 4)
    (ha : PastFace (p.aligned (p.psi x)) D.wedge (p.psi x)) :
    PastFace (tensor p.g x) p.domain x := by
  classical
  obtain ⟨F, hf, hm⟩ := ha
  let pre := fun (f : X 4 → ℝ) => f ∘ p.psi
  refine ⟨F.image pre, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hh, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hreg, hc⟩ := hf _ hh
    have hk : 1 ≤ (Aug.mid c : ℕ∞) := by budget c []
    have hr := hreg.chain ((a.psi_reg _).lower hk)
    refine ⟨hr, ?_⟩
    change IsTime _ _ (grad4 (pre f) x)
    rw [← isTime_pull (a.phi_det hk (p.psi x)).ne']
    have dphi := (a.phi_reg (p.psi x)).diff hk
    have dpre : DifferentiableAt ℝ (pre f) (p.phi (p.psi x)) := by
      rw [a.phi_psi]; exact hr.diff le_rfl
    have he := pull_cov_grad dphi dpre
    rw [show pre f ∘ p.phi = f from funext fun y => congrArg f (a.psi_phi y),
        pullCov, a.phi_psi] at he
    rw [← he, Rim.Chart.tp_dt, jac_time dphi p.phi_time]
    unfold Aug.Play.aligned pullMetric at hc
    rw [a.phi_psi] at hc
    exact hc
  · filter_upwards [(a.psi_reg x).continuousAt.eventually hm] with y hy
    rw [a.mem_domain, a.toFits.domain, hy]
    simp [pre]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
