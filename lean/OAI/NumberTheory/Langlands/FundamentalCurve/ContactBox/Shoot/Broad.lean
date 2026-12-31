module

import OAI.NumberTheory.Langlands.WireSys.Estimates

import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Cutout
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcLattice
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# The patched cutout in a broad active presentation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L)

open Set _root_.MeasureTheory

variable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {F : Light L.K}
    (h : m.site.Covers s t F) {w : ℝ≥0} (hw : s ≤ w)
include hs ht h

private lemma fill_sector :
    ∃ g u, F.pr ≤ g ∧ g.fiber m.χ ≤ (fun _ => s) ∧ g.mass = s ∧
      u.fiber m.χ m.χ = t ∧ Contact.Erodes F.pr u g := by
  obtain ⟨v,r,q,c,safe,b⟩ := h
  obtain ⟨g,u,le,f,rfl,k⟩ := safe.pressure m.χ.hasPeriod_stab ht.le (s := fun _ => s)
    measurable_const (fun _ => hs.le) (fun _ => le_rfl) b
  refine ⟨g,u,le,f.le.trans (indicator_le_self' (fun _ _ => hs.le)),?_,rfl,k⟩
  rw [← m.χ.integral_fiber,f]
  have : ∀ᵐ x ∂m.μ, x ∈ MulAction.orbit L.Z m.χ := m.χ.ae_compactLaw_orbit
  rw [integral_congr_ae (this.mono fun x hx => indicator_of_mem hx _)]
  simp

include hw

lemma full_fits : F.pr.mass ≤ w := by
  obtain ⟨_,_,le,_,eq,_⟩ := m.fill_sector hs ht h
  exact (Profile.mass_le_mass le).trans (eq.le.trans hw)

variable {e : Sector m.μ} (he : e.area ⊆ MulAction.orbit L.Z m.χ)

omit ht h in
private lemma sector_width : (e.width s : ℝ) ≤ w := by
  rw [e.width_eq hs.le]
  exact le_trans (mul_le_of_le_one_left hs.le measureReal_le_one) hw

include he

private lemma shared_fits : (m.patch e F).mass ≤ w :=
  (m.fits he hs ht h).trans (m.sector_width hs hw)

local notation "p" => m.χ.read t
local notation "age" => Arc.kernel (m.arc e.tag) w (e.span s)
local notation "inside" => IsTape.kernel (m.hl e.tag) w (m.patch e F)

lemma sector_le : (p).sp age ≤ (p).sp inside := by
  obtain ⟨g,u,_,fiber,eq,b,k⟩ := m.press_width he hs ht h
  have hg := eq.le.trans (m.sector_width hs hw)
  rw [← fiber,← ((m.hl e.tag).arcLaws _).kernel hg (x := m.χ) rfl]
  exact m.mixed_erode e.tag k (m.shared_fits hs ht h hw he) hg ht b.ge

lemma full_patch :
    (p).sp ((m.hl e.tag).kernel w F.pr) ⊔ (p).sp age = (p).sp inside := by
  refine eq_of_le_of_rk_ge (sup_le (m.kernel_read_anti e.tag _ _ ?_)
    (m.sector_le hs ht h hw he)) ?_
  · intro a; rw [patch_eq]; split; exact le_rfl; exact F.nonneg _
  obtain ⟨_,_,le,b,_⟩ := m.fill_sector hs ht h
  have fit := m.full_fits hs ht h hw
  have d : Arc.EndDate m.μ w (fun _ => s) :=
    ⟨fun _ => hs.le,measurable_const,integrable_const _,by simpa⟩
  have a := (m.χ.endDate fit).self.of_le ((Profile.fiber_mono _ le).trans b)
  have k : Arc.Earlier (e.span s) (fun _ => s) :=
    (e.date hs.le).self.of_le (indicator_le_self' (fun _ _ => hs.le))
  have eq : F.pr.fiber m.χ ⊓ e.span s = (m.patch e F).fiber m.χ := by
    rw [patch, Profile.fiber_restrict _ _ e.meas]
    funext x
    rw [Pi.inf_apply,Sector.span,Arc.spot]; by_cases hx : x ∈ e.area
    · rw [indicator_of_mem hx,indicator_of_mem hx]; exact inf_eq_left.mpr (a.le x)
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]; exact inf_eq_right.mpr (a.nonneg x)
  have l := (drift m.χ).tan
  have q := (m.hl e.tag).arcLaws m.χ.label
  refine le_trans ?_ ((drift m.χ).upper ht _ _)
  rw [(l.good _).rk_sp,max_eq_left ht.le,l.fixed (q.constant_kernel (d.earlier k)),
    ← l.rank inside,q.kernel (m.shared_fits hs ht h hw he) rfl,q.kernel fit rfl]
  have u := (q.shows d).den_inf a k (tUnit B.R.N)
  rw [eq,Arc.den,Arc.den,Arc.den, ← TensorPP.lcyl_sup] at u
  have z := congrArg rk u
  rw [L.unary.rk_lcyl,L.unary.rk_lcyl,L.unary.mass_unit,one_mul,one_mul] at z
  exact (congrArg (t * ·) z).le

variable (b : Bool)

local notation "radix" => IsTape.rad (m.hl e.tag) (m.pin e.tag b) (e.width s) w

omit h he in
lemma radix_compl : IsCompl ((p).map radix ⊤) ((p).sp age) ∧
    rk ((p).map radix ⊤) = rk (⊤ : (p).pred ((m.hl e.tag).wire (e.width s))) := by
  have d := (drift m.χ).tan
  have le := NNReal.coe_le_coe.mp (m.sector_width (e:=e) hs hw)
  have eq : (p).sp (m.rail e.tag w b (e.width s)) = (p).map radix ⊤ := by
    rw [rail,(d.lights t).sp_map _ L.constants.top,(d.good t).sp_top]
  rw [← eq]
  refine ⟨(drift m.χ).compl ht ?_,?_⟩
  · rw [d.fixed (m.clear e.tag _ _ _),d.fixed (((m.hl e.tag).arcLaws _).constant_kernel
      { (e.date hs.le) with fits := (e.full hs.le).le.trans (m.sector_width hs hw) })]
    exact m.rail_kernel e.tag b le (m.away e.tag b) (e.date hs.le) (e.full hs.le)
  · rw [← (d.good t).sp_top,(d.good t).rk_sp,(d.good t).rk_sp,
      m.rank e.tag b le,L.unary.rk_top,m.mass]

omit ht h he in
private lemma radical :
    m.cutout e s F ≤ L.unary.pre radix inside := by
  change L.D.sub.incl ((m.hl e.tag).kernel _ _) ≤
    ((m.tape e.tag).radTG _ _ _).pull (L.D.sub.incl ((m.hl e.tag).kernel _ _))
  rw [(m.hl e.tag).onWires.incl_kernel,(m.hl e.tag).onWires.incl_kernel]
  exact ((m.hl e.tag).label.kernel_rad_pull (m.hl e.tag).tape (m.uses e.tag b) (e.width s).property
      (m.sector_width hs hw) _).ge

/-- Under the radix identification of the compressed slot with the full sector-age
(`radix_compl`; isomorphism from the smaller wire to the primal quotient by
that age kernel), the cutout in the active reading **is** the original
F-packet intersected with the passive-age sector. Thus the sector patch
really uses the ordinary one-active-age presentation. -/
theorem cutout_full :
    (p).sp (m.cutout e s F) =
      (p).pre radix ((p).sp ((m.hl e.tag).kernel w F.pr) ⊔ (p).sp age) := by
  rw [m.full_patch hs ht h hw he]
  have d := (drift m.χ).tan.good t
  refine eq_of_le_of_rk_ge ((d.obs.mono (m.radical hs hw b)).trans
    (d.obs.sp_pre_le ..)) ?_
  have z := (gap_anti_right (((p).gc radix).l_u_le ((p).sp inside)) _).trans
    ((p).gap_map radix ⊤ _)
  have sup : (p).map radix ⊤ ⊔ (p).sp inside = ⊤ :=
    top_unique (((m.radix_compl hs ht hw b).1.sup_eq_top).ge.trans
      (sup_le_sup le_rfl (m.sector_le hs ht h hw he)))
  have u (a : ℝ≥0) : rk (⊤ : (p).pred ((m.hl e.tag).wire a)) = max t 0 * ((m.tape e.tag).mult * a) := by
    rw [← d.sp_top,d.rk_sp,L.unary.rk_top,m.mass]
  rw [gap_eq,sup,u,gap,top_inf_eq,u,d.rk_sp,m.kernel_rk e.tag (m.shared_fits hs ht h hw he)] at z
  linarith [show rk ((p).sp (m.cutout e s F)) = max t 0 * _ by
    rw [cutout,d.rk_sp,m.kernel_rk e.tag (m.fits he hs ht h)]]

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
