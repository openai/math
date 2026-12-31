module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Post
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.Analysis.AsymptoticField.Pushforward
public import OAI.Analysis.AsymptoticField.MovingDomain.MovingKernelEstimatesOnLedger
public import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition

/-!
# Active yard; geometry prices, ledger algebra with stars

Two presses:
* Journal: the active ledger (restricted clock and workspace).
* Magazine: with paid vertical rate; used specially in P.

We intentionally keep two presentations for active ledgers.
`journal` and `magazine` have manifest product form, good for the
yard analysis (e.g., integrals). `daybook` and `paid` have domain
restricted from the global workspace and unchanged clock, convenient
e.g. when the same fields cross both. Under climate hypotheses their
sheets agree.

Later in the file we go through the global scale geometry bills
(ribbon) and consequences. This prepares for Light (prices of
projected velocity and time cutoff) and Axis (more detailed prices
for horizontal reduction).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

/-! ## Ledgers on the active yard -/

section Yard

variable [Scale]
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {A r : ℝ}

namespace Post

section Time

variable {c : MovingDomain.Clock} {f : 𝓡 → Y}

lemma hist (hf : Post c 1 1 f A) : MovingDomain.PathExtensionBound c f A :=
  ⟨hf.loan, MovingDomain.dirDerivWithin_deriv f ▸ hf.one_dot⟩

variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

lemma of_deriv (h : c.OK) (hf : MovingDomain.LineExtensionBound c f A)
    (hd : MovingDomain.LineExtensionBound c (deriv f) (r * A)) :
    Post c 1 r f A :=
  make h.sheet hf (MovingDomain.dirDerivWithin_deriv f ▸ hd)

lemma of_pathExtensionBound (h : c.OK)
    (hf : MovingDomain.PathExtensionBound c f A) : Post c 1 1 f A :=
  of_deriv h hf.val ((one_mul A).symm ▸ hf.dot)

end Time

lemma from_clock {f : 𝓡 → Y} {L : MovingDomain.Ledger AsymptoticVector3}
    (hf : Post L.clock 1 r f A) (h : L.OK) :
    Post L.sheet (1, 0) r (fun p => f p.1) A :=
  hf.comp h.maps_clock (fun _ _ => HasRegularDerivAlongAt.id.fst)

end Post

variable [Params]

namespace ProbeBudget

abbrev Rate := 𝓡 → AsymptoticVector3 → AsymptoticVector3

variable {d : ProbeBudget} {t : 𝓡} {x : AsymptoticVector3} {p : ST} {k : Rate}

lemma yard_fibre (ht : t ∈ d.days) : MovingDomain.fibre d.yard t = d.omega :=
  ext fun _ => and_iff_right ht

lemma press_alarm (hx : x ∈ d.omega) :
    d.sundial.sheet.Maps (d.press k) (fun t => (t, x)) where
  ni := by fun_prop
  maps _ ht := ⟨ht, hx⟩
  dir {t v} hv := by
    refine ⟨(v, 0), hv.dir.imp (fun hv => Or.inl ⟨rfl, hv⟩) (fun h => by rw [h]; rfl), ?_⟩
    intro a _
    simp

namespace Climate

variable (h : d.Climate)
include h

lemma open_yard : OpenRep d.yard := h.open_days.prod h.open_omega

lemma yard_sub : d.yard ⊆ d.D := h.floor_eq.ge.trans inter_subset_left

lemma yard_mem (hp : p ∈ d.D) (ha : p.1 ∈ d.active) : p ∈ d.yard :=
  h.floor_eq.le ⟨hp, ha, mem_univ _⟩

lemma yard_move : MovingDomain.Move d.yard d.Y := h.move.mono h.open_yard h.yard_sub

lemma yard_place (ht : t ∈ d.days) : MovingDomain.Place d.omega (MovingDomain.freeze d.Y t) :=
  yard_fibre ht ▸ h.yard_move.place t

lemma yard_inlage : MovingDomain.Inlage d.days d.yard (d.days ×ˢ d.body) :=
  (show d.floorplan = d.yard from h.floor_eq) ▸ h.body_inlage

lemma journal_sub : d.journal.sheet.Sub d.L :=
  ⟨h.yard_sub, fun _ => subset_rfl⟩

lemma journal_sheet : d.journal.sheet = d.daybook.sheet :=
  congrArg (fun S => Sheet.mk S d.journal.sheet.dir) h.floor_eq.symm

lemma magazine_sheet : d.magazine.sheet = d.paid.sheet :=
  congrArg (fun S => Sheet.mk S d.magazine.sheet.dir) h.floor_eq.symm

variable [HarmonicTransfer.FarApart]

private lemma press_ok
    (hl : (Ledger.mk d.clock k d.floorplan).OK) : (d.press k).OK where
  clock := h.day_clock
  time hp := hp.1
  mem hp hs := h.floor_eq.le (hl.mem (h.floor_eq.ge hp) hs)
  cap_eq ht := hl.cap_eq ht.1
  linear ht := hl.linear ht.1
  upper := hl.upper.imp (fun _ hb t ht => hb t ht.1)
  lower := hl.lower.imp (fun _ hb t ht => hb t ht.1)

lemma journal_ok : d.journal.OK := h.press_ok h.daybook_ok

lemma magazine_ok : d.magazine.OK := h.press_ok h.layout.paidOK

lemma journal_magazine : d.journal.sheet.Sub d.magazine := by
  rw [h.journal_sheet, h.magazine_sheet]
  exact h.daybook_paid

lemma journal_day (ht : t ∈ d.days) :
    (d.journal.day t).sheet = (d.L.day t).sheet := by
  rw [← h.daybook_eq ht]
  exact congrArg (fun S => ((Ledger.mk d.sundial d.L.cap S).day t).sheet) h.floor_eq.symm

omit [HarmonicTransfer.FarApart] in
lemma magazine_day (t) :
    (d.magazine.day t).sheet = (d.paid.day t).sheet :=
  congrArg (fun S => ((Ledger.mk d.sundial d.paid.cap S).day t).sheet) h.floor_eq.symm

end Climate

end ProbeBudget

lemma Post.alarm {d : ProbeBudget} {k : ProbeBudget.Rate} {f : ST → Y}
    (hf : Post (d.press k) (1, 0) r f A) {x} (hx : x ∈ d.omega) :
    Post d.sundial.sheet 1 r (fun t => f (t, x)) A :=
  hf.comp (ProbeBudget.press_alarm hx) fun _ _ => HasRegularDerivAlongAt.id.prod
    (HasRegularDerivAlongAt.const _)

/-! ### Support and extension to the global ledger -/

namespace ProbeBudget

namespace Climate
variable {d : ProbeBudget} (h : d.Climate)
include h
variable [HarmonicTransfer.FarApart]

variable [ModelVectorSpace Y Y₀] {f : ST → Y} {K : Set AsymptoticVector3}

/-- Pass to global if already set to zero off-yard. -/
lemma lineExtensionBound_of_journal (hf : MovingDomain.LineExtensionBound d.journal f A)
    (hi : MovingDomain.Inside d.D (d.late ×ˢ K) f) :
    MovingDomain.LineExtensionBound d.L f A :=
  h.lineExtensionBound_of_active (h.journal_sheet ▸ hf) fun _ hp he => hi.eq_zero hp fun h => he h.1

/-- Extension by zero. Most of the late arguments can take place
purely on the active suffix. -/
lemma extend_lineExtensionBound (hf : MovingDomain.LineExtensionBound d.journal f A)
    (hi : MovingDomain.Inside d.yard (d.late ×ˢ K) f) :
    MovingDomain.LineExtensionBound d.L (d.yard.indicator f) A :=
  h.lineExtensionBound_of_journal (hf.congr fun _ hp => indicator_of_mem hp _)
    (hi.indicator.mono (subset_univ _))

lemma post_of_journal [FiniteDimensional 𝓡 Y] (hf : Post d.journal (1, 0) r f A)
    (hi : MovingDomain.Inside d.D (d.late ×ˢ K) f) :
    Post d.L (1, 0) r f A := by
  have hl := h.lineExtensionBound_of_journal hf.loan hi
  exact ⟨hl,
    h.lineExtensionBound_of_journal hf.dot ((hi.weaken (prod_mono subset_rfl (subset_univ _))).cd
      (h.op.isOpen.sdiff (closed_county isClosed_univ)) _),
    fun hp => (hl.reg h.sheet).regAt (h.op.isOpen.mem_nhds hp)⟩

end Climate

/-- Primitive on the active suffix only. -/
def bank (d : ProbeBudget) (f : ST → Y) (p : ST) :=
  intervalIntegral d.act p.1 fun t => f (t, p.2)

namespace Climate

variable {d : ProbeBudget} (h : d.Climate)
include h

variable [HarmonicTransfer.FarApart]

lemma magazine_epoch : Epoch d.magazine d.act d.act ∅ :=
  .fixed h.magazine_ok h.timing.act_days h.timing.days_ord rfl fun _ _ => rfl

variable [ModelVectorSpace Y Y₀] {f : ST → Y} {K : Set AsymptoticVector3}

lemma bank_inside (hi : MovingDomain.Inside d.yard (d.late ×ˢ K) f) :
    MovingDomain.Inside d.yard (d.late ×ˢ K) (d.bank f) := by
  rintro ⟨t, x⟩ hp hn
  by_contra he
  apply hn
  refine intervalIntegral_eq_zero_of_uIcc fun s hs => ?_
  refine hi.eq_zero ⟨h.timing.days_ord.uIcc_subset h.timing.act_days hp.1 hs, hp.2⟩
    fun h => he ⟨?_, h.2⟩
  exact late_upper ((mem_uIcc.mp hs).resolve_right (fun hs => before_act hs.2 h.1)).2 h.1

variable [FiniteDimensional 𝓡 Y] [EpochAPI]

lemma bank_post {k : Rate} (hk : Epoch (d.press k) d.act d.act ∅)
    (hf : MovingDomain.LineExtensionBound (d.press k) f A) :
    Post (d.press k) (1, 0) 1 (d.bank f) A ∧ EqOn (MovingDomain.dot (d.bank f)) f d.yard := by
  have hb : MovingDomain.HasLineExtensionBound (d.press k) (d.bank f) :=
    (hk.prim_start hf.filed (fun _ ha => ha.elim)).1
  have he : EqOn (MovingDomain.dot (d.bank f)) f d.yard := by
    intro p hp
    exact (hb.hasDerivAt hk.ok hp).unique
      ((hasDerivWithinAt_intervalIntegral h.timing.days_ord (hf.comp (press_alarm hp.2)).ni
        h.timing.act_days hp.1).hasDerivAt (h.open_days.isOpen.mem_nhds hp.1))
  have hd := hf.congr he
  refine ⟨Post.make hk.ok.sheet (hb.lineExtensionBound_of_dot hk.ok hd hf.nonneg ?_ ?_)
    ((one_mul A).symm ▸ hd), he⟩
  · intro p hp
    have hu := h.timing.days_ord.uIcc_subset h.timing.act_days hp.1
    exact (norm_intervalIntegral_le ((hf.comp (press_alarm hp.2)).ni.mono hu)
      (fun _ hs => hf.bound ⟨hu hs, hp.2⟩)).trans (mul_le_of_le_one_left hf.nonneg
        (h.timing.norm_sub hp.1.1 h.timing.act_days.1))
  · exact fun p hp => mul_le_of_le_one_left hf.nonneg
      ((h.span hp.1.1).trans (by ratify d.tier []))

end Climate
end ProbeBudget

end Yard

/-! ## Geometry prices -/

section Geometry

variable [Scale] {L L' : MovingDomain.Ledger AsymptoticVector3} {Y : Vec} {G V : ℝ}

lemma ribbon_sub (r : Geo.Ribbon L Y G V) (h : L'.sheet.Sub L) :
    Geo.Ribbon L' Y G V where
  position := r.position.restrict h
  velocity := r.velocity.restrict h
  accel := r.accel.restrict h
  grad := r.grad.restrict h
  dotGrad := r.dotGrad.restrict h
  curl := r.curl.restrict h
  jac := r.jac.restrict h
  inv := r.inv.restrict h
  slip _ _ _ hp hq v hv := r.slip (h.dom hp) (h.dom hq) v (h.dir hp hv)

lemma ribbon_of_days (ok : L.OK) (m : MovingDomain.Travel L.dom Y) (hg : 0 ≤ G) (hv : 0 ≤ V)
    (hr : ∀ t ∈ L.clock.dom, Geo.Ribbon (L.day t) Y G V) :
    Geo.Ribbon L Y G V where
  position := LineExtensionBound.of_days ok hg m.reg.ni
    fun t ht => (hr t ht).position
  velocity := LineExtensionBound.of_days ok hg m.reg_dot.ni
    fun t ht => (hr t ht).velocity
  accel := LineExtensionBound.of_days ok hg (m.reg_dot.timeDot m.isOpen).ni
    fun t ht => (hr t ht).accel
  grad := LineExtensionBound.of_days ok hg m.reg_strainY.ni
    fun t ht => (hr t ht).grad
  dotGrad := LineExtensionBound.of_days ok hg (m.reg_strainY.timeDot m.isOpen).ni
    fun t ht => (hr t ht).dotGrad
  curl := LineExtensionBound.of_days ok hg (m.reg_strainY.transpose.sub m.reg_strainY).ni
    fun t ht => (hr t ht).curl
  jac := LineExtensionBound.of_days ok hv m.reg_frame.ni
    fun t ht => (hr t ht).jac
  inv := LineExtensionBound.of_days ok hv m.reg_inv.ni
    fun t ht => (hr t ht).inv
  slip _ _ _ hp hq := (hr _ (ok.time hp)).slip (ok.day_mem hp) (ok.day_mem hq)

lemma passage_of_ribbon (ok : L.OK) (m : MovingDomain.Move L.dom Y) (r : Geo.Ribbon L Y G V) (n : ℕ) :
    L.Passage L.dom Y n (G ^ n) where
  ok := ok
  travel := m.toTravel
  fibre_eq _ _ := rfl
  det p hp := by rw [m.vol p hp, norm_one]
  slip := r.slip
  nonneg := pow_nonneg r.position.nonneg n
  gain _ _ _ hp hq :=
    pow_le_pow_left₀ (norm_nonneg _) (by trop [r.position.bound hp, r.position.bound hq]) n

section
variable [Params]
namespace ProbeBudget
variable {d : ProbeBudget} {k : Rate}

inductive Edition (d : ProbeBudget) : Rate → Prop
  | journal : d.Edition d.L.cap
  | magazine (h : d.tier = .P) : d.Edition d.paid.cap

namespace Climate
variable (c : d.Climate)
include c

lemma belt : Geo.Ribbon d.L d.Y d.tier.G d.tier.resolution :=
  ribbon_of_days c.ok c.move.toTravel (by ratify d.tier []) (by ratify d.tier []) c.ribbon.geometry

lemma passage (n) : d.L.Passage d.D d.Y n (d.tier.G ^ n) :=
  passage_of_ribbon c.ok c.move c.belt n

section
variable [HarmonicTransfer.FarApart]
lemma magazine_ribbon (hp : d.tier = .P) :
    Geo.Ribbon d.magazine d.Y d.tier.G d.tier.G :=
  ribbon_of_days c.magazine_ok c.yard_move.toTravel (by ratify d.tier []) (by ratify d.tier [])
    fun t ht => ribbon_sub (c.ribbon.tallP hp t ht)
      (by rw [c.magazine_day]; exact ⟨subset_rfl, fun _ => subset_rfl⟩)

lemma edition_ok (e : d.Edition k) : (d.press k).OK := by
  cases e
  · exact c.journal_ok
  · exact c.magazine_ok

lemma edition_ribbon (e : d.Edition k) :
    Geo.Ribbon (d.press k) d.Y d.tier.G d.tier.resolution := by
  cases e
  · exact ribbon_sub c.belt c.journal_sub
  · rename_i hp
    let r := c.magazine_ribbon hp
    have le : d.tier.G ≤ d.tier.resolution := by ratify d.tier []
    exact { r with jac := r.jac.mono le, inv := r.inv.mono le }

lemma edition_passage (e : d.Edition k) (n) :
    (d.press k).Passage d.yard d.Y n (d.tier.G ^ n) :=
  passage_of_ribbon (c.edition_ok e) c.yard_move (c.edition_ribbon e) n

end

lemma lips : (d.press k).Lips d.Y (MovingDomain.dot d.Y) d.tier.G where
  nonneg := (c.ribbon.lips _ c.timing.act_days).nonneg
  fare _ _ _ hp hq := (c.ribbon.lips _ hp.1).fare (c.ok.day_mem (c.yard_sub hp))
    (c.ok.day_mem (c.yard_sub hq))

end Climate
end ProbeBudget
end

variable {a : ℝ}

lemma axial_lineExtensionBound {f : ST → AsymptoticMatrix3}
    (hf : MovingDomain.LineExtensionBound L f a) :
    MovingDomain.LineExtensionBound L (fun p => axial (f p)) a :=
  hf.linear_of axial_linear (fun _ h => (norm_axial_le _).trans h)

variable
  {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

lemma label_lineExtensionBound {f : ST → E} {v : AsymptoticVector3}
    {b : ℝ} (h : L.OK) (hf : MovingDomain.LineExtensionBound L f a)
    (hb : 0 ≤ b) (hv : ∀ t ∈ L.clock.dom, ‖L.cap t v‖ ≤ b) :
    MovingDomain.LineExtensionBound L (dirDerivWithin univ (0, v) f) (a * b) :=
  LineExtensionBound.of_days h (mul_nonneg hf.nonneg hb)
    ((hf.reg h.sheet).cds_univ h.open_dom [_]).ni
    fun t ht => ((hf.day t).dirDerivWithin_space_day h ht v).mono
      (mul_le_mul_of_nonneg_left (hv t ht) hf.nonneg)

lemma frame_lineExtensionBound {f : Vec} {b : ℝ}
    (h : L.OK) (hf : MovingDomain.LineExtensionBound L f a)
    (hb : 0 ≤ b) (hv : ∀ i, ∀ t ∈ L.clock.dom, ‖L.cap t (asymptoticUnitVec i)‖ ≤ b) :
    MovingDomain.LineExtensionBound L (MovingDomain.frame f) (a * b) :=
  LineExtensionBound.of_entry (mul_nonneg hf.nonneg hb) fun i j =>
    ((label_lineExtensionBound h hf hb (hv j)).apply i).congr fun _ hp =>
      MovingDomain.frame_apply ((hf.reg h.sheet).regAt (h.open_dom.mem_nhds hp)) i j

namespace ProbeBudget.Climate
variable [Params] [HarmonicTransfer.FarApart] {d : ProbeBudget} (c : d.Climate)
include c

lemma cap_asymptoticUnitVec (i) (t) (ht : t ∈ d.U) :
    ‖d.L.cap t (asymptoticUnitVec i)‖ ≤ d.tier.resolution :=
  (norm_cap_asymptoticUnitVec_le d.tier.H_pos (c.z_lb ht) _).trans (c.layout.z_ub t ht)

lemma frameL {f : Vec} (hf : MovingDomain.LineExtensionBound d.L f a) :
    MovingDomain.LineExtensionBound d.L (MovingDomain.frame f) (a * d.tier.resolution) :=
  frame_lineExtensionBound c.ok hf (Real.exp_pos _).le c.cap_asymptoticUnitVec

lemma jac {f : Vec} (hf : MovingDomain.LineExtensionBound d.L f a) :
    MovingDomain.LineExtensionBound d.L (MovingDomain.jacY d.Y f) (a * d.tier.resolution ^ 2) := by
  rw [sq, ← mul_assoc]
  exact (c.frameL hf).matMul c.belt.inv

lemma curl {f : Vec} (hf : MovingDomain.LineExtensionBound d.L f a) :
    MovingDomain.LineExtensionBound d.L (MovingDomain.curlY d.Y f) (a * d.tier.resolution ^ 2) :=
  axial_lineExtensionBound (c.jac hf)

lemma sdiv {f : ST → AsymptoticMatrix3} (hf : MovingDomain.LineExtensionBound d.L f a) :
    MovingDomain.LineExtensionBound d.L (MovingDomain.sdivY d.Y f) (a * d.tier.resolution ^ 2) :=
  LineExtensionBound.pi
    (mul_nonneg hf.nonneg (sq_nonneg _)) fun i => (c.jac (hf.rowApply i)).trace

end ProbeBudget.Climate

end Geometry

/-! ## Sky-lit geometry -/

namespace ProbeBudget
variable [Scale] [Params] {d : ProbeBudget} {u : Vec} {M : ST → AsymptoticMatrix3}

lemma Climate.chart_glass (c : d.Climate) : d.Glass d.Y :=
  ⟨c.belt.position.filed, fun _ hs => (c.ribbon.awake _ hs).lit⟩

lemma Climate.skew_ship (c : d.Climate) : d.Ship d.B :=
  ⟨c.belt.curl.filed, c.ribbon.skew, c.ribbon.inside⟩

variable [EpochAPI] [HarmonicTransfer.FarApart]

lemma Glass.frameL (h : d.Glass u) (c : d.Climate) : d.Glass (MovingDomain.frame u) := by
  refine ⟨(c.frameL h.loan).filed, fun _ hs => Lit.of_entry fun i j => ?_⟩
  have ht := ((h.lit _ hs).dirDerivWithin_space (c.fit hs) h.filed (asymptoticUnitVec j)).apply i
  exact ht.congr (c.fit hs).stable fun _ hp =>
    MovingDomain.frame_apply ((h.reg c).regAt (c.op.isOpen.mem_nhds ((c.fit hs).sub hp))) i j

lemma Climate.frame_glass (c : d.Climate) : d.Glass (MovingDomain.frame d.Y) :=
  c.chart_glass.frameL c

lemma Climate.inv_glass (c : d.Climate) : d.Glass (fun p => (MovingDomain.frame d.Y p)⁻¹) := by
  refine ⟨c.belt.inv.filed, c.starry_congr (fun _ hs => (c.frame_glass.lit _ hs).adjugate) ?_⟩
  intro p hp
  dsimp only
  rw [Matrix.inv_def, c.move.vol p hp, Ring.inverse_one, one_smul]

lemma Glass.jacY (h : d.Glass u) (c : d.Climate) : d.Glass (MovingDomain.jacY d.Y u) :=
  ⟨(c.jac h.loan).filed, fun _ hs =>
    ((h.frameL c).lit _ hs).matMul (c.inv_glass.lit _ hs)⟩

lemma Glass.sdivY (h : d.Glass M) (c : d.Climate) : d.Glass (MovingDomain.sdivY d.Y M) :=
  ⟨(c.sdiv h.loan).filed, fun _ hs => Lit.pi fun i => (((h.row i).jacY c).lit _ hs).trace⟩

lemma Ship.sdivY (h : d.Ship M) (c : d.Climate) : d.Ship (MovingDomain.sdivY d.Y M) :=
  (h.glass.sdivY c).ship (h.inside.sdivY c.layout.complement)

end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
