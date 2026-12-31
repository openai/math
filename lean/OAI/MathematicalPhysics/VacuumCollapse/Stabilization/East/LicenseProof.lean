module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerProof
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerProof
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.DefenseProof
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBStage
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Germ
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-! # The forward policy

Make the period marker into an anchored east device to carry through
calibration / west treatments.

* Taking powers: on periodic inputs, loading uses the same extension
  through repetitions, so rebasing uses exactly the same target; we
  really iterate our station. The calibration is the identity, thus
  recalibration follows; the infinitesimal meter readings just scale.
* High moves: plots and continuity as in marker theory.
* Firewall: see below.
-/

set_option autoImplicit false
noncomputable section
section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.UPar
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology _root_.ContDiff ENat _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Cal SmoothBranching.Bichar

variable {θ : Turf} {P : ℝ} {d k m : ℕ} {c : Config d} {g : Met} {e : Env}

section Power

variable [Bank.LoadAPI]
private theorem load (hp : Function.Periodic g (tx P 0)) :
    Bank.load (m*P) g = Bank.load P g := by
  refine Bank.load_indep ?_ hp
  have t : tx (m*P) 0 = (m • tx P 0 : V 4) := by
    simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using tx_smul P (0 : V 3) m
  rw [t]
  exact hp.nsmul m

namespace Config.Live

private theorem sameU (hp : Function.Periodic g (tx P 0)) :
    c.u (m*P) g = c.u P g := by unfold Spec.u; rw [load hp]

private theorem sameSetup (hp : Function.Periodic g (tx P 0)) :
    c.setup (m*P) g = c.setup P g := by unfold Spec.setup; rw [sameU hp]

variable [BaseAPI] [Return.API] (h : c.Live θ P g)
    (hp : Function.Periodic g (tx P 0)) (hm : 0 < m)
include h hp hm

theorem iter : c.Live θ (m*P) g where
  sound := ⟨h.sound.valid,h.sound.right.repeat hm,h.sound.no_alloc⟩
  clear := by unfold Spec.Clear; rw [load hp]; exact h.clear
  frame := by rw [sameU hp, sameSetup hp]; exact h.frame.repeat hm
  negative := h.negative

theorem pow : c.mat (m*P) g = c.mat P g ^ m := by
  unfold mat ret
  rw [sameU hp, sameSetup hp]
  exact h.frame.repeat_action hm

theorem square_scale [Square.API] (hn : c.mat P g = 1) :
    c.square (m*P) g = (m : ℝ) • c.square P g := by
  unfold square Spec.cell
  rw [sameU hp, sameSetup hp]
  refine Eq.trans ?_ (Nat.cast_smul_eq_nsmul ℝ m (c.square P g)).symm
  have a : (East.ret c.γ P c.β (c.setup P g) (c.u P g)).action c.R = 1 := hn
  have b : (East.ret c.γ (m*P) c.β (c.setup P g) (c.u P g)).action c.R = 1 := by
    rw [h.frame.repeat_action hm, a, one_pow]
  exact (h.frame.packet.facts.neutral h.negative.le a).reprise
    ((h.frame.repeat hm).packet.facts.neutral h.negative.le b)
    (((h.frame.reprise hm).frame h.frame.reads).2.2.2)

end Config.Live
end Power

private theorem deriv_pow {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℝ → A} {v : A} (h : HasDerivAt f v 0) (hf : f 0 = 1) (m : ℕ) :
    HasDerivAt (fun t => f t ^ m) ((m : ℝ) • v) 0 := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_smul]
    exact hasDerivAt_const _ _
  | succ m ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    simpa only [hf, one_pow, one_mul, mul_one] using! ih.mul h

theorem target [MarkerAPI] [BaseAPI] [Return.API] [Bank.LoadAPI]
    (h : c.Live θ P g) (hn : c.mat P g = 1) (hm : 0 < m)
    (hp : Function.Periodic g (tx P 0))
    (hg : ∀ z ∈ eastWindow, ContDiffAt ℝ 600100 g z)
    (hk : 600100 ≤ k) {r s} :
    (c.device θ P).CanTarget k P g r (c.device θ (m * P)) s := by
  intro b'
  refine ⟨fun i => b' i / m, ?_⟩
  intro v dr hf he
  let f (t : ℝ) := g + t • v
  have h0 : f 0 = g := by simp [f]
  have h1 : c.Live θ P (f 0) := h0.symm ▸ h
  have cd z (hz : z ∈ eastWindow) :
      ContDiffAt ℝ 600100 (fun y => f y.1 y.2) (0,z) :=
    ((hg z hz).comp _ contDiffAt_snd).add (contDiffAt_fst.smul
      (((hf.cd _ hz).of_le (by exact_mod_cast hk)).comp _ contDiffAt_snd))
  have hd := ((h1.plot (l := pure ()) (gi := fun _ => f) fun z hz =>
    (cd z hz).tendsCAt).contDiffAt.differentiableAt (by decide)).hasDerivAt
  have ht : TendsCOn 600100 (𝓝 (0 : ℝ)) f (f 0) eastWindow :=
    fun z hz =>
      ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen (cd z hz).tendsCAt
  have eq : (fun t => c.mat (m * P) (f t)) =ᶠ[𝓝 0] fun t => c.mat P (f t) ^ m := by
    filter_upwards [(h1.persists ht).1] with t ht
    exact ht.pow (by intro z; simp only [f, Pi.add_apply, Pi.smul_apply, hp z, hf.periodic z]) hm
  have hd' := (deriv_pow hd (by rw [h0, hn]) m).congr_of_eventuallyEq eq
  refine ⟨dr, fun i hi => ?_⟩
  let a : rows d := ⟨i,hi⟩
  rw [c.dval θ _ _ _ hd' dr a, map_smul, Pi.smul_apply,
    ← c.dval θ P _ r hd dr a, he hi]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')

variable [SiteCore] {φ : Farm} {s : Shell} {r : ℝ}

theorem high (h : Header φ r s) : 600100 ≤ φ.j := by
  upar at h.farm.turf.tower

theorem east_high (h : Header e.farm r s) (hj : e.design.J = e.θ.J) :
    e.farm.j ≤ e.eastDepth := by
  rw [Env.eastDepth, hj]
  upar at h.farm.turf.tower

theorem peri (h : Header φ r s) : Function.Periodic s.e (tx s.P 0) :=
  h.coated.echo.back .f

theorem smooth (h : Header φ r s) : ContDiff ℝ 600100 s.e :=
  (Cyl.contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (h.coated.isCd.contDiffAt hx).contDiffWithinAt) .f).of_le (Nat.cast_le.mpr (high h))

theorem «repeat» [Bank.LoadAPI] [Square.API] [BaseAPI] [Return.API]
    (h : Header φ r s) (hc : c.Holds θ k s) (hm : 0 < m) :
    c.Holds θ k (s.rep m) where
  live := by rw [Shell.rep_P]; exact hc.live.iter (peri h) hm
  neutral := by
    rw [Shell.rep_P, Shell.rep_e, hc.live.pow (peri h) hm, hc.neutral, one_pow]
  armed := by
    rw [Shell.rep_P, Shell.rep_e, hc.live.square_scale (peri h) hm hc.neutral]
    exact hc.armed.smul (Nat.cast_ne_zero.mpr hm.ne')
  inside := by
    unfold Inside
    rw [Shell.rep_rev, Shell.rep_sheet]
    exact hc.inside

/-- The open conditions, for the original period. -/
structure Good (c : Config d) (θ : Turf) (k : ℕ) (P : ℝ) (s : Shell) : Prop where
  period : s.P = P
  inside : Inside s c.prototype
  live : c.Live θ P s.e
  armed : c.mat P s.e = 1 → Armed k (c.square P s.e)

omit [SiteCore] in
theorem Good.finish {t : Site} (he : e.policy = c.policy e.θ k)
    (h : Good c e.θ k P t.shell) {r}
    (hz : (c.device e.θ P).Zero t.e r) :
    e.policy.Supports t ∧ e.policy.Mount t (c.device e.θ P) r := by
  obtain rfl := h.period
  have hn := (c.zero ..).mp hz
  rw [he]
  exact ⟨⟨h.live,hn,h.armed hn,h.inside⟩,rfl⟩

theorem good [HeaderWorld] [HeaderFace] [HeaderStrong] [MarkerAPI] (h : Header φ r s) (hc : c.Holds θ k s)
    {t : Hy Shell} (ht : StrongShell φ uf @t s) :
    Ev (Good c θ k s.P t) := by
  have hg : TendsCOn 600100 uf (fun _ => t.e) s.e eastWindow :=
    fun _ _ => (Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) ht.tends .f _ trivial).of_le
      (Nat.cast_le.mpr (high h))
  obtain ⟨hl,_,hs⟩ := hc.live.persists hg
  filter_upwards [ht.same_P, hc.inside.persist h hc.live.sound.right ht, hl,
    hs.eventually (isOpen_armed.mem_nhds hc.armed)] with _ hp hi hl ha
  exact ⟨hp,hi,hl,fun _ => ha⟩

omit [SiteCore] in
theorem installed (he : e.policy = c.policy e.θ k)
    {s D r} (h : EastMount e s D r) :
    c.Holds e.θ k s.shell ∧ D = c.device e.θ s.P :=
  have ha := And.intro h.supports h.mount
  (show (c.policy e.θ k).Supports s ∧ (c.policy e.θ k).Mount s D r by rwa [← he])

theorem license [HeaderWorld] [HeaderFace] [HeaderStrong] [Bank.LoadAPI] [MarkerAPI]
    [BaseAPI] [Square.API] [Return.API]
    (he : e.policy = c.policy e.θ k) (hj : e.design.J = e.θ.J) :
    PolicyLicense e where
  repeatable hg ha _ hm := by
    rw [he] at ha ⊢
    obtain ⟨_,h⟩ := hg.header
    exact «repeat» h ha hm
  install _ _ := by
    rw [he]
    exact ⟨_, 0, fun _ _ => ⟨rfl,trivial⟩⟩
  valid {s} hg ha {D r} h := by
    have hs := ha
    have hm := h
    rw [he] at ha h
    change c.Holds .. at ha
    obtain (rfl : D = _) := h
    obtain ⟨_,hh⟩ := hg.header
    exact ⟨hs,hm,Finset.disjoint_empty_right _, c.works _ _ ((high hh).trans (east_high hh hj)),
      ha.live, (c.zero ..).mpr ha.neutral, rfl⟩
  transition {s} hg {m} hm _ _ h _ _ h' _ := by
    obtain ⟨hc,rfl⟩ := installed he h
    obtain ⟨_,rfl⟩ := installed he h'
    obtain ⟨_,hh⟩ := hg.header
    rw [show (s.rep m).P = m * s.P from s.shell.rep_P m]
    exact target hc.live hc.neutral hm (peri hh) (fun _ _ => (smooth hh).contDiffAt)
      ((high hh).trans (east_high hh hj))
  drift {s} hg _ _ h {t z} hm hc ht _ _ hz := by
    obtain ⟨ha,rfl⟩ := installed he h
    obtain ⟨_,hh⟩ := hg.header
    have hu := good hh ha (hh.coated.strong_move
      ((hm.and hc).mono fun ⟨hm,h⟩ => by
        obtain ⟨_,h⟩ := h.header
        have hp : t.shell.p = s.shell.p := (congrArg Shell.p hm :)
        exact hp ▸ h.coated.echo)
      (hc.mono fun h => h.header.choose_spec.coated.isCd)
      (fun _ hx => (ht _ hx).of_le (Nat.cast_le.mpr (east_high hh hj))))
    filter_upwards [hu, hm, hz] with _ hu hm hz
    exact Good.finish he (by rwa [hm]) hz

/-! ## Firewall

Use the low norms to ensure the qualitative station properties at
the actual shell. The stronger results are available for the slow proxy,
including control of armor, packet cut and square.

Then work at a **fixed** pair (actual, slow). The coefficients and
wires match on an open buffer around the protected region. This gives
matched stations as in the general barrier argument: the sheet has the
required domain-of-dependence property, so all whole-line spectral
data (the relevant cut and frame, matrix; at neutrality also square)
transfer from proxy to actual.
-/

def Background (c : Config d) (θ : Turf) (P : ℝ) (g : Met) : Prop :=
  Base θ c.γ P 600000 (c.setup P g) (c.u P g) ∧ c.Clear P g

omit [SiteCore] in
set_option synthInstance.maxSize 2048 in
theorem low [BaseAPI] [MarkerAPI] [Bank.SpaceAPI]
    (h : c.Live θ P g) {g' : Hy Met} (hg : Ev (ContDiff ℝ 600100 g'))
    (ht : TendsCOn (1 : ℕ) uf @g' g eastWindow) :
    Ev (Background c θ P g') := by
  have b := h.frame.toBase
  have hz := Bank.load_mem h.sound.pos (fun _ hx => (ht _ hx).contDiffAt)
  have ht := Bank.load_tendsto h.sound.pos ht
  refine (b.weak_persist ?_).and <|
    ht.around.eventually (h.sound.sharp_around le_rfl hz h.clear)
  have reg : Ev (c.Regular P 600000 g') :=
    hg.mono fun hg => h.sound.regular fun _ _ => hg.contDiffAt.of_le (by decide)
  have f : c.u P g' - c.u P g ≺₀g[Iso 1 univ] 1 :=
    Iso_valid.evValid.little_one.mpr fun _ he =>
      ((h.sound.field_sm hz 1).tendsto le_rfl ht _ he).mono fun _ h => h.2
  refine ⟨.of_forall h.sound.no_alloc, reg.mono (·.right), ?_, reg.mono (·.profile),
    reg.mono (·.periodic), f⟩
  -- Non-target settings don't change at all in a marker configuration.
  have eq (g : Met) :
      (fun t x => ((c.setup P g).localS t x).2) = fun t x => (c.prototype.localS t x).2 := by
    funext t x
    rw [Spec.setup, Setup.rebase_localS]
    exact add_zero _
  exact Iso_evValid.zero.congr (.of_forall (by intro; rw [eq, eq, sub_self]))

/-- Protected side in the expansion coordinates, including the horizon. -/
def crown (s : Shell) : Set (V 4) :=
  {z | s.rev.sheet.gap (Cyl.revT z) ≤ 0}

def HasRise (s : Shell) : Prop :=
  IsClosed (crown s) ∧ PB.Rise s.e (PB.pitch shop) (crown s)

omit [SiteCore] in
theorem east_eq {t : Shell} {z : V 4} (h : s.rev.i (Cyl.revT z) = t.rev.i (Cyl.revT z)) :
    s.e z = t.e z := by
  rw [show s.e = Cyl.revMet s.rev.i from Cyl.geP_mirror _,
    show t.e = Cyl.revMet t.rev.i from Cyl.geP_mirror _, Cyl.revMet, Cyl.revMet, h]

variable [PanelAPI]

omit [SiteCore] in
theorem deck_window : deck ⊆ interior eastWindow := by
  let D : Set (V 4) := {z | 0.123 < radF (sp z)}
  have d : D ⊆ eastWindow := fun _ h => mem_eastWindow.mpr (mem_core.mpr (le_of_lt h))
  exact fun _ hz => interior_maximal d
    (isOpen_lt continuous_const (continuous_radF.comp continuous_sp))
    (lt_of_lt_of_le (by norm_num) ((PB.pitchE allowed).mp hz).1)

variable [Bank.LoadAPI] [BaseAPI] [ClipAPI] [LabelAPI] [Lor.LimitAPI] [Lor.PathCalc]

theorem island (h : Header φ r s) (hr : HasRise s) (hp : s.P = P)
    (hb : Background c θ P s.e) :
    Island (panelMet c.γ (c.u P s.e)) (deck ∩ crown s) := by
  subst P
  have e := hb.2.agrees (peri h) (fun _ _ => Cyl.back_symm .f _ _)
  exact hb.1.rising (e.mono (deck_window.trans interior_subset)) hr.1 hr.2

theorem matchesCrown {t : Shell}
    (hs : Header φ r s) (ht : Header φ r t) (hrs : HasRise s) (hrt : HasRise t)
    (g : Good c θ k P s) (hp : t.P = P) (b : Background c θ P t.e)
    (he : t.rev.sheet = s.rev.sheet)
    {K : Set (V 4)} (hk : {z | s.rev.sheet.gap z ≤ 0} ⊆ interior K)
    (ha : EqOn t.rev.i s.rev.i K) :
    Matched θ c.γ P 600000 (deck ∩ crown s)
      (c.setup P s.e) (c.u P s.e) (c.setup P t.e) (c.u P t.e) := by
  have left := g.live.frame.toBase
  have eq : crown t = crown s := by unfold crown; rw [he]
  let V := interior eastWindow ∩ Cyl.revT ⁻¹' interior K
  have ho : IsOpen V :=
    isOpen_interior.inter (isOpen_interior.preimage Cyl.contDiff_revT.continuous)
  refine ⟨left,b.1,island hs hrs g.period ⟨left,g.live.clear⟩,
    eq ▸ island ht hrt hp b, Germ.of_rebase ho ?_ ?_ (SameOn.of_eqOn ?_)⟩
  · exact fun _ hz => ⟨left.locus_deck hz,(g.inside _ hz).le⟩
  · exact fun _ hz => ⟨deck_window hz.1,hk hz.2⟩
  · intro z hz
    have hw := interior_subset hz.1
    rw [c.u_eq (g.period ▸ peri hs) hw, c.u_eq (hp ▸ peri ht) hw]
    exact congrArg c.snap (east_eq (ha.symm (interior_subset hz.2)))

variable [RunAPI] [PDE.FinitePropagation] [Return.API] [Taylor.API] [Square.API]

theorem relay {t : Shell}
    (hs : Header φ r s) (ht : Header φ r t) (hrs : HasRise s) (hrt : HasRise t)
    (g : Good c θ k P s) (hp : t.P = P) (b : Background c θ P t.e)
    (he : t.rev.sheet = s.rev.sheet)
    {K : Set (V 4)} (hk : {z | s.rev.sheet.gap z ≤ 0} ⊆ interior K)
    (ha : EqOn t.rev.i s.rev.i K) :
    Good c θ k P t ∧ c.mat P t.e = c.mat P s.e := by
  have m := matchesCrown hs ht hrs hrt g hp b he hk ha
  have hm : c.mat P s.e = c.mat P t.e := m.action g.live.frame
  refine ⟨⟨hp,?_,⟨g.live.sound,b.2,m.frame g.live.frame,g.live.negative⟩,fun hn => ?_⟩, hm.symm⟩
  · unfold Inside; rw [he]; exact g.inside
  · have hs : c.square P s.e = c.square P t.e :=
      m.square g.live.frame g.live.negative.le (hm.trans hn)
    rw [← hs]
    exact g.armed (hm.trans hn)

variable [HeaderWorld] [HeaderFace] [HeaderStrong] [MarkerAPI] [Bank.SpaceAPI]

theorem fireproof (rise : ∀ {φ r s}, Header φ r s → HasRise s)
    (he : e.policy = c.policy e.θ k) : Fireproof e := by
  intro s D k₀ h _ a g δ z hf _
  obtain ⟨hc,rfl⟩ := installed he h
  have ha := low hc.live (hf.actual_header.mono smooth) hf.low
  have hg := good hf.header hc hf.strong
  have hh : Ev (Good c e.θ k s.P a ∧ c.mat s.P a.e = c.mat s.P g.e) := by
    filter_upwards [hf.slow_header,hf.actual_header,hg,hf.actual_p,ha,hf.sheet_eq,
      hf.shelters,hf.agree] with _ hs ht hg hp ha he hk h
    exact relay hs ht (rise hs) (rise ht) hg (congrArg (fun n => Cyl.shift (n : ℕ)) hp) ha he hk h
  refine ⟨hh.mono fun h => h.1.live, hh.mono fun h i hi => ?_, ?_⟩
  · let j : rows d := ⟨i,hi⟩
    change (c.device e.θ s.P).val a.e z j = (c.device e.θ s.P).val g.e z j
    rw [c.val, c.val, h.2]
  · intro _ _ _ hz t hs _
    filter_upwards [hh,hs,hz] with _ h hs hz
    exact Good.finish he (hs.symm ▸ h.1) (by rwa [Site.e, hs])

public theorem makeLicenseAPI [Geometry.Sheet.BasinAPI] :
    LicenseAPI where
  license := license
  fireproof := fireproof fun h => PB.crown_e h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.East.makeLicenseAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
