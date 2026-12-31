module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRenderFace

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header

/-!
# What makes a header

Concretize the predicates of `Base`. Proof of the geometric elimination
principles: reading back both fronts and the resulting course geometry.
-/

set_option autoImplicit false
noncomputable section

section
open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar Branching.Cyl SmoothBranching.Cyl
open scoped ContDiff Matrix.Norms.Elementwise

/-- The remaining payload in each predicate. -/
@[expose, instance_reducible]
public def payload : SiteCore where
  header φ _ s := PrismWard s.g ∧ HostSide φ s ∧ HostSide φ s.rev
  dwells _ r s := Render.Reg (cutAll r) s.p s.g

attribute [local instance] payload

variable {φ : Farm} {r : ℝ} {s : Shell}

lemma parts (hs : Header φ r s) :
    PrismWard s.g ∧ HostSide φ s ∧ HostSide φ s.rev :=
  hs.header_extra

lemma side (hs : Header φ r s) : HostSide φ s := hs.parts.2.1

variable {h : Sheet} {src sink : ℝ → V 3} {κ : ℝ} {b : V 2} {k : ℝ}

lemma ofPorch (farm : φ.Valid) (lo : 0.193 ≤ r) (hi : r ≤ 0.202)
    (hp : 0 < s.p) (P : Coated φ s) (w : PrismWard s.g)
    (f : HostSide φ s) (f' : HostSide φ s.rev) : Header φ r s :=
  ⟨farm, lo, hi, hp, P.echo, P.echo_f, f.base, f.base_f, P.isCd, P.isCd_f, P.clean, P.clean_rev,
    w, f, f'⟩

/-! ## Reading back -/

lemma onlyI (f : IFront φ s h src sink κ b k) :
    h.Only s.i (shell 0 Sector.R \ s.dirty) := by
  intro t e he
  apply f.only_f
  intro u
  have hc := (he u).congr fun _ hz =>
    ((Shell.notMem_dirty (hz.1.2.trans (by norm_num [Sector.R]))).mp hz.2).symm
  exact hc.1.mono sdiff_subset

/-- Read off a sheet uniquely: compared to another sheet in the band, all
of that sheet's rays are trapped in the indicated region. -/
lemma read_only (hs : Porch φ s) {g : Met} (ho : h.Only g (shell 0 Sector.R \ s.dirty))
    (hv : h.Valid g) (hb : IBand h) :
    readSheet g = h ∧ ∀ a : Sheet, a.Valid g → IBand a → a = h := by
  suffices H : ∀ a : Sheet, a.Valid g → IBand a → a = h from
    have b : (readSheet g).Valid g ∧ IBand (readSheet g) :=
      Classical.epsilon_spec (show ∃ a : Sheet, a.Valid g ∧ IBand a from ⟨h, hv, hb⟩)
    ⟨H _ b.1 b.2, H⟩
  intro a va ba
  apply va.canonical.ext hv.canonical
  intro t x _
  have d : h.defect t (normed (a.phase t x)) = 0 := by
    apply ho
    intro u
    refine ⟨va.lives t x u, fun v _ => ?_⟩
    rw [← pRay_fst, va.invariant]
    exact ⟨ba.porch_pt va _ _, ba.porch_clear va hs _ _⟩
  rw [normed_eq (va.unit ..), Sheet.defect, sub_eq_zero, va.angle_phase,
    va.state_phase, hv.canonical] at d
  exact d

lemma read_κ {a : ℕ} (p : s.sheet.Pole s.i s.P a s.src s.sink κ b k) :
    s.κ = κ := by
  rw [Shell.κ, p.m_src, Real.log_exp, mul_div_cancel_right₀ _ p.periodic.pos.ne']

lemma read_k {a : ℕ} (p : s.sheet.Pole s.i s.P a s.src s.sink κ b k) :
    s.k = k := by
  rw [Shell.k, p.m_sink, Real.log_exp, mul_div_cancel_right₀ _ p.periodic.pos.ne']

section

variable [Sheet.PoleAPI]

lemma actual (hs : Porch φ s) (f : IFront φ s h src sink κ b k) :
    h.Pole s.i s.P φ.θ.a src sink κ b k :=
  f.pole_f.laws.congr hs.period_i fun _ _ _ =>
    ((Shell.notMem_dirty
      ((f.band.porch_pt f.pole_f.valid _ _).2.trans (by norm_num [Sector.R]))).mp
      (f.band.porch_clear f.pole_f.valid hs _ _)).symm

lemma orbits {a : ℕ} (p : s.sheet.Pole s.i s.P a src sink κ b k) :
    s.src = src ∧ s.sink = sink := by
  have hx : ∃ q, s.sheet.Orbit s.i q ∧ ∀ t, 0 < q t 0 :=
    ⟨src, p.ns.sourcePole.orbit, fun t => (pole_signs p t).1⟩
  have hy : ∃ q, s.sheet.Orbit s.i q ∧ ∀ t, q t 0 < 0 :=
    ⟨sink, p.ns.sinkPole.orbit, fun t => (pole_signs p t).2⟩
  obtain ⟨x, xp⟩ := Classical.epsilon_spec hx
  obtain ⟨y, yn⟩ := Classical.epsilon_spec hy
  exact ⟨p.laws.eq_src x (fun t => (xp t).le), p.laws.eq_sink y fun t => (yn t).le⟩

variable [Frame.ReadingAPI]

lemma rate_read {a : ℕ} (p : s.sheet.Pole s.i s.P a s.src s.sink κ b k) :
    Frame.Red a s.P s.i (s.red 0) (s.rates a) ∧ (s.rates a).κ = κ ∧ (s.rates a).b = b := by
  obtain ⟨spin, h⟩ := p.laws.red
  rw [show s.rates a = (κ, b, spin) from h.facts.read_eq]
  exact ⟨h, rfl, rfl⟩

public theorem makeIntro : HeaderIntro where
  of_front := ofPorch
  identify {φ r s} hs h src sink κ b k f := by
    have p := actual hs.porch f
    obtain rfl : s.sheet = h := (read_only hs.porch (onlyI f) p.valid f.band).1
    obtain ⟨rfl, rfl⟩ := orbits p
    exact ⟨rfl, rfl, rfl, read_κ p, (rate_read p).2.2, read_k p⟩

end

/-! ## The actual and fake I geometries -/

section

variable [HeaderIntro] (hs : Header φ r s)
include hs

lemma frontI :
    IFront φ s s.sheet s.src s.sink s.κ (s.rates φ.θ.a).b s.k := by
  obtain ⟨_, _, _, _, _, _, f⟩ := hs.side.front
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs.identify f
  exact f

lemma fakeRead :
    readSheet s.fi = s.sheet ∧ ∀ a : Sheet, a.Valid s.fi → IBand a → a = s.sheet :=
  read_only hs.porch
    (fun t e he => hs.frontI.only_f t e (fun u => (he u).mono sdiff_subset))
    hs.frontI.pole_f.valid hs.frontI.band

variable [Sheet.PoleAPI]

lemma actualPole :
    s.sheet.Pole s.i s.P φ.θ.a s.src s.sink s.κ (s.rates φ.θ.a).b s.k :=
  actual hs.porch hs.frontI

lemma fakeGentle : s.sheet.Gentle s.fi (-1) s.κ :=
  hs.frontI.gentle hs.porch

lemma poleRep {n : ℕ} (hn : 0 < n) :
    s.sheet.Pole s.i (s.rep n).P φ.θ.a s.src s.sink s.κ (s.rates φ.θ.a).b s.k := by
  rw [Shell.rep_P, ← nsmul_eq_mul]
  exact hs.actualPole.laws.rep hn

variable [Frame.ReadingAPI]

omit hs in
public theorem makeFace [HeaderWorld] [Rig.Geo.API] [DiskPastAPI] [PRS.Course.API] : HeaderFace where
  sector hf := ⟨hf.rho_pos, hf.rho_lt, continuous_const, fun _ _ _ _ _ _ => zero_lt_one,
    isCompact_empty, fun _ hx => hx.elim⟩
  front := frontI
  setting h := ⟨h.actualPole.valid, h.actualPole.periodic,
    h.frontI.setting_f.facing, h.frontI.setting_f.inside,
    h.porch.setup_i (by norm_num [Sector.R]),
    fun _ _ => (h.cd_i.of_le h.farm.porch_three).contDiffAt⟩
  only h := onlyI h.frontI
  pole h := h.actualPole
  frame_red h := (rate_read h.actualPole).1
  rates_κ h := (rate_read h.actualPole).2.1
  periodic_src h := h.actualPole.laws.periodic_src
  periodic_sink h := h.actualPole.laws.periodic_sink
  gentle h := h.actualPole.laws.gentle h.farm.porch_common
    (h.farm.porch_κ h.frontI.planned)
  gentle_f h := h.fakeGentle
  strict h := h.actualPole.laws.strict h.farm.porch_strict
  strict_f h := h.frontI.pole_f.laws.strict h.farm.porch_strict
  cone {φ r s} h := by
    refine Rig.Geo.API.cone h.course.toBasic h.track ?_ h.farm.rho_lt ⟨h.r_lo, h.r_hi⟩
    have e : PRS.Flight.sheet s.f true = s.rev.sheet :=
      h.rev.frontI.sheet_eq h.rev.porch
    exact fun t x => e ▸ (h.rev.frontI.band t x).2
  readSheet_fake h := h.fakeRead.1
  sheet_unique h := (read_only h.porch (onlyI h.frontI) h.actualPole.valid h.frontI.band).2
  sheet_unique_f h := h.fakeRead.2
  rep_κ h _ hn := read_κ (h.poleRep hn)
  rep_k h _ hn := read_k (h.poleRep hn)
  rep_rates h _ hn := by
    rw [Shell.rates, Shell.rep_P, ← nsmul_eq_mul]
    exact ((rate_read h.actualPole).1.facts.nsmul hn).facts.read_eq

end

/-! ## World conditions -/

lemma reversed (hs : Header φ r s) : Header φ r s.rev :=
  ofPorch hs.farm hs.r_lo hs.r_hi hs.p_pos hs.coated.rev (hs.parts.1.rev true)
    hs.parts.2.2 (by rw [Shell.rev_rev]; exact hs.side)

lemma repSide [Sheet.PoleAPI] (hs : HostSide φ s) {n : ℕ} (hn : 0 < n) :
    HostSide φ (s.rep n) := by
  refine ⟨hs.base, hs.base_f, hs.ma, ?_, hs.track⟩
  obtain ⟨h, src, sink, κ, b, k, f⟩ := hs.front
  have pole : h.Pole s.fi (s.rep n).P φ.θ.a src sink κ b k := by
    rw [Shell.rep_P, ← nsmul_eq_mul]
    exact f.pole_f.laws.rep hn
  exact ⟨_,_,_,_,_,_,
    { f with pole_f := pole, setting_f := { f.setting_f with periodic := pole.periodic } }⟩

lemma center (hs : Header φ r s) : PRS.Flight.Track s.f false 0 :=
  hs.side.track 0 (by simpa using hs.farm.rho_pos.le)

public theorem makeWorld [Sheet.PoleAPI] [DiskPastAPI] [PRS.Course.API] : HeaderWorld where
  world hs := ⟨hs.side.ma, hs.parts.1,
    course_of hs.porch hs.reversed.porch hs.side.front hs.reversed.side.front
      hs.center hs.reversed.center,
    hs.side.track⟩
  damped hs := hs.side.ma.damped
    ((div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans hs.farm.maSlack)
  live hs := hs.porch.live
  live_f hs := hs.porch.live_f
  reach hs lo hi := { hs with r_lo := lo, r_hi := hi }
  rep hs hn :=
    have p := hs.porch.rep hn
    ofPorch hs.farm hs.r_lo hs.r_hi p.p_pos p.toCoated hs.parts.1
      (repSide hs.side hn) (repSide hs.reversed.side hn)
  rev := reversed

/-! ## Bridge to playback -/

section Bridge
open scoped SmoothBranching.Ultra.UPar

lemma core (farm : φ.Valid) : Render.coreLevel ≤ φ.j := by
  rw [Render.coreLevel_eq, Render.baseLevel_eq]
  upar at farm.turf.tower

variable [Render.UpgradeAPI]
variable [HeaderStrong] {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {t : ι → Shell}

lemma keep_station (h : Dwells φ r s) (ht : StrongShell φ l t s) :
    ∀ᶠ i in l, Render.Vac (cutAll r) (t i).g → Dwells φ r (t i) := by
  have reg : Render.Reg (cutAll r) s.p s.g := h.dwells_extra
  obtain ⟨ε, hp, hs⟩ := reg.stable
  have e : ∀ᶠ i in l, (t i).g 0 = 0 ∧ Echo s.p (t i).g := by
    filter_upwards [ht.coated, ht.same] with i hc he
    exact ⟨hc.isCd.at_zero, he ▸ hc.echo⟩
  have hk := core h.header.farm
  have b := (cdGauge_tendsto_iff_echo reg.hp e reg.cd reg.echo).mpr
    (fun x hx => (ht.tends x hx).of_le (by exact_mod_cast hk))
  filter_upwards [h.header.strong ht, ht.same, e, b ε hp] with i hh hs' he hb hv
  exact ⟨hh, show Render.Reg (cutAll r) (t i).p (t i).g from hs' ▸ hs he.2 hb hv⟩

public theorem makeBridge [HeaderWorld] [EAlg.CovarianceAPI] : SiteBridge where
  dwells_iff := ⟨fun h => ⟨h.header, h.dwells_extra⟩, fun h => ⟨h.1, h.2⟩⟩
  dwells_reach h lo hi :=
    ⟨h.header.reach lo hi, Render.Reg.at_full h.dwells_extra (cutAll_pos _) (cutAll_pos _)⟩
  dwells_rev h :=
    ⟨h.header.rev, Render.Reg.face_reg (b := true) h.dwells_extra (cutAll_pos _)
      (h.header.rev.damped.of_le (core h.header.farm))⟩
  dwells_rep h hn :=
    ⟨h.header.rep hn, Render.Reg.of_dvd h.dwells_extra (mul_pos h.header.p_pos hn)
      (dvd_mul_right ..)⟩
  dwells_strong h ht := by
    obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
    exact (keep_station h ht).filter_mono hle

end Bridge

end

/-! ## Actual and fake sheet steps -/

section
open SmoothBranching

open Set SmoothBranching.Geometry SmoothBranching.Bichar Branching.Cyl SmoothBranching.Cyl

public theorem makePast [SiteCore] [HeaderFace] : HeaderPast where
  step_eq {φ r s} hs := by
    funext t x u
    have v := hs.front.pole_f.valid
    have h : Through s.fi (shell 0 Sector.R \ s.dirty) t (s.sheet.phase t x) u :=
      ⟨v.lives t x u, fun _ _ => by
        rw [← pRay_fst, v.invariant]
        exact ⟨hs.front.band.porch_pt v _ _, hs.front.band.porch_clear v hs.porch _ _⟩⟩
    have eq := (h.congr fun _ hz =>
      (Shell.notMem_dirty (hz.1.2.trans (by norm_num [Sector.R]))).mp hz.2).2
    unfold Sheet.step
    rw [pRay_fst, pRay_fst, eq]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.Header.payload Stabilization.Branching.Cal.Header.makeIntro
  Stabilization.Branching.Cal.Header.makeFace Stabilization.Branching.Cal.Header.makeWorld Stabilization.Branching.Cal.Header.makeBridge
  Stabilization.Branching.Cal.Header.makePast

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header
