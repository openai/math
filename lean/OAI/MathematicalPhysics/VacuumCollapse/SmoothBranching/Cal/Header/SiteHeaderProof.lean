module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SitePorch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import Mathlib.Tactic.ScopedNS

/-!
# What makes a header

Concretize the predicates of `Base`. Proof of the geometric elimination
principles: reading back the I front, using actual as well as fake labels,
global conditions, and how to bring in the stationary test and access.
Cf. X (including Xe, Xc and guards against hole interference).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header

set_option autoImplicit false
noncomputable section

section

open Set Filter Geometry Bichar Cyl
open scoped ContDiff Matrix.Norms.Elementwise

/-- The remaining payload in each of the four predicates. -/
@[expose, instance_reducible]
public def payload : SiteCore where
  farm φ := φ.zone.Proper ∧ Sector.Base φ.rho φ.ok φ.locus
  header φ r s := GlobalFront φ r s ∧ ∃ h src sink κ b k, IFront φ r s h src sink κ b k
  dwells _ r s := Render.Reg (cut r) s.p s.g
  heart φ _ s := Qualified φ.zone s.p s.g ∧ QualifiedAccess φ.zone φ.anchor s.p s.g

attribute [local instance] payload

variable {φ : Farm} {r : ℝ} {s : Shell}

lemma goodFarm (hf : φ.Valid) : φ.zone.Proper ∧ Sector.Base φ.rho φ.ok φ.locus :=
  hf.farm_extra

lemma parts (hs : Header φ r s) :
    GlobalFront φ r s ∧ ∃ h src sink κ b k, IFront φ r s h src sink κ b k :=
  hs.header_extra

variable {h : Sheet} {src sink : ℝ → V 3} {κ : ℝ} {b : V 2} {k : ℝ}

lemma ofPorch (P : Porch φ s) (lo : 0.193 ≤ r) (hi : r ≤ 0.202)
    (w : GlobalFront φ r s) (f : IFront φ r s h src sink κ b k) : Header φ r s :=
  ⟨P.farm, lo, hi, P.p_pos, P.echo, P.echo_f, P.base, P.base_f, P.isCd, P.isCd_f, P.clean,
    w, _, _, _, _, _, _, f⟩

/-! ## Reading back -/

lemma onlyI (f : IFront φ r s h src sink κ b k) :
    h.Only s.i (shell 0 Sector.R \ s.dirty) := by
  intro t e he
  apply f.only_f
  intro u
  exact ((he u).congr fun z hz => (Shell.notMem_dirty.mp hz.2).symm).1.mono sdiff_subset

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

lemma actual (hs : Porch φ s) (f : IFront φ r s h src sink κ b k) :
    h.Pole s.i s.P φ.θ.a src sink κ b k :=
  f.pole_f.laws.congr hs.period_i fun _ _ _ =>
    (Shell.notMem_dirty.mp (f.band.porch_clear f.pole_f.valid hs _ _)).symm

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
  of_front hf hl hr hp hc hb hb' hw _ _ _ _ _ _ f :=
    ofPorch ⟨hc, hf, hp, hb, hb'⟩ hl hr hw f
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
    IFront φ r s s.sheet s.src s.sink s.κ (s.rates φ.θ.a).b s.k := by
  obtain ⟨_, _, _, _, _, _, f⟩ := hs.parts.2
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
  hs.frontI.pole_f.laws.gentle hs.farm.porch_common
    (hs.farm.porch_κ hs.frontI.planned)

lemma poleRep {n : ℕ} (hn : 0 < n) :
    s.sheet.Pole s.i (s.rep n).P φ.θ.a s.src s.sink s.κ (s.rates φ.θ.a).b s.k := by
  rw [Shell.rep_P, ← nsmul_eq_mul]
  exact hs.actualPole.laws.rep hn

variable [Frame.ReadingAPI]

omit hs in
public theorem makeFace [Sector.API] : HeaderFace where
  sector hf := (goodFarm hf).2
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
  pin h := h.frontI.pin_f.congr h.porch_gate_f h.base_f
    ⟨h.frontI.setting_f, h.fakeGentle, h.frontI.only_f⟩ h.porch_gate h.porch_stage_eq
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

lemma restrict_header (hs : Header φ r s)
    {r' : ℝ} (lo : 0.193 ≤ r') (hi : r' ≤ r) :
    Header φ r' s := by
  obtain ⟨w, h, src, sink, κ, b, k, f⟩ := hs.parts
  have w' : GlobalFront φ r' s :=
    { w with freq_e := w.freq_e.subset fun _ hx => ⟨hx.1, hx.2.trans hi⟩ }
  have margin : 0.182 ≤ r' := le_trans (by norm_num) lo
  have g := hs.base_f.gate hs.porch.live_f ⟨margin, hi.trans hs.porch_range.2⟩
  have f' : IFront φ r' s h src sink κ b k :=
    { f with
      cone := f.cone.shrink g hi (hs.farm.rho_lt.trans_le (le_trans (by norm_num) lo))
      pin_f := f.pin_f.shrink g hi ((goodFarm hs.farm).2.zone_before margin) }
  exact ofPorch hs.porch lo (hi.trans hs.r_hi) w' f'

public theorem makeWorld [Sheet.PoleAPI] [Pin.RootsAPI] : HeaderWorld where
  world hs := hs.parts.1
  damped hs := hs.parts.1.ma.damped hs.farm.maSlack
  live hs := hs.porch.live
  live_f hs := hs.porch.live_f
  pinZone hf := ⟨(goodFarm hf).1.compact, fun _ hx => (goodFarm hf).1.subset hx⟩
  unpinned hf := (goodFarm hf).1.unpinned
  edgeSetup hs := hs.porch.edge
  mono hs lo hi := restrict_header hs lo hi
  rep {φ r s e n} hs he hn := by
    obtain ⟨w, h, src, sink, κ, b, k, f⟩ := hs.parts
    have w' : GlobalFront φ r (s.rep n) :=
      { w with
        egood := by
          rw [Shell.rep_P]
          cases hp : φ.pinned
          · rw [show φ.K = ∅ from ((goodFarm hs.farm).1.unpinned hp).1]
            exact EGood_empty
          · exact w.egood.repeated (he hp) hs.porch.period_e hn
        unpinned := fun hp => by
          rw [Shell.rep_P]
          have hu := w.unpinned hp
          exact ⟨hu.strict, hu.bounds,
            (w.stable hp).repeat hs.porch.edge hu.strict hu.objective _ hn⟩ }
    have pole : h.Pole s.fi (s.rep n).P φ.θ.a src sink κ b k := by
      rw [Shell.rep_P, ← nsmul_eq_mul]
      exact f.pole_f.laws.rep hn
    have f' : IFront φ r (s.rep n) h src sink κ b k :=
      { f with pole_f := pole, setting_f := { f.setting_f with periodic := pole.periodic } }
    exact ofPorch (hs.porch.rep hn) hs.r_lo hs.r_hi w' f'

/-! ## Bridge to the playback equations, and to the access test -/

section Bridge
open scoped Ultra.UPar

lemma decrease [HeaderWorld] (h : Dwells φ r s) {r' : ℝ} (hl : 0.193 ≤ r') (hr : r' ≤ r) :
    Dwells φ r' s :=
  have hp : 0 < r' := lt_of_lt_of_le (by norm_num) hl
  ⟨h.header.mono hl hr, Render.Reg.mono h.dwells_extra
    (.inl ⟨⟨cut_pos _, cut_lt_one hp⟩, cut_pos _, cut_lt_one (hp.trans_le hr)⟩) <|
    cut_strictMonoOn.monotoneOn hp (hp.trans_le hr) hr⟩

lemma low_cost (φ : Farm) : (φ.zone.U : ℕ∞ω) ≤ φ.j := by
  exact_mod_cast (show φ.zone.U ≤ φ.j by unfold Zone.U Farm.j Farm.θ; omega)

lemma stage_of [HeaderWorld] (h : Dwells φ r s) :
    Stage φ.zone s.p s.g :=
  have cd := h.header.isCd
  have cd₀ : IsCd φ.zone.θ.M s.g := cd.of_le (by
    exact_mod_cast (show φ.zone.θ.M ≤ φ.j by unfold Farm.j Farm.θ; omega))
  ⟨⟨(decrease h le_rfl h.header.r_lo).dwells_extra, cd₀,
    h.header.damped, h.header.base, h.header.flash, h.header.room⟩,
    cd.of_le (low_cost _), h.header.healthy,
    fun hp => (h.header.world.unpinned hp).strict⟩

variable [Render.UpgradeAPI]

lemma repeat_station [HeaderWorld] (h : Dwells φ r s) {e : Phase}
    (he : φ.pinned = true → Tangency φ.zone s.p s.g e)
    {n : ℕ} (hn : 0 < n) : Dwells φ r (s.rep n) :=
  ⟨h.header.rep he hn, Render.Reg.of_dvd h.dwells_extra (mul_pos h.header.p_pos hn)
    (dvd_mul_right ..)⟩

variable [HeaderStrong] {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {t : ι → Shell}

lemma keep_station (h : Dwells φ r s) (ht : StrongShell φ l t s) :
    ∀ᶠ i in l, Render.Vac (cut r) (t i).g → Dwells φ r (t i) := by
  have reg : Render.Reg (cut r) s.p s.g := h.dwells_extra
  obtain ⟨ε, hp, hs⟩ := reg.stable
  have e : ∀ᶠ i in l, (t i).g 0 = 0 ∧ Echo s.p (t i).g := by
    filter_upwards [ht.coated, ht.same] with i hc he
    exact ⟨hc.isCd.at_zero, he ▸ hc.echo⟩
  have hk : Render.coreLevel ≤ φ.j := by
    rw [Render.coreLevel_eq, Render.baseLevel_eq]
    upar at h.header.farm.turf.tower
  have b := (cdGauge_tendsto_iff_echo reg.hp e reg.cd reg.echo).mpr
    (fun x hx => (ht.tends x hx).of_le (by exact_mod_cast hk))
  filter_upwards [h.header.strong ht, ht.same, e, b ε hp] with i hh hs' he hb hv
  exact ⟨hh, show Render.Reg (cut r) (t i).p (t i).g from hs' ▸ hs he.2 hb hv⟩

variable [HeaderWorld] [AccessAPI]

lemma keep_heart (h : Heart φ r s) (ht : StrongShell φ l t s) :
    ∀ᶠ i in l, Render.Vac (cut r) (t i).g → Qualified φ.zone (t i).p (t i).g → Heart φ r (t i) := by
  apply (eventually_inf_principal (s := {i | Render.Vac (cut r) (t i).g})).mp
  let l' := l ⊓ 𝓟 {i | Render.Vac (cut r) (t i).g}
  have hv : ∀ᶠ i in l', Render.Vac (cut r) (t i).g := mem_inf_of_right (by simp)
  have he : ∀ᶠ i in l', Dwells φ r (t i) :=
    hv.mp ((keep_station h.dwells ht).filter_mono inf_le_left)
  have hp := ht.same.filter_mono (show l' ≤ l from inf_le_left)
  have ho : ∀ᶠ i in l', Output φ.zone s.p (t i).g := by
    filter_upwards [he, hp] with i hd hp
    exact hp ▸ (stage_of hd).output
  have hz := (goodFarm h.header.farm).1
  have ha := (stage_of h.dwells).local_qualifiedAccess hz φ.anchor h.heart_extra.1 ho
    (fun x hx => ((ht.tends x hx).of_le (low_cost _)).reindex (tendsto_id'.mpr inf_le_left))
  filter_upwards [ha, he, hp] with i ha hd hp hr
  refine ⟨hd, hr, ?_⟩
  rw [hp] at hr ⊢
  exact (ha hr).mp h.heart_extra.2

public theorem makeBridge : SiteBridge where
  valid_iff := ⟨fun h => h.farm_extra,
    fun h => ⟨h.1.valid, h.2.pos, h.2.small, h⟩⟩
  dwells_iff := ⟨fun h => ⟨h.header, h.dwells_extra⟩, fun h => ⟨h.1, h.2⟩⟩
  heart_iff := ⟨fun h => ⟨h.dwells, h.heart_extra⟩, fun h => ⟨h.1, h.2⟩⟩
  stage := stage_of
  dwells_mono h hl hr := decrease h hl hr
  dwells_rep h ht hn := repeat_station h ht hn
  heart_rep {φ r s} _ h hn := by
    have hz := (goodFarm h.header.farm).1
    obtain ⟨e, ht⟩ := Qualified.tangent h.heart_extra.1
    have st := stage_of h.dwells
    exact ⟨repeat_station h.dwells ht hn,
      Qualified.repeat_qualified h.heart_extra.1 hz st hn,
      QualifiedAccess.repeat_qualifiedAccess h.heart_extra.2 hz st ht hn⟩
  dwells_strong h ht := by
    obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
    exact (keep_station h ht).filter_mono hle
  heart_strong h ht := by
    obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
    exact (keep_heart h ht).filter_mono hle

end Bridge

end

/-! ## Ray labels without spoiling the past -/

section

open Set Filter Geometry Bichar Cyl
open scoped Topology

variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
include hs

lemma pt_clear (t : ℝ) (x : V 3) : s.sheet.pt t x ∉ s.dirty :=
  hs.front.band.porch_clear hs.front.pole_f.valid hs.porch _ _

lemma step_same : s.sheet.step s.i = s.sheet.step s.fi := by
  funext t x u
  have v := hs.front.pole_f.valid
  have h : Through s.fi s.dirtyᶜ t (s.sheet.phase t x) u :=
    ⟨v.lives t x u, fun _ _ => by
      rw [← pRay_fst, v.invariant]
      exact hs.pt_clear _ _⟩
  unfold Sheet.step
  rw [pRay_fst, pRay_fst, (h.congr fun z hz => Shell.notMem_dirty.mp hz).2]

variable [Sheet.LabelAPI] {t : ℝ} {e : Phase}

lemma deep_clean (a : s.sheet.Approaches s.fi t e) :
    ∀ᶠ q in atBot ×ˢ 𝓝 (t, e),
      tx q.1 (ray s.fi q.2.1 q.2.2 q.1).1 ∉ s.dirty := by
  have h := continuous_rad.continuousAt.tendsto.comp (hs.arena_f.labeling.track a).tendsto.fst_nhds
  have small : rad (0 : Phase).1 < 0.01 := by norm_num
  filter_upwards [h.eventually (gt_mem_nhds small),
    tendsto_fst.eventually (eventually_le_atBot 0)] with ⟨u, t', e'⟩ hall hu
  let x := s.sheet.labelAt s.fi t' e' u
  have far : 0.0995 < rad (s.sheet.phase u x).1 := by
    rw [hs.front.pole_f.valid.rad_phase]
    exact (hs.front.band _ _).1
  change u ≤ 0 at hu
  have pk := hs.κ_pos
  have he : 1 ≤ Real.exp (0.7 * s.κ * -u) :=
    Real.one_le_exp (mul_nonneg (by positivity) (neg_nonneg.mpr hu))
  change rad (Real.exp (0.7 * s.κ * -u) •
    ((pRay s.fi t' e' u).1 - (s.sheet.phase u x).1)) < 0.01 at hall
  rw [rad_smul, abs_of_pos (Real.exp_pos _), pRay_fst, rad_sub_comm] at hall
  apply hs.notMem_dirty
  rw [sp_tx]
  have hsmall := ((le_mul_of_one_le_left (rad_nonneg _) he).trans_lt hall)
  linarith only [rad_sub_rad_le (s.sheet.phase u x).1 (ray s.fi t' e' u).1,
    hs.farm.rho_lt, far, hsmall]

lemma change_label (a : s.sheet.Approaches s.fi t e)
    (hc : ∀ u ≤ t, tx u (ray s.fi t e u).1 ∉ s.dirty) :
    s.sheet.Approaches s.i t e ∧ s.sheet.label s.i t e = s.sheet.label s.fi t e := by
  have h := hs.arena_f.labeling.agree (hs.setting.labeling hs.gentle)
    (fun _ _ => Shell.notMem_dirty.mp (hs.pt_clear _ _))
    a (fun _ hu => Shell.notMem_dirty.mp (hc _ hu))
  exact ⟨h.1, h.2.1⟩

lemma cleanPast (a : s.sheet.Approaches s.fi t e)
    (hc : ∀ u ≤ t, tx u (ray s.fi t e u).1 ∉ s.dirty) :
    Unspoiled s t e := by
  have segment (u : ℝ) (hu : u ≤ t) : Through s.fi s.dirtyᶜ t e u :=
    ⟨a.lives _ hu, fun _ hv => hc _ ((uIcc_of_ge hu) ▸ hv : _ ∈ Icc u t).2⟩
  refine ⟨(hs.change_label a hc).1, a, fun u hu => ?_, ?_⟩
  · obtain ⟨b, eq⟩ := (segment u hu).congr fun _ hz => Shell.notMem_dirty.mp hz
    exact ⟨b.finish, eq⟩
  -- For nearby rays split off the far tail; for the remaining finite
  -- segment we have openness of "through" in the clean region.
  obtain ⟨_, lo, _, near, tail⟩ := eventually_prod_iff.mp (hs.deep_clean a)
  obtain ⟨u, hu⟩ := eventually_atBot.1 (lo.and (eventually_le_atBot t))
  have mid : ∀ᶠ q in 𝓝 (t, e), Through s.fi s.dirtyᶜ q.1 q.2 u :=
    have hf : Tendsto (fun q => (q.1, q.2, u)) (𝓝 (t, e)) (𝓝 (t, e, u)) :=
      continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds tendsto_const_nhds)
    hf.eventually
      ((segment u (hu u le_rfl).2).eventually s.isClosed_dirty.isOpen_compl)
  filter_upwards [hs.arena_f.labeling.approaches_open.mem_nhds a, near, mid]
    with q aq nq mq
  apply (hs.change_label aq ?_).2
  intro v hv
  rcases le_total v u with h|h
  · exact tail (hu v h).1 nq
  · exact mq.mem v (Icc_subset_uIcc' ⟨h, hv⟩)

open Geometry.Sector

/-! ### Application to the entry of a sector probe -/

section

variable [Sheet.BasinAPI] [DiskPastAPI] [ChangeAPI]

lemma clean_entry {f : Met} {q : ℝ}
    (hp : Probe φ.rho r s.g s.sheet f t q e) :
    Unspoiled s t (enter s.g t q e) := by
  let a := enter s.g t q e
  have small : rad a.1 ≤ 0.114 := hp.small.le
  have ne : a.2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' hp.through.lives.finish.2
  -- Follow the actual entry ray to its past in the inner disk.
  let D := shell 0 0.114
  have disk (u : ℝ) (hu : u ≤ t) : Through s.i D t a u :=
    DiskPastAPI.disk_past (hs.porch.setup_i (by norm_num)) small ne hu
  have sub : D ⊆ inside :=
    fun _ hz => inside_117 (hz.2.trans (by norm_num))
  have dom : ofI '' D ⊆ stage r := by
    rintro _ ⟨z, hz, rfl⟩
    apply before_subset
    apply tube_before (rho := 0.114) hs.porch_gate.large
      (lt_of_lt_of_le (by norm_num) hs.r_lo)
    exact ⟨ofI_mem _, by rw [mem_ofPred, toI_ofI]; exact hz.2⟩
  have ra : resize t a = ray (met s.g) q e (slice t) := by
    simp [resize, a, enter, inPhase, Real.exp_neg, smul_smul]
  have clean (u : ℝ) (hu : u ≤ t) : tx u (ray s.i t a u).1 ∉ s.dirty := by
    have thu := disk u hu
    have ht := (through_resize hs.porch.live sub).mpr thu
    rw [ra] at ht
    have hit := hp.through.trans (ht.mono dom)
    have eq : tx (qTime u) (ray (met s.g) q e (qTime u)).1 =
        ofI (tx u (ray s.i t a u).1) := by
      rw [inside_place (sub thu.finish), tx_zero, sp_tx, ← hp.through.lives.comp hit.lives, ← ra]
      change tx _ (ray _ (qTime t) _ _).1 = _
      rw [ray_resize hs.porch.live sub thu]
      rfl
    have avoids := hp.avoids hit
    rw [eq] at avoids
    apply hs.notMem_dirty
    exact le_of_not_gt fun h => avoids ⟨ofI_mem _, by rw [mem_ofPred, toI_ofI]; exact h.le⟩
  -- The fake thus sees exactly the same past.
  refine hs.cleanPast
    (hs.arena_f.approaches _ (small.trans (by norm_num [R])) ne)
    (fun u hu => ?_)
  have seg : Through s.i s.dirtyᶜ t a u :=
    ⟨(disk u hu).lives, fun _ hv => clean _ ((uIcc_of_ge hu) ▸ hv : _ ∈ Icc u t).2⟩
  exact (seg.congr fun _ hz => (Shell.notMem_dirty.mp hz).symm).1.finish

lemma entry_eq {f : Met} {q : ℝ}
    (hp : Probe φ.rho r s.g s.sheet f t q e) :
    fderiv ℝ (s.sheet.label s.i t ∘ enter s.g t q) e =
    fderiv ℝ (s.sheet.label s.fi t ∘ enter s.g t q) e := by
  have h0 : Tendsto (fun e' => (q, e', slice t)) (𝓝 e) (𝓝 (q, e, slice t)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have h := ((Bichar.good (met s.g)).continuousAt_flowMap
    (p := (q, e, slice t)) hp.through.lives).tendsto.comp h0
  change ContinuousAt (fun e' => ray (met s.g) q e' (slice t)) e at h
  have hc : ContinuousAt (enter s.g t q) e :=
    ((continuousAt_const (y := Real.exp t)).smul h.fst).prodMk
      ((continuousAt_const (y := Real.exp (-t))).smul h.snd)
  exact ((hs.clean_entry hp).label_germ.comp_tendsto hc).fderiv_eq

omit hs in
public theorem makePast : HeaderPast where
  step_eq := step_same
  unspoiled h := h.cleanPast
  entry h := h.clean_entry
  probe_actual h := by
    constructor
    · intro hp
      exact { hp with rank := by rw [h.entry_eq hp]; exact hp.rank }
    · intro hp
      exact { hp with rank := by rw [← h.entry_eq hp]; exact hp.rank }

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.Header.payload SmoothBranching.Cal.Header.makeIntro
  SmoothBranching.Cal.Header.makeFace SmoothBranching.Cal.Header.makeWorld SmoothBranching.Cal.Header.makeBridge
  SmoothBranching.Cal.Header.makePast

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header
