module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.MGScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.SkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.Cert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Bloom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Gate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Single
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Strokes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Hessian

/-!
# AF last-cut witness

ADk, ADl; the outgoing singular comparison in the tangent theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false

noncomputable section
section

open Set Filter
open scoped Topology ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ## The reading convention

Let's first tie the definition to `Box.last`. Besides the through-cut
chart in the definition, this only uses the calibration properties on the
given AF leg.
-/

namespace Leg

/-- In static calibration we read the cut at angular-dependent time
`Box.last`. These points are exactly the last cut of the sky (no assertion
of common parametrizations). -/
public theorem Witness.Valid.last_cut {k : ℕ} {l : Leg} {j : ℕ∞ω} {w : Witness}
    (hw : w.Valid l) (hl : l.Valid k) (cal : l.box.FoldCalibration j) :
    (fun x : V 3 => w.φ (l.box.cut (l.box.last x) x)) '' {x | rad x = 1} =
      range (fun θ => w.sky.e (w.sky.cut w.B θ, θ)) := by
  rw [← hw.cut]
  apply Subset.antisymm
  · rintro _ ⟨x, (hx : rad x = 1), rfl⟩
    have h := rad_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
    have runs := (cal.runs_iff h).mpr (Ioo_subset_Icc_self (cal.last_between h))
    have hk := runs.2.2 _ (right_mem_Icc.mpr runs.1)
    exact ⟨_, ⟨⟨hk, (cal.last_iff h runs).mpr rfl⟩, (cal.onScri h runs).1⟩, rfl⟩
  · rintro _ ⟨p, ⟨⟨hk, hz⟩, hΩ⟩, rfl⟩
    have nondeg : fderiv ℝ l.box.c.Ω p ≠ 0 := by
      intro he
      have hp : (fun i => pd i l.box.c.Ω p) = 0 := by
        funext i
        rw [pd, he]; rfl
      have h := (hl.box.shape.scri hk hΩ).1
      rw [Coord.gradUp, hp, Matrix.mulVec_zero] at h
      exact lt_irrefl _ h
    obtain ⟨u, x, hx, runs, rfl⟩ := cal.cover hk hΩ nondeg
    have when := (cal.last_iff hx runs).mp hz
    have rim : l.box.rim (dir x) = l.box.rim x := by simp only [Box.rim, dir_dir]
    have last : l.box.last (dir x) = l.box.last x := by
      unfold Box.last Box.Runs Box.cut
      rw [rim]
    exact ⟨dir x, rad_dir hx, congrArg w.φ (by rw [last, when, Box.cut, rim]; rfl)⟩

end Leg

open World

/-! ## Recognizing the last cut in a successful world

Suppose we can map the calibrated box into a world, landing on the
nonpositive side of the strip, with the zero level corresponding to
the box's exit face. Suppose it covers Scri there. Then the pre-region
description identifies the last cut: indeed, on every generator the sign
of the strip level is exactly the sign of the optical label. -/

section

variable {w : Workspace} {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
  (hs : w.IsStrip G.toRadGraph F s)
include hs

lemma upper_pre {x : w.N} (hx : x ∈ w.Upper) :
    x ∈ w.preA G s ↔ s.u x < 0 :=
  ⟨fun h => h.2.2 hx, fun h => ⟨hx.1, fun he => (hs.u_neg ⟨he, hx⟩).mp h, fun _ => h⟩⟩

lemma top_pos : 0 < F.top := hs.pos.trans hs.top

lemma edge_zero (θ : sph 2) : s.u (F.e (0, θ)) = 0 :=
  hs.u_sky (abs_zero.trans_lt hs.pos)

lemma edge_neg {u : ℝ} (hu : u < 0) (θ : sph 2) : s.u (F.e (u, θ)) < 0 := by
  rw [hs.label_scri _ (hu.trans (top_pos hs))]
  exact max_lt (neg_lt_zero.mpr hs.pos) ((min_le_right _ _).trans_lt hu)

lemma cut_zero {M : Set w.N} (he : F.End w.g w.h M (w.preA G s) w.P w.D)
    (hup : ∀ x ∈ w.D \ w.P, s.u x ≤ 0 → x ∈ w.Upper) (θ : sph 2) :
    F.cut (w.preA G s) θ = 0 := by
  have step (u : ℝ) (hut : u < F.top) (hl : s.u (F.e (u, θ)) ≤ 0) :
      u < F.cut (w.preA G s) θ ↔ s.u (F.e (u, θ)) < 0 :=
    (he.face u hut θ).symm.trans (upper_pre hs (hup _ (he.frame.e_mem hut) hl))
  apply le_antisymm
  · have hz := edge_zero hs θ
    exact not_lt.mp ((step _ (top_pos hs) hz.le).not.mpr hz.ge.not_gt)
  · by_contra! hn
    have hu := edge_neg hs hn θ
    exact lt_irrefl _ ((step _ (he.cut_lt θ) hu.le).mpr hu)

end

open Cau.Plus in
lemma hasCut_of_win [SurfaceAPI] [SkyTestAPI] {w : Workspace} {r : ℕ} {d : Data}
    {gi ge rp : V 4 → Mat 4 4} {G : Graph.Horizon} {F : Sky w.N}
    {s : Strip w.N} {p : Emitter.Profile} (win : w.WinsA r d gi ge rp G F s p)
    (collar : Collar.Strong ⟨w.g, w.h, F.Ω, w.P, w.D⟩)
    {l : Leg} {mass : ℝ} {γ : V 3 ≃ₜ V 3} (hpos : 0 < mass)
    (hc : ContDiff ℝ ∞ γ) (hi : ContDiff ℝ ∞ γ.symm)
    (hdata : (l.seed.d.scale mass).pullback γ = d)
    (shelf : Attach.Host.Shelf 2 1 l.box.R l.box.c) (φ : V 4 → w.N)
    (side : ∀ x ∈ l.sun, φ x ∈ w.Upper ∧ s.u (φ x) ≤ 0 ∧
      (s.u (φ x) = 0 ↔ x ∈ l.exitFace))
    (inj : InjOn φ l.sun)
    (cd : ∀ x ∈ l.sun, CdAt (flat 4) w.N 2 φ x)
    (det : ∀ x ∈ l.sun, (jac (flat 4) w.N φ x).det ≠ 0)
    (pull : ∀ x ∈ l.sun, ∃ a : ℝ, 0 < a ∧ F.Ω (φ x) = a * l.box.c.Ω x ∧
      (w.h.cone (φ x)).pull (jac (flat 4) w.N φ x) =
        (Cone.ofSlice (l.box.c.g x)).scale ((mass * a) ^ 2))
    (hits : ∀ y ∈ w.D \ w.P, s.u y ≤ 0 → y ∈ φ '' l.sun)
    (anchor : ∀ z, l.box.R ≤ rad z →
      φ (Static.bend 1 l.box.R (Static.bottom 1 z)) = w.σ (γ.symm z)) :
    l.HasCut := by
  obtain ⟨a, δ, hδ⟩ := win.chips
  obtain ⟨_, facts, _, _, vis, _⟩ := win.conclusion a δ hδ
  have hs := win.sol.strip
  have fr := facts.sky.frame
  have maps : MapsTo φ l.sun w.D := by
    intro x hx
    obtain ⟨hup, hle, _⟩ := side x hx
    exact hs.mem_D _ hup (hle.trans_lt hs.pos)
  have cut (θ : sph 2) : F.cut (w.preA G s) θ = 0 := by
    refine cut_zero hs facts.sky (fun y hy hu => ?_) θ
    obtain ⟨x, hx, rfl⟩ := hits y hy hu
    exact (side x hx).1
  have edge {x : V 4} (hx : x ∈ l.sun) : l.box.c.Ω x = 0 ↔ φ x ∈ w.D \ w.P := by
    obtain ⟨a', ha, hΩ, _⟩ := pull x hx
    rw [← mul_eq_zero_iff_left ha.ne', ← hΩ]
    exact ⟨fun he => ⟨maps hx, fun hp => (fr.Ω_pos hp).ne' he⟩, fr.Ω_eq_zero⟩
  obtain ⟨mg, dat⟩ := normalizeMG win.mg hpos hc hi (hdata.trans win.sol.data.symm)
  obtain ⟨canonical, affine⟩ := SkyTestAPI.test collar win.sol.sky facts.sky
    win.mg.connected.nonempty win.mg.isOpen (win.pre.pastSet_physical win.sol.toGood)
    facts.exhausts
  have range_eq := γ.symm.surjective.range_comp w.σ
  have late := (facts.signals false).late
  rw [← range_eq] at late
  refine ⟨⟨w.N, w.g, w.h, mass, w.preA G s ∩ w.P, w.P, w.preA G s, w.D, w.σ ∘ γ.symm, F, φ⟩, {
    pos := hpos
    mg := mg
    data := dat
    vacuum := ⟨⟨win.sol.regular, win.sol.vacuum.ricci⟩, win.sol.connected_P⟩
    scri := facts.sky
    canonical := canonical
    affine := affine
    exhausts := facts.exhausts
    visible := vis
    singular := ⟨a false, δ false, facts.emitters false, late, facts.arrivals false⟩
    shelf := shelf
    maps := maps
    inj := inj
    cd := cd
    jac_ne := det
    pull := pull
    ordinary := ?_
    covers := ?_
    cut := ?_
    anchor := anchor
  }⟩
  · intro x hx
    obtain ⟨hup, hle, he⟩ := side x hx
    exact (upper_pre hs hup).trans ((lt_iff_le_and_ne.trans (and_iff_right hle)).trans he.not)
  · rintro y ⟨hb, hn⟩
    have hy : y ∈ w.D \ w.P := ⟨facts.sky.sub hb, fun hp => hn ⟨hb, hp⟩⟩
    apply hits _ hy
    obtain ⟨⟨u, θ⟩, hu, rfl⟩ := fr.image.symm.subset hy
    have hu' := (facts.sky.face u hu θ).mp hb
    rw [cut] at hu'
    exact (edge_neg hs hu' θ).le
  · change φ '' _ = range (fun θ => F.e (F.cut (w.preA G s) θ, θ))
    simp only [cut]
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hf, hz⟩, rfl⟩
      have hx : x ∈ l.sun := .inl ⟨hf.1, hf.2.ge⟩
      obtain ⟨⟨u, θ⟩, hu, he⟩ := fr.image.symm.subset ((edge hx).mp hz)
      have hz' : s.u (F.e (u, θ)) = 0 := he.symm ▸ (side x hx).2.2.mpr hf
      have hu0 : u = 0 :=
        (hs.recover_sky hu (by rw [hz', abs_zero]; exact hs.pos)).symm.trans hz'
      subst u
      exact ⟨θ, he⟩
    · rintro _ ⟨θ, rfl⟩
      have hy : F.e (0, θ) ∈ w.D \ w.P := fr.e_mem (top_pos hs)
      have hu := edge_zero hs θ
      obtain ⟨x, hx, he⟩ := hits _ hy hu.le
      rw [← he] at hu hy
      exact ⟨x, ⟨(side x hx).2.2.mp hu, (edge hx).mpr hy⟩, he⟩

/-! ## Recovering the chart

The canopy and cap widening are coordinated so we can both read out the
quiet leg and place it into the completed world. On Scri we use these two
descriptions all the way to the cut.
-/

open World.Panel Glue Attach.Host

def Side (a b : ℝ) : Prop := (a ≤ 0 ↔ b ≤ 0) ∧ (a = 0 ↔ b = 0)

structure Sides (L : Layout) (c : Canopy) (b : Strip L.Y.N) : Prop where
  mid : ∀ p : V 4, p ∈ c.mid.W → Side (b.u (L.roof.mid p)) (c.side p)
  far : ∀ p : V 4, p ∈ c.far.W → Side (b.u (L.roof.far p)) (Far.t p)

section

variable {k : ℕ} {a : Core} {v : Kite} {L : Layout} {c : Canopy} {s : Trim}
  {b : Strip L.Y.N} {φ : V 4 → L.Y.N}
  (ok : L.Ok k a.gi a.repaired s c a.d)
  (im : Gate.Image v c L.roof φ)

include ok im

lemma image_side (sides : Sides L c b) {x} (hx : x ∈ Gate.sun v) :
    φ x ∈ (L.world c s).Upper ∧ b.u (φ x) ≤ 0 ∧
    (b.u (φ x) = 0 ↔ x ∈ Gate.horizon v) := by
  rcases im.loc hx with ⟨p, hp, he, hl, hz⟩|⟨p, hp, he, hl, hz⟩
  · rw [← he]
    have hw := c.mid_DW hp
    have side := sides.mid p hw
    exact ⟨ok.mid_upper hw, side.1.mpr hl, side.2.trans hz⟩
  · rw [← he]
    have hw := c.far_DW hp
    have side := sides.far p hw
    exact ⟨ok.far_upper hw, side.1.mpr hl, side.2.trans hz⟩

lemma image_hits (sides : Sides L c b) {y} (hy : y ∈ (L.world c s).D \ (L.world c s).P)
    (hu : b.u y ≤ 0) :
    y ∈ φ '' Gate.sun v := by
  obtain ⟨p, hp, rfl⟩ := ok.completed.face.symm.subset hy
  have hz := hp.2.1
  have hd : p ∈ c.far.D := ⟨hp.1, ⟨hz.ge, hz.trans_le ok.canopy.G_pos.le⟩, hp.2.2⟩
  obtain ⟨x, hx, _, he, _⟩ := im.hits hd hz ((sides.far p (c.far_DW hd)).1.mp hu)
  exact ⟨x, hx, he⟩

variable {l : Leg} {γ : V 3 ≃ₜ V 3} {Ψ : V 4 ≃ₜ V 4}
  (pos : 0 < v.m) (big : 1 < v.R)
  (pr : Cap.Print k a v l γ Ψ)
include pos big pr

lemma image_anchor (z : V 3) (hz : l.box.R ≤ rad z) :
    φ (Ψ (Static.bend 1 l.box.R (Static.bottom 1 z))) =
      (L.world c s).σ (γ.symm z) := by
  rw [pr.gamma_tail z (pr.seed_radius.trans_le hz), pr.psi_tail _ (by
      rwa [Static.sp_bend, Static.sp_bottom]),
    ← Static.bend_dil pos, ← Static.bottom_smul pos, mul_one,
    pr.radius, mul_div_cancel₀ _ pos.ne']
  have hr : v.R ≤ rad (v.m • z) := by
    rw [rad_smul, abs_of_pos pos]
    exact (div_le_iff₀' pos).mp (pr.radius.symm.trans_le hz)
  have hclock : 1 < radClock (v.m • z) := by
    rw [← not_le, radClock_le_iff (by norm_num), not_le]
    exact radius_one_lt_stop.trans (((by norm_num [stop] : stop < 1).trans big).trans_le hr)
  exact (im.anchor hr).2.2.trans
    (ok.mark_σ (((by norm_num : (1:ℝ) / 4 < 1).trans hclock))).eq_of_nhds

lemma hasCut_of_layout [SurfaceAPI] [CurvatureAPI] [Cau.Plus.SkyTestAPI] (sides : Sides L c b)
    (win : (L.world c s).WinsA 2 a.d a.gi a.ge a.repaired a.h (L.sky c) b a.profile) :
    l.HasCut := by
  have hk : (↑(2 : ℕ) : ℕ∞ω) ≤ k := by
    have := ok.high
    exact_mod_cast (show 2 ≤ k by omega)
  have shelf : Shelf 2 1 l.box.R l.box.c :=
    ⟨fun h => (pr.shelf.vacuum h).mono fun _ hv => hv.of_le hk, fun h => pr.shelf.edge h⟩
  have sun (x) : Ψ x ∈ Gate.sun v ↔ x ∈ l.sun :=
    or_congr (pr.through x) (pr.wedge_iff x)
  have maps : MapsTo Ψ l.sun (Gate.sun v) := fun x => (sun x).mpr
  have cd (x) : CdAt (flat 4) (flat 4) 2 Ψ x :=
    (cdAt_flat_iff.mpr pr.psi.contDiffAt).of_le (by decide)
  have chain (x) (hx : x ∈ l.sun) :=
    jac_comp (M := flat 4) (N := flat 4) (f := Ψ) (g := φ) x
      ((im.cd (maps hx)).of_le (by decide)) ((cd x).of_le (by decide))
  refine hasCut_of_win win (Cau.Plus.face_of_layout ok).1
    pos pr.gamma pr.gamma_symm pr.launch shelf (φ ∘ Ψ) ?_
    (im.inj.comp Ψ.injective.injOn maps)
    (fun x hx => CdAt.comp (M := flat 4) (N := flat 4) (P := L.Y.N) (f := Ψ) (g := φ) x
      (im.cd (maps hx)) (cd x)) ?_ ?_ ?_ (image_anchor ok im pos big pr)
  · intro x hx
    have h := image_side ok im sides (maps hx)
    exact ⟨h.1, h.2.1, h.2.2.trans (pr.sheet x)⟩
  · intro x hx
    change (jac (flat 4) L.Y.N (φ ∘ Ψ) x).det ≠ 0
    rw [chain x hx, Matrix.det_mul]
    exact mul_ne_zero (im.det (maps hx)) (relabel_det_ne pr.psi pr.psi_symm x)
  · intro x hx
    obtain ⟨r, hr, hΩ, he⟩ := im.factor (maps hx)
    rw [pr.omega] at hΩ
    refine ⟨r, hr, hΩ, ?_⟩
    change (L.Y.h.cone (φ (Ψ x))).pull (jac (flat 4) L.Y.N (φ ∘ Ψ) x) = _
    rw [chain x hx, Cone.pull_mul, he, Cone.pull_scale, ← jacmat_eq_jac, pr.cone,
      Cone.scale_scale, ← mul_pow, mul_comm r]
  · intro y hy hu
    obtain ⟨x, hx, he⟩ := image_hits ok im sides hy hu
    obtain ⟨x, rfl⟩ := Ψ.surjective x
    exact ⟨x, (sun x).mp hx, he⟩

end

/-! ## Issuing

We only need the unperturbed AF assembly. That is, with the **actual**
core (already after repair), we start a new exterior centered on the cap
for this very core. This gives us an exact unfolded correspondence through
the horizon.

There is surplus regularity on the core side; here we only use the panel
at the lower AF order, `k`. And while the calibration needs this order,
only regularity 2 need be invoked in the `WinsA` conclusion.
-/

lemma cap_side (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    Side (max (-ε) (min ε (1 - Real.exp (-x)))) x := by
  let y := max (-ε) (min ε (1 - Real.exp (-x)))
  have hl : y ≤ 0 ↔ x ≤ 0 := by
    unfold y
    rw [max_le_iff, and_iff_right (neg_nonpos.mpr he.le),
      min_le_iff, or_iff_right he.not_ge, sub_nonpos, Real.one_le_exp_iff,
      neg_nonneg]
  have ht : y < 0 ↔ x < 0 := by
    unfold y
    rw [max_lt_iff, and_iff_right (neg_lt_zero.mpr he),
      min_lt_iff, or_iff_right he.not_gt, sub_neg, Real.one_lt_exp_iff, neg_pos]
  exact ⟨hl, show y = 0 ↔ x = 0 by
    rw [le_antisymm_iff, ← not_lt (a := y), ht, hl, not_lt, ← le_antisymm_iff]⟩

lemma strip [Strokes] {k : ℕ} {a : Core} {L : Layout} {s : Trim} {c : Canopy} {δ : ℝ}
    (ok : L.Ok k a.gi a.repaired s c a.d)
    (opt : OptCut a.h.toRadGraph c.m c.Z s c.side c.last δ) :
    ∃ b : Strip L.Y.N, (L.world c s).IsStrip a.h.toRadGraph (L.sky c) b ∧ Sides L c b := by
  obtain ⟨b, hb, -, hm, hf⟩ := Strokes.strip ok opt
  refine ⟨b, hb, ?_, ?_⟩
  · intro p hp
    rw [hm p hp]
    exact cap_side _ hb.pos
  · intro p hp
    rw [hf p hp, Far.u_eq hp.1]
    exact cap_side _ hb.pos

section

variable [SurfaceAPI] [LayoutAPI] [LowerAPI] [Gate.API] [Strokes] [FinishOne]
variable [CurvatureAPI] [Cau.Plus.SkyTestAPI]

lemma issue {r k : ℕ} (hk : 100 ≤ k) (hle : k ≤ r) {a : Core}
    (zero : a.lam = 0)
    (smooth : a.d.SmoothVac)
    (clean : Clean r a)
    (cert : Build.Cert r a)
    (bloom : Bloom a)
    (solve : ∀ {w : Workspace} {F : Sky w.N} {b : Strip w.N},
      w.ReadyA 2 a.d a.gi a.repaired a.h F b →
      w.SolvedA 2 a.d a.gi a.ge a.repaired a.h F b)
    (ready : ∃ p, Cap.Ready k a p) :
    ∃ (leg : Leg) (mass : ℝ), leg.Valid k ∧ leg.Match a mass ∧
      leg.HasCut ∧ leg.Transposes a.d := by
  -- Arrange the widened cap and canopy at the reduced order.
  obtain ⟨wide, t, fills, ef, wide_ok⟩ := cert.fills
  rw [zero] at fills
  obtain ⟨p, ready⟩ := ready
  have wrapped := ready.wrapped (r := k + 20000) (by omega)
  have reg : a.h.Reg 1 (Iic 0) :=
    clean.horizon.reg.of_le (by exact_mod_cast (show 1 ≤ r + 1 by omega))
  obtain ⟨b, cap, K, h, c, s, gate⟩ :=
    Gate.API.rechart hk reg fills.trim wide_ok wrapped
  obtain ⟨_, high, kite⟩ := gate.kite
  obtain ⟨l, γ, Ψ, pr⟩ := ready.readout (a := b) (c' := cap) (K := K) (h := h) high kite
  refine ⟨l, _, pr.valid, pr.matched, ?_,
    ⟨_, γ, pr.gamma, pr.gamma_symm, pr.gamma_tail, pr.launch, wrapped.pos⟩⟩
  -- Lay out the world around this very canopy.
  have payload : Payload 0 k a.gi a.repaired s a.d (p.d.pullback p.x) := by
    rw [ready.fold, ef]
    have hkr : (k : ℕ∞ω) ≤ r + 1 := by exact_mod_cast (show k ≤ r + 1 by omega)
    refine (fills.narrow hkr gate.trim gate.sub).payload
      (by exact_mod_cast (show 30 ≤ k by omega)) (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨L, ok⟩ := LayoutAPI.build (by omega : 40 ≤ k) gate.canopy
    gate.bottom_le gate.bottom_lt smooth payload gate.data
  -- Finish in this world. Thus we really get the last cut here.
  obtain ⟨φ, im⟩ := gate.recover ok.placed
  obtain ⟨δ, opt⟩ := gate.opt
  obtain ⟨_, hs, sides⟩ := strip (a := a) ok opt
  have sol := solve (ok.readyA (by omega : 2 + 1 ≤ k) opt.covers hs)
  exact hasCut_of_layout (a := a) ok im wrapped.pos wrapped.large pr sides
    (FinishOne.win sol rfl bloom.engine bloom.chatter)

open scoped Assembly.Target in
public theorem issuer
    [LaunchBase] [ECore] [Run] [Chambers] [Closed.Passage] [EmitterStart] [Folds]
    [CoreKit] [CoreClean] [Build.FromKit] [CoreBloom]
    [Centered] [FlatRun] [ActualGood] [Cap.Issue] [SolverA] :
    Issuer where
  ev := by
    have := Centered.high
    have hk : 100 ≤ afOrder := by unfold afOrder; omega
    have hle : afOrder ≤ Run.r := Nat.sub_le _ _
    filter_upwards [Centered.centers.tail, ActualGood.ev, Cap.Issue.ev, SolverA.solver]
      with n h g hp hs
    exact issue (a := actual n) hk hle (FlatRun.zero n) h.1 (CoreClean.clean g)
      (Build.FromKit.cert g) (CoreBloom.bloom g) (fun hw => hs le_rfl (by omega) hw) hp

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.ADS.Star.issuer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
