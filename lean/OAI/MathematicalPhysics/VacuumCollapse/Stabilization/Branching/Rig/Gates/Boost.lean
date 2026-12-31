module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDesign
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Camera
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates

/-!
# Central gate directions

Macro choices on the clean host before strong placement (Nb2). We use
center = chamber event `0` as base point. Cones from it have emissions
to red at some time; in finding that time we can exploit communication.
The logic gate directions go roughly the same way, but off axis, so that
both past label and future crossing avoid the poles.

Here we can work in the full-cone geometry (fake metric); applied with
actual metric equal to fake.

We also cover the linear algebra of the placements of gate normals in Nb2.
Given a
list of requested past null covectors in Minkowski space, we almost align
all of them to a prescribed past null direction by pushing them through
a conformal frame.

We work even with an arbitrary constraint on a *pilot screen pair* (at the
logic gates there's none). We need this at write gates to refer all screen
axes on red to a common origin. And we control limiting **size** as well as
direction to allow matching finite frequencies via the arm sockets.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section
open SmoothBranching

open Cal SmoothBranching.Geometry SmoothBranching.Bichar _root_.Set _root_.Filter
open scoped Topology

def redEvent (s : Shell) (t : ℝ) : V 4 := tx t (s.red t).1

/-- Cone of momentum directions for terminal legs at the cavity center. -/
def Onstage (p : V 3) : Prop :=
  p ≠ 0 ∧ dir p 0 < -0.966

/-- Narrower cone off the pole, used for logic directions. -/
def Oblique (p : V 3) : Prop :=
  Onstage p ∧ 0.02 < dir p 1

lemma Onstage.smul {p : V 3} {c : ℝ} (h : Onstage p) (hc : 0 < c) : Onstage (c • p) :=
  ⟨smul_ne_zero hc.ne' h.1, by rw [dir_smul hc]; exact h.2⟩

lemma Oblique.smul {p : V 3} {c : ℝ} (h : Oblique p) (hc : 0 < c) : Oblique (c • p) :=
  ⟨h.1.smul hc, by rw [dir_smul hc]; exact h.2⟩

private lemma ca {p : V 3} (h : p ≠ 0) (i : Fin 3) :
    ContinuousAt (fun q => dir q i) p :=
  (continuous_apply i).continuousAt.comp (contDiffAt_dir (k := 0) h).continuousAt

lemma Onstage.eventually {p : V 3} (h : Onstage p) : ∀ᶠ q in 𝓝 p, Onstage q :=
  (eventually_ne_nhds h.1).and ((ca h.1 0).eventually (eventually_lt_nhds h.2))

lemma Oblique.eventually {p : V 3} (h : Oblique p) : ∀ᶠ q in 𝓝 p, Oblique q :=
  h.1.eventually.and ((ca h.1.1 1).eventually (eventually_gt_nhds h.2))

lemma oblique_exists : ∃ p : V 3, Oblique p := by
  let p : V 3 := ![-99/101, 20/101, 0]
  have hu : rad p = 1 := by
    norm_num [p, rad, dotProduct, Fin.sum_univ_three]
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · rintro h; simp [h] at hu
  all_goals rw [dir, hu, inv_one, one_smul]; norm_num [p]

private lemma bounds {x : V 3} {r : ℝ} (hx : rad x < r) (i : Fin 3) :
    -r < x i ∧ x i < r :=
  abs_lt.mp (((norm_le_pi_norm x i).trans (norm_le_rad x)).trans_lt hx)

section

variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell}
    (hs : Header φ r s)
include hs

private lemma poles_y (t : ℝ) :
    |s.src t 1| < (10 ^ 6 : ℝ)⁻¹ ∧ |s.sink t 1| < (10 ^ 6 : ℝ)⁻¹ := by
  have n := bounds (hs.pole.near_src t) 1
  have s := bounds (hs.pole.near_sink t) 1
  simp [Sheet.N] at n s
  exact ⟨abs_lt.mpr n, abs_lt.mpr s⟩

private lemma avoids (t : ℝ) {y : V 3} (hy : (10 ^ 6 : ℝ)⁻¹ ≤ |y 1|) :
    y ≠ s.src t ∧ y ≠ s.sink t := by
  constructor <;> rintro rfl
  · exact (poles_y hs t).1.not_ge hy
  · exact (poles_y hs t).2.not_ge hy

lemma Oblique.incoming {z : V 4} (hz : rad (sp z) ≤ φ.rho)
    {p : V 3} (hp : Oblique p) : Incoming s z p := by
  apply avoids hs
  apply le_trans _ (le_abs_self _)
  have a := bounds (hs.front.sectors.incoming (z 0) _ hz _ (rad_dir hp.1.1)) 1
  simp only [Pi.sub_apply] at a
  linarith only [a.1, hp.2]

lemma Oblique.outgoing {z : V 4} (hz : rad (sp z) ≤ φ.rho)
    {p : V 3} (hp : Oblique p) : Outgoing s z p := by
  intro y hy hg
  apply avoids hs
  apply le_trans _ (neg_le_abs _)
  have a := bounds (hs.front.sectors.outgoing z hz _ y hy hg) 1
  simp only [Pi.add_apply] at a
  linarith only [a.2, hp.2]

lemma rail : s.sheet.Rail s.fi Sector.R 0 :=
  hs.front.sectors.rail 0 (by rw [rad_zero]; exact hs.farm.sector.pos.le)

lemma red_gap (t : ℝ) : s.sheet.gap (redEvent s t) = 0 :=
  hs.setting.valid.gap_pt ..

lemma red_in_band (t : ℝ) : rad (s.red t).1 ∈ Ioo 0.0995 0.104 := by
  rw [Shell.red, hs.setting.valid.rad_phase]
  exact hs.front.band ..

lemma red_angle (t : ℝ) : angle (s.red t).1 = s.src t := by
  rw [Shell.red, hs.setting.valid.angle_phase]
  exact angle_eq (hs.ns.sourcePole.orbit.rad t)

lemma red_ne (t : ℝ) : (s.red t).1 ≠ 0 := hs.setting.valid.phase_ne t _

lemma red_unit (t : ℝ) : rad (s.red t).2 = 1 := hs.setting.valid.unit ..

lemma red_ne_p (t : ℝ) : (s.red t).2 ≠ 0 := hs.setting.valid.p_ne t _

lemma red_continuous : Continuous s.red := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [← show pRay s.i 0 (s.red 0) = s.red from funext (hs.pRay_red _)]
  exact (cd_normed (n := 0) (hs.lives_red 0 t).finish.2).continuousAt.comp
    (f := ray s.i 0 (s.red 0)) (hs.lives_red 0 t).deriv.continuousAt

lemma red_pRay (t u : ℝ) : pRay s.fi t (s.red t) u = s.red u := by
  unfold Shell.red
  rw [hs.front.setting_f.valid.invariant, hs.ns_f.sourcePole.orbit.step]

lemma onstage_write {p : V 3} {t : ℝ}
    (h : Incidence s.fi Sector.R 1 0 p (redEvent s t)) : Onstage p := by
  have a := bounds (hs.front.sectors.outgoing 0
    (by rw [sp_zero, rad_zero]; exact hs.farm.sector.pos.le) _ _ h (red_gap hs t)) 0
  have b := bounds (hs.pole.near_src t) 0
  rw [redEvent, sp_tx, red_angle hs, Pi.add_apply] at a
  simp [Sheet.N] at b
  refine ⟨rad_pos_iff.mp (h.unit.symm ▸ one_pos), ?_⟩
  rw [dir, h.unit, inv_one, one_smul]
  linarith only [a, b]

lemma red_shell (t : ℝ) : redEvent s t ∈ shell 0 Sector.R :=
  hs.setting.pt_mem ..

lemma red_recv (t : ℝ) : redEvent s t ∈ s.sheet.recvRegion Sector.R 1 :=
  ⟨red_shell hs t, show (1 : ℝ) = -1 → _ from fun h => by norm_num at h⟩

lemma redEvent_continuous : Continuous (redEvent s) :=
  continuous_id.tx (red_continuous hs).fst

lemma vertex (t : ℝ) : s.sheet.Vertex s.fi Sector.R (tx t 0) := rail hs t

lemma center_red [Sheet.ArenaAPI] :
    ∃ (t : ℝ) (p : V 3), Incidence s.fi Sector.R 1 0 p (redEvent s t) := by
  let f (t : ℝ) := emit s.fi Sector.R 1 0 (redEvent s t)
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine (hs.arena_f.emit_continuous (.inl rfl) (rail hs) (red_recv hs t)).tendsto.comp
      (f := fun t => (0, redEvent s t)) ?_
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.prodMk (redEvent_continuous hs)).continuousAt (x := t),
        .of_forall fun t => ⟨trivial, red_recv hs t⟩⟩
  have hi (t : ℝ) := hs.arena_f.incidence (.inl rfl) (rail hs) (red_recv hs t)
  have h0 : f 0 ≤ 0 := by
    simpa [f, redEvent] using (hi 0).sign
  obtain ⟨T, ht⟩ := hs.arena_f.late (rail hs) (vertex hs 0).gap
  have h1 : 0 < f (max 0 T) :=
    (hs.arena_f.emit_future (rail hs) 0 (red_shell hs (max 0 T))).mp
      (ht _ (red_shell hs (max 0 T)) (le_max_right _ _))
  obtain ⟨t, _, he⟩ := intermediate_value_Icc (le_max_left 0 T) hc.continuousOn ⟨h0, h1.le⟩
  replace hi := hi t
  dsimp only [f] at he
  rw [he, tx_zero_zero] at hi
  exact ⟨t, _, hi⟩

end

/-! ## Inner rays -/

/-- Working region including the band, inside all placement cutoffs. -/
def vault : Set (V 4) := {z | rad (sp z) < 0.110}

lemma vault_sub : vault ⊆ shell 0 Sector.R :=
  fun _ hz => ⟨rad_nonneg _, (show _ < (0.110 : ℝ) from hz).le.trans (by norm_num [Sector.R])⟩

lemma vault_open : IsOpen vault :=
  isOpen_lt (continuous_rad.comp continuous_id.sp) continuous_const

lemma inside_band {sh : Sheet} (hb : IBand sh) {z : V 4} (hz : sh.gap z ≤ 0) :
    rad (sp z) < 0.104 := by
  change rad (sp z) - sh.r _ _ ≤ 0 at hz
  exact (sub_nonpos.mp hz).trans_lt (hb ..).2

lemma inside_vault {sh : Sheet} (hb : IBand sh) {z : V 4} (hz : sh.gap z ≤ 0) :
    z ∈ vault := (inside_band hb hz).trans (by norm_num)

section

variable [Lor.PathCalc] [Sheet.BasinAPI] {g : Met} {sh : Sheet} {P : ℝ}

omit [Sheet.BasinAPI] in
private lemma ray_causal {s t u : ℝ} {e : Phase}
    (ht : Lives g s e t) (hu : Lives g s e u) (h : t ≤ u) :
    (Lor.ofSlice g).Causal univ (tx t (ray g s e t).1) (tx u (ray g s e u).1) := by
  have l (v : ℝ) (hv : v ∈ Icc t u) : Lives g s e v :=
    ht.trans ((ht.changeStart hu).sub (by rwa [uIcc_of_le h]))
  let p v := tx v (ray g s e v).1
  have hp : (Lor.ofSlice g).CausalOn p (Icc t u) := by
    apply Lor.CausalOn.of_deriv (fun v hv => (l v hv).base_deriv.differentiableAt)
    intro v hv
    rw [(l v hv).base_deriv.deriv]
    exact Bichar.tang_causal (l v hv).finish.1.sliced (l v hv).finish.2
  exact hp.causal h (fun _ _ => trivial)

/-- Past barrier for rays, with no working-region restriction. -/
lemma past_barrier (hs : sh.Setting g P 0 Sector.R) {s t u : ℝ} {e : Phase}
    (ht : Lives g s e t) (hu : Lives g s e u) (h : t ≤ u) :
    (sh.gap (tx u (ray g s e u).1) < 0 → sh.gap (tx t (ray g s e t).1) < 0) ∧
    (sh.gap (tx u (ray g s e u).1) ≤ 0 → sh.gap (tx t (ray g s e t).1) ≤ 0) :=
  hs.valid.gap_causal hs.facing (ray_causal ht hu h)

omit [Lor.PathCalc] [Sheet.BasinAPI] in
/-- Trapping on an interval where the ray can't leave the inside. -/
lemma vault_trap (hs : sh.Setting g P 0 Sector.R) (hb : IBand sh)
    {s t : ℝ} {e : Phase} (he : sh.gap (tx s e.1) ≤ 0) (hn : e.2 ≠ 0)
    (h : ∀ u ∈ uIcc s t, Through g vault s e u → sh.gap (tx u (ray g s e u).1) ≤ 0) :
    Through g vault s e t := by
  let K := (fun z => tx z.1 z.2) '' (uIcc s t ×ˢ {x : V 3 | rad x ≤ 0.104})
  have hk : IsCompact K :=
    (isCompact_uIcc.prod (isCompact_rad_le _)).image (continuous_fst.tx continuous_snd)
  have sub : K ⊆ vault := by
    rintro _ ⟨⟨t', x⟩, ⟨-, hx⟩, rfl⟩
    change rad (sp (tx t' x)) < _
    rw [sp_tx]
    exact (show rad x ≤ _ from hx).trans_lt (by norm_num)
  have reg : ∀ z ∈ vault, Regular g z :=
    fun z hz => hs.setup.regular z (vault_sub hz)
  have hv := inside_vault hb he
  refine trap_compact hk (fun z hz => reg z (sub hz)) vault_open sub
    isPreconnected_uIcc left_mem_uIcc right_mem_uIcc ⟨reg _ hv, hn⟩ hv ?_
  intro u hu hh
  refine ⟨(u, (ray g s e u).1), ⟨hu, ?_⟩, rfl⟩
  simpa using (inside_band hb (h u hu hh)).le

lemma past_vault (hs : sh.Setting g P 0 Sector.R) (hb : IBand sh)
    {s t : ℝ} {e : Phase} (he : sh.gap (tx s e.1) ≤ 0) (hn : e.2 ≠ 0) (ht : t ≤ s) :
    Through g vault s e t ∧ sh.gap (tx t (ray g s e t).1) ≤ 0 := by
  have k (u : ℝ) (hu : u ∈ uIcc s t) (h : Through g vault s e u) :
      sh.gap (tx u (ray g s e u).1) ≤ 0 :=
    (past_barrier hs h.lives (h.lives.sub left_mem_uIcc)
      (by rw [uIcc_of_ge ht] at hu; exact hu.2)).2 (by simpa)
  have w := vault_trap hs hb he hn k
  exact ⟨w, k t right_mem_uIcc w⟩

end

/-! ## Gate aiming lines

We want momenta `p` at the macro gate event that send a ray back
to the center at time zero. -/

structure Line (s : Shell) (t : ℝ) (x p : V 3) : Prop where
  through : Through s.fi vault t (x, p) 0
  to_center : (ray s.fi t (x, p) 0).1 = 0
  correct : Onstage (ray s.fi t (x, p) 0).2

structure ToRed (s : Shell) (t : ℝ) (p : V 3) : Prop extends Line s t (s.red t).1 p where
  time : 0 < t

lemma Line.smul {s : Shell} {t : ℝ} {x p : V 3} (h : Line s t x p)
    {c : ℝ} (hc : 0 < c) : Line s t x (c • p) := by
  refine ⟨(through_rescale (e := (x, p)) hc).mpr h.through, ?_, ?_⟩
  · rw [show (x, c • p) = rescale c (x, p) from rfl, ray_rescale hc]
    exact h.to_center
  · rw [show (x, c • p) = rescale c (x, p) from rfl, ray_rescale hc]
    exact h.correct.smul hc

section

variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell}
    (hs : Header φ r s)
include hs

lemma vault_reg {z : V 4} (hz : z ∈ vault) : Regular s.fi z :=
  hs.front.setting_f.setup.regular z (vault_sub hz)

lemma zero_reg : Regular s.fi 0 :=
  vault_reg hs (by norm_num [vault])

lemma center_line {p : V 3} (hp : Onstage p) : Line s 0 0 p := by
  refine ⟨?_, by simp, by simpa⟩
  have hv : tx 0 (0 : V 3) ∈ vault := by norm_num [vault]
  exact through_refl ⟨vault_reg hs hv, hp.1⟩ hv

lemma ToRed.off {t : ℝ} {p : V 3} (h : ToRed s t p) :
    dir p ≠ dir (s.red t).2 := by
  intro he
  have e : normed ((s.red t).1, p) = normed (s.red t) := Prod.ext rfl he
  have z := congrArg (fun q => (pRay s.fi t q 0).1) e
  rw [pRay_normed, pRay_normed, red_pRay hs, pRay_fst, h.to_center] at z
  exact red_ne hs _ z.symm

lemma red_line [Lor.PathCalc] [Sheet.BasinAPI] [Sheet.ArenaAPI] :
    ∃ (t : ℝ) (p : V 3), ToRed s t p := by
  obtain ⟨t, q, h⟩ := center_red hs
  let p := (ray s.fi 0 (0, q) t).2
  have l : Lives s.fi 0 (0, q) t := h.through.lives
  have xpos : (ray s.fi 0 (0, q) t).1 = (s.red t).1 := by simpa [redEvent] using h.pos
  have ht : 0 < t := by
    have : 0 ≤ t := by simpa [redEvent] using h.sign
    refine lt_of_le_of_ne this ?_
    intro he
    apply red_ne hs t
    rw [← xpos, ← he, ray_self]
  have e : ray s.fi t ((s.red t).1, p) 0 = (0, q) := by
    rw [← xpos]
    exact l.back
  refine ⟨t, p, ⟨?_, congrArg Prod.fst e, ?_⟩, ht⟩
  · exact (past_vault (e := ((s.red t).1, p)) hs.front.setting_f hs.front.band
      (red_gap hs t).le l.finish.2 ht.le).1
  · rw [e]
    exact onstage_write hs h

end

/-! ## Write endpoint separation

Moving the demand at a write gate changes the terminal position.
This also works near the intended line; the terminal positions
themselves can be used as cone vertices.
-/

section
variable {s : Shell} {y : ℝ} {e : Phase}

private lemma terminal_emit (hy : 0 ≤ y) (h : Through s.fi vault y e 0) :
    Incidence s.fi Sector.R 1 (tx 0 (pRay s.fi y e 0).1) (pRay s.fi y e 0).2
      (tx y e.1) := by
  refine ⟨h.lives.rad_pRay, by simpa, ?_, ?_⟩
  · rw [sp_tx]
    exact h.p_rev.mono vault_sub
  · rw [sp_tx, tx_zero, tx_zero, sp_tx, ← pRay_fst, Prod.mk.eta, h.lives.p_back]
    rfl

lemma terminal_sep [SiteCore] [HeaderFace] [Sheet.ArenaAPI] {φ : Farm} {r : ℝ}
    (hs : Header φ r s) (hy : 0 < y) {x p q : V 3}
    (hp : Through s.fi vault y (x, p) 0) (hq : Through s.fi vault y (x, q) 0)
    (hx : rad (ray s.fi y (x, p) 0).1 ≤ φ.rho) (hne : dir p ≠ dir q) :
    (ray s.fi y (x, p) 0).1 ≠ (ray s.fi y (x, q) 0).1 := by
  intro he
  let a := pRay s.fi y (x, p) 0
  let z := tx 0 a.1
  have iq : Incidence s.fi Sector.R 1 z (pRay s.fi y (x, q) 0).2 (tx y x) := by
    unfold z a
    rw [pRay_fst, he]
    exact terminal_emit hy.le hq
  have ip : Incidence s.fi Sector.R 1 z a.2 (tx y x) := terminal_emit hy.le hp
  have rr : s.sheet.Rail s.fi Sector.R (sp z) := by
    rw [show sp z = a.1 from sp_tx ..]
    exact hs.front.sectors.rail _ hx
  have hz : tx y x ≠ z := fun h => hy.ne' (congrFun h 0)
  have he' : pRay s.fi y (x, p) 0 = pRay s.fi y (x, q) 0 :=
    Prod.ext he ((hs.arena_f.aim_eq (.inl rfl) rr ip hz).symm.trans
      (hs.arena_f.aim_eq (.inl rfl) rr iq hz))
  apply hne
  change (normed (x, p)).2 = (normed (x, q)).2
  rw [← hp.lives.p_back, ← hq.lives.p_back, he']

end

/-! ## Echoes in the chamber

When we lengthen a period, we continue to use shifts of the original
host, uniformly even over arbitrarily many periods; likewise for
shifts by the new period after placement.
-/

def Reprise (g : Met) (q : ℝ) : Prop := shift q g = g

namespace Reprise

variable {g : Met} {q : ℝ} (h : Reprise g q)
include h

lemma met (t : ℝ) (x : V 3) : g (tx (t + q) x) = g (tx t x) := by
  rw [← shift_tx q g, h]

lemma lives (a : ℝ) (e : Phase) (b : ℝ) :
    Lives g (a + q) e (b + q) ↔ Lives g a e b := by
  rw [← lives_shift, h]

lemma through (a : ℝ) (e : Phase) (b : ℝ) (R : V 3 → Prop) :
    Through g {z | R (sp z)} (a + q) e (b + q) ↔ Through g {z | R (sp z)} a e b := by
  rw [← through_shift (U := {z | R (sp z)}), h]
  intro z; simp [sp_add]

lemma vault (a : ℝ) (e : Phase) (b : ℝ) :
    Through g vault (a + q) e (b + q) ↔ Through g vault a e b :=
  h.through _ _ _ (fun x => rad x < 0.110)

lemma shell (a : ℝ) (e : Phase) (b r R : ℝ) :
    Through g (shell r R) (a + q) e (b + q) ↔ Through g (shell r R) a e b :=
  h.through _ _ _ (fun x => rad x ∈ Icc r R)

lemma ray (a : ℝ) (e : Phase) (b : ℝ) :
    ray g (a + q) e (b + q) = ray g a e b := by rw [← ray_shift, h]

lemma pRay (a : ℝ) (e : Phase) (b : ℝ) :
    pRay g (a + q) e (b + q) = pRay g a e b := by rw [← pRay_shift, h]

lemma int_mul (n : ℤ) : Reprise g (n * q) := by
  funext z
  rw [← tx_sp z, shift_tx]
  have hp : Function.Periodic (fun t => g (tx t (sp z))) q := fun t => h.met t _
  exact hp.int_mul n _

end Reprise

structure Chorus (s : Shell) (q : ℝ) : Prop where
  actual : Reprise s.i q
  clean : Reprise s.fi q
  sheet : s.sheet.shift q = s.sheet
  src : Function.Periodic s.src q
  sink : Function.Periodic s.sink q

lemma chorus [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell}
    (hs : Header φ r s) : Chorus s s.P :=
  ⟨hs.setting.periodic.metric, hs.front.setting_f.periodic.metric,
    hs.setting.periodic.sheet, hs.periodic_src, hs.periodic_sink⟩

namespace Chorus

variable {s : Shell} {q : ℝ} (h : Chorus s q)
include h

lemma state (x : V 3) : Function.Periodic (fun t => s.sheet.state (t, x)) q :=
  fun t => congrArg (fun sh => sh.state (t, x)) h.sheet

lemma int_mul (n : ℤ) : Chorus s (n * q) := by
  refine ⟨h.actual.int_mul n, h.clean.int_mul n, ?_, h.src.int_mul n, h.sink.int_mul n⟩
  apply Sheet.ext
  funext z
  exact (h.state z.2).int_mul n z.1

lemma gap (t : ℝ) (x : V 3) :
    s.sheet.gap (tx (t+q) x) = s.sheet.gap (tx t x) := by
  unfold Sheet.gap
  rw [RadGraph.gap_tx, RadGraph.gap_tx]
  change rad x - (s.sheet.shift q).r t (angle x) = _
  rw [h.sheet]
  rfl

lemma red : Function.Periodic s.red q := by
  intro t
  unfold Shell.red
  rw [h.src]
  change (s.sheet.shift q).phase t _ = _
  rw [h.sheet]

end Chorus

end

section
open SmoothBranching

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology
open SmoothBranching.Bichar

/-! ## Avoid the pilot direction before boosting -/

/-- Strength surviving a boost: on tangent coordinates
`v = R *ᵥ eta *ᵥ k`, columns 0, 3 contribute with opposite signs in
the limit. -/
def strength (R : Mat 4 4) (k : V 4) : ℝ :=
  let v := R *ᵥ eta 4 *ᵥ k;
  -v 0 + v 3

/-- Orientation-preserving rotation fixing the time column. -/
structure Turn (R : Mat 4 4) : Prop where
  pull : SmoothBranching.pull (eta 4) R = eta 4
  time : R.col 0 = Pi.single 0 1
  det : 0 < R.det

lemma Turn.one : Turn 1 := ⟨pull_one _, by ext; simp [Matrix.one_apply, Pi.single_apply], by simp⟩

lemma Turn.camera {R G F : Mat 4 4} (h : Turn R) (hf : Spin.Camera G F) :
    Spin.Camera G (F * R) := by
  have e : (F * R).col 0 = F.col 0 := by
    rw [← mulVec_single_one, ← mulVec_mulVec, mulVec_single_one, h.time, mulVec_single_one]
  refine ⟨e.symm ▸ hf.time, ?_, ?_⟩
  · rw [e, pull_mul, hf.pull, smul_pull, h.pull]
  · rw [det_mul]; exact mul_pos hf.det h.det

private lemma mink4 (v w : V 4) :
    bil (eta 4) v w =
      -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) := by
  rw [bil_eta, dotProduct, Fin.sum_univ_three]; rfl

lemma strength_one (k : V 4) : strength 1 k = -bil (eta 4) k Hb.red := by
  simp [strength, eta_mulVec_apply, mink4, Hb.red, add_comm]

private def swing (t : ℝ) : Mat 4 4 :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, Real.cos t, -Real.sin t;
     0, 0, Real.sin t, Real.cos t]

private lemma swing_apply (t : ℝ) (v : V 4) :
    swing t *ᵥ v =
      ![v 0, v 1, Real.cos t * v 2 - Real.sin t * v 3, Real.sin t * v 2 + Real.cos t * v 3] := by
  ext i
  fin_cases i <;> simp [swing, mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

private lemma swing_pull (t : ℝ) : pull (eta 4) (swing t) = eta 4 := by
  apply bil_ext
  intro x y
  rw [bil_pull, mink4, mink4, swing_apply, swing_apply]
  change -(x 0 * y 0) +
    (x 1 * y 1 +
     (Real.cos t * x 2 - Real.sin t * x 3) * (Real.cos t * y 2 - Real.sin t * y 3) +
     (Real.sin t * x 2 + Real.cos t * x 3) * (Real.sin t * y 2 + Real.cos t * y 3)) = _
  linear_combination (x 2 * y 2 + x 3 * y 3) * Real.sin_sq_add_cos_sq t

private lemma swing_turn (t : ℝ) : Turn (swing t) := by
  refine ⟨swing_pull t, ?_, ?_⟩
  · ext i; fin_cases i <;> rfl
  · rw [det_succ_column_zero, Fin.sum_univ_four]
    simp [swing, Matrix.det_fin_three, pow_two]
    rw [← pow_two, ← pow_two, add_comm, Real.sin_sq_add_cos_sq]
    exact one_pos

private lemma swing_strength {k : V 4} (hk : Hb.PastNull k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < strength (swing t) k := by
  have form (t : ℝ) :
      strength (swing t) k = k 0 + (Real.sin t * k 2 + Real.cos t * k 3) := by
    rw [strength, swing_apply]
    simp [eta_mulVec_apply]
  obtain ⟨ht, h⟩ := hk
  by_cases e : 0 < k 0 + k 3
  · have hc : Continuous (fun t => strength (swing t) k) := by simp_rw [form]; fun_prop
    apply nhdsWithin_le_nhds
    refine hc.continuousAt (x := 0) (Ioi_mem_nhds ?_)
    simpa [form]
  push Not at e
  have eq : k 3 = -k 0 := by
    have he := (norm_le_pi_norm k 3).trans (eta_speed h.le)
    rw [abs_of_pos ht, Real.norm_eq_abs] at he
    exact le_antisymm (by linarith only [e]) (abs_le.mp he).1
  rw [mink4, eq] at h
  have e2 : k 2 = 0 := by
    apply mul_self_eq_zero.mp
    apply le_antisymm _ (mul_self_nonneg _)
    linarith only [h, mul_self_nonneg (k 1)]
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht'
  have a := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    (Ioo_subset_Icc_self ht') ht'.1
  rw [Real.cos_zero] at a
  rw [form, e2, eq, mul_neg, mul_zero, zero_add]
  simpa [← sub_eq_add_neg] using (sub_pos.mpr ((mul_lt_mul_of_pos_right a ht).trans_eq (one_mul _)))

lemma exists_turn {ι : Type} [Finite ι] {k : ι → V 4} (hk : ∀ i, Hb.PastNull (k i)) :
    ∃ R, Turn R ∧ ∀ i, 0 < strength R (k i) := by
  obtain ⟨t, ht⟩ := (eventually_all.mpr (fun i => swing_strength (hk i))).exists
  exact ⟨_, swing_turn t, ht⟩

/-! ## A boost with finite strength

Let T range over future observers, aiming to tend to K, the future null
direction towards which we want to steer. The frame formula extends
continuously to K, provided K is not the pilot direction: the adjustment
denominator there is nonzero. At K the transverse columns vanish, the time
column is K and the last column is -K.

Scale the observer by its *inverse energy squared* (relative to rest).
Then pushing covectors through this rescaled frame amounts to raising in
Minkowski, applying the **original** frame, and lowering. Thus the
limiting covectors are explicit. This controls frequencies as well as
directions.
-/

open SmoothBranching.Spin

variable {G R : Mat 4 4} {p : V 3} {T : V 4} {e : Pair}

/-- Observer scaled to make the dual formula linear. -/
def focus (G : Mat 4 4) (T : V 4) : V 4 :=
  (size G T ^ 2)⁻¹ • T

lemma focus_time (hg : Sliced G) (ht : (Cone.ofSlice G).time T) :
    (Cone.ofSlice G).time (focus G T) :=
  hg.good.time_smul (inv_pos.2 (pow_pos (size_pos ht) _)) ht

lemma dual_formula (ht : (Cone.ofSlice G).time T) (hf : Camera G (frame G p T e))
    (hR : Turn R) :
    (frame G p (focus G T) e * R)⁻¹ᵀ = G * (frame G p T e * R) * eta 4 := by
  have hp : pull G (frame G p T e * R) = size G T ^ 2 • eta 4 := by
    rw [pull_mul, hf.pull, smul_pull, hR.pull]; rfl
  have hs : 0 < size G T ^ 2 := pow_pos (size_pos ht) _
  rw [transpose_nonsing_inv, focus, frame_resize (inv_pos.2 hs), Matrix.smul_mul,
    transpose_smul]
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc, Matrix.smul_mul, ← mul_assoc _ G, ← pull, hp,
    inv_smul_smul₀ hs.ne', eta_mul_eta]

private lemma cols_apply (v x y z w : V 4) :
    cols v x y z *ᵥ w = w 0 • v + w 1 • x + w 2 • y + w 3 • z := by
  ext
  rw [mulVec, dotProduct_comm, dotProduct, Fin.sum_univ_four]
  rfl

private lemma continuousAt_frame (h : bil G T (tang G p) ≠ 0) (e : Pair) (w : V 4) :
    ContinuousAt (fun V => frame G p V e *ᵥ w) T := by
  have ha {x : V 4 → V 4} (hx : ContinuousAt x T) :
      ContinuousAt (fun V => adjust G p V (x V)) T :=
    hx.sub (((continuousAt_const.bil continuousAt_id hx).div
      (continuousAt_const.bil continuousAt_id continuousAt_const) h).smul continuousAt_const)
  have hs : ContinuousAt (size G) T :=
    (continuousAt_const.bil continuousAt_id continuousAt_id).neg.sqrt
  simp_rw [frame, cols_apply]
  refine ((ContinuousAt.add ?_ ?_).add ?_).add ?_
  · exact (continuousAt_id (x := T)).const_smul (w 0)
  · exact (hs.smul (ha continuousAt_const)).const_smul (w 1)
  · exact (hs.smul (ha continuousAt_const)).neg.const_smul (w 2)
  · exact (ha continuousAt_id).neg.const_smul (w 3)

private lemma frame_null (h : bil G T T = 0) (k : V 4) :
    frame G p T e *ᵥ R *ᵥ eta 4 *ᵥ k = -strength R k • T := by
  have hs : size G T = 0 := by rw [size, h, neg_zero, Real.sqrt_zero]
  have ha : adjust G p T T = T := by rw [adjust, h, zero_div, zero_smul, sub_zero]
  rw [frame, hs, zero_smul, zero_smul, neg_zero, ha, cols_apply, smul_zero, smul_zero,
    add_zero, add_zero, smul_neg, ← neg_smul, ← add_smul, strength]
  simp [add_comm]

private lemma tang_lower (hp : Beam G p) :
    sp (G *ᵥ tang G p) = (aff G p)⁻¹ • p := by
  have e' : wav G p = aff G p • (G *ᵥ tang G p) := by
    ext i
    rw [← dotProduct_single_one (wav G p), hp.wav_eval, bil_eq_dot hp.sliced.isSymm,
      dotProduct_single_one]
    rfl
  have z : sp (wav G p) = p := sp_tx ..
  rw [e', sp_smul] at z
  exact (inv_smul_smul₀ hp.aff_neg.ne _).symm.trans (congrArg _ z)

private lemma tang_causal (hp : Beam G p) :
    (Cone.ofSlice G).causal (tang G p) :=
  hp.sliced.causal_iff.mpr ⟨hp.null.le, by rw [Spin.tang_time]; exact zero_le_one⟩

lemma tang_transverse {q : V 3} (hp : Beam G p) (hq : Beam G q)
    (hn : dir p ≠ dir q) : bil G (tang G p) (tang G q) ≠ 0 := by
  intro hb
  have hp' : tang G p ≠ 0 := by
    intro h
    exact one_ne_zero ((Spin.tang_time ..).symm.trans (congrFun h 0))
  obtain ⟨s, _, hs⟩ := hp.sliced.good.eq_smul (tang_causal hp) hp' (tang_causal hq) hb
  have h : 1 = s := by simpa [Spin.tang_time] using congrFun hs 0
  rw [← h, one_smul] at hs
  have aux {r : V 3} (hr : Beam G r) : dir r = dir (-sp (G *ᵥ tang G r)) := by
    rw [tang_lower hr, ← neg_smul, dir_smul (neg_pos.2 (inv_neg''.2 hr.aff_neg))]
  exact hn (by rw [aux hp, aux hq, hs])

/-- Filter of observer parameters steering toward target momentum `p`. -/
def aiming (G : Mat 4 4) (p : V 3) : Filter (V 4) :=
  𝓝[{v | (Cone.ofSlice G).time v}] (tang G p)

lemma aiming_neBot (hp : Beam G p) : (aiming G p).NeBot := by
  rw [aiming, ← mem_closure_iff_nhdsWithin_neBot, hp.sliced.good.closure_time]
  exact tang_causal hp

lemma aiming_time (G : Mat 4 4) (p : V 3) :
    ∀ᶠ T in aiming G p, (Cone.ofSlice G).time T :=
  self_mem_nhdsWithin

/-- Steering frame with pilot momentum `q`, screen `e` and rotation `R`. -/
def lens (G : Mat 4 4) (q : V 3) (e : Pair) (R : Mat 4 4)
    (T : V 4) : Mat 4 4 :=
  frame G q (focus G T) e * R

/-- The spatial momentum demanded by covector k in camera F. -/
def demand (F : Mat 4 4) (k : V 4) : V 3 :=
  sp (F⁻¹ᵀ *ᵥ k)

/-- Limiting demand at target p. -/
def aim (G : Mat 4 4) (p : V 3) (R : Mat 4 4) (k : V 4) : V 3 :=
  (-strength R k * (aff G p)⁻¹) • p

lemma aim_pos (hp : Beam G p) {k : V 4} (hk : 0 < strength R k) :
    ∃ c : ℝ, 0 < c ∧ aim G p R k = c • p :=
  ⟨_, mul_pos_of_neg_of_neg (neg_neg_of_pos hk) (inv_neg''.2 hp.aff_neg), rfl⟩

lemma aim_limit {q : V 3} (hp : Beam G p) (hq : Beam G q) (hn : dir p ≠ dir q)
    (he : Pos G q e)
    (hR : Turn R) (k : V 4) :
    Tendsto (fun T => demand (lens G q e R T) k) (aiming G p)
      (𝓝 (aim G p R k)) := by
  let f T := sp (G *ᵥ frame G q T e *ᵥ R *ᵥ eta 4 *ᵥ k)
  have hc : ContinuousAt f (tang G p) :=
    (continuousAt_const.matrix_mulVec
      (continuousAt_frame (tang_transverse hp hq hn) e _)).sp
  have heq : f (tang G p) = aim G p R k := by
    dsimp [f]
    rw [frame_null hp.null, mulVec_smul, sp_smul, tang_lower hp, ← mul_smul]
    rfl
  have hf : Tendsto f (aiming G p) (𝓝 (aim G p R k)) :=
    heq ▸ hc.mono_left nhdsWithin_le_nhds
  refine hf.congr' ?_
  filter_upwards [aiming_time G p] with T ht
  dsimp [f]
  rw [demand, lens, dual_formula ht (he.camera hp.sliced ht) hR]
  simp only [← mulVec_mulVec]

/-! ## Demand seen in the frame -/

structure Lens (G F : Mat 4 4) : Prop where
  sliced : Sliced G
  camera : Camera G F

namespace Lens

variable {F : Mat 4 4} {k l : V 4} (h : Lens G F)
include h

private lemma carries (hk : Hb.PastNull k) : Wav G (F⁻¹ᵀ *ᵥ k) := by
  have hw := h.camera.wave h.sliced
  refine hw.map ⟨?_, ?_⟩
  · rw [inv_eta]
    exact hk.2
  · rw [inv_eta, eta_mulVec_apply, ite_eq_left rfl]
    exact neg_neg_of_pos hk.1

lemma demand_ne (hk : Hb.PastNull k) : demand F k ≠ 0 :=
  (h.carries hk).sp_ne h.sliced

lemma read (hk : Hb.PastNull k) : Fᵀ *ᵥ wav G (demand F k) = k := by
  rw [demand, ← (h.carries hk).eq h.sliced, mulVec_mulVec, ← transpose_mul,
    mat_inv_mul h.camera.det.ne', transpose_one, one_mulVec]

lemma read_dir (hk : Hb.PastNull k) :
    Fᵀ *ᵥ wav G (dir (demand F k)) = (rad (demand F k))⁻¹ • k := by
  rw [dir, wav_smul _ _ (inv_nonneg.2 (rad_nonneg _)), mulVec_smul, h.read hk]

lemma sep (hk : Hb.PastNull k) (hl : Hb.PastNull l) (hb : bil (eta 4) k l < 0) :
    dir (demand F k) ≠ dir (demand F l) := by
  intro e
  have ej := h.read_dir hk
  rw [e, h.read_dir hl] at ej
  have z := mul_neg_of_pos_of_neg (inv_pos.2 (rad_pos_iff.mpr (h.demand_ne hk))) hb
  rw [← bil_smul_left, ← ej, bil_smul_left, hl.2, mul_zero] at z
  exact lt_irrefl _ z

end Lens
end

open SmoothBranching

open _root_.Set _root_.Filter _root_.Matrix SmoothBranching.Code
open scoped Topology
open SmoothBranching.Bichar Cal SmoothBranching.Geometry

/-! ## Logic and write frames on the host

A logic lens can already be fixed on the standard scale. A write
lens should wait for
* the lift (to know the common pilot screen there);
* the required precision in the cavity (to focus finely enough).

The demands nevertheless have *standard* limits as we focus more and more.
-/

section
variable {c : Circuit} {d : Hb.Design} {Λ : ℝ}
variable (hd : d.Good c Λ)
include hd

lemma arm_null {a : Hb.Arm} (ha : a ∈ c.arms) : Hb.PastNull (d.normal a) := by
  obtain ⟨h, hi⟩ := c.mem_arms.mp ha
  exact hd.null _ h _ hi

lemma strength_write {a : Hb.Arm} (ha : a ∈ c.arms) (h : ¬a.gate.Emits) :
    0 < strength 1 (d.normal a) := by
  obtain ⟨hg, hi⟩ := c.mem_arms.mp ha
  rw [strength_one, Hb.Design.normal]
  cases e : a.slot with
  | none => exact (h (hi e)).elim
  | some i => exact neg_pos.2 ((hd.write _ (c.mem_writes.mpr ⟨hg, not_not.mp h⟩)).transverse i)

lemma Lens.sep_arm {G F : Mat 4 4} (h : Lens G F) {a b : Hb.Arm}
    (ha : a ∈ c.arms) (hb : b ∈ c.arms) (hne : a ≠ b) (he : a.gate = b.gate) :
    dir (demand F (d.normal a)) ≠ dir (demand F (d.normal b)) := by
  apply h.sep (arm_null hd ha) (arm_null hd hb)
  obtain ⟨_, hi⟩ := c.mem_arms.mp ha
  obtain ⟨hg, hj⟩ := c.mem_arms.mp hb
  rw [Hb.Design.normal, he]
  rw [he] at hi
  apply hd.sep _ hg _ _ hi hj
  intro hs
  apply hne
  rw [← Hb.Arm.mk_gate_slot a, he, hs, Hb.Arm.mk_gate_slot]

end

section
open SmoothBranching.Spin

/-- One logic camera even suffices for *all* the logic gates. -/
lemma logic_lens {c : Circuit} {d : Hb.Design} {Λ : ℝ} (hd : d.Good c Λ)
    {G : Mat 4 4} (hg : Sliced G) :
    ∃ F, Lens G F ∧ ∀ a ∈ c.arms, Oblique (demand F (d.normal a)) := by
  obtain ⟨p, hp⟩ := oblique_exists
  have h : Beam G p := ⟨hg, hp.1.1⟩
  have h' : Beam G (-p) := ⟨hg, neg_ne_zero.mpr h.ne⟩
  have hn : dir p ≠ dir (-p) := by
    rw [dir_neg]
    intro he
    have : dir p 1 = - dir p 1 := congrFun he 1
    linarith only [this, hp.2]
  obtain ⟨e, he⟩ := exists_pos hg h'.ne
  obtain ⟨R, hr, hz⟩ := exists_turn (k := fun a : c.arms => d.normal a.val)
    (fun a => arm_null hd a.property)
  have hs (a : c.arms) : ∀ᶠ T in aiming G p, Oblique (demand (lens G (-p) e R T) (d.normal a.val)) := by
    apply (aim_limit h h' hn he hr (d.normal a.val)).eventually
    obtain ⟨c, hc, ec⟩ := aim_pos h (hz a)
    rw [ec]
    exact (hp.smul hc).eventually
  have := aiming_neBot h
  obtain ⟨T, ht, hs'⟩ := ((aiming_time G p).and (eventually_all.mpr hs)).exists
  refine ⟨lens G (-p) e R T, ⟨hg, ?_⟩, fun a ha => hs' ⟨a, ha⟩⟩
  exact hr.camera (he.camera hg (focus_time hg ht))

lemma write_lens {G : Mat 4 4} {p q : V 3} (hp : Beam G p)
    (hn : dir p ≠ dir q) {e : Pair} (he : Pos G q e) {ι : Type} [Finite ι]
    (k : ι → V 4) {S : ι → Set (V 3)} (hS : ∀ i, S i ∈ 𝓝 (aim G p 1 (k i))) :
    ∃ F, Lens G F ∧ frame G q (F.col 0) e = F ∧ ∀ i, demand F (k i) ∈ S i := by
  have := aiming_neBot hp
  have hs (i : ι) : ∀ᶠ T in aiming G p, demand (lens G q e 1 T) (k i) ∈ S i :=
    aim_limit hp ⟨hp.sliced, he.ne⟩ hn he Turn.one (k i) (hS i)
  obtain ⟨T, ht, hs'⟩ := ((aiming_time G p).and (eventually_all.mpr hs)).exists
  simp only [lens, mul_one] at hs'
  exact ⟨_, ⟨hp.sliced, he.camera hp.sliced (focus_time hp.sliced ht)⟩, rfl, hs'⟩

end

/-- Vertical frequency. -/
def freq (G : Mat 4 4) (p : V 3) : ℝ :=
  wav G p ⬝ᵥ tx (Real.sqrt (-(G 0 0)))⁻¹ 0

section
variable {G : Mat 4 4} {p : V 3}

lemma freq_pos (hg : Sliced G) (ht : G 0 0 < 0) (hp : p ≠ 0) : 0 < freq G p := by
  have f : (Cone.ofSlice G).time (tx (Real.sqrt (-(G 0 0)))⁻¹ 0) := by
    have e (r : ℝ) : tx r 0 = r • (Pi.single 0 1 : V 4) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [e]
    apply hg.good.time_smul (inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 ht)))
    exact ⟨by rwa [bil_single], by simp⟩
  rw [freq, wav_dot hg hp]
  refine mul_pos_of_neg_of_neg (aff_neg hg hp)
    (hg.good.bil_causal_time (Bichar.tang_causal hg hp) f ?_)
  intro h; exact one_ne_zero ((Spin.tang_time ..).symm.trans (congrFun h 0))

open scoped Matrix.Norms.Elementwise

lemma freq_cts (hg : Sliced G) (ht : G 0 0 < 0) (hp : p ≠ 0) :
    ContinuousAt (fun z => freq z.1 z.2) (G, p) := by
  apply (cd_wav (n := 0) hg hp).continuousAt.dotProduct
  refine ContinuousAt.tx (ContinuousAt.inv₀ ?_ (Real.sqrt_pos.2 (neg_pos.2 ht)).ne') continuousAt_const
  fun_prop

end

/-! ## Standard choices -/

set_option genSizeOf false
set_option genInjectivity false

/-- Macro/gate data fixed even before the cavity scale. -/
structure Reel where
  φ : Farm
  r : ℝ
  s : Shell
  c : Circuit
  d : Hb.Design
  Λ : ℝ
  /-- Raw logic frame. -/
  F : Mat 4 4
  /-- Write time offset. -/
  w : ℝ
  /-- Write aiming momentum. -/
  p : V 3
  /-- Generous bound for terminal frequencies and reciprocals. -/
  M : ℝ

namespace Reel

variable (D : Reel)

/-- We work on the fake chamber, agreeing with the actual for the clean host. -/
abbrev g := D.s.fi

def wr : Phase := D.s.red D.w

def time (l : Gate) : ℝ :=
  if l.Emits then 0 else D.w

def x (l : Gate) : V 3 :=
  if l.Emits then 0 else D.wr.1

def G (l : Gate) := D.g (tx (D.time l) (D.x l))

def mom (a : Hb.Arm) : V 3 :=
  if a.gate.Emits then demand D.F (D.d.normal a)
  else aim (D.G a.gate) D.p 1 (D.d.normal a)

def seat (a : Hb.Arm) : Phase := (D.x a.gate, D.mom a)

def back (a : Hb.Arm) : Phase :=
  ray D.g (D.time a.gate) (D.seat a) 0

variable [SiteCore]

structure Base : Prop where
  host : Header D.φ D.r D.s
  clean : D.s.i = D.g
  vert : D.g 0 0 0 < 0
  good : D.d.Good D.c D.Λ
  logic : Lens (D.g 0) D.F
  angle {a} : a ∈ D.c.arms → Oblique (demand D.F (D.d.normal a))
  write : ToRed D.s D.w D.p

structure Good : Prop extends D.Base where
  bound : 2 ≤ D.M
  freq {a} : a ∈ D.c.arms → freq (D.g 0) (D.back a).2 ∈ Ioo (2 / D.M) (D.M / 2)

variable {D}

omit [SiteCore] in
lemma gLogic {l : Gate} (h : l.Emits) : D.G l = D.g 0 := by simp [G, x, time, h]

omit [SiteCore] in
lemma gWrite {l : Gate} (h : ¬l.Emits) : D.G l = D.g (tx D.w D.wr.1) := by simp [G, x, time, h]

namespace Base

variable (d : D.Base)
include d

lemma oblique {a : Hb.Arm} (ha : a ∈ D.c.arms) (hl : a.gate.Emits) : Oblique (D.mom a) := by
  rw [mom, ite_eq_left hl]
  exact d.angle ha

lemma logic_sep {a b : Hb.Arm} (ha : a ∈ D.c.arms) (hb : b ∈ D.c.arms)
    (hne : a ≠ b) (he : a.gate = b.gate) (hl : a.gate.Emits) :
    dir (D.mom a) ≠ dir (D.mom b) := by
  rw [mom, ite_eq_left hl, mom, ite_eq_left (he ▸ hl)]
  exact d.logic.sep_arm d.good ha hb hne he

lemma beam : Spin.Beam (D.g (tx D.w D.wr.1)) D.p :=
  ⟨d.write.through.lives.start.1.sliced, d.write.through.lives.start.2⟩

lemma write_mom {a : Hb.Arm} (ha : a ∈ D.c.arms) (hl : ¬a.gate.Emits) :
    ∃ c : ℝ, 0 < c ∧ D.mom a = c • D.p := by
  rw [mom, ite_eq_right hl, gWrite hl]
  exact aim_pos d.beam (strength_write d.good ha hl)

variable [HeaderFace]

lemma line {a : Hb.Arm} (ha : a ∈ D.c.arms) :
    Line D.s (D.time a.gate) (D.x a.gate) (D.mom a) := by
  by_cases hl : a.gate.Emits
  · rw [time, x, ite_eq_left hl, ite_eq_left hl]
    exact center_line d.host (d.oblique ha hl).1
  · obtain ⟨c, hc, e⟩ := d.write_mom ha hl
    rw [time, x, ite_eq_right hl, ite_eq_right hl, e]
    exact d.write.smul hc

lemma mom_ne {a : Hb.Arm} (ha : a ∈ D.c.arms) : D.mom a ≠ 0 :=
  (d.line ha).through.lives.start.2

omit [HeaderFace] in
lemma sliced (l : Gate) : Sliced (D.G l) := by
  by_cases h : l.Emits
  · rw [gLogic h]
    exact d.logic.sliced
  · rw [gWrite h]
    exact d.beam.sliced

lemma back_zero {a : Hb.Arm} (ha : a ∈ D.c.arms) : (D.back a).1 = 0 :=
  (d.line ha).to_center

lemma back_ok {a : Hb.Arm} (ha : a ∈ D.c.arms) : Onstage (D.back a).2 :=
  (d.line ha).correct

end Base

lemma exists_good [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI] [Sheet.ArenaAPI]
    {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
    (hc : s.i = s.fi) (hv : s.fi 0 0 0 < 0)
    {c : Circuit} {d : Hb.Design} {Λ : ℝ} (hd : d.Good c Λ) :
    ∃ F w p M, Good ⟨φ, r, s, c, d, Λ, F, w, p, M⟩ := by
  obtain ⟨F, hl, ha⟩ := logic_lens hd (zero_reg hs).sliced
  obtain ⟨w, p, hp⟩ := red_line hs
  let D (M : ℝ) : Reel := ⟨φ, r, s, c, d, Λ, F, w, p, M⟩
  have h (M : ℝ) : (D M).Base := ⟨hs, hc, hv, hd, hl, ha _, hp⟩
  let f (a : c.arms) := freq (s.fi 0) ((D 0).back a.val).2
  have hf (a : c.arms) : ∀ᶠ M in atTop, f a ∈ Ioo (2 / M) (M / 2) := by
    have hp : 0 < f a := freq_pos hl.sliced hv ((h 0).back_ok a.property).1
    exact ((tendsto_const_nhds.div_atTop tendsto_id).eventually (eventually_lt_nhds hp)).and
      ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually (eventually_gt_atTop _))
  obtain ⟨M, hm, hf'⟩ := ((eventually_ge_atTop 2).and (eventually_all.mpr hf)).exists
  exact ⟨_, _, _, _, h M, hm, fun ha => hf' ⟨_, ha⟩⟩

end Reel

/-! ## Refocusing after choosing lifts -/

abbrev Frames := Gate → Mat 4 4

namespace Frames

variable (A : Frames) (D : Reel)

/-- Nominal demand. -/
def mom (a : Hb.Arm) := demand (A a.gate) (D.d.normal a)

/-- Nominal seat. -/
def seat (a : Hb.Arm) : Phase := (D.x a.gate, A.mom D a)

structure Ready (ε : ℝ) : Prop where
  lens {l} : l ∈ D.c.gates → Lens (D.G l) (A l)
  near {a} : a ∈ D.c.arms → dist (A.mom D a) (D.mom a) < ε

def Exhibits (l : Gate) (e : Spin.Pair) : Prop :=
  Spin.frame (D.G l) D.wr.2 ((A l).col 0) e = A l

variable [SiteCore] {D}
variable (d : D.Base)
include d

lemma choose [HeaderFace] {ε : ℝ} (hε : 0 < ε) {e : Gate → Spin.Pair}
    (he : ∀ l ∈ D.c.gates, ¬l.Emits → Spin.Pos (D.G l) D.wr.2 (e l)) :
    ∃ A : Frames, A.Ready D ε ∧ ∀ l ∈ D.c.gates, ¬l.Emits → A.Exhibits D l (e l) := by
  have h (l : Gate) (hl : l ∈ D.c.gates) : ∃ F,
      Lens (D.G l) F ∧
      (¬ l.Emits → Spin.frame (D.G l) D.wr.2 (F.col 0) (e l) = F) ∧
      ∀ a ∈ D.c.arms, a.gate = l → dist (demand F (D.d.normal a)) (D.mom a) < ε := by
    by_cases hl' : l.Emits
    · rw [Reel.gLogic hl']
      refine ⟨D.F, d.logic, fun h => (h hl').elim, fun a _ e => ?_⟩
      rw [Reel.mom, ite_eq_left (e ▸ hl'), dist_self]
      exact hε
    · have hp : Spin.Beam (D.G l) D.p := by
        rw [Reel.gWrite hl']; exact d.beam
      let k (a : D.c.arms) := D.d.normal a.val
      obtain ⟨F, hf, hw, hd⟩ := write_lens hp (d.write.off d.host) (he _ hl hl') k
        (fun i => Metric.ball_mem_nhds (aim (D.G l) D.p 1 (k i)) hε)
      refine ⟨_, hf, fun _ => hw, fun a ha e => ?_⟩
      rw [Reel.mom, ite_eq_right (e ▸ hl'), e]
      exact hd ⟨a, ha⟩
  choose! A ha hw hd using h
  exact ⟨A, ⟨ha _, fun h => hd _ (D.c.mem_arms.mp h).1 _ h rfl⟩, hw⟩

lemma Ready.sep {A : Frames} {ε : ℝ} (h : A.Ready D ε)
    {a b : Hb.Arm} (ha : a ∈ D.c.arms) (hb : b ∈ D.c.arms)
    (hne : a ≠ b) (he : a.gate = b.gate) :
    dir (A.mom D a) ≠ dir (A.mom D b) := by
  rw [mom, mom, he]
  exact (h.lens (D.c.mem_arms.mp hb).1).sep_arm d.good ha hb hne he

lemma Ready.write_sep [HeaderFace] [Sheet.ArenaAPI] {A : Frames} {ε : ℝ} (h : A.Ready D ε)
    {a b : Hb.Arm} (ha : a ∈ D.c.arms) (hb : b ∈ D.c.arms)
    (hne : a ≠ b) (he : a.gate = b.gate)
    (xa : Through D.g vault D.w (A.seat D a) 0)
    (xb : Through D.g vault D.w (A.seat D b) 0)
    (hx : rad (ray D.g D.w (A.seat D a) 0).1 ≤ D.φ.rho) :
    (ray D.g D.w (A.seat D a) 0).1 ≠ (ray D.g D.w (A.seat D b) 0).1 := by
  unfold seat at *
  rw [← he] at xb ⊢
  exact terminal_sep d.host d.write.time xa xb hx (h.sep d ha hb hne he)

end Frames

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates
