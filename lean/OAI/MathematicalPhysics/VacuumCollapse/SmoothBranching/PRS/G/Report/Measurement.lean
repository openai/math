module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Early
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Explicit news computation

Together with the through-equations, the coverage by calibrated round
cuts is enough to use a manifestly regular formula for the news. We omit
the cutoff and use `lastSlot` (the null transverse) algebraically.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter ADS Coord Stage NP.G
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

@[expose] public section

lemma d {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x}
    (h : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by decide)

variable (w : CapWing) (R : ℝ)

def canvas (z) := scale w R z ^ 2 • w.c.g (cut w R z)
def ruling := pd 0 (cut w R)
def side (z) (i : Fin 3) := pd i.succ (cut w R) z
def seed (z) (i) := pd i w.c.Ω (cut w R z)

def normal (z) :=
  lastSlot (canvas w R z) (ruling w R z) (side w R z) (seed w R z)

def bendForm (z : V 4) : Mat 3 3 :=
  Matrix.of fun i j =>
    second w.c.g (cut w R) z (normal w R z) i.succ j.succ

def crease (z) :=
  let B := bendForm w R z
  (2 * scale w R z ^ 2) • (B - (B.trace / 2) • NP.q z)

def unitize (z : V 4) := tx (z 0) (dir (sp z))

def surface := crease w R ∘ unitize
def recount := pd 0 (surface w R)

variable {w R} {z : V 4} {n : V 3} {u : ℝ}

lemma sp_ne (hn : n ≠ 0) (u : ℝ) : sp (tx u n) ≠ 0 := by rwa [sp_tx]

lemma nbhd (hz : sp z ≠ 0) : ∀ᶠ y in 𝓝 z, sp y ≠ 0 :=
  continuous_sp.continuousAt.eventually_ne hz

lemma q_tx (u n) : NP.q (tx u n) = screen n := by rw [NP.q, screen, sp_tx]

lemma screen_kills (hn : rad n = 1) : screen n *ᵥ n = 0 := by
  simp [screen, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, rad_eq_one.mp hn]

lemma radial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 3 → F} (he : f ∘ dir = f) (hn : rad n = 1)
    (hd : DifferentiableAt ℝ f n) : fderiv ℝ f n n = 0 := by
  rw [← he, fderiv_comp _ (by rwa [dir_eq hn]) (differentiableAt_dir (nz hn)),
    ContinuousLinearMap.comp_apply, ← jacmat_mulVec, jac_screen hn, screen_kills hn, map_zero]

namespace Plate
variable (h : Plate w R)
include h

lemma map_cut (hz : sp z ≠ 0) : cut w R z ∈ w.face R := (h.maps _ hz).1
lemma pos_scale (hz : sp z ≠ 0) : 0 < scale w R z := h.scale_pos _ hz
lemma isMetric (hz : sp z ≠ 0) : IsMetricAt ∞ w.c.g (cut w R z) :=
  h.metric (h.map_cut hz)

lemma ruling_eq (hz : sp z ≠ 0) :
    ruling w R z = (scale w R z)⁻¹ • gradUp w.c.g w.c.Ω (cut w R z) := by
  have e := h.velocity (z 0) hz
  rwa [tx_sp] at e

lemma symm (hz : sp z ≠ 0) : (canvas w R z).IsSymm :=
  (h.isMetric hz).isSymm.smul _

lemma pairing (hz : sp z ≠ 0) (v) :
    bil (canvas w R z) (ruling w R z) v =
      scale w R z * fderiv ℝ w.c.Ω (cut w R z) v := by
  rw [canvas, smul_bil, h.ruling_eq hz, bil_smul_left, bil_grad (h.isMetric hz)]
  field_simp [(h.pos_scale hz).ne']

lemma orth (hz : sp z ≠ 0) (i) :
    bil (canvas w R z) (ruling w R z) (pd i (cut w R) z) = 0 := by
  have e : w.c.Ω ∘ cut w R =ᶠ[𝓝 z] fun _ => 0 :=
    (nbhd hz).mono fun _ hy => (h.map_cut hy).2
  rw [h.pairing hz, ← pd_comp (d (h.cd (h.map_cut hz))) (d (h.cd_cut hz)),
    e.pd_eq, pd_const, mul_zero]

lemma side_eq (u) (hn : n ≠ 0) (i) :
    side w R (tx u n) i = pd i ((fullCap w R).cut u) n := (h.pd_cut u hn i).symm

lemma hasScreen' (u) (hn : rad n = 1) :
    Screen (tx u n) (canvas w R (tx u n)) (ruling w R (tx u n)) (side w R (tx u n)) := by
  have h0 := nz hn
  have hz := sp_ne h0 u
  refine ⟨show rad (sp _) = 1 by rwa [sp_tx], h.symm hz, h.orth hz 0,
    fun i => h.orth hz i.succ, ?_, ?_⟩
  · intro i j
    rw [canvas, smul_bil, cut_tx, scale_tx, h.side_eq u h0, h.side_eq u h0,
      q_tx, ← h.sphere u hn, Matrix.smul_apply, pullback, pull_apply]
    rfl
  · simp only [sp_tx, h.side_eq u h0]
    rw [← fderiv_apply_eq_sum_pd]
    exact radial (funext (cut_dir _ _)) hn (d (h.cd_ring u h0))

lemma hasScreen (hz : rad (sp z) = 1) :
    Screen z (canvas w R z) (ruling w R z) (side w R z) := by
  simpa only [tx_sp] using h.hasScreen' (z 0) hz

lemma bait (hz : sp z ≠ 0) :
    bil (canvas w R z) (seed w R z) (ruling w R z) ≠ 0 := by
  have hd := (h.outflow (h.map_cut hz) (h.maps _ hz).2).1
  rw [bil_comm (h.symm hz), h.pairing hz, fderiv_apply_eq_sum_pd]
  refine mul_ne_zero (h.pos_scale hz).ne' (dotProduct_self_eq_zero.not.mpr fun he => ?_)
  change 0 < ((w.c.g (cut w R z))⁻¹ *ᵥ seed w R z) 0 at hd
  simp [he] at hd

lemma transverse_iff_slot (u) (hn : n ≠ 0) (v) :
    (fullCap w R).IsTransverse u n v ↔
      LastSlot (canvas w R (tx u n)) (ruling w R (tx u n)) (side w R (tx u n)) v := by
  have hz := sp_ne hn u
  have hl := (bil_comm (h.symm hz) v _).trans (h.pairing hz v)
  rw [scale_tx, cut_tx] at hl
  have he (e) : bil (canvas w R (tx u n)) v e = 0 ↔
      bil (w.c.g ((fullCap w R).cut u n)) v e = 0 := by
    rw [canvas, smul_bil, cut_tx, mul_eq_zero, or_iff_right (pow_ne_zero _ (h.pos_scale hz).ne')]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨hl.trans c, fun i => by rw [he, h.side_eq u hn]; exact b i, (he v).mpr a⟩
  · rintro ⟨a, b, c⟩
    exact ⟨(he v).mp c, fun i => by rw [← he, ← h.side_eq u hn]; exact b i, hl.symm.trans a⟩

variable [GAPI]

lemma slot (hz : rad (sp z) = 1) :
    LastSlot (canvas w R z) (ruling w R z) (side w R z) (normal w R z) :=
  GAPI.lastSlot_valid (h.hasScreen hz) _ (h.bait (nz hz))

lemma iff_normal (u) (hn : rad n = 1) {v} :
    (fullCap w R).IsTransverse u n v ↔ v = normal w R (tx u n) := by
  have hs := h.slot (z := tx u n) (by rwa [sp_tx])
  rw [h.transverse_iff_slot u (nz hn)]
  exact ⟨fun hv => GAPI.lastSlot_unique (h.hasScreen' u hn) hv hs, fun e => e.symm ▸ hs⟩

lemma normal_spec (u) (hn : rad n = 1) :
    (fullCap w R).IsTransverse u n (normal w R (tx u n)) :=
  (h.iff_normal u hn).mpr rfl

lemma normal_eq (u) (hn : rad n = 1) :
    (fullCap w R).transverse u n = normal w R (tx u n) :=
  (h.iff_normal u hn).mp (Classical.epsilon_spec ⟨_, h.normal_spec u hn⟩)

end Plate

/-! ## Regularity -/

namespace Stage.Varies

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Stage} {x : E} {m n : ℕ}

lemma inner {u v : S.Ix → E → V n}
    (hu : S.Varies u x) (hv : S.Varies v x) :
    S.Varies (fun i a => u i a ⬝ᵥ v i a) x :=
  (hu.pair hv).post (contDiffAt_fst.dotProduct contDiffAt_snd)

lemma form {g : S.Ix → E → Mat n n} {u v : S.Ix → E → V n}
    (hg : S.Varies g x) (hu : S.Varies u x) (hv : S.Varies v x) :
    S.Varies (fun i a => bil (g i a) (u i a) (v i a)) x :=
  hu.inner (hg.mv hv)

lemma gamma {g : S.Ix → V 4 → Mat 4 4} {p u v : S.Ix → E → V 4}
    (hp : S.Varies p x) (hg : S.Varies g (p S.o x))
    (hd : (g S.o (p S.o x)).det ≠ 0)
    (hu : S.Varies u x) (hv : S.Varies v x) :
    S.Varies (fun i a => christApply (g i) (p i a) (u i a) (v i a)) x :=
  let h := hp.andThen (hg.Γ hd)
  pi fun i => sum fun j => sum fun k =>
    ((((h.app i).app j).app k).mul (hu.app j)).mul (hv.app k)

lemma accel {g : S.Ix → V 4 → Mat 4 4} {p : S.Ix → V m → V 4} {x}
    (hp : S.Varies p x) (hg : S.Varies g (p S.o x))
    (hd : (g S.o (p S.o x)).det ≠ 0) (j k) :
    S.Varies (fun i a => acc (g i) (p i) a j k) x :=
  ((hp.pd k).pd j).add (hp.gamma hg hd (hp.pd j) (hp.pd k))

lemma slot {G : S.Ix → E → Mat 4 4} {l v : S.Ix → E → V 4}
    {e : S.Ix → E → Fin 3 → V 4}
    (hG : S.Varies G x) (hl : S.Varies l x) (he : S.Varies e x) (hv : S.Varies v x)
    (hd : bil (G S.o x) (v S.o x) (l S.o x) ≠ 0) :
    S.Varies (fun i a => lastSlot (G i a) (l i a) (e i a) (v i a)) x := by
  have ht := ((hG.form hv hl).inv hd).smul hv
  have hu := ht.sub (sum fun j => (hG.form ht (he.app j)).smul (he.app j))
  exact hu.sub (((hG.form hu hu).div (const (c := (2 : ℝ))) (by norm_num)).smul hl)

lemma outer {u : S.Ix → E → V m} {v : S.Ix → E → V n}
    (hu : S.Varies u x) (hv : S.Varies v x) :
    S.Varies (fun i a => Matrix.vecMulVec (u i a) (v i a)) x :=
  mat fun _ _ => (hu.app _).mul (hv.app _)

lemma sphere : S.Varies (fun _ => NP.q) z :=
  const.sub (id.space.outer id.space)

lemma unit (hz : sp z ≠ 0) : S.Varies (fun _ => unitize) z :=
  (id.app 0).pack (id.space.post (contDiffAt_dir hz))

end Stage.Varies

lemma unit_mem (hz : sp z ≠ 0) : rad (sp (unitize z)) = 1 := by
  rw [unitize, sp_tx, rad_dir hz]

lemma fixed_unit (hz : rad (sp z) = 1) : unitize z = z := by
  rw [unitize, dir_eq hz, tx_sp]

namespace Story
variable {S : Stage} {w : S.Ix → CapWing} (h : Story S w R)
include h

lemma reg_canvas (hz : sp z ≠ 0) : S.Varies (fun i => canvas (w i) R) z :=
  ((h.reg_scale hz).pow 2).smul ((h.reg_cut hz).andThen (h.reg_g (h.map_cut hz)))

lemma reg_normal (hz : sp z ≠ 0) : S.Varies (fun i => normal (w i) R) z :=
  (h.reg_canvas hz).slot ((h.reg_cut hz).pd 0) (Varies.pi fun _ => (h.reg_cut hz).pd _)
    (Varies.pi fun _ => (h.reg_cut hz).andThen ((h.reg_Ω (h.map_cut hz)).pd _))
    (h.bait hz)

lemma reg_B (hz : sp z ≠ 0) : S.Varies (fun i => bendForm (w i) R) z := by
  have hp := h.reg_cut hz
  have hg := h.reg_g (h.map_cut hz)
  exact Varies.mat fun j k => ((hp.andThen hg).form (h.reg_normal hz)
    (hp.accel hg (h.isMetric hz).det_ne _ _)).neg

lemma reg_crease (hz : sp z ≠ 0) : S.Varies (fun i => crease (w i) R) z := by
  have hB := h.reg_B hz
  have two := Varies.const (c := (2 : ℝ)) (S := S) (x := z)
  exact (two.mul ((h.reg_scale hz).pow 2)).smul
    (hB.sub ((hB.tr.div two (by norm_num)).smul Varies.sphere))

lemma reg_surface (hz : sp z ≠ 0) : S.Varies (fun i => surface (w i) R) z :=
  (Varies.unit hz).andThen (h.reg_crease (nz (unit_mem hz)))

lemma reg_recount (hz : sp z ≠ 0) : S.Varies (fun i => recount (w i) R) z :=
  (h.reg_surface hz).pd 0

end Story

/-! ## Agreement with measured shear -/

namespace Plate
variable (h : Plate w R)
include h

lemma bendForm_ring (u) (hn : n ≠ 0) : bendForm w R (tx u n) =
    second w.c.g ((fullCap w R).cut u) n (normal w R (tx u n)) := by
  ext i j
  rw [show (fullCap w R).cut u = cut w R ∘ tx u from funext fun _ => (cut_tx ..).symm]
  rw [second, Matrix.of_apply, acc_slice ((h.cd_cut (sp_ne hn u)).of_le (by decide))]
  rfl

variable [GAPI] [Static.API] [SecondAPI]

lemma pure (hu : u ≤ first R) (hn : rad n = 1) :
    ∃ c : ℝ, bendForm w R (tx u n) = c • screen n := by
  obtain ⟨v, hv, hp, hΩ, c, he⟩ := h.transverse (rho_spec h.far hu).1 hn
  have hg := h.early_germ hu (nz hn)
  have hn' : v = normal w R (tx u n) := by
    rw [← h.iff_normal u hn]
    simp only [Box.IsTransverse, hg.self_of_nhds, hg.pd_eq, (h.exact_cut hu (nz hn)).2]
    exact ⟨hv, hp, hΩ⟩
  refine ⟨c, ?_⟩
  rw [h.bendForm_ring u (nz hn), ← hn', second_congr .rfl hg, he]

lemma creased (hu : u ≤ first R) (hn : rad n = 1) : crease w R (tx u n) = 0 := by
  obtain ⟨c, hc⟩ := h.pure hu hn
  simp [crease, q_tx, hc, trace_screen hn]

lemma shear_eq (hz : sp z ≠ 0) : (fullCap w R).shear z = surface w R z := by
  have hn := rad_dir hz
  simp only [Box.shear, surface, Function.comp_apply, unitize]
  split_ifs with he
  · exact (h.creased he.le hn).symm
  · rw [crease, h.bendForm_ring _ (nz hn), h.normal_eq _ hn, scale_tx, q_tx]
    rfl

lemma crease_eq (hz : rad (sp z) = 1) : (fullCap w R).shear z = crease w R z := by
  rw [h.shear_eq (nz hz), surface, Function.comp_apply, fixed_unit hz]

lemma shear_near (hz : sp z ≠ 0) : (fullCap w R).shear =ᶠ[𝓝 z] surface w R :=
  (nbhd hz).mono fun _ => h.shear_eq

lemma cd_shear (hz : sp z ≠ 0) : ContDiffAt ℝ ∞ (fullCap w R).shear z :=
  (h.fixed.reg_surface hz).cd.congr_of_eventuallyEq (h.shear_near hz)

lemma cd_news (hz : sp z ≠ 0) : ContDiffAt ℝ ∞ (fullCap w R).news z :=
  (h.cd_shear hz).pd 0 le_rfl

lemma news_eq (hz : sp z ≠ 0) : (fullCap w R).news z = recount w R z :=
  (h.shear_near hz).pd_eq

lemma derivative (u) (hn : n ≠ 0) : HasDerivAt (fun t => (fullCap w R).shear (tx t n))
    ((fullCap w R).news (tx u n)) u :=
  hasDerivAt_tx_left (d (h.cd_shear (sp_ne hn u)))

lemma zero_shear (hu : u ≤ first R) (hn : n ≠ 0) : (fullCap w R).shear (tx u n) = 0 := by
  rw [h.shear_eq (sp_ne hn u), surface, Function.comp_apply, unitize, tx_zero, sp_tx,
    h.creased hu (rad_dir hn)]

lemma zero_news (hu : u ≤ first R) (hn : n ≠ 0) : (fullCap w R).news (tx u n) = 0 := by
  have hd := (h.derivative u hn).hasDerivWithinAt (s := Iic u)
  exact (uniqueDiffWithinAt_Iic u).eq_deriv _ hd
    ((hasDerivWithinAt_const ..).congr (fun _ ht => h.zero_shear (le_trans ht hu) hn)
      (h.zero_shear hu hn))

end Plate

/-! ## Tensor properties -/

def angular (n : V 3) : Submodule ℝ (Mat 3 3) where
  carrier := {B | B.IsSymm ∧ B.trace = 0 ∧ B *ᵥ n = 0}
  zero_mem' := by simp [Matrix.IsSymm]
  add_mem' := by
    rintro B C ⟨s, t, k⟩ ⟨s', t', k'⟩
    exact ⟨s.add s', by simp [t, t'], by simp [Matrix.add_mulVec, k, k']⟩
  smul_mem' := by
    rintro a B ⟨s, t, k⟩
    exact ⟨s.smul a, by simp [t], by simp [Matrix.smul_mulVec, k]⟩

lemma angular_diff {f : ℝ → Mat 3 3} {v} (h : HasDerivAt f v u)
    (ha : ∀ t, f t ∈ angular n) : v ∈ angular n := by
  refine (angular n).closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope
    (.of_forall fun t => ?_)
  rw [slope_def_module]
  exact (angular n).smul_mem _ ((angular n).sub_mem (ha t) (ha u))

lemma angular_of_dir {B : Mat 3 3} (h : B ∈ angular (dir n)) : B ∈ angular n := by
  rcases h with ⟨s, t, k⟩
  refine ⟨s, t, ?_⟩
  rw [← rad_smul_dir n, Matrix.mulVec_smul, k, smul_zero]

lemma screen_symm (n) : (screen n).IsSymm := by simp [Matrix.IsSymm, screen]

lemma project_angular (hn : rad n = 1) {B : Mat 3 3} (hs : B.IsSymm) (hk : B *ᵥ n = 0) :
    B - (B.trace / 2) • screen n ∈ angular n :=
  ⟨hs.sub ((screen_symm n).smul _), by simp [trace_screen hn],
    by rw [Matrix.sub_mulVec, hk, Matrix.smul_mulVec, screen_kills hn, smul_zero, sub_self]⟩

/-- The redundant-slot second form has no radial part. -/
lemma second_kills [SecondAPI] {f : V 3 → V 4} (he : f ∘ dir = f) (hn : rad n = 1)
    (hf : ContDiffAt ℝ 2 f n) {g} (hg : IsMetricAt 1 g (f n))
    {v} (hv : ∀ i, bil (g (f n)) v (pd i f n) = 0) :
    second g f n v *ᵥ n = 0 := by
  have h : (jacmat f n)ᵀ *ᵥ (g (f n) *ᵥ v) = 0 := funext fun i =>
    (bil_comm hg.isSymm _ _).trans (hv i)
  have e := second_precomp (g := g) (f := f) (ν := v)
    (he := contDiffAt_dir (nz hn)) (hg := by rwa [dir_eq hn])
    (hf := by rwa [dir_eq hn]) (hn := by rwa [dir_eq hn])
  rw [he] at e
  rw [e, jac_screen hn, pull, ← Matrix.mulVec_mulVec, screen_kills hn, Matrix.mulVec_zero]

namespace Plate
variable (h : Plate w R) [GAPI] [SecondAPI]
include h

lemma bendForm_shape (u) (hn : rad n = 1) :
    (bendForm w R (tx u n)).IsSymm ∧ bendForm w R (tx u n) *ᵥ n = 0 := by
  have hf := (h.cd_ring u (nz hn)).of_le (show 2 ≤ ∞ by decide)
  have hg := (h.metric (h.maps u (nz hn)).1).of_le (show 1 ≤ ∞ by decide)
  rw [h.bendForm_ring u (nz hn)]
  exact ⟨second_symm hg hf _,
    second_kills (f := (fullCap w R).cut u) (funext (cut_dir _ _)) hn hf hg (h.normal_spec u hn).2.1⟩

lemma crease_angular (u) (hn : rad n = 1) : crease w R (tx u n) ∈ angular n := by
  obtain ⟨hs, he⟩ := h.bendForm_shape u hn
  rw [crease, q_tx]
  exact (angular n).smul_mem _ (project_angular hn hs he)

variable [Static.API]

lemma shear_angular (u) (hn : n ≠ 0) : (fullCap w R).shear (tx u n) ∈ angular n := by
  rw [h.shear_eq (sp_ne hn u), surface, Function.comp_apply, unitize, tx_zero, sp_tx]
  exact angular_of_dir (h.crease_angular u (rad_dir hn))

lemma news_angular (u) (hn : n ≠ 0) : (fullCap w R).news (tx u n) ∈ angular n :=
  angular_diff (h.derivative u hn) (fun _ => h.shear_angular _ hn)

lemma marking : Marked (fullCap w R) where
  life := h.life
  target u _ hn := let m := h.maps u hn; ⟨m.1.1, m.1.2, m.2⟩
  cover hK hΩ := h.covers ⟨hK, hΩ⟩
  unique := h.unique
  cd_cut u _ := h.cd_cut₂ u
  cd_scale u _ := h.cd_scale₂ u
  pos := h.scale_pos
  early {u n} hu hn := by
    rw [(h.exact_cut hu hn).1, (h.exact_cut hu hn).2]
    obtain ⟨hr, he⟩ := rho_spec h.far hu
    have hp := h.pos10.trans_le hr
    refine ⟨rho u • dir n, ?_⟩
    rw [dir_smul hp, dir_dir, rad_smul, abs_of_pos hp, rad_dir hn, mul_one]
    exact ⟨hr, rfl, he.symm, rfl, rfl⟩
  round := h.sphere
  transverse_iff u _ _ hn := by rw [h.normal_eq u hn, h.iff_normal u hn]
  shear u _ hn := by
    rw [h.crease_eq (by rwa [sp_tx]), crease, h.bendForm_ring u (nz hn), q_tx,
      h.normal_eq u hn, scale_tx]
    rfl
  cd u _ hn := ⟨h.cd_shear (sp_ne hn u), h.cd_news (sp_ne hn u)⟩
  stf u _ := h.news_angular u
  zero hu hn := ⟨h.zero_shear hu hn, h.zero_news hu hn⟩

lemma calibrated : Calibrated (fullCap w R) where
  toMarked := h.marking
  static_cut := h.at_radius
  velocity u _ := h.velocity u
  angular u _ := h.shear_angular u
  cd_transverse u n hn := by
    have hz := sp_ne hn u
    exact ((Varies.unit hz).andThen (h.fixed.reg_normal (nz (unit_mem hz)))).cd.congr_of_eventuallyEq
      ((nbhd hz).mono fun _ hy => h.normal_eq _ (rad_dir hy))

end Plate

/-! ## Realization and pairs -/

/-- Unbent leg extending all the face geometry. -/
structure Replay (w : CapWing) (R : ℝ) (l : NP.Leg) : Prop where
  good : l.Good ∞
  K : l.K = w.area R
  v : l.v = w.v
  g {p} : p ∈ w.face R → l.g =ᶠ[𝓝 p] w.c.g
  Ω : l.Ω = w.c.Ω

lemma Replay.face {l} (h : Replay w R l) : l.face = w.face R := by
  rw [NP.Leg.face, h.K, h.Ω]
  rfl

structure Authentic (w : CapWing) (R : ℝ) : Prop extends Plate w R where
  replay : ∃ l, Replay w R l

lemma realize [Box.NewsAPI] [Static.API] (hs : w.Sound R) (hb : w.Backup R) :
    Authentic w R := by
  obtain ⟨d, c, hp, ha, hΩ, hg, l, hl, hK, hv, hlg, hlΩ⟩ := hb.backup
  have hr : Replay w R l :=
    ⟨hl, hK, hv, fun hm => by rw [hlg]; exact hg _ hm, hlΩ.trans hΩ⟩
  let b : Box := ⟨w.K, R, c, w.v, 0, 0⟩
  have hy : b.Past d.flipK := by
    change Quiet.Past _ _ _ d.flipK.flipK .. ∧ _
    rw [Data.flipK_flipK]
    exact ⟨hp, ha⟩
  have ham : Album w R := ⟨hs, fun {p} hm => by
    refine ⟨l, ?_⟩
    filter_upwards [hl.equations p (by rw [hK]; exact hm.1), hr.g hm] with q he ge
    exact ⟨he, ge.symm, congrFun hr.Ω.symm q⟩⟩
  have par : Parent w R b :=
    ⟨ham, rfl, rfl, hΩ, fun hm => hg _ hm, Box.NewsAPI.past_calibration hy⟩
  exact ⟨par.plate, _, hr⟩

lemma Album.face_ne_zero (h : Album w R) {p} (hm : p ∈ w.face R) : p ≠ 0 := by
  rintro rfl
  exact one_ne_zero (h.near.self_of_nhds.symm.trans hm.2)

def near {X : Type} [TopologicalSpace X] (x : X) : Stage := ⟨X, x, 𝓝 x⟩

section
variable {X : Type} [TopologicalSpace X] {r : Raw X} {a : Car X}
variable [Box.NewsAPI] [Static.API]

lemma actual (h : a.Ready r) (b x) : Authentic (a.cap b x) a.R :=
  realize (h.sound b x) (h.backup b x)

lemma narrative (h : a.Ready r) (b x) :
    Story (near x) (fun i => a.cap b i.i) a.R where
  toPlate := (actual h b x).toPlate
  reg_g hm := Varies.of_tends (S := near x) (f := fun y => (a.cap b y).c.g)
    ((h.sweep b).metric x _ hm.1 ((actual h b x).face_ne_zero hm)).tends
  reg_Ω hm := Varies.of_tends (S := near x) (f := fun y => (a.cap b y).c.Ω)
    ((h.sweep b).scale x _ hm.1).tends

lemma N_tends [GAPI] [SecondAPI] (h : a.Ready r) (b x) (hz : sp z ≠ 0) :
    TendsCAt ∞ (𝓝 x) (fun y => (a.full b y).news) (a.full b x).news z :=
  ((narrative h b x).reg_recount hz).slice.congr
    ((tendsto_snd.eventually (nbhd hz)).mono fun _ hy => ((actual h b _).news_eq hy).symm)
    ((nbhd hz).mono fun _ hy => ((actual h b _).news_eq hy).symm)

end

structure Duplicate (w w' : CapWing) (R : ℝ) (z : V 4) : Prop where
  g : w.c.g =ᶠ[𝓝 (cut w R z)] w'.c.g
  Ω : w.c.Ω =ᶠ[𝓝 (cut w R z)] w'.c.Ω
  path : cut w R =ᶠ[𝓝 z] cut w' R
  factor : scale w R =ᶠ[𝓝 z] scale w' R

namespace Duplicate
variable {w' : CapWing} (h : Duplicate w w' R z)
include h

lemma normal_eq : normal w R z = normal w' R z := by
  unfold normal canvas ruling side seed
  simp only [h.path.pd_eq, h.factor.self_of_nhds,
    h.Ω.pd_eq, h.g.self_of_nhds]
  rw [h.path.self_of_nhds]

lemma crease_eq [SecondAPI] : crease w R z = crease w' R z := by
  have he : bendForm w R z = bendForm w' R z := by
    simp only [bendForm, second_congr h.g h.path, h.normal_eq]
  rw [crease, crease, he, h.factor.self_of_nhds]

end Duplicate

variable {w' : CapWing}

def Match (w w' : CapWing) (p : V 4) : Prop :=
  w.c.g =ᶠ[𝓝 p] w'.c.g ∧ w.c.Ω =ᶠ[𝓝 p] w'.c.Ω

lemma Match.near {p} (h : Match w w' p) : ∀ᶠ q in 𝓝 p, Match w w' q :=
  h.1.eventually_nhds.and h.2.eventually_nhds

namespace Plate
variable (h : Plate w R)
include h

lemma local_copy (hz : sp z ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, ∀ t ∈ uIcc (first R) (y 0), Match w w' ((fullCap w R).cut t (sp y))) :
    Duplicate w w' R z := by
  have e : ∀ᶠ y in 𝓝 z, cut w R y = cut w' R y ∧ scale w R y = scale w' R y := by
    filter_upwards [nbhd hz, he] with y hy ee
    exact Prod.mk.inj (transfer (fullCap w R) (fullCap w' R) (y 0) (sp y)
      (h.life _ hy) rfl ee).2.symm
  have g := he.self_of_nhds _ right_mem_uIcc
  exact ⟨g.1, g.2, e.mono fun _ => And.left, e.mono fun _ => And.right⟩

lemma duplicate (he : ∀ p ∈ w.face R, Match w w' p) (hz : sp z ≠ 0) :
    Duplicate w w' R z :=
  h.local_copy hz ((nbhd hz).mono fun _ hy t _ => he _ (h.maps t hy).1)

lemma identical [SecondAPI] [Static.API] [GAPI] (h' : Plate w' R)
    (he : ∀ p ∈ w.face R, Match w w' p) (hz : sp z ≠ 0) :
    (fullCap w R).news z = (fullCap w' R).news z := by
  have e := (nbhd hz).mono fun _ hy => (h.duplicate he (nz (unit_mem hy))).crease_eq
  rw [h.news_eq hz, h'.news_eq hz]
  exact (show surface w R =ᶠ[𝓝 z] surface w' R from e).pd_eq

omit h in
lemma rim_cut (n) :
    (fullCap w R).cut (first R) n = tx 0 ((10 * R) • dir n) := by
  exact congrArg Prod.fst (Evolution.flow_self ..)

lemma rim_match (h' : Plate w' R) (hn : n ≠ 0) :
    Match w w' ((fullCap w R).cut (first R) n) := by
  have r : rad ((10 * R) • dir n) = 10 * R := by
    rw [rad_smul, abs_of_pos h.pos10, rad_dir hn, mul_one]
  have l : R ≤ rad ((10 * R) • dir n) := by rw [r]; linarith only [h.pos]
  have e := (h.aligned l r.le).and (h'.aligned l r.le)
  rw [rim_cut]
  exact ⟨e.mono fun _ g => g.1.1.trans g.2.1.symm, e.mono fun _ g => g.1.2.trans g.2.2.symm⟩

lemma rim_local (h' : Plate w' R) (hz : sp z ≠ 0) (hu : z 0 = first R) :
    ∀ᶠ y in 𝓝 z, Duplicate w w' R y := by
  have e : ∀ᶠ y in 𝓝 z, ∀ t ∈ uIcc (first R) (y 0), Match w w' ((fullCap w R).cut t (sp y)) := by
    obtain ⟨_, hU, V, hV, he⟩ := mem_nhds_prod_iff.mp ((h.cd_cut₂ (first R) hz).continuousAt.eventually
      (h.rim_match h' hz).near)
    obtain ⟨a, b, hm, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    have h0 : ∀ᶠ y in 𝓝 z, y 0 ∈ Ioo a b :=
      (continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds (show z 0 ∈ _ by rwa [hu]))
    filter_upwards [h0, continuous_sp.continuousAt.eventually hV] with y ht hy t hm'
    exact he (a := (t, sp y)) ⟨hs (ordConnected_Ioo.uIcc_subset hm ht hm'), hy⟩
  filter_upwards [nbhd hz, e.eventually_nhds] with y hy ey
  exact h.local_copy hy ey

end Plate

end

variable {w w' : CapWing} {R : ℝ} {n : V 3}

/-! ## All required windows -/

def roof (s : ℝ) (p : V 4) := s - p 0

lemma cd_roof (s p) : ContDiffAt ℝ ∞ (roof s) p :=
  contDiffAt_const.sub (contDiff_apply ℝ ℝ 0).contDiffAt

lemma d_roof (s p v) : fderiv ℝ (roof s) p v = -v 0 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  have d : HasFDerivAt (roof s) _ p := (hasFDerivAt_const s p).sub L.hasFDerivAt
  rw [d.fderiv]
  simp [L]

lemma temporal {g} {p} (hg : Sliced (g p)) (s) :
    0 < gradUp g (roof s) p 0 ∧ bil (g p) (gradUp g (roof s) p) (gradUp g (roof s) p) < 0 := by
  have he : (fun i => pd i (roof s) p) = -Pi.single 0 (1 : ℝ) := by
    ext
    simp [pd, d_roof, Pi.single_apply, eq_comm]
  rw [gradUp, bil_raise_left hg.isSymm hg.det_ne, he]
  simp [Matrix.mulVec, hg.inv_neg]

def cropped (w : CapWing) (R s : ℝ) : Box :=
  ⟨w.K ∩ {p | p 0 ≤ s}, R, w.c, w.v, roof s, 0⟩

lemma cropped_valid {d : Data} (hp : Quiet.Past ∞ 1 R d w.c w.K w.v)
    (ha : Quiet.Aligned 1 R w.c) {s} (hs : s ∈ Ioo 0 (w.v 0)) :
    (cropped w R s).Future d := by
  have ne {p} (hm : p ∈ (cropped w R s).K) : p ≠ w.v := by
    rintro rfl
    exact hs.2.not_ge hm.2
  refine ⟨?_, ha, ?_⟩
  · exact ⟨fun hm => hp.vacuum hm.1, hp.mass, hp.radius, fun hm => hp.inner hm.1,
      fun hm => hp.outer hm.1⟩
  refine ⟨hp.compact.inter_right (isClosed_le (continuous_apply 0) continuous_const),
    ?_, fun hm => hp.scri hm.1 (ne hm), fun _ => .of_forall (cd_roof s), ?_, ?_⟩
  · intro p hm
    filter_upwards [hp.local_iff hm.1 (ne hm)] with q he
    simp only [cropped, roof, mem_inter_iff, he, mem_ofPred_eq, sub_nonneg, and_assoc]
  · intro p hm he
    exact ⟨(show s = p 0 from sub_eq_zero.mp he) ▸ hs.1,
      temporal (hp.vacuum hm.1).self_of_nhds.sliced.self_of_nhds _⟩
  · simp [cropped, hp.bottom, hs.1.le]

lemma compact_roof {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hc : ContinuousOn f K) {t} (ht : 0 < t) (hf : ∀ x ∈ K, f x < t) :
    ∃ s ∈ Ioo 0 t, ∀ x ∈ K, f x ≤ s := by
  obtain h | h := K.eq_empty_or_nonempty
  · obtain ⟨s, h1, h2⟩ := exists_between ht
    exact ⟨s, ⟨h1, h2⟩, by simp [h]⟩
  · obtain ⟨x, hx, m⟩ := hK.exists_isMaxOn h hc
    obtain ⟨s, h1, h2⟩ := exists_between (max_lt ht (hf x hx))
    exact ⟨s, ⟨(max_lt_iff.mp h1).1, h2⟩, fun _ hy => (m hy).trans (max_lt_iff.mp h1).2.le⟩

lemma point_ne (θ : sph 2) : θ.1 ≠ 0 := nz (rad_eq_one.mpr θ.2)

lemma Plate.window [Box.NewsAPI] (h : Plate w R) {d}
    (hp : Quiet.Past ∞ 1 R d w.c w.K w.v) (K : Set cyl) (hK : IsCompact K) :
    ∃ s, (cropped w R s).Future d ∧ ∀ q ∈ K, q.1 < (cropped w R s).final q.2.1 := by
  obtain ⟨M, hM⟩ : BddAbove ((fun q : cyl => (q.1 : ℝ)) '' K) :=
    hK.bddAbove_image continuous_fst.continuousOn
  obtain ⟨u, hu⟩ := exists_gt (max M (first R))
  let t (x : ℝ × cyl) := (fullCap w R).cut x.1 x.2.2.1 0
  have ct : Continuous t := by
    refine (continuous_apply 0).comp (continuous_iff_continuousAt.mpr fun x => ?_)
    exact (h.cd_cut₂ x.1 (point_ne x.2.2)).continuousAt.comp
      (f := fun x : ℝ × cyl => (x.1, x.2.2.1))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)).continuousAt
  have lt (x : ℝ × cyl) : t x < w.v 0 :=
    let m := h.maps x.1 (point_ne x.2.2)
    h.last m.1.1 m.2
  obtain ⟨s, hs, hs'⟩ := compact_roof ((isCompact_Icc (a := first R) (b := u)).prod hK)
    ct.continuousOn hp.time_pos (fun x _ => lt x)
  have hf := cropped_valid hp h.aligned hs
  refine ⟨s, hf, fun q hq => ?_⟩
  have hn := point_ne q.2
  have hr : (cropped w R s).Runs u q.2.1 :=
    ⟨(max_lt_iff.mp hu).2.le, h.life u hn, fun v hv =>
      ⟨(h.bent_cut hn).mpr hv.1, hs' (v, q) ⟨hv, hq⟩⟩⟩
  have hle := ((Box.NewsAPI.window_calibration hf).runs_iff hn).mp hr
  exact (lt_of_le_of_lt (hM ⟨q, hq, rfl⟩) (max_lt_iff.mp hu).1).trans_le hle.2

/-! ## Cylinder tensor -/

def project (q : cyl) := q.2.1

lemma cd_project (k : ℕ∞ω) (q) : CdAt cyl (flat 3) k project q :=
  (sph.cd_incl k q.2).comp _ (cd_snd (sph.reg 2 k) q)

lemma cd_cylinder (k : ℕ∞ω) (q) : CdAt cyl (flat 4) k cylMap q := by
  have h₁ := cd_fst (N := sph 2) (k := k) reg_line q
  have h₂ := cd_project k q
  refine ⟨(h₁.continuousAt.tx h₂.continuousAt).continuousWithinAt, fun p _ hp _ => ?_⟩
  have ht : ContDiffAt ℝ k (fun x => (((cyl.chart p).symm x).1 : ℝ)) (cyl.chart p q) :=
    ((h₁.tendsMCAt (l := (⊥ : Filter Unit))).tendsCAt_line hp).contDiffAt
  exact ht.tx (h₂.2 p _ hp ((flat 3).mem _))

def shift := jac (flat 4) (flat 3) sp 0

lemma jac_project (q) :
    jac cyl (flat 3) project q = shift * jac cyl (flat 4) cylMap q := by
  have hp : project = sp ∘ cylMap := funext fun _ => (sp_tx ..).symm
  rw [hp, jac_comp _ (cdAt_flat_iff.mpr contDiff_sp.contDiffAt) (cd_cylinder 1 _),
    shift, jac_flat, jac_flat]
  simp only [show sp = ⇑(spCLM 3) from rfl, ContinuousLinearMap.fderiv]

def inflate (B : Mat 3 3) := pull ((2 / 3 : ℝ) • B) shift

lemma cd_inflate (B) : ContDiffAt ℝ ∞ inflate B :=
  ((contDiffAt_const (c := shiftᵀ)).matrix_mul
    ((contDiffAt_const (c := (2 / 3 : ℝ))).smul (contDiffAt_id (x := B)))).matrix_mul
    (contDiffAt_const (c := shift))

lemma radiation_tensor (N) :
    Tangent.radiation N = cyl.pullback (flat 4) cylMap (inflate ∘ pd 0 N) := by
  funext q
  change _ • pull _ (jac cyl (flat 3) project q) =
    pull (pull _ shift) _
  rw [jac_project, ← smul_pull, pull_mul]

lemma signal_tends {X : Type} [TopologicalSpace X] (N : X → V 4 → Mat 3 3) (x : X)
    (h : ∀ z, sp z ≠ 0 → TendsCAt ∞ (𝓝 x) N (N x) z) (q) :
    cyl.TendsTensorAt ∞ (𝓝 x) (fun y => Tangent.radiation (N y))
      (Tangent.radiation (N x)) q := by
  have hz : sp (cylMap q) ≠ 0 := sp_ne (point_ne _) _
  have ht := (Varies.of_tends (S := near x) (h _ hz)).pd 0
  have hb := Mfd.tendsTensorAt_flat_iff.mpr (ht.slice.post (cd_inflate _))
  simp only [radiation_tensor]
  exact hb.pullback (cd_cylinder _ q).tendsMCAt

def includeCut (u : ℝ) (x : V 3) : cyl := (u, sph.toSph x)

lemma jac_inclusion (u) (hn : rad n = 1) :
    cylMap (includeCut u n) = tx u n ∧
    jac cyl (flat 3) project (includeCut u n) * jac (flat 3) cyl (includeCut u) n =
      screen n := by
  have he : project ∘ includeCut u =ᶠ[𝓝 n] dir := sph.eventually_incl_toSph (nz hn)
  have cd : CdAt (flat 3) cyl 1 (includeCut u) n :=
    cdAt_const.prodMk (sph.cdAt_toSph (nz hn))
  rw [← jac_comp (M := flat 3) (f := includeCut u) n (cd_project _ _) cd,
    ← jacmat_eq_jac, he.jacmat_eq, jac_screen hn]
  exact ⟨congrArg (tx u) (he.self_of_nhds.trans (dir_eq hn)), rfl⟩

lemma projected {B} (h : B ∈ angular n) : pull B (screen n) = B := by
  rcases h with ⟨s, t, k⟩
  have he : B * screen n = B := by simp [screen, mul_sub, Matrix.mul_vecMulVec, k]
  have ht : (screen n)ᵀ * B = B := by
    simpa [s.eq] using congrArg Matrix.transpose he
  rw [pull, ht, he]

lemma recover (N) (u) (hn : rad n = 1)
    (ha : pd 0 N (tx u n) ∈ angular n) :
    pull (Tangent.radiation N (includeCut u n)) (jac (flat 3) cyl (includeCut u) n) =
      (2 / 3 : ℝ) • pd 0 N (tx u n) := by
  change pull (_ • pull _ (jac cyl (flat 3) project _)) _ = _
  obtain ⟨e, g⟩ := jac_inclusion u hn
  rw [smul_pull, ← pull_mul, g, e, projected ha]

public lemma constancy {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : ∀ t, HasDerivAt f 0 t) (u v : ℝ) : f u = f v :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) u v

namespace Plate
variable [Static.API] [SecondAPI] [GAPI] (h : Plate w R)
include h

lemma slope_news (u) (hn : n ≠ 0) :
    HasDerivAt (fun t => (fullCap w R).news (tx t n))
      (pd 0 (fullCap w R).news (tx u n)) u :=
  hasDerivAt_tx_left (d (h.cd_news (sp_ne hn u)))

lemma pd_news (u) (hn : n ≠ 0) :
    pd 0 (fullCap w R).news (tx u n) ∈ angular n :=
  angular_diff (h.slope_news u hn) (fun t => h.news_angular t hn)

lemma determines (h' : Plate w' R)
    (he : Tangent.radiation (fullCap w R).news = Tangent.radiation (fullCap w' R).news)
    (u) (hn : rad n = 1) :
    (fullCap w R).news (tx u n) = (fullCap w' R).news (tx u n) := by
  have hx := nz hn
  let f t := (fullCap w R).news (tx t n) - (fullCap w' R).news (tx t n)
  have hd t : HasDerivAt f 0 t := by
    have e : pd 0 (fullCap w R).news (tx t n) = pd 0 (fullCap w' R).news (tx t n) := by
      apply smul_right_injective _ (by norm_num : (2 / 3 : ℝ) ≠ 0)
      dsimp only
      rw [← recover _ t hn (h.pd_news t hx), ← recover _ t hn (h'.pd_news t hx), he]
    rw [← sub_eq_zero.mpr e]
    exact (h.slope_news t hx).sub (h'.slope_news t hx)
  have hz : f (first R) = 0 := by unfold f; rw [h.zero_news le_rfl hx, h'.zero_news le_rfl hx, sub_self]
  exact sub_eq_zero.mp ((constancy hd u _).trans hz)

end Plate

/-! ## Assembly -/

variable {X : Type} [TopologicalSpace X] {a : Car X} {r : Raw X}

def compactCap (w : CapWing) (R : ℝ) : Box := ⟨w.K, R, w.c, w.v, 0, 0⟩

lemma quiet (h : a.Ready r) {x} (hx : x ∈ r.regular) :
    (a.seed x).Quiet (compactCap (a.cap false x) a.R) :=
  ⟨⟨h.regular false x hx, (h.sound false x).aligned⟩, le_rfl⟩

lemma result [Static.API] [SecondAPI] [Box.NewsAPI] [GAPI] (h : a.Ready r) :
    a.Radiates r where
  calibrated b x := (actual h b x).calibrated
  tends b x := signal_tends _ x (fun _ => N_tends h b x)
  N_tends b x _ := N_tends h b x
  same b {i j} hij _ hz := by
    obtain ⟨-, -, hΩ, hg⟩ := h.pair b i j hij
    exact (actual h b _).identical (actual h b _).toPlate
      (fun p hp => ⟨hg p hp, .of_forall (congrFun hΩ)⟩) hz
  quiet _ hx := ⟨_, quiet h hx⟩
  cover x hx b K hK := by
    cases b
    · exact ⟨(compactCap (a.cap false x) a.R).wave .past, Or.inl ⟨_, quiet h hx, rfl⟩,
        rfl, subset_univ K, rfl⟩
    · obtain ⟨s, hf, hd⟩ := (actual h true x).window (h.regular true x hx) K hK
      exact ⟨(cropped (a.cap true x) a.R s).wave .future, Or.inr ⟨_, ⟨hf, le_rfl⟩, rfl⟩,
        rfl, fun _ => hd _, rfl⟩
  determines b x y he z hz := by
    rw [← tx_sp z]
    exact (actual h b x).determines (actual h b y).toPlate he _ hz

public theorem waveAPI [Static.API] [SecondAPI] [Box.NewsAPI] [GAPI] : WaveAPI :=
  ⟨result⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Report.waveAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
