module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Light
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGFacePhysics

/-!
# The lens around a last cut

First half of the record window construction (ADn). The FG collar
is our common reference, including for identifying the pre across the wall.
* Stamp coordinates; smooth choices approaching the deadline preserve the geometry.
* A late graph of the horizon with vertical slope control.
* Box and lens construction; `View` bundles the placement used next.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Window

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

/-!
## A stamp for the late chart

In geodesic defining gauge, use spatial coordinates on a round collar
and time measured relative to a fixed stamp on the sphere. We'll use
both a finite-regularity stamp (exactly the deadline) and smooth stamps
approaching it from below.

Coordinates and the geometry through the wall.
-/

section

open _root_.Set _root_.Filter Topology Bichar Wall
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## The coordinate map and its inverse -/

abbrev Sky := sph 2

def ray (z : ℝ) (θ : Sky) : V 3 := Real.sqrt (radius^2 - z) • sph.incl θ

def ang (x : V 3) : Sky := sph.toSph x

variable {z : ℝ} {x : V 3} {p : V 4} {k : ℕ∞ω}

lemma rho_ray (hz : z ≤ radius^2) (θ : Sky) : rho (ray z θ) = z := by
  rw [rho, ray, smul_dotProduct, dotProduct_smul, show sph.incl θ ⬝ᵥ sph.incl θ = 1 from θ.2,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, Real.sq_sqrt (sub_nonneg.mpr hz)]
  ring

lemma ray_ang (x : V 3) : ray (rho x) (ang x) = x := by
  rw [ray, rho, sub_sub_cancel]
  exact sph.rad_smul_incl_toSph x

lemma ang_ray (hz : z < radius^2) (θ : Sky) : ang (ray z θ) = θ := by
  rw [ang, ray, sph.toSph_smul (Real.sqrt_pos.mpr (sub_pos.mpr hz)), sph.toSph_incl]

lemma cd_ang (hx : rho x < radius^2) : CdAt (flat 3) Sky k ang x :=
  sph.cdAt_toSph (by rintro rfl; simp [rho] at hx)

lemma cd_ray {m : ℕ} {M : Mfd m} {t : M → ℝ} {f : M → Sky} {x : M}
    (ht : CdAt M line k t x) (hf : CdAt M Sky k f x) (hz : t x < radius^2) :
    CdAt M (flat 3) k (fun y => ray (t y) (f y)) x :=
  (((cdAt_iff_contDiffAt line line).mpr (Real.contDiffAt_sqrt (sub_pos.mpr hz).ne')).comp x
    (cdAt_const.sub ht)).smul ((sph.cd_incl k _).comp _ hf)

lemma cdRho : CdAt (flat 3) line k rho x :=
  (cdAt_iff_contDiffAt (flat 3) line).mpr
    (contDiffAt_const.sub (contDiffAt_id.dotProduct contDiffAt_id))

lemma cdT : CdAt (flat 4) line k (fun q => q 0) p :=
  (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiff_apply ℝ ℝ _).contDiffAt

lemma cdSp : CdAt (flat 4) (flat 3) k sp p :=
  cdAt_flat_iff.mpr contDiff_sp.contDiffAt

lemma cdDepth : CdAt (flat 4) line k depth p := cdRho.comp _ cdSp

lemma cdTx {m : ℕ} {M : Mfd m} {t : M → ℝ} {f : M → V 3} {x : M}
    (ht : CdAt M line k t x) (hf : CdAt M (flat 3) k f x) :
    CdAt M (flat 4) k (fun y => tx (t y) (f y)) x :=
  ((cdAt_iff_contDiffAt (line ×ᵐ flat 3) (flat 4)).mpr
    (contDiffAt_fst.tx contDiffAt_snd)).comp _ (ht.prodMk hf)

lemma rad2_pos : 0 < radius^2 := by norm_num [radius]

abbrev Stamp := Sky → ℝ

variable (s : Stamp)

def jump (x : V 3) : ℝ := s (ang x)

def mark (p : V 4) : cyl := (p 0 + jump s (sp p), ang (sp p))

def pos (p : V 4) : FGStrip := (depth p, mark s p)

def inlay (u : FGStrip) : V 4 :=
  tx ((u.2.1 : ℝ) - s u.2.2) (ray u.1 u.2.2)

def station (q : cyl) : V 4 := inlay s (0, q)

lemma inlay_pos (p : V 4) : inlay s (pos s p) = p := by
  simp only [inlay, pos, mark, jump, add_sub_cancel_right, depth, ray_ang, tx_sp]

lemma pos_inlay {u : FGStrip} (hu : (u.1 : ℝ) < radius^2) : pos s (inlay s u) = u := by
  simp only [inlay, pos, depth, mark, jump, tx_zero, sp_tx, rho_ray hu.le, ang_ray hu,
    sub_add_cancel]

lemma pos_station (q : cyl) : pos s (station s q) = (0, q) :=
  pos_inlay s rad2_pos

lemma station_mark (hp : depth p = 0) : station s (mark s p) = p := by
  conv_lhs => rw [station, ← hp]
  exact inlay_pos _ _

lemma regStrip : Reg FGStrip k := reg_line.prod reg_cyl

variable {s}

lemma cd_mark (hs : Cd Sky line k s) (hp : depth p < radius^2) :
    CdAt (flat 4) cyl k (mark s) p := by
  have h := (cd_ang (k := k) hp).comp p cdSp
  exact (cdT.add ((hs _).comp _ h)).prodMk h

lemma cd_pos (hs : Cd Sky line k s) (hp : depth p < radius^2) :
    CdAt (flat 4) FGStrip k (pos s) p :=
  cdDepth.prodMk (cd_mark hs hp)

lemma cd_inlay (hs : Cd Sky line k s) {u : FGStrip} (hu : (u.1 : ℝ) < radius^2) :
    CdAt FGStrip (flat 4) k (inlay s) u := by
  have h := (regStrip (k := k)).id u
  exact cdTx (h.snd.fst.sub ((hs _).comp _ h.snd.snd)) (cd_ray h.fst h.snd.snd hu)

lemma cd_station (hs : Cd Sky line k s) : Cd cyl (flat 4) k (station s) := fun q =>
  (cd_inlay hs (u := (0, q)) rad2_pos).comp q (cdAt_const.prodMk reg_cyl.id.cdAt)

lemma det_pos_ne (hs : Cd Sky line 1 s) (hp : depth p < radius^2) :
    (jac (flat 4) FGStrip (pos s) p).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (jac_left_inv (cd_pos hs hp)
    (cd_inlay hs hp) (Eventually.of_forall (inlay_pos s)))

/-! ## Wall transplantation in a positive gauge -/

variable {M N : Mfd 4}

structure Dye (Y : Wall M) (W : Wall N) (f : M → N) (x : M) (a : ℝ) : Prop where
  pos : 0 < a
  om : Y.Ω x = a * W.Ω (f x)
  cone : Y.h.cone x = ((W.h.cone (f x)).pull (jac M N f x)).scale (a^2)

section Dye

variable {Y : Wall M} {W : Wall N} {f : M → N} {x : M} {a : ℝ}

lemma Dye.zero_iff (h : Dye Y W f x a) : Y.Ω x = 0 ↔ W.Ω (f x) = 0 := by
  rw [h.om, mul_eq_zero, or_iff_right h.pos.ne']

lemma Dye.nonneg_iff (h : Dye Y W f x a) : 0 ≤ Y.Ω x ↔ 0 ≤ W.Ω (f x) := by
  rw [h.om, mul_nonneg_iff_of_pos_left h.pos]

lemma Dye.conformal (h : Dye Y W f x a) : Y.Conformal W f x a⁻¹ := by
  refine ⟨inv_pos.mpr h.pos, by rw [h.om, inv_mul_cancel_left₀ h.pos.ne'], ?_⟩
  rw [h.cone, Cone.scale_scale, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h.pos.ne'), Cone.scale_one]

lemma reprint [CurvatureAPI] {a : M → ℝ} {U : Set M} {T : Set N}
    (hw : W.Good k T) (hr : Reg M 2)
    (ho : RelOpen U (f ⁻¹' T)) (hc : CdNear M N (k+1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) (hi : InjOn f U)
    (ha : CdNear M line k a U)
    (h : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, Dye Y W f y (a y))
    (hm : EqOn (W.mark ∘ f) Y.mark (Y.face U)) :
    Y.Good k U ∧ Y.Emb W k U T f := by
  let P := W.pullback M f
  have hp : P.Basic k U := hw.toBasic.pullback hr ho hc hd
  have hy x hx := (h x hx).self_of_nhds
  have hg : P.GaugeChange Y k U := by
    refine ⟨?_, ?_, fun x hx => ⟨_, (hy x hx).pos, (hy x hx).om, (hy x hx).cone⟩,
      fun x hx => (hm ⟨hx.1, (hy _ hx.1).zero_iff.mpr hx.2⟩).symm⟩
    · have aa : CdNear M line k (fun x => a x ^ 2) U :=
        cdNear_iff.mpr fun _ hx => (cdNear_iff.mp ha _ hx).mono fun _ H => H.pow _
      exact (RegNear.scale hp.regularNear aa (fun _ hx => pow_pos (hy _ hx).pos _)).congr
        fun _ hx => (h _ hx).mono fun _ H => H.cone
    · have aa : CdNear M line k (fun x => a x * P.Ω x) U :=
        cdNear_iff.mpr fun _ hx => ((cdNear_iff.mp ha _ hx).and
          (cdNear_iff.mp hp.cdNear _ hx)).mono fun _ H => H.1.mul H.2
      exact aa.congr fun _ hx => (h _ hx).mono fun _ H => H.om
  have b := hg.basic hp
  have i : Y.Emb W k U T f := ⟨Imm.of_conformal b hw.toBasic ho.subset hc
    (fun _ hx => ⟨_, (hy _ hx).conformal⟩) hm, hi⟩
  exact ⟨hw.transfer b i, i⟩

end Dye

/-! ## A collar in stamped coordinates -/

variable {Z : Mode}

abbrev Order (Z : Mode) : ℕ∞ω := Z.order

lemma le_order (hk : k ≤ 100) : k ≤ Order Z := by
  apply hk.trans
  unfold Order
  exact_mod_cast (show 100 ≤ Z.order by unfold Mode.order Mode.w; omega)

lemma le_order1 (hk : k ≤ 100) : k ≤ Order Z + 1 :=
  (le_order hk).trans (self_le_add_right _ _)

lemma order1_le : Order Z + 1 ≤ ∞ := by
  simp [Order]

/-- A fixed through-wall collar. -/
structure Film (Z : Mode) (W : Wall M) (T : Set M) extends Collar M where
  valid : toCollar.Valid W (Order Z) T
  inj : InjOn toCollar.e toCollar.D
  upgrade : toCollar.SmoothUpgrade W

namespace Film

variable {W : Wall M} {T : Set M} (F : Film Z W T) (s : Stamp)

def S : Set (V 4) := {p | depth p < radius^2 ∧ pos s p ∈ F.D}

def push : V 4 → M := F.e ∘ pos s

def gain : V 4 → ℝ := F.a ∘ pos s

def lor : Lor (flat 4) := (F.toCollar.h W).pullback (flat 4) (pos s)

def wall : Wall (flat 4) := ⟨F.lor s, depth, mark s⟩

lemma inject : InjOn (F.push s) (F.S s) :=
  F.inj.comp (Function.LeftInverse.injective (inlay_pos s)).injOn fun _ hp => hp.2

variable {s}

lemma pos_gain (hp : p ∈ F.S s) : 0 < F.gain s p := F.valid.pos _ hp.2

lemma maps (hp : p ∈ F.S s) (hne : 0 ≤ depth p) : F.push s p ∈ T :=
  F.valid.maps _ hp.2 hne

abbrev Fine (Z : Mode) (s : Stamp) := Cd Sky line (Order Z + 1) s

lemma through (hp : p ∈ F.S s) : F.D ∈ 𝓝 (pos s p) :=
  F.valid.regular.isOpen.mem_nhds hp.2

variable (hs : Fine Z s)
include hs

lemma isOpen : IsOpen (F.S s) :=
  isOpen_iff_mem_nhds.mpr fun _ hp =>
    ((cdDepth (k := 1)).continuousAt.eventually (gt_mem_nhds hp.1)).and
      ((cd_pos hs hp.1).continuousAt.eventually (F.through hp))

lemma regular : (F.lor s).Regular (Order Z) (F.S s) :=
  F.valid.regular.pullback reg_flat (F.isOpen hs) (fun _ hp => hp.2)
    (fun _ hp => (cd_pos hs hp.1).cdWithinAt)
    fun _ hp => det_pos_ne (hs.of_le (self_le_add_left _ _)) hp.1

lemma cd_push (hp : p ∈ F.S s) : CdAt (flat 4) M (Order Z + 1) (F.push s) p :=
  (F.valid.cd.cdAt (F.through hp)).comp (M := flat 4) (f := pos s) p (cd_pos hs hp.1)

lemma cd_gain (hp : p ∈ F.S s) : CdAt (flat 4) line (Order Z) (F.gain s) p :=
  (F.valid.cd_a.cdAt (F.through hp)).comp (M := flat 4) (f := pos s) p
    ((cd_pos hs hp.1).of_le (self_le_add_right _ _))

lemma jac_push (hp : p ∈ F.S s) :
    jac (flat 4) M (F.push s) p =
      jac FGStrip M F.e (pos s p) * jac (flat 4) FGStrip (pos s) p :=
  jac_comp (M := flat 4) (f := pos s) p
    ((F.valid.cd.cdAt (F.through hp)).of_le (self_le_add_left _ _))
    ((cd_pos hs hp.1).of_le (self_le_add_left _ _))

lemma det_push (hp : p ∈ F.S s) : (jac (flat 4) M (F.push s) p).det ≠ 0 := by
  rw [F.jac_push hs hp, Matrix.det_mul]
  exact mul_ne_zero (F.valid.det _ hp.2)
    (det_pos_ne (hs.of_le (self_le_add_left _ _)) hp.1)

lemma dye (hp : p ∈ F.S s) : Dye (F.wall s) W (F.push s) p (F.gain s p) := by
  refine ⟨F.pos_gain hp, (F.valid.depth _ hp.2).symm, ?_⟩
  rw [F.jac_push hs hp, Cone.pull_mul, ← Cone.pull_scale]
  rfl

omit hs in
lemma stamp (hp : p ∈ F.S s) (hz : depth p = 0) :
    W.mark (F.push s p) = mark s p := by
  have e : pos s p = (0, mark s p) := Prod.ext hz rfl
  rw [push, Function.comp_apply, e]
  exact F.valid.param.mark _ (show (0, mark s p) ∈ F.D from e ▸ hp.2)

lemma plant [CurvatureAPI] (hw : W.Good (Order Z) T)
    {O : Set (V 4)} (ho : IsOpen O) (ht : O ⊆ F.S s)
    (g : Lor (flat 4)) (hg : EqOn g.cone (F.lor s).cone O) :
    let Y : Wall (flat 4) := ⟨g, depth, mark s⟩
    Y.Good (Order Z) (O ∩ half) ∧ Y.Emb W (Order Z) (O ∩ half) T (F.push s) := by
  apply reprint hw reg_flat (a := F.gain s)
  · refine ⟨fun _ hp => F.maps (ht hp.1) hp.2, fun _ hp => eventually_nhdsWithin_iff.mpr
      ((ho.eventually_mem hp.1).mono fun _ hq h => ⟨hq,
        (F.dye hs (ht hq)).nonneg_iff.mpr (hw.nonneg h)⟩)⟩
  · exact ⟨O, ho, inter_subset_left, fun _ hp => (F.cd_push hs (ht hp)).cdWithinAt⟩
  · exact fun _ hp => F.det_push hs (ht hp.1)
  · exact (F.inject s).mono (inter_subset_left.trans ht)
  · exact ⟨O, ho, inter_subset_left, fun _ hp => (F.cd_gain hs (ht hp)).cdWithinAt⟩
  · exact fun _ hp => (ho.eventually_mem hp.1).mono fun _ hq =>
      let d := F.dye hs (ht hq)
      ⟨d.pos, d.om, (hg hq).trans d.cone⟩
  · exact fun _ hp => F.stamp (ht hp.1.1) hp.2

/-! ## Angles at the cut -/

omit hs

lemma vp3 (v : V 1) (w : V 3) : vprod 1 3 (v, w) = tx (v 0) w := by
  ext i
  fin_cases i <;> rfl

lemma gauss_bil {q : cyl} (hq : q ∈ F.toCollar.base) (a : ℝ) (v : V 3) :
    bil ((F.toCollar.h W).mat (0, q)) (tx a v) (tx a v) =
      a^2 + bil (cylMetric q) v v := by
  let G := (F.toCollar.h W).mat (0, q)
  have sym : G.IsSymm := (F.valid.regular.good _ hq).isSymm
  have h₀ (i) : G 0 i = if i = 0 then 1 else 0 := F.valid.gauss _ hq i
  have h₁ (i : Fin 3) : G i.succ 0 = 0 := by rw [← sym.apply, h₀, ite_eq_right (Fin.succ_ne_zero _)]
  rw [← F.valid.gamma_zero _ hq]
  change bil G _ _ = _ + bil (G.submatrix Fin.succ Fin.succ) _ _
  simp [bil, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), h₀, h₁, sq]

def front (s : Stamp) (θ : Sky) : cyl := (s θ, θ)

def Space (s : Stamp) : Prop :=
  ∀ θ, (Sky.pullback cyl (front s) cylMetric θ).PosDef

lemma pos_tx (s : Stamp) (x : V 3) :
    pos s (tx 0 x) = (rho x, front s (ang x)) := by
  simp [pos, mark, depth, front, jump]

lemma angular (hs : Cd Sky line 1 s) (hx : rho x < radius^2) (v : V 3) :
    ∃ a w, jac (flat 4) FGStrip (pos s) (tx 0 x) *ᵥ tx 0 v =
      tx a (jac Sky cyl (front s) (ang x) *ᵥ w) := by
  have hx' : depth (tx 0 x) < radius^2 := by rwa [depth, sp_tx]
  have hi : CdAt (flat 3) (flat 4) 1 (tx 0) x :=
    cdTx cdAt_const reg_flat.id.cdAt
  have hc : CdAt Sky cyl 1 (front s) (ang x) :=
    (hs _).prodMk (sph.reg _ _).id.cdAt
  have e : pos s ∘ tx 0 = fun y => (rho y, (front s ∘ ang) y) := funext (pos_tx s)
  have ev : tx 0 v = jac (flat 3) (flat 4) (tx 0) x *ᵥ v :=
    by rw [← jacmat_eq_jac, jacmat_tx_mulVec]
  rw [ev, Matrix.mulVec_mulVec, ← jac_comp (M := flat 3) (f := tx 0) x (cd_pos hs hx') hi, e,
    jac_prodMk cdRho (hc.comp (M := flat 3) x (cd_ang hx)), jac_comp x hc (cd_ang hx),
    vstack_mulVec, vp3, ← Matrix.mulVec_mulVec]
  exact ⟨_, _, rfl⟩

include hs

lemma sliced (hc : Space s) (hx : rho x = 0) (hp : tx 0 x ∈ F.S s) :
    Sliced ((F.lor s).mat (tx 0 x)) := by
  refine sliced_iff_pos.mpr ⟨((F.regular hs).good _ hp).toLorentz, fun v hv hv0 => ?_⟩
  have h1 := hs.of_le (self_le_add_left _ _)
  have hn := mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (det_pos_ne h1 hp.1)) hv0
  obtain ⟨a, w, e⟩ := angular h1 (hx.trans_lt rad2_pos) (sp v)
  rw [show tx 0 (sp v) = v by rw [← hv, tx_sp]] at e
  rw [e] at hn
  have e' := pos_tx s x
  rw [hx] at e'
  have hq : front s (ang x) ∈ F.toCollar.base :=
    show (0, _) ∈ F.D from e' ▸ hp.2
  change 0 < bil ((flat 4).pullback FGStrip (pos s) (F.toCollar.h W).mat _) _ _
  rw [Mfd.bil_pullback, e, e', F.gauss_bil hq, ← Mfd.bil_pullback]
  by_cases hw : w = 0
  · subst w
    rw [Matrix.mulVec_zero] at hn
    have ha : a ≠ 0 := by rintro rfl; exact hn tx_zero_zero
    rw [bil_zero_left, add_zero]
    exact sq_pos_of_ne_zero ha
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((hc _).bil_pos hw)

lemma time {t : ℝ} (hx : rho x = 0) (hp : tx t x ∈ F.S s) :
    (F.lor s).time (tx t x) (tx 1 0) := by
  let m (u : ℝ) : cyl := (u + jump s x, ang x)
  have ep u : pos s (tx u x) = (0, m u) := by simp [pos, mark, depth, hx, m]
  have e u : F.push s (tx u x) = F.toCollar.edge (m u) :=
    congrArg F.e (ep u)
  have hq : m t ∈ F.toCollar.base := show (0, _) ∈ F.D from ep t ▸ hp.2
  have hm : HasVelAt cyl m (Pi.single 0 1) t := by
    rw [show Pi.single (0 : Fin 3) (1 : ℝ) = vprod 1 2 (1, 0) from
      funext fun i => by fin_cases i <;> rfl]
    exact (hasVelAt_line_iff.mpr ((hasDerivAt_id t).add_const _)).prodMk hasVelAt_const
  have hu := ((F.valid.param.cd.cdAt (F.valid.param.isOpen.mem_nhds hq)).hasJacAt
    (self_le_add_left _ _)).comp_hasVelAt (f := m) t hm
  have ht : HasVelAt (flat 4) (fun u => tx u x) (tx 1 0) t :=
    hasVelAt_flat_iff.mpr ((hasDerivAt_id t).tx (hasDerivAt_const _ _))
  have hv := ((F.cd_push hs hp).hasJacAt (self_le_add_left _ _)).comp_hasVelAt
    (M := flat 4) (f := fun u => tx u x) t ht
  have he := hv.unique (hu.congr_of_eventuallyEq (Eventually.of_forall e))
  change ((F.wall s).h.cone _).time _
  rw [(F.dye hs hp).cone, Cone.scale_time, Cone.pull_time, he, e]
  exact F.valid.param.time _ hq

end Film

/-! ## Robust tilt tests -/

lemma gradSlope {m : ℕ} {f : V m → ℝ} {g : ℝ → V m} {t : ℝ} {v : V m}
    (hf : DifferentiableAt ℝ f (g t)) (hg : HasDerivAt g v t) :
    HasDerivAt (fun u => f (g u)) (grad f (g t) ⬝ᵥ v) t := by
  rw [grad_dot]
  exact hf.hasFDerivAt.comp_hasDerivAt t hg

lemma depthZero (p : V 4) : grad depth p ⬝ᵥ tx 1 0 = 0 := by
  rw [← tx_sp p]
  apply (gradSlope ((contDiff_depth (k := 1)).differentiable (by decide) _)
    ((hasDerivAt_id _).tx (hasDerivAt_const _ _))).unique
  simpa [depth] using hasDerivAt_const (p 0) (depth p)

lemma jacDot {m : ℕ} (f : V m → ℝ) (x v : V m) :
    (jac (flat m) line f x *ᵥ v) 0 = grad f x ⬝ᵥ v := by
  rw [grad_dot, jac_eq_fderiv, linCL_symm_mulVec]
  rfl

def tilt (l : ℝ) (p : V 4) : V 4 := Pi.single 0 1 + l • grad depth p

structure Test (l : ℝ) (c : Cone 4) (p : V 4) : Prop where
  good : c.Good
  up : c.time (tx 1 0)
  temp : c.temporal (Pi.single 0 1)
  plus : c.temporal (tilt l p)
  minus : c.temporal (tilt (-l) p)

lemma gradT (p : V 4) : grad (fun q => q 0) p = Pi.single 0 1 := by
  ext i
  change pd i (fun q => id q 0) p = _
  rw [pd_apply (Φ := id) differentiableAt_id, pd_id, Pi.single_apply,
    Pi.single_apply]
  simp only [eq_comm (a := i)]

lemma gradTilt (p : V 4) (l : ℝ) : grad (fun q => q 0 + l * depth q) p = tilt l p := by
  rw [tilt, ← gradT p]
  ext i
  have hd := (contDiff_depth (k := 1)).differentiable (by decide) p
  rw [grad, pd_fun_add (differentiableAt_apply 0 p) (hd.const_mul l), pd_const_mul]
  rfl

variable {c : Cone 4} {l : ℝ} {h : Lor (flat 4)}

lemma tempTilt (a : (h.cone p).temporal (tilt l p)) :
    h.TemporalAt (fun q => q 0 + l * depth q) p :=
  ⟨cdT.add (cdAt_const.mul cdDepth), fun v hv hv0 => by
    rw [jacDot, gradTilt]
    exact a _ hv hv0⟩

lemma Test.time (a : Test l (h.cone p) p) :
    h.TemporalAt (fun q => q 0) p :=
  ⟨cdT, fun v hv hv0 => by rw [jacDot, gradT]; exact a.temp _ hv hv0⟩

lemma Test.slice (a : Test l (h.cone p) p) : (Lor.ofSlice h.mat).cone p = h.cone p :=
  a.good.slice_eq a.temp

lemma Test.normal (a : Test l c p) (hp : depth p < radius^2) :
    0 < bil c.g⁻¹ (grad depth p) (grad depth p) :=
  lt_of_not_ge fun hn =>
    (a.good.mono_dot_pos ((a.good.mono_iff_bil a.up).mpr ⟨hn, (depthZero p).ge⟩)
      (grad_depth_ne hp) a.up).ne' (depthZero p)

lemma Test.angles (a : Test l (h.cone p) p) (hp : depth p < radius^2) :
    Box.Angles l h.mat p := by
  have b : Test l ((Lor.ofSlice h.mat).cone p) p := a.slice.symm ▸ a
  refine ⟨a.good.sliced a.temp, b.up, a.normal hp, tempTilt b.plus, ?_⟩
  simpa only [sub_eq_add_neg, neg_mul] using tempTilt b.minus

lemma Test.eventually {α : Type*} {u : Filter α} {L : α → ℝ} {C : α → Cone 4} {P : α → V 4}
    (a : Test l c p) (hl : Tendsto L u (𝓝 l)) (hc : Tendsto C u (𝓝 c))
    (hp : Tendsto P u (𝓝 p)) :
    ∀ᶠ i in u, Test (L i) (C i) (P i) := by
  have d := continuous_grad_depth.continuousAt.tendsto.comp hp
  filter_upwards [hc.eventually a.good.eventually,
    hc.eventually ((Cone.isOpen_time_const _).eventually_mem a.up),
    (hc.prodMk_nhds tendsto_const_nhds).eventually a.temp.eventually,
    (hc.prodMk_nhds ((hl.smul d).const_add _)).eventually a.plus.eventually,
    (hc.prodMk_nhds ((hl.neg.smul d).const_add _)).eventually a.minus.eventually]
    with i h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩

lemma Test.zero (hg : c.Good) (hs : Sliced c.g) (ht : c.time (tx 1 0)) :
    Test 0 c p := by
  have e := hg.eq_of_time hs.good rfl ht ⟨hg.neg ht, by simp⟩
  have a : c.temporal (Pi.single 0 1) := by rw [e]; exact hs.temporal
  exact ⟨hg, ht, a, by simpa [tilt], by simpa [tilt]⟩

/-! ## A fixed stamp around a spacelike cut -/

lemma skyAll {α : Type*} {f : Filter α} {P : α → Sky → Prop}
    (h : ∀ θ, ∀ᶠ x in f ×ˢ 𝓝 θ, P x.1 x.2) :
    ∀ᶠ a in f, ∀ θ, P a θ :=
  (isCompact_univ.eventually_all (p := P) (fun θ _ => h θ)).mono fun _ H θ => H θ trivial

lemma ray_cont (hz : z < radius^2) (θ : Sky) :
    ContinuousAt (fun p : ℝ × Sky => ray p.1 p.2) (z, θ) := by
  have h := (reg_cyl (k := 1)).id (z, θ)
  exact (cd_ray h.fst h.snd hz).continuousAt

lemma shell {P : V 3 → Prop} (h : ∀ x, rho x = 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∃ R > 0, ∀ x, |rho x| < R → P x := by
  have h' : ∀ᶠ z in 𝓝 0, ∀ θ, P (ray z θ) := by
    refine skyAll fun θ => ?_
    rw [← nhds_prod_eq]
    exact (ray_cont rad2_pos θ).eventually (h _ (rho_ray rad2_pos.le _))
  obtain ⟨R, hR, hp⟩ := Metric.eventually_nhds_iff.mp h'
  refine ⟨R, hR, fun x hx => ?_⟩
  rw [← ray_ang x]
  exact hp (by simpa) _

lemma tx_cont : Continuous (fun p : ℝ × V 3 => tx p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((contDiffAt_fst (n := 1)).tx contDiffAt_snd).continuousAt

lemma bandAll {α : Type*} {f : Filter α} {P : α → V 4 → Prop}
    (h : ∀ x, rho x = 0 → ∀ᶠ y in f ×ˢ 𝓝 (tx 0 x), P y.1 y.2) :
    ∃ R > 0, ∀ᶠ a in f, ∀ p ∈ band R, P a p := by
  have h' : ∀ᶠ y in f ×ˢ 𝓝 ((0, 0) : ℝ × ℝ), ∀ θ, P y.1 (tx y.2.1 (ray y.2.2 θ)) := by
    refine skyAll fun θ => ?_
    let u := (f ×ˢ 𝓝 ((0, 0) : ℝ × ℝ)) ×ˢ 𝓝 θ
    have t : Tendsto (fun y => y.1.2) u (𝓝 (0, 0)) := tendsto_snd.comp tendsto_fst
    rw [nhds_prod_eq] at t
    have r := (ray_cont rad2_pos θ).tendsto.comp (t.snd.prodMk_nhds tendsto_snd)
    exact ((tendsto_fst.comp tendsto_fst).prodMk (tx_cont.continuousAt.tendsto.comp
      (t.fst.prodMk_nhds r))).eventually (h _ (rho_ray rad2_pos.le θ))
  obtain ⟨_, ha, _, hb, hp⟩ := eventually_prod_iff.mp h'
  obtain ⟨R, hR, ht⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨R, hR, ha.mono fun a h₁ p h₂ => ?_⟩
  have hh : dist (p 0, depth p) (0, 0) < R := by simpa [Prod.dist_eq, band] using h₂
  simpa [depth, ray_ang] using hp h₁ (ht hh) (ang (sp p))

namespace Film
variable {W : Wall M} {T : Set M} (F : Film Z W T)

def On (s : Stamp) (l : ℝ) (p : V 4) : Prop :=
  p ∈ F.S s ∧ Test l ((F.lor s).cone p) p

lemma continuous_cone (hs : Fine Z s) (hp : p ∈ F.S s) : ContinuousAt (F.lor s).cone p :=
  (Lor.goodOn_flat.mp (F.regular hs).toGoodOn).2.continuousAt ((F.isOpen hs).mem_nhds hp)

lemma spin (hs : Fine Z s) (hc : Space s) (hq : ∀ θ, front s θ ∈ F.toCollar.base) :
    ∃ R > 0, ∃ l > 0, ∀ p ∈ band R, F.On s l p := by
  have h x (hx : rho x = 0) : ∀ᶠ y in 𝓝[>] 0 ×ˢ 𝓝 (tx 0 x), F.On s y.1 y.2 := by
    have hp : tx 0 x ∈ F.S s := by
      refine ⟨by rw [depth, sp_tx, hx]; exact rad2_pos, ?_⟩
      rw [pos_tx, hx]
      exact hq _
    exact (tendsto_snd.eventually ((F.isOpen hs).eventually_mem hp)).and
      ((Test.zero ((F.regular hs).good _ hp) (F.sliced hs hc hx hp) (F.time hs hx hp)).eventually
        (tendsto_fst.mono_right nhdsWithin_le_nhds)
        ((F.continuous_cone hs hp).tendsto.comp tendsto_snd) tendsto_snd)
  obtain ⟨R, hR, hh⟩ := bandAll h
  exact ⟨R, hR, (eventually_mem_nhdsWithin.and hh).exists⟩

end Film

/-! ## Moving the stamp -/

def diff (s d : Stamp) (x : V 3) : ℝ := jump s x - jump d x

def shift (s d : Stamp) (p : V 4) : V 4 := tx (p 0 + diff s d (sp p)) (sp p)

variable (s d : Stamp)

lemma shift_z (p : V 4) : depth (shift s d p) = depth p := by simp [shift, depth]

lemma shift_back (p : V 4) : shift s d (shift d s p) = p := by
  simp only [shift, sp_tx, tx_zero, diff, add_assoc, sub_add_sub_cancel,
    sub_self, add_zero, tx_sp]

lemma pos_shift (p : V 4) : pos d (shift s d p) = pos s p := by
  simp [pos, mark, depth, shift, diff, add_assoc]

variable {s d}

lemma cdJump (hs : Cd Sky line k s) (hx : rho x < radius^2) :
    ContDiffAt ℝ k (jump s) x :=
  (cdAt_iff_contDiffAt (flat 3) line).mp ((hs _).comp (M := flat 3) x (cd_ang hx))

lemma cdDiff (hs : Cd Sky line k s) (hd : Cd Sky line k d) (hx : rho x < radius^2) :
    ContDiffAt ℝ k (diff s d) x :=
  (cdJump hs hx).sub (cdJump hd hx)

lemma cdShift (hs : Cd Sky line k s) (hd : Cd Sky line k d) (hp : depth p < radius^2) :
    CdAt (flat 4) (flat 4) k (shift s d) p :=
  cdTx (cdT.add (((cdAt_iff_contDiffAt (flat 3) line).mpr
    (cdDiff hs hd hp)).comp p cdSp)) cdSp

/-- Smooth choices converging from below. -/
structure Refining (Z : Mode) (d : Stamp) (st : ℕ → Stamp) (δ : ℕ → ℝ) : Prop where
  base : Film.Fine Z d
  cd (n) : Cd Sky line ∞ (st n)
  pos (n) : 0 < δ n
  small : Tendsto δ atTop (𝓝 0)
  range (n) (θ) : d θ - st n θ ∈ Icc (δ n / 3) (2*δ n / 3)
  tends (x : V 3) : rho x < radius^2 →
    TendsCAt 4 atTop (fun n => diff (st n) d) (fun _ => 0) x

variable {st : ℕ → Stamp} {δ : ℕ → ℝ}

lemma Refining.fine (u : Refining Z d st δ) (n : ℕ) : Film.Fine Z (st n) :=
  (u.cd n).of_le order1_le

lemma Refining.tendsShift (u : Refining Z d st δ) (hp : depth p < radius^2) :
    TendsCAt 4 atTop (fun n => shift (st n) d) id p := by
  have X : TendsCAt 4 (atTop (α := ℕ)) (fun _ => sp) sp p :=
    contDiff_sp.contDiffAt.tendsCAt
  have A := ((contDiff_apply ℝ ℝ 0).contDiffAt.tendsCAt.add
    (X.andThen (u.tends _ hp))).prodMk X
  refine (A.post (contDiffAt_fst.tx contDiffAt_snd)).congr
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun q => ?_)
  change tx (q 0 + 0) (sp q) = q
  rw [add_zero, tx_sp]

namespace Film
open Cone.Extensions
variable {W : Wall M} {T : Set M} (F : Film Z W T)

lemma shift_mem : shift s d p ∈ F.S d ↔ p ∈ F.S s := by
  simp [S, shift_z, pos_shift]

lemma shift_push : F.push d (shift s d p) = F.push s p :=
  congrArg F.e (pos_shift ..)

lemma pull (hs : Fine Z s) (hd : Fine Z d) (hp : depth p < radius^2) :
    ((F.lor d).cone (shift s d p)).pull (jacmat (shift s d) p) = (F.lor s).cone p := by
  have c := (cdShift hs hd hp).of_le (self_le_add_left _ _)
  have e := jac_comp (M := flat 4) (f := shift s d) p
    (cd_pos (hd.of_le (self_le_add_left _ _)) (by rwa [shift_z])) c
  rw [show pos d ∘ shift s d = pos s from funext (pos_shift s d)] at e
  change (((F.toCollar.h W).cone _).pull _).pull _ = _
  rw [← Cone.pull_mul, jacmat_eq_jac, ← e, pos_shift]
  rfl

lemma cdMetric (hs : Fine Z s) (hp : p ∈ F.S s) :
    ContDiffAt ℝ (Order Z) (F.lor s).mat p :=
  (Lor.regular_flat.mp (F.regular hs)).2.2.contDiffAt ((F.isOpen hs).mem_nhds hp)

lemma ev_pull (u : Refining Z d st δ) (hp : p ∈ F.S d) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p,
      ((F.lor d).cone (shift (st z.1) d z.2)).pull (jacmat (shift (st z.1) d) z.2)
        = (F.lor (st z.1)).cone z.2 :=
  (tendsto_snd.eventually ((F.isOpen u.base).eventually_mem hp)).mono
    fun _ h => F.pull (u.fine _) u.base h.1

lemma tendsMetric (u : Refining Z d st δ) (hp : p ∈ F.S d) :
    TendsCAt 3 atTop (fun n => (F.lor (st n)).mat) (F.lor d).mat p := by
  have g : ContDiffAt ℝ 3 (F.lor d).mat (id p) :=
    (F.cdMetric u.base hp).of_le (le_order (by decide))
  have a := g.tendsCAt.coord_pullback (u.tendsShift hp.1)
  rw [Coord.pullback_id] at a
  exact a.congr ((F.ev_pull u hp).mono fun _ h => congrArg Cone.g h) EventuallyEq.rfl

lemma ev_on (u : Refining Z d st δ) (hp : F.On d l p) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, F.On (st z.1) l z.2 := by
  have h := u.tendsShift hp.1.1
  have J : TendsCAt 3 atTop (fun n => jacmat (shift (st n) d)) (jacmat id) p :=
    (h.fderiv_right (by decide)).clm (matCL 4 4).symm.toContinuousLinearMap
  have j := J.tendsto
  rw [jacmat_id] at j
  have t := (((F.continuous_cone u.base hp.1).tendsto.comp h.tendsto).cone_pull j
    hp.2.good (by simp)).congr' (F.ev_pull u hp.1)
  rw [Cone.pull_one] at t
  have e := h.tendsto.eventually ((F.isOpen u.base).eventually_mem hp.1)
  exact (e.mono fun _ H => (F.shift_mem (d := d)).mp H).and
    (hp.2.eventually tendsto_const_nhds t tendsto_snd)

end Film
end

/-!
## Late graph

Near the cut the horizon cylinder projects diffeomorphically to space.
We represent it as an arrival graph (across and up to the wall), in raw
coordinates stamped at the deadline. The old evolution lies on the strict
past side; conversely, vertically below any such horizon point we're in
the old evolution. Also identify the ruling and control its late slopes.
We'll move this geometry into smooth stamped boxes.
-/

section

open _root_.Set _root_.Filter Topology Bichar Wall
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {X : Universe} {r : Runaway X} {Z : Mode}

/-- Starting regularity. -/
structure Input (Z : Mode) (r : Runaway X) where
  order : ℕ
  high : price Z.k ≤ order
  spec : r.Features order

namespace Input
variable (i : Input Z r)

lemma rich : Order Z + 8 ≤ (i.order : ℕ∞ω) := by
  calc
    _ ≤ (↑(Z.order + 8) : ℕ∞ω) := by simp [Order]
    _ ≤ _ := by exact_mod_cast (show Z.order + 8 ≤ i.order from
      (show Z.order + 8 ≤ price Z.k by unfold Mode.order Mode.w price; omega).trans i.high)

lemma plenty : Order Z ≤ (i.order : ℕ∞ω) := (self_le_add_right _ _).trans i.rich

include i

lemma fine : Film.Fine Z r.d :=
  i.spec.deadline_cd.of_le
    ((add_le_add le_rfl (by decide) : Order Z + 1 ≤ Order Z + 8).trans i.rich)

lemma good : X.W.Good (Order Z) r.D :=
  i.spec.full.wall.of_le (le_order (by decide)) i.plenty

end Input

/-- Coordinates stamped at the deadline. -/
structure Camera (Z : Mode) (r : Runaway X) where
  i : Input Z r
  F : Film Z X.W r.D
  l : ℝ
  m : ℝ
  l_pos : 0 < l
  m_pos : 0 < m
  on_band : ∀ p ∈ band m, F.On r.d l p

lemma camera_exists [FGAPI] (i : Input Z r) : Nonempty (Camera Z r) := by
  have : Nonempty X.M := ⟨r.H.e (1, r.H.star)⟩
  have h : Cd Sky cyl (Order Z + 1) r.cutMap :=
    fun θ => (i.fine θ).prodMk (sph.reg _ _).id.cdAt
  obtain ⟨c, hc, hj, hu, hb⟩ := i.spec.full.wall.compact_collar (le_order (by decide)) i.rich
    (isCompact_range h.continuous) i.spec.deadline_cut
  let F : Film Z X.W r.D := ⟨c, hc, hj, hu⟩
  obtain ⟨m, hm, l, hl, he⟩ := F.spin i.fine i.spec.deadline_spacelike
    (fun θ => hb (mem_range_self (f := r.cutMap) θ))
  exact ⟨⟨i, F, l, m, hl, hm, he⟩⟩

namespace Camera
variable (c : Camera Z r) {p : V 4} {x : V 3} {q : cyl}

abbrev e := c.F.push r.d

abbrev h := c.F.lor r.d

/-- The horizon cylinder in stamped coordinates, for parameters near its cut. -/
def trace (q : cyl) : V 4 :=
  Function.invFunOn c.e (c.F.S r.d) (r.H.e q)

def loc (q : cyl) : V 3 := sp (c.trace q)

lemma on_cut (hx : rho x = 0) : c.F.On r.d c.l (tx 0 x) :=
  c.on_band _ (by simp [band, depth, hx, c.m_pos])

lemma endpoint (hx : rho x = 0) : c.e (tx 0 x) ∈ X.W.face r.D ∧
    X.mark (c.e (tx 0 x)) = r.cutMap (ang x) := by
  have h := (c.on_cut hx).1
  have z : depth (tx 0 x) = 0 := by simpa [depth]
  refine ⟨⟨c.F.maps h z.ge, (c.F.dye c.i.fine h).zero_iff.mp z⟩,
    (c.F.stamp h z).trans ?_⟩
  simp [mark, jump, Runaway.cutMap]

lemma trace_eq (hp : p ∈ c.F.S r.d) (e : r.H.e q = c.e p) : c.trace q = p := by
  rw [trace, e]; exact (c.F.inject _).leftInvOn_invFunOn hp

lemma surj (hx : rho x = 0) : ∃ θ, c.loc (1, θ) = x := by
  have h : c.e (tx 0 x) ∈ r.cut :=
    ⟨(c.endpoint hx).1, _, (c.endpoint hx).2.symm⟩
  rw [← c.i.spec.cylinder_end.end_eq] at h
  obtain ⟨θ, h⟩ := h
  exact ⟨θ, by rw [loc, c.trace_eq (c.on_cut hx).1 h, sp_tx]⟩

lemma end_trace (θ : Sky) :
    c.trace (1, θ) = tx 0 (c.loc (1, θ)) ∧ rho (c.loc (1, θ)) = 0 ∧
    r.H.e (1, θ) = c.e (c.trace (1, θ)) := by
  have h : r.H.e (1, θ) ∈ r.cut := by
    rw [← c.i.spec.cylinder_end.end_eq]; exact ⟨θ, rfl⟩
  obtain ⟨hf, η, he⟩ := h
  have z := rho_ray rad2_pos.le η
  obtain ⟨hg, hm⟩ := c.endpoint z
  rw [ang_ray rad2_pos] at hm
  have e := c.i.good.injOn hf hg (he.symm.trans hm.symm)
  rw [loc, c.trace_eq (c.on_cut z).1 e, sp_tx]
  exact ⟨rfl, z, e⟩

lemma inj_end (θ η : Sky) (h : c.loc (1, θ) = c.loc (1, η)) : θ = η := by
  have i : InjOn r.H.e Cylinder.domain :=
    injOn_iff_injective.mpr c.i.spec.cylinder.embedding.injective
  have e : r.H.e (1, θ) = r.H.e (1, η) := by
    rw [(c.end_trace θ).2.2, (c.end_trace η).2.2,
      (c.end_trace θ).1, (c.end_trace η).1, h]
  exact (Prod.mk.inj (i (show (1:ℝ) ≤ 1 from le_rfl) (show (1:ℝ) ≤ 1 from le_rfl) e)).2

structure Lit (q : cyl) : Prop where
  mem : c.trace q ∈ band (c.m / 2)
  cd : CdAt cyl (flat 4) 3 c.trace q
  agrees : c.e ∘ c.trace =ᶠ[𝓝 q] r.H.e

lemma lit_end (θ : Sky) : c.Lit (1, θ) := by
  let q : cyl := (1, θ)
  obtain ⟨e, z, t⟩ := c.end_trace θ
  have hp : c.trace q ∈ c.F.S r.d := e.symm ▸ (c.on_cut z).1
  have a := c.F.cd_push c.i.fine hp
  have d := c.F.det_push c.i.fine hp
  let g := Function.invFunOn c.e (c.F.S r.d)
  have left : ∀ᶠ p in 𝓝 (c.trace q), g (c.e p) = p :=
    ((c.F.isOpen c.i.fine).eventually_mem hp).mono fun _ hy =>
      (c.F.inject _).leftInvOn_invFunOn hy
  have right : ∀ᶠ y in 𝓝 (r.H.e q), c.e (g y) = y := by
    rw [t, ← a.map_nhds_eq (self_le_add_left _ _) d]
    exact eventually_map.mpr (left.mono fun _ h => congrArg c.e h)
  have h := a.cdAt_left_inverse (self_le_add_left _ _) d left
  have h : CdAt X.M (flat 4) (Order Z + 1) g (r.H.e q) := by rw [t]; exact h
  have b := c.i.spec.cd q (show (1:ℝ) ≤ 1 from le_rfl)
  exact ⟨by rw [e]; simpa [band, depth, z] using c.m_pos,
    (h.of_le (le_order1 (by decide))).comp q
      (b.of_le ((le_order (by decide) : (3:ℕ∞ω) ≤ Order Z).trans c.i.plenty)),
    b.continuousAt.eventually right⟩

variable {c}

lemma Lit.eventually (l : c.Lit q) : ∀ᶠ q' in 𝓝 q, c.Lit q' := by
  filter_upwards [l.cd.continuousAt.eventually (open_band.eventually_mem l.mem),
    l.cd.eventually reg_cyl reg_flat (by decide), l.agrees.eventuallyEq_nhds]
    with _ a b h using ⟨a, b, h⟩

lemma Lit.on (l : c.Lit q) : c.F.On r.d c.l (c.trace q) :=
  c.on_band _ ⟨l.mem.1.trans (half_lt_self c.m_pos), l.mem.2.trans (half_lt_self c.m_pos)⟩

lemma Lit.eq (l : c.Lit q) : c.e (c.trace q) = r.H.e q :=
  l.agrees.eq_of_nhds

lemma Lit.cd_loc (l : c.Lit q) : CdAt cyl (flat 3) 3 c.loc q :=
  cdSp.comp q l.cd

end Camera

lemma Dye.time {M N : Mfd 4} {Y : Wall M} {W : Wall N} {f : M → N} {x : M} {a : ℝ}
    (h : Dye Y W f x a) {v : V 4} :
    Y.h.time x v ↔ W.h.time (f x) (jac M N f x *ᵥ v) := by
  rw [Lor.time, h.cone, Cone.scale_time, Cone.pull_time]

lemma Dye.causal {M N : Mfd 4} {Y : Wall M} {W : Wall N} {f : M → N} {x : M} {a : ℝ}
    (h : Dye Y W f x a) (hd : (jac M N f x).det ≠ 0) {v : V 4} :
    Y.h.causal x v ↔ W.h.causal (f x) (jac M N f x *ᵥ v) := by
  rw [Lor.causal, h.cone, Cone.scale_causal _ (pow_pos h.pos _), Cone.pull_causal _ hd]

namespace Camera
variable {c : Camera Z r} {q : cyl}

lemma Lit.jac (l : c.Lit q) (v : V 3) :
    jac cyl X.M r.H.e q *ᵥ v =
      jac (flat 4) X.M c.e (c.trace q) *ᵥ jac cyl (flat 4) c.trace q *ᵥ v := by
  rw [← jac_congr l.agrees, jac_comp q
    ((c.F.cd_push c.i.fine l.on.1).of_le (self_le_add_left _ _)) (l.cd.of_le (by decide)),
    Matrix.mulVec_mulVec]

lemma det_end (c : Camera Z r) (θ : Sky) : (jac cyl (flat 3) c.loc (1, θ)).det ≠ 0 := by
  let q : cyl := (1, θ)
  have hq : q ∈ Cylinder.domain := show (1:ℝ) ≤ 1 from le_rfl
  have l : c.Lit q := c.lit_end θ
  have E : r.H.e q ∈ r.cut := by rw [← c.i.spec.cylinder_end.end_eq]; exact ⟨θ, rfl⟩
  have g := c.i.good.good E.1.1
  let J := jac (flat 4) X.M c.e (c.trace q)
  have t : X.h.time (r.H.e q) (J *ᵥ tx 1 0) := by
    rw [← l.eq]
    exact (c.F.dye c.i.fine l.on.1).time.mp l.on.2.up
  have n := g.bil_time_causal t (c.i.spec.cylinder.causal q hq) (by
    intro h
    have a := c.i.spec.cylinder_end.transverse θ
    change r.H.vel 1 θ = 0 at h
    rw [h, Matrix.mulVec_zero] at a; exact (lt_irrefl 0 a))
  refine mulVec_injective_iff_det_ne.mp (mulVec_injective_iff.mpr fun v hv => ?_)
  let w := jac cyl (flat 4) c.trace q *ᵥ v
  have z : sp w = 0 := by
    rw [show c.loc = sp ∘ c.trace from rfl,
      jac_comp q cdSp (l.cd.of_le (by decide)), ← Matrix.mulVec_mulVec,
      jac_flat_mulVec, show sp = ⇑(spCLM 3) from rfl, ContinuousLinearMap.fderiv] at hv
    exact hv
  have e : jac cyl X.M r.H.e q *ᵥ v = w 0 • (J *ᵥ tx 1 0) := by
    rw [l.jac, ← Matrix.mulVec_smul, ← tx_smul, smul_zero, mul_one, ← z, tx_sp]
  have a := c.i.spec.cylinder.orthogonal q hq v
  rw [e, bil_comm g.isSymm, bil_smul_left] at a
  have b := (mul_eq_zero.mp a).resolve_right n.ne
  exact mulVec_injective_iff.mp (c.i.spec.cylinder.immersion q hq) _ (by rw [e, b, zero_smul])

def tube (lo hi : ℝ) : Set cyl := {q | q.1 ∈ Ioo lo hi}

/-- Restricting to a late tube where the cylinder lives in coordinates
and is a graph over the spatial variables. -/
structure Shot (Z : Mode) (r : Runaway X) extends Camera Z r where
  lo : ℝ
  hi : ℝ
  bot : lo < 1
  top : 1 < hi
  lit {q : cyl} : q ∈ tube lo hi → toCamera.Lit q
  det {q : cyl} : q ∈ tube lo hi → (jac cyl (flat 3) toCamera.loc q).det ≠ 0
  inj : InjOn toCamera.loc (tube lo hi)

lemma shoot (c : Camera Z r) : Nonempty (Shot Z r) := by
  have k : IsCompact (range (fun θ : Sky => ((1, θ) : cyl))) :=
    isCompact_range (continuous_const.prodMk continuous_id)
  obtain ⟨O, ho, hm, hj⟩ := exists_open_injOn (A := univ) (f := c.loc) k (by
      rintro _ ⟨θ, rfl⟩ _ ⟨η, rfl⟩ h
      rw [c.inj_end θ η h])
    (by rintro _ ⟨θ, rfl⟩; exact (c.lit_end θ).cd_loc.continuousAt.continuousWithinAt)
    (by
      rintro _ ⟨θ, rfl⟩
      obtain ⟨e, h, e', -⟩ := (c.lit_end θ).cd_loc.local_inverse' (by decide) (c.det_end θ)
      rw [e']
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds h), e.injOn⟩)
  rw [inter_univ] at hj
  have ev : ∀ᶠ t in 𝓝 (1:ℝ), ∀ θ, c.Lit (t, θ) ∧
      (jac cyl (flat 3) c.loc (t, θ)).det ≠ 0 ∧ (t, θ) ∈ O := by
    refine skyAll fun θ => ?_
    rw [← nhds_prod_eq]
    exact (c.lit_end θ).eventually.and
      (((c.lit_end θ).cd_loc.eventually_det_ne (by decide) (c.det_end θ)).and
        (ho.eventually_mem (hm ⟨θ, rfl⟩)))
  obtain ⟨lo, hi, h, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  exact ⟨⟨c, lo, hi, h.1, h.2, fun {q} h => (e h q.2).1,
    fun {q} h => (e h q.2).2.1, hj.mono fun q h => (e h q.2).2.2⟩⟩

/-! ## Signs at the end -/

lemma coordVel (c : Camera Z r) {s : Stamp} (hs : Film.Fine Z s) {θ : Sky} {t : ℝ}
    {g : ℝ → V 4} (hp : g t ∈ c.F.S s) (dc : CdAt line (flat 4) 1 g t)
    (e : c.F.push s ∘ g =ᶠ[𝓝 t] fun u => r.H.e (u, θ)) (ht : t ≤ 1) :
    (c.F.lor s).causal (g t) (vel (flat 4) g t) := by
  have a := ((c.F.cd_push hs hp).hasJacAt (self_le_add_left _ _)).comp_hasVelAt
    (M := flat 4) (f := g) t (dc.hasVelAt le_rfl)
  apply ((c.F.dye hs hp).causal (c.F.det_push hs hp)).mpr
  rw [← (a.congr_of_eventuallyEq e.symm).vel, show c.F.push s (g t) = _ from e.eq_of_nhds]
  exact c.i.spec.cylinder.causal (t, θ) ht

def path (c : Camera Z r) (θ : Sky) (u : ℝ) : V 4 := c.trace (u, θ)

variable {θ : Sky} {t : ℝ}

lemma Lit.cd_path (l : c.Lit (t, θ)) : CdAt line (flat 4) 3 (c.path θ) t :=
  l.cd.comp (M := line) (N := cyl) (f := fun u => (u, θ)) t (reg_line.id.cdAt.prodMk cdAt_const)

lemma Lit.agrees_path (l : c.Lit (t, θ)) :
    c.e ∘ c.path θ =ᶠ[𝓝 t] fun u => r.H.e (u, θ) :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually l.agrees

lemma slopes_end (c : Camera Z r) (θ : Sky) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b + c.l * a ∧
      HasDerivAt (fun t => depth (c.path θ t)) a 1 ∧
      HasDerivAt (fun t => c.path θ t 0) b 1 := by
  have l := c.lit_end θ
  have hp : c.path θ 1 ∈ c.F.S r.d := l.on.1
  have dc := l.cd_path.of_le (by decide : (1:ℕ∞ω) ≤ 3)
  have eq := l.agrees_path
  have h := dc.hasVelAt le_rfl
  have v := c.coordVel c.i.fine hp dc eq le_rfl
  have dz := hasVelAt_line_iff.mp ((cdDepth.hasJacAt le_rfl).comp_hasVelAt 1 h)
  have dt := hasVelAt_line_iff.mp ((cdT.hasJacAt le_rfl).comp_hasVelAt 1 h)
  have neg : deriv (fun t => depth (c.path θ t)) 1 < 0 := by
    have hf : r.H.e (1, θ) ∈ X.W.face r.D := (show _ ∈ r.cut by
      rw [← c.i.spec.cylinder_end.end_eq]; exact ⟨θ, rfl⟩).1
    have ca := ((c.F.cd_gain c.i.fine hp).of_le (le_order (by decide) : (1:ℕ∞ω) ≤ Order Z)).comp
      (f := c.path θ) (M := line) (N := flat 4) 1 dc
    have ce := ((c.F.cd_push c.i.fine hp).of_le (self_le_add_left _ _)).comp
      (f := c.path θ) (M := line) (N := flat 4) 1 dc
    let f (u : ℝ) := r.H.e (u, θ)
    have co := (c.i.good.cdNear.cdAt hf.1).hasJacAt (le_order (by decide))
    have a := hasVelAt_line_iff.mp (ca.hasVelAt le_rfl)
    have b := hasVelAt_line_iff.mp (co.comp_hasVelAt (f := f) 1
      ((ce.congr_of_eventuallyEq eq.symm).hasVelAt le_rfl))
    have E : (fun t => depth (c.path θ t)) =ᶠ[𝓝 1]
        (c.F.gain r.d ∘ c.path θ) * (X.W.Ω ∘ f) := by
      filter_upwards [eq,
        dc.continuousAt.eventually ((c.F.isOpen c.i.fine).eventually_mem hp)] with u e h
      change _ = _ * X.W.Ω (r.H.e (u, θ))
      rw [← e]
      exact (c.F.dye c.i.fine h).om
    rw [((a.mul b).congr_of_eventuallyEq E).deriv,
      show (X.W.Ω ∘ f) 1 = 0 from hf.2, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (c.F.pos_gain hp) (c.i.spec.cylinder_end.transverse θ)
  refine ⟨_, _, dz.deriv ▸ neg, ?_, dz, dt⟩
  have n : vel (flat 4) (c.path θ) 1 ≠ 0 := by
    intro e
    change deriv (depth ∘ c.path θ) 1 < 0 at neg
    rw [dz.deriv, e, Matrix.mulVec_zero] at neg
    exact lt_irrefl 0 neg
  have s : Test c.l ((c.F.lor r.d).cone (c.path θ 1)) (c.path θ 1) := l.on.2
  have a := s.plus _ v n
  rw [tilt, add_dotProduct, smul_dotProduct, ← gradT (c.path θ 1)] at a
  rwa [jacDot, jacDot]

lemma Lit.nonneg (l : c.Lit q) (hq : q ∈ Cylinder.domain) :
    0 ≤ depth (c.trace q) :=
  (c.F.dye c.i.fine l.on.1).nonneg_iff.mpr (c.i.good.nonneg (by
    rw [show c.F.push r.d (c.trace q) = r.H.e q from l.eq]
    have h : r.H.e q ∈ r.H.complete := ⟨q, hq, rfl⟩
    rw [← c.i.spec.full.frontier_eq] at h
    exact h.1.1))

namespace Shot
variable (s : Shot Z r)

abbrev tubeS := tube s.lo s.hi

lemma at_end (θ : Sky) : (1, θ) ∈ s.tubeS := ⟨s.bot, s.top⟩

lemma zero_iff (hq : q ∈ s.tubeS) : depth (s.trace q) = 0 ↔ q.1 = 1 := by
  constructor
  · intro z
    obtain ⟨θ, e⟩ := s.surj (x := s.loc q) z
    rw [← s.inj (s.at_end θ) hq e]
  · cases q; rintro (h : _); dsimp at h; subst h
    exact (s.end_trace _).2.1

lemma sign (hq : q ∈ s.tubeS) : 0 ≤ depth (s.trace q) ↔ q ∈ Cylinder.domain := by
  refine ⟨?_, (s.lit hq).nonneg⟩
  obtain ⟨t, θ⟩ := q
  let f u := depth (s.path θ u)
  have z : f 1 = 0 := (s.end_trace θ).2.1
  obtain ⟨a, _, ha, _, d, _⟩ := s.slopes_end θ
  have e := (hasDerivAt_iff_tendsto_slope.mp (show HasDerivAt f a 1 from d)).mono_left
    (nhdsGT_le_nhdsNE _)
  intro h
  change (t : ℝ) ≤ 1
  refine le_of_not_gt fun ht => ?_
  obtain ⟨u, hu, n⟩ := (Eventually.and (Ioo_mem_nhdsGT ht) (e.eventually (gt_mem_nhds ha))).exists
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hu.1), z, zero_mul, sub_zero] at n
  have p v (hv : v ∈ Icc u (t : ℝ)) : (v, θ) ∈ s.tubeS :=
    ⟨(s.bot.trans hu.1).trans_le hv.1, hv.2.trans_lt hq.2⟩
  have c : ContinuousOn f (Icc u (t : ℝ)) := fun v hv =>
    ((contDiff_depth (k := 1)).continuous.continuousAt.comp
      (s.lit (p v hv)).cd_path.continuousAt).continuousWithinAt
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc hu.2.le c ⟨n.le, h⟩
  exact (hu.1.trans_le hv.1).ne' ((s.zero_iff (p v hv)).mp e)

/-! ## Arrival graph in raw coordinates -/

def field := s.loc '' s.tubeS

def address : V 3 → cyl :=
  Function.invFunOn s.loc s.tubeS

/-- Negative arrival time (in the camera stamp). -/
def A (x : V 3) : ℝ := -s.trace (s.address x) 0

variable {x : V 3}

lemma addr (hq : q ∈ s.tubeS) : s.address (s.loc q) = q :=
  s.inj.leftInvOn_invFunOn hq

lemma at_addr (hx : x ∈ s.field) :
    s.address x ∈ s.tubeS ∧ s.loc (s.address x) = x := by
  obtain ⟨_, hq, rfl⟩ := hx
  rw [s.addr hq]
  exact ⟨hq, rfl⟩

lemma tube_open : IsOpen s.tubeS := isOpen_Ioo.preimage continuous_fst

lemma field_open : IsOpen s.field :=
  CdOn.isOpen_image (fun _ h => (s.lit h).cd_loc.cdWithinAt)
    (by decide) s.tube_open (fun _ h => s.det h)

lemma cd_addr (hx : x ∈ s.field) : CdAt (flat 3) cyl 3 s.address x := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact (s.lit hq).cd_loc.cdAt_left_inverse (by decide) (s.det hq)
    ((s.tube_open.eventually_mem hq).mono fun _ => s.addr)

lemma cd_A (hx : x ∈ s.field) : ContDiffAt ℝ 3 s.A x :=
  (cdAt_iff_contDiffAt (flat 3) line).mp ((cdT.comp (M := flat 3) x
    ((s.lit (s.at_addr hx).1).cd.comp (M := flat 3) (f := s.address) x (s.cd_addr hx))).neg)

lemma graph (hx : x ∈ s.field) :
    s.trace (s.address x) = tx (-s.A x) x :=
  (tx_sp ..).symm.trans (congrArg₂ tx (neg_neg _).symm (s.at_addr hx).2)

lemma A_loc (hq : q ∈ s.tubeS) : s.A (s.loc q) = -s.trace q 0 := by
  rw [A, s.addr hq]

lemma center (hz : rho x = 0) :
    x ∈ s.field ∧ s.A x = 0 ∧ (s.address x).1 = 1 := by
  obtain ⟨θ, rfl⟩ := s.surj hz
  have h := s.at_end θ
  rw [s.addr h, s.A_loc h, (s.end_trace θ).1, tx_zero, neg_zero]
  exact ⟨⟨_, h, rfl⟩, rfl, rfl⟩

def B (p : ℝ × V 3) : ℝ := s.A (ray p.1 (ang p.2))

def slope (x : V 3) : ℝ := fderiv ℝ s.B (rho x, x) (1, 0)

lemma B_eq (x : V 3) : s.B (rho x, x) = s.A x :=
  congrArg s.A (ray_ang x)

lemma cd_B (hx : x ∈ s.field) (h : rho x < radius^2) :
    ContDiffAt ℝ 3 s.B (rho x, x) := by
  have g := (reg_line.prod (reg_flat (m := 3) (k := 3))).id (rho x, x)
  exact (s.cd_A ((ray_ang x).symm ▸ hx)).comp _
    ((cdAt_iff_contDiffAt (line ×ᵐ flat 3) (flat 3)).mp
      (cd_ray g.fst ((cd_ang h).comp _ g.snd) h))

/-- On the sphere the differential of `A` is slope times differential of depth.
Curve version; use the horizon ruling itself below, to see that the slope
even exceeds the tilt constant. -/
lemma total {f : ℝ → V 3} {v : V 3} {a : ℝ} (hf : HasDerivAt f v t)
    (hz : rho (f t) = 0) (ha : HasDerivAt (fun u => rho (f u)) a t) :
    HasDerivAt (fun u => s.A (f u)) (a * s.slope (f t)) t := by
  have d := ((s.cd_B (s.center hz).1 (hz.trans_lt rad2_pos)).differentiableAt
    (by decide)).hasFDerivAt
  have g₀ : fderiv ℝ s.B (rho (f t), f t) (0, v) = 0 := by
    apply (d.comp_hasDerivAt (f := fun u => (rho (f t), f u)) t
      ((hasDerivAt_const _ _).prodMk hf)).unique
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall fun u =>
      (s.center ((rho_ray (hz.trans_lt rad2_pos).le (ang (f u))).trans hz)).2.1)
  have g := d.comp_hasDerivAt (f := fun u => (rho (f u), f u)) t (ha.prodMk hf)
  rw [show (a, v) = a • ((1, 0) : ℝ × V 3) + (0, v) by simp, map_add, g₀, add_zero,
    map_smul] at g
  exact g.congr_of_eventuallyEq (Eventually.of_forall fun _ => (s.B_eq _).symm)

lemma steep (hz : rho x = 0) : s.l < s.slope x := by
  obtain ⟨θ, rfl⟩ := s.surj hz
  let f u := s.loc (u, θ)
  obtain ⟨a, b, ha, hb, d, t⟩ := s.slopes_end θ
  have cf : CdAt line (flat 3) 3 f 1 := cdSp.comp (M := line) 1 (s.lit_end θ).cd_path
  have g := s.total (hasVelAt_flat_iff.mp (cf.hasVelAt (by decide))) hz d
  have e := g.unique (t.neg.congr_of_eventuallyEq (by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (s.tube_open.eventually_mem (s.at_end θ))]
      with _ h using s.A_loc h))
  change a * s.slope (s.loc (1, θ)) = _ at e
  by_contra! h
  linarith [mul_le_mul_of_nonpos_left h ha.le]

lemma vertical (hz : rho x = 0) :
    grad s.A x = s.slope x • grad rho x := by
  ext i
  let v : V 3 := Pi.single i (1 : ℝ)
  let f (u : ℝ) := x + u • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have e : f 0 = x := by simp [f]
  have z : rho (f 0) = 0 := e.symm ▸ hz
  have hr : ContDiffAt ℝ 1 rho (f 0) := (cdAt_iff_contDiffAt (flat 3) line).mp cdRho
  have h := (gradSlope ((s.cd_A (s.center z).1).differentiableAt (by decide)) hf).unique
    (s.total hf z (gradSlope (hr.differentiableAt (by decide)) hf))
  rw [e, mul_comm] at h
  simpa [v] using h

lemma slope_cont (hx : x ∈ s.field) (h : rho x < radius^2) : ContinuousAt s.slope x :=
  (((s.cd_B hx h).continuousAt_fderiv (by decide)).comp (f := fun y => (rho y, y))
    ((cdRho (k := 1)).continuousAt.prodMk_nhds continuousAt_id)).clm_apply continuousAt_const

lemma slope_ray {z : ℝ} (hz : z < radius^2) (h : ray z θ ∈ s.field) :
    HasDerivAt (fun u => s.A (ray u θ)) (s.slope (ray z θ)) z := by
  have b := s.cd_B h ((rho_ray hz.le θ).trans_lt hz)
  rw [rho_ray hz.le] at b
  rw [slope, rho_ray hz.le]
  have d := (b.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun u => (u, ray z θ)) z ((hasDerivAt_id z).prodMk (hasDerivAt_const _ _))
  change HasDerivAt (fun u => s.A (ray u (ang (ray z θ)))) _ _ at d
  rwa [ang_ray hz] at d

def early : ℝ := (s.lo + 1) / 2

lemma lower : s.lo < s.early := by unfold early; linarith [s.bot]
lemma early_lt : s.early < 1 := by unfold early; linarith [s.bot]

lemma late : ∃ R > 0, ∀ x, |rho x| < R →
    x ∈ s.field ∧ s.early < (s.address x).1 ∧ s.l < s.slope x := by
  refine shell (P := fun x => x ∈ s.field ∧ _ ∧ _) fun x hx => ?_
  obtain ⟨h, _, e⟩ := s.center hx
  exact (s.field_open.eventually_mem h).and
    (((s.cd_addr h).continuousAt.fst.eventually (lt_mem_nhds (s.early_lt.trans_eq e.symm))).and
      ((s.slope_cont h (hx.trans_lt rad2_pos)).eventually (lt_mem_nhds (s.steep hx))))

/-! ## The pre side -/

lemma on_graph (h : x ∈ s.field) (hz : 0 ≤ rho x) :
    s.address x ∈ Cylinder.domain ∧
    s.e (tx (-s.A x) x) = r.H.e (s.address x) ∧
    (rho x = 0 ↔ (s.address x).1 = 1) := by
  obtain ⟨ha, e⟩ := s.at_addr h
  have z : depth (s.trace (s.address x)) = rho x := congrArg rho e
  rw [← z, ← s.graph h]
  exact ⟨(s.sign ha).mp (hz.trans_eq z.symm), (s.lit ha).eq, s.zero_iff ha⟩

variable [Lor.PathCalc]

lemma up {a b : ℝ} (hab : a < b) (hz : 0 ≤ rho x)
    (ha : tx a x ∈ band s.m) (hb : tx b x ∈ band s.m) :
    X.h.Chron r.D (s.e (tx a x)) (s.e (tx b x)) := by
  let f t := tx t x
  have cd t : CdAt line (flat 4) 1 f t := cdTx reg_line.id.cdAt cdAt_const
  have p t (ht : t ∈ Icc a b) : s.F.On r.d s.l (f t) := by
    apply s.on_band
    simp only [band, mem_ofPred_eq, f, tx_zero, depth, sp_tx, abs_lt] at ha hb ⊢
    exact ⟨⟨ha.1.1.trans_le ht.1, ht.2.trans_lt hb.1.2⟩, ha.2⟩
  have e t ht : CdAt (flat 4) X.M 1 s.e (f t) :=
    (s.F.cd_push s.i.fine (p t ht).1).of_le (self_le_add_left _ _)
  refine Lor.Chron.of_vel (p := s.e ∘ f) hab (fun t ht => (e t ht).comp (M := line) t (cd t))
    (fun t ht => s.F.maps (p t ht).1 (by simpa [f, depth])) (fun t ht => ?_)
  have v : HasVelAt (flat 4) f (tx 1 0) t :=
    hasVelAt_flat_iff.mpr ((hasDerivAt_id t).tx (hasDerivAt_const _ _))
  rw [vel_comp t (e t ht) (cd t), v.vel]
  exact (s.F.dye s.i.fine (p t ht).1).time.mp (p t ht).2.up

lemma pre [CausalAPI] (h : x ∈ s.field) (hz : 0 ≤ rho x) (p : tx t x ∈ band s.m) :
    s.e (tx t x) ∈ X.U ↔ t < -s.A x := by
  have g : tx (-s.A x) x ∈ band s.m := by
    rw [← s.graph h]
    have m := (s.lit (s.at_addr h).1).mem
    exact ⟨m.1.trans (half_lt_self s.m_pos), m.2.trans (half_lt_self s.m_pos)⟩
  obtain ⟨hq, e, _⟩ := s.on_graph h hz
  have f : s.e (tx (-s.A x) x) ∈ r.H.complete := ⟨_, hq, e.symm⟩
  rw [← s.i.spec.full.frontier_eq] at f
  constructor
  · intro hu
    refine lt_of_not_ge fun ht => f.2 ?_
    rcases ht.eq_or_lt with rfl|ht
    · exact hu
    · exact s.i.spec.full.past ((s.up ht hz g p).causal s.i.good.goodOn) hu
  · intro ht
    have a := CausalAPI.eventually_chron_right s.i.good.toLocal (le_order (by decide))
      (s.up ht hz p g)
    obtain ⟨y, hy, b⟩ := ((mem_closure_iff_frequently.mp f.1.2).and_eventually
      (eventually_nhdsWithin_iff.mp a)).exists
    exact s.i.spec.full.past ((b (s.i.spec.full.subset hy)).causal s.i.good.goodOn) hy

end Shot
end Camera

end

/-!
## Moving into the late box

Using smooth stamps converging from below, construct lenses meeting
the box collapse criteria. Record also their placement in the ambient
spacetime, where the old development is exactly on the pre side.
-/

section

open _root_.Set _root_.Filter Topology Bichar Wall
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {X : Universe} {r : Runaway X} {Z : Mode}

/-- A view of the final cut. `f` places the lens; `a` is the gauge gain. -/
structure View (r : Runaway X) where
  L : Lens
  f : V 4 → X.M
  a : V 4 → ℝ
  focus : L.Focus
  inj : InjOn f (band L.B.R)
  cd {p} : p ∈ band L.B.R → CdAt (flat 4) X.M (Order L.mode + 1) f p
  cd_a {p} : p ∈ band L.B.R → CdAt (flat 4) line (Order L.mode) a p
  det {p} : p ∈ band L.B.R → (jac (flat 4) X.M f p).det ≠ 0
  pull {p} : p ∈ band L.B.R → Dye L.mother X.W f p (a p)
  mark {p} : p ∈ band L.B.R → depth p = 0 → X.mark (f p) = L.mark p
  maps {p} : p ∈ band L.B.R → 0 ≤ depth p → f p ∈ r.D
  smooth {p} : p ∈ L.clear →
    CdAt (flat 4) X.M ∞ f p ∧ CdAt (flat 4) line ∞ a p ∧
    (0 ≤ depth p → f p ∈ r.S)
  gap (q : cyl) : L.B.gap (L.station q) = (q.1 : ℝ) - r.d q.2
  pre {p} : p ∈ L.B.K → (f p ∈ X.U ↔ L.B.gap p < 0)
  ruling {p} : p ∈ L.B.H →
    ∃ t : ℝ, t ≤ 1 ∧ f p = r.H.e (t, L.B.tag p) ∧ (depth p = 0 ↔ t = 1)
  regular {p} : p ∈ L.B.H → L.B.tag p ≠ r.H.star → p ∈ L.clear

open Camera

structure Model (Z : Mode) (r : Runaway X) where
  s : Shot Z r
  d : Stamp
  R : ℝ
  T : ℝ

namespace Model
variable (m : Model Z r)

def B : Box where
  R := m.R
  T := m.T
  ell := m.s.l
  eps := m.T
  g₀ := (m.s.F.lor m.d).mat
  A := m.s.A + diff m.d r.d
  tag p := (m.s.address (sp p)).2

abbrev g := m.s.F.lor m.d
abbrev f := m.s.F.push m.d
abbrev a := m.s.F.gain m.d

def clear : Set (V 4) :=
  interior {p ∈ band m.R |
    CdAt (flat 4) X.M ∞ m.f p ∧ CdAt (flat 4) line ∞ m.a p ∧
    (0 ≤ depth p → m.f p ∈ r.S) ∧ ContDiffAt ℝ ∞ m.B.g₀ p}

def L : Lens := ⟨Z, m.B, mark m.d, station m.d, m.clear⟩

def track (θ : Sky) (t : ℝ) : V 4 :=
  shift r.d m.d (m.s.path θ t)

structure Ready : Prop where
  size : m.B.Sized
  cd : Cd Sky line ∞ m.d
  room : m.R + m.T < m.s.m
  cut (θ) : r.d θ - m.d θ ∈ Icc (m.T / 3) (2 * m.T / 3)
  late {x} : |rho x| < m.R →
    x ∈ m.s.field ∧ m.s.early < (m.s.address x).1 ∧ m.s.l < m.s.slope x
  on {p} : p ∈ band m.R → m.s.F.On m.d m.s.l p
  runs (θ) (t) : t ∈ Icc m.s.early 1 → m.s.F.On m.d m.s.l (m.track θ t)

variable {m} {p : V 4} {x : V 3}

namespace Ready
variable (h : m.Ready)
include h

lemma kband (hp : p ∈ m.B.K) : p ∈ band m.R := h.size.K_band hp
lemma small (hx : |rho x| < m.R) : rho x < radius^2 := by
  have a : 0 < m.R := h.size.R_pos
  have b : 4 * m.R < radius^2 := h.size.narrow
  linarith [(abs_lt.mp hx).2]
lemma fine : Film.Fine Z m.d := h.cd.of_le order1_le

lemma slice (hp : p ∈ band m.R) : m.L.mother.h.cone p = m.g.cone p :=
  (h.on hp).2.slice

lemma pull (hp : p ∈ band m.R) : Dye m.L.mother X.W m.f p (m.a p) :=
  let d := m.s.F.dye h.fine (h.on hp).1
  ⟨d.pos, d.om, (h.slice hp).trans d.cone⟩

lemma pre [CausalAPI] [Lor.PathCalc] (hp : p ∈ band m.R) (hz : 0 ≤ depth p) :
    m.f p ∈ X.U ↔ m.B.gap p < 0 := by
  obtain ⟨ha, hb⟩ := h.cut (ang (sp p))
  have t : 0 < m.T := h.size.T_pos
  have q : tx (p 0 + diff m.d r.d (sp p)) (sp p) ∈ band m.s.m := by
    constructor
    · rw [tx_zero, diff, jump, jump, abs_lt]
      obtain ⟨_, _⟩ := abs_lt.mp hp.1
      constructor <;> linarith [h.room]
    · rw [depth, sp_tx]; exact hp.2.trans (by linarith [h.room])
  have e : m.s.e (tx (p 0 + diff m.d r.d (sp p)) (sp p)) = m.f p :=
    m.s.F.shift_push (s := m.d) (d := r.d)
  rw [← e, m.s.pre (h.late hp.2).1 hz q]
  change _ ↔ p 0 + (m.s.A (sp p) + diff m.d r.d (sp p)) < 0
  constructor <;> intro a <;> linarith

lemma ruling (hy : p ∈ m.B.H) :
    ∃ t : ℝ, t ≤ 1 ∧ m.f p = r.H.e (t, m.B.tag p) ∧ (depth p = 0 ↔ t = 1) := by
  have z : 0 ≤ rho (sp p) := hy.1.2.1
  obtain ⟨ha, e, a⟩ := m.s.on_graph (h.late (h.kband hy.1).2).1 z
  refine ⟨_, ha, ?_, a⟩
  have b : p 0 + (m.s.A (sp p) + diff m.d r.d (sp p)) = 0 := hy.2
  have w : shift m.d r.d p = tx (-m.s.A (sp p)) (sp p) :=
    congrArg (tx · (sp p)) (by linarith)
  rw [← w] at e
  exact m.s.F.shift_push.symm.trans e

lemma graph_cd (hx : |rho x| < m.R) : ContDiffAt ℝ 3 m.B.A x :=
  (m.s.cd_A (h.late hx).1).add
    ((cdDiff h.fine m.s.i.fine (h.small hx)).of_le (le_order1 (by decide)))

lemma wall_cut (hx : rho x = 0) : -m.B.A x ∈ Icc (m.T/3) (2*m.T/3) := by
  change -(m.s.A x + diff m.d r.d x) ∈ _
  rw [(m.s.center hx).2.1, zero_add, diff, neg_sub]
  exact h.cut _

lemma slope (θ : Sky) (z : ℝ) (hz : |z| < m.R) :
    ∃ a, m.s.l < a ∧ HasDerivAt (fun t => m.B.A (ray t θ)) a z := by
  have b : z < radius^2 := (abs_lt.mp hz).2.trans (by
    have n : 4 * m.R < radius^2 := h.size.narrow
    linarith [rad2_pos])
  have e := h.late (x := ray z θ) (by rwa [rho_ray b.le])
  refine ⟨_, e.2.2, ((m.s.slope_ray b e.1).add_const (m.d θ - r.d θ)).congr_of_eventuallyEq ?_⟩
  filter_upwards [gt_mem_nhds b] with t ht
  change m.s.A _ + diff m.d r.d (ray t θ) = _
  rw [diff, jump, jump, ang_ray ht]

lemma graph_ne (hx : |rho x| < m.R) : grad m.B.A x ≠ 0 := by
  obtain ⟨a, ha, d⟩ := h.slope (ang x) _ hx
  have c := cd_ray reg_line.id.cdAt (cdAt_const (y := ang x)) (k := 1) (h.small hx)
  have b : |rho (ray (rho x) (ang x))| < m.R := by rwa [ray_ang]
  have e := d.unique (gradSlope ((h.graph_cd b).differentiableAt (by decide))
    (hasVelAt_flat_iff.mp (c.hasVelAt le_rfl)))
  intro z
  rw [ray_ang, z, zero_dotProduct] at e
  exact (m.s.l_pos.trans ha).ne' e

lemma lower (hx : |rho x| < m.R) {z : ℝ} (hz : 0 ≤ z) (hlt : z ≤ rho x) :
    m.s.l * (rho x - z) ≤ m.B.A x - m.B.A (ray z (ang x)) := by
  rcases hlt.eq_or_lt with rfl|hlt
  · simp [ray_ang]
  let g (u : ℝ) := m.B.A (ray u (ang x))
  have d u (hu : u ∈ Ioo (-m.R) m.R) :
      DifferentiableAt ℝ g u ∧ m.s.l < deriv g u := by
    obtain ⟨_, ha, p⟩ := h.slope (ang x) u (abs_lt.mpr hu)
    exact ⟨p.differentiableAt, ha.trans_eq p.deriv.symm⟩
  have hp : 0 < m.R := h.size.R_pos
  have b := (convex_Ioo (-m.R) m.R).mul_sub_lt_image_sub_of_lt_deriv
    (fun u hu => (d _ hu).1.continuousAt.continuousWithinAt)
    (fun u hu => (d _ (interior_subset hu)).1.differentiableWithinAt)
    (fun u hu => (d _ (interior_subset hu)).2)
    z ⟨by linarith, hlt.trans (abs_lt.mp hx).2⟩ _ (abs_lt.mp hx) hlt
  simpa [g, ray_ang] using b.le

lemma edge (hp : p ∈ m.B.K) (e : m.B.beta p = m.B.T) : 0 < m.B.gap p := by
  have a := h.lower (h.kband hp).2 le_rfl hp.2.1
  have b := (h.wall_cut (rho_ray rad2_pos.le (ang (sp p)))).2
  change p 0 + m.s.l * rho (sp p) = m.T at e
  have t : 0 < m.T := h.size.T_pos
  unfold Box.gap
  linarith

lemma past [Lor.PathCalc] [CausalAPI] {x y} (c : (Lor.ofSlice m.B.g₀).Causal m.B.K x y)
    (hy : m.B.gap y < 0) : m.B.gap x < 0 := by
  have a p (hp : p ∈ m.B.K) := (h.on (h.kband hp)).1
  have b : X.h.Causal r.D (m.f x) (m.f y) :=
    c.map (fun _ hp => m.s.F.maps (a _ hp) hp.2.1)
      (fun p hp => (m.s.F.cd_push h.fine (a _ hp)).of_le (self_le_add_left _ _))
      fun p hp _ => ((h.pull (h.kband hp)).causal (m.s.F.det_push h.fine (a _ hp))).mp
  exact (h.pre (h.kband c.left_mem) c.left_mem.2.1).mp (m.s.i.spec.full.past b
    ((h.pre (h.kband c.right_mem) c.right_mem.2.1).mpr hy))

/-! ### Tracking back to the bottom -/

variable {t u : ℝ}

omit h in
lemma tube (θ : Sky) (ht : t ∈ Icc m.s.early 1) : (t, θ) ∈ m.s.tubeS :=
  ⟨m.s.lower.trans_le ht.1, ht.2.trans_lt m.s.top⟩

lemma track_cd (θ : Sky) (ht : t ∈ Icc m.s.early 1) :
    CdAt line (flat 4) 1 (m.track θ) t :=
  let l := m.s.lit (tube θ ht)
  ((cdShift m.s.i.fine h.fine l.on.1.1).of_le (self_le_add_left _ _)).comp
    (M := line) (N := flat 4) (f := m.s.path θ) t (l.cd_path.of_le (by decide))

lemma track_causal [Lor.PathCalc] (θ : Sky) (htu : t ≤ u) (ht : m.s.early ≤ t)
    (hu : u ≤ 1) {S} (maps : MapsTo (m.track θ) (Icc t u) S) :
    (Lor.ofSlice m.B.g₀).Causal S (m.track θ t) (m.track θ u) := by
  have b := Icc_subset_Icc ht hu
  refine Lor.Causal.of_vel htu (fun _ hv => h.track_cd _ (b hv)) maps (fun v hv => ?_)
  have r := h.runs θ v (b hv)
  change ((Lor.ofSlice (m.s.F.lor m.d).mat).cone _).causal _
  rw [r.2.slice]
  apply m.s.coordVel h.fine r.1 (h.track_cd θ (b hv)) _ (b hv).2 (θ := θ)
  filter_upwards [(m.s.lit (tube θ (b hv))).agrees_path] with _ e
  exact m.s.F.shift_push.trans e

lemma track_times [Lor.PathCalc] (θ : Sky) (htu : t ≤ u) (ht : m.s.early ≤ t)
    (hu : u ≤ 1) : m.track θ t 0 ≤ m.track θ u 0 ∧
      m.B.beta (m.track θ t) ≤ m.B.beta (m.track θ u) := by
  let g := Lor.ofSlice (m.s.F.lor m.d).mat
  let S := {p | Test m.s.l (g.cone p) p}
  have c := h.track_causal (S := S) θ htu ht hu fun v hv => by
    have a := (h.runs θ _ (Icc_subset_Icc ht hu hv)).2
    change Test _ _ _
    exact a.slice.symm ▸ a
  exact ⟨c.temporal_le (fun _ hp => Test.time hp),
    c.temporal_le (M := flat 4) (f := m.B.beta) (fun _ hp => tempTilt (Test.plus hp))⟩

omit h in
lemma track_data (θ : Sky) (ht : t ∈ Icc m.s.early 1) :
    0 ≤ depth (m.track θ t) ∧ m.B.gap (m.track θ t) = 0 ∧
    m.s.address (sp (m.track θ t)) = (t, θ) := by
  have a := tube θ ht
  rw [track, shift_z]
  refine ⟨(m.s.sign a).mpr ht.2, ?_⟩
  rw [Box.gap, shift, tx_zero, sp_tx]
  change m.s.trace (t, θ) 0 + diff r.d m.d (m.s.loc (t, θ)) +
    (m.s.A (m.s.loc (t, θ)) + diff m.d r.d (m.s.loc (t, θ))) = _ ∧ _
  rw [m.s.A_loc a, diff, diff]
  exact ⟨by ring, m.s.addr a⟩

lemma track_hit (hp : p ∈ m.B.H) :
    ∃ θ t, t ∈ Icc m.s.early 1 ∧ m.track θ t = p := by
  obtain ⟨a, b, _⟩ := h.late (h.kband hp.1).2
  refine ⟨(m.s.address (sp p)).2, _, ⟨b.le, (m.s.on_graph a hp.1.2.1).1⟩, ?_⟩
  have e : p 0 + (m.s.A (sp p) + diff m.d r.d (sp p)) = 0 := hp.2
  rw [track, path, Prod.mk.eta, m.s.graph a, shift, tx_zero, sp_tx,
    show -m.s.A (sp p) + diff r.d m.d (sp p) = p 0 by
      rw [diff] at *
      linarith,
    tx_sp]

lemma born [Lor.PathCalc] (p : V 4) (hp : p ∈ m.B.H) :
    ∃ x ∈ m.B.H, x 0 = 0 ∧ m.B.tag x = m.B.tag p ∧
      (Lor.ofSlice m.B.g₀).Causal m.B.H x p := by
  obtain ⟨θ, t, ht, rfl⟩ := h.track_hit hp
  have sb := Icc_subset_Icc (le_refl m.s.early) ht.2
  let tm u := m.track θ u 0
  have stay u (hu : u ∈ Icc m.s.early t) (z : 0 ≤ tm u) : m.track θ u ∈ m.B.H :=
    ⟨⟨z, (track_data θ (sb hu)).1,
      (h.track_times θ hu.2 hu.1 ht.2).2.trans hp.1.2.2⟩, (track_data θ (sb hu)).2.1⟩
  have ct : ContinuousOn tm (Icc m.s.early t) := fun u hu =>
    ((continuous_apply _).continuousAt.comp
      (h.track_cd θ (sb hu)).continuousAt).continuousWithinAt
  -- At the earlier parameter we're certainly below the bottom already:
  -- otherwise we'd be in K and thus strictly later.
  have n : tm m.s.early < 0 := by
    refine lt_of_not_ge fun z => ?_
    have a := stay _ (left_mem_Icc.mpr ht.1) z
    have b := (h.late (h.kband a.1).2).2.1
    rw [(track_data θ (sb (left_mem_Icc.mpr ht.1))).2.2] at b
    exact lt_irrefl _ b
  obtain ⟨u, hu, z⟩ := intermediate_value_Icc ht.1 ct ⟨n.le, hp.1.1⟩
  have tag v hv : m.B.tag (m.track θ v) = θ :=
    congrArg Prod.snd (track_data θ hv).2.2
  exact ⟨_, stay u hu z.ge, z, (tag _ (sb hu)).trans (tag _ ht).symm,
    h.track_causal θ hu.2 hu.1 ht.2 (fun v hv => stay _ ⟨hu.1.trans hv.1, hv.2⟩
      (z.ge.trans (h.track_times θ hv.1 hu.1 (hv.2.trans ht.2)).1))⟩

lemma layout [Lor.PathCalc] [CausalAPI] : m.B.Layout where
  toSized := h.size
  graph_cd _ := h.graph_cd
  graph_ne _ := h.graph_ne
  cut _ := h.wall_cut
  edge _ := h.edge
  cd _ hp := (m.s.F.cdMetric h.fine (h.on hp).1).of_le (le_order (by decide))
  symm _ hp := (h.on hp).2.good.isSymm
  past := h.past
  born := h.born

/-! ### Smooth segments -/

lemma clear_of_segment (hp : p ∈ band m.R) (hz : 0 ≤ depth p) (hs : m.f p ∈ r.S)
    (seg : ∀ u ∈ Icc 0 (depth p), (u, mark m.d p) ∈ m.s.F.D ∧
      m.s.F.e (u, mark m.d p) ∈ r.S) :
    p ∈ m.clear := by
  have w := m.s.i.spec.smaller.wall
  have through := (h.on hp).1
  have b := open_band.eventually_mem hp
  have d : ∀ᶠ y in 𝓝 p, CdAt (flat 4) X.M ∞ m.f y ∧ CdAt (flat 4) line ∞ m.a y := by
    filter_upwards [b, (cd_pos h.cd through.1).continuousAt.eventually
      (m.s.F.upgrade _ w.toLocal _ _ hz seg)] with y hy a
    exact ⟨a.1.comp (M := flat 4) (f := pos m.d) y (cd_pos h.cd (h.on hy).1.1),
      a.2.comp (M := flat 4) (f := pos m.d) y (cd_pos h.cd (h.on hy).1.1)⟩
  have rg : RegNear m.L.mother.h ∞ {p} := by
    have cd : CdNear (flat 4) X.M (∞+1) m.f {p} :=
      cdNear_iff.mpr (by rintro y rfl; exact d.mono fun _ a => a.1.of_le (by decide))
    have ca : CdNear (flat 4) line ∞ (fun y => m.a y ^ 2) {p} :=
      cdNear_iff.mpr (by rintro y rfl; exact d.mono fun _ a => a.2.pow 2)
    have a := RegNear.pullback w.regularNear reg_flat cd
      (by rintro y rfl; exact hs)
      (by rintro y rfl; exact m.s.F.det_push h.fine through)
    apply (a.scale ca (by rintro y rfl; exact pow_pos (h.pull hp).pos _)).congr
    rintro y rfl
    exact b.mono fun _ hx => (h.pull hx).cone
  obtain ⟨O, ho, g⟩ := rg
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [b, d, d.self_of_nhds.1.continuousAt.eventually (w.eventually hs),
    g.isOpen.eventually_mem (ho (mem_singleton p))]
    with y hy dc H hO
  exact ⟨hy, dc.1, dc.2, fun hz => H.mpr ((h.pull hy).nonneg_iff.mp hz),
    (Lor.regular_flat.mp g).2.2.contDiffAt (g.isOpen.mem_nhds hO)⟩

variable [Lor.PathCalc] [CausalAPI]

/-- Smooth FG rays reach every retained horizon point in this box:
all shallower points on the ray are pre. -/
lemma clear (hp : p ∈ m.B.K) (hg : m.B.gap p ≤ 0) (hs : m.f p ∈ r.S) : p ∈ m.clear := by
  have b := h.kband hp
  apply h.clear_of_segment b hp.2.1 hs
  intro u hu
  rcases hu.2.eq_or_lt with e|u_lt
  · rw [e]
    exact ⟨(h.on b).1.2, hs⟩
  let x := ray u (ang (sp p))
  let q := tx (p 0) x
  have u_sm := u_lt.trans (h.on b).1.1
  have d : depth q = u := by simp [q, x, depth, rho_ray u_sm.le]
  have qb : q ∈ band m.R := ⟨by simpa [q] using b.1, by
    rw [d, abs_of_nonneg hu.1]; exact u_lt.trans (abs_lt.mp b.2).2⟩
  have e : pos m.d q = (u, mark m.d p) :=
    Prod.ext d (by simp [pos, q, x, mark, jump, ang_ray u_sm])
  rw [← e]
  refine ⟨(h.on qb).1.2, m.s.i.spec.smaller.subset
    ((h.pre qb (hu.1.trans_eq d.symm)).mpr ?_)⟩
  have g : 0 < m.B.A (sp p) - m.B.A x :=
    (mul_pos m.s.l_pos (sub_pos.mpr u_lt)).trans_le (h.lower b.2 hu.1 hu.2)
  simp only [Box.gap, q, sp_tx, tx_zero]; unfold Box.gap at hg
  linarith

variable [HemAPI] [CurvatureAPI]

lemma focus (safe : m.B.Safe) : m.L.Focus where
  safe := safe
  station_cd := cd_station h.cd
  depth_zero q := congrArg Prod.fst (pos_station m.d q)
  mark_station q := congrArg Prod.snd (pos_station m.d q)
  station_mark _ := station_mark _
  mark_cd := fun _ hp => (cd_mark h.cd (h.on hp).1.1).cdWithinAt
  good := (m.s.F.plant h.fine m.s.i.good open_band (fun _ hp => (h.on hp).1)
    m.L.mother.h (fun _ hp => h.slice hp)).1
  cd _ hp := m.s.F.cdMetric h.fine (h.on hp).1
  face_jets hv _ hl :=
    have a := hv.self_of_nhds
    have t := (h.on a.2.1).1
    m.s.F.valid.contDiffAt_pds m.s.i.good.toLocal (le_order (by decide))
      (cd_pos h.cd t.1) a.1 t.2 (hv.mono fun _ b => b.2.2) hl
  isOpen := isOpen_interior
  subset _ hp := (interior_subset hp).1
  pre _ hp hg := h.clear hp hg.le (m.s.i.spec.smaller.subset
    ((h.pre (h.kband hp) hp.2.1).mpr hg))
  clear_cd _ hp := (interior_subset hp).2.2.2.2

lemma view (safe : m.B.Safe) : ∃ v : View r, v.L.mode = Z := by
  refine ⟨{
    L := m.L, f := m.f, a := m.a, focus := h.focus safe
    inj := (m.s.F.inject _).mono (fun _ hp => (h.on hp).1)
    cd hp := m.s.F.cd_push h.fine (h.on hp).1
    cd_a hp := m.s.F.cd_gain h.fine (h.on hp).1
    det hp := m.s.F.det_push h.fine (h.on hp).1
    pull := h.pull
    mark hp := m.s.F.stamp (h.on hp).1
    maps hp := m.s.F.maps (h.on hp).1
    smooth hp :=
      have a := (interior_subset hp).2
      ⟨a.1, a.2.1, a.2.2.1⟩
    gap := ?_
    pre hp := h.pre (h.kband hp) hp.2.1
    ruling := h.ruling
    regular := ?_ }, rfl⟩
  · rintro ⟨t, θ⟩
    change m.B.gap (tx ((t : ℝ) - m.d θ) (ray 0 θ)) = (t : ℝ) - r.d θ
    simp only [Box.gap, sp_tx, tx_zero]
    change _ + (m.s.A _ + diff m.d r.d _) = _
    rw [(m.s.center (rho_ray rad2_pos.le _)).2.1, diff, jump, jump, ang_ray rad2_pos]
    ring
  · intro p hp hg
    apply h.clear hp.1 hp.2.le
    obtain ⟨t, ht, e, _⟩ := h.ruling hp
    have b : m.f p ∈ r.retained := ⟨(t, m.B.tag p), ⟨ht, hg⟩, e.symm⟩
    rw [← m.s.i.spec.retains] at b
    exact b.1

end Ready
end Model

/-! ## Passing from smooth refining stamps to a safe box -/

namespace Refining

variable {st : ℕ → Stamp} {δ : ℕ → ℝ}
variable (u : Refining Z r.d st δ) (s : Shot Z r)
include u

lemma along {p : V 4} (hp : s.F.On r.d s.l p) :
    ∀ᶠ y in atTop ×ˢ 𝓝 p, s.F.On (st y.1) s.l (shift r.d (st y.1) y.2) := by
  have x := (cdSp (p := p) (k := 1)).continuousAt.tendsto.comp
    (tendsto_snd (f := atTop (α := ℕ)))
  have t := (cdT (p := p) (k := 1)).continuousAt.tendsto.comp
    (tendsto_snd (f := atTop (α := ℕ)))
  have d := (u.tends _ hp.1.1).tendsto.comp (tendsto_fst.prodMk x)
  have v : Tendsto (fun y => shift r.d (st y.1) y.2) (atTop ×ˢ 𝓝 p) (𝓝 p) := by
    simpa only [Function.comp_def, diff, neg_sub, neg_zero, add_zero, tx_sp, shift] using
      tx_cont.continuousAt.tendsto.comp ((t.add d.neg).prodMk_nhds x)
  exact (tendsto_fst.prodMk v).eventually (s.F.ev_on u hp)

lemma tracks : ∀ᶠ n in atTop, ∀ θ t, t ∈ Icc s.early 1 →
    s.F.On (st n) s.l (shift r.d (st n) (s.path θ t)) := by
  have c : IsCompact ((Icc s.early 1 ×ˢ univ) : Set (ℝ × Sky)) :=
    isCompact_Icc.prod isCompact_univ
  have p := c.eventually_all
    (p := fun n q => s.F.On (st n) s.l (shift r.d (st n) (s.trace q)))
    (l := atTop)
    (by
      intro q hq
      have l := s.lit (q := q) ⟨s.lower.trans_le hq.1.1, hq.1.2.trans_lt s.top⟩
      exact (tendsto_fst.prodMk (l.cd.continuousAt.tendsto.comp tendsto_snd)).eventually
        (u.along s l.on))
  exact p.mono fun n a θ t ht => a (t, θ) ⟨ht, trivial⟩

lemma ready : ∃ R > 0, R < s.m ∧
    ∀ᶠ n in atTop, Model.Ready ⟨s, st n, R, δ n⟩ := by
  obtain ⟨R₁, h₁, late⟩ := s.late
  obtain ⟨R₂, h₂, b⟩ := bandAll (f := atTop)
    (P := fun n => s.F.On (st n) s.l)
    (fun x hx => s.F.ev_on u (s.on_cut hx))
  obtain ⟨R, hR, h⟩ := exists_between
    (lt_min (lt_min h₁ h₂) (lt_min s.m_pos (div_pos rad2_pos (by norm_num : (0:ℝ) < 4))))
  simp only [lt_min_iff] at h
  have room : ∀ᶠ n in atTop, 4 * (δ n + δ n / s.l) < R :=
    ((u.small.add (u.small.div_const s.l)).const_mul 4).eventually
      (gt_mem_nhds (by simpa))
  refine ⟨R, hR, h.2.1, ?_⟩
  filter_upwards [b, u.tracks s, room, (u.small.const_add R).eventually
    (gt_mem_nhds (by simpa using h.2.1))] with n a runs z z'
  exact {
    size := ⟨u.pos _, s.l_pos, hR, u.pos _, show 4 * R < radius^2 by linarith [h.2.2], z⟩
    cd := u.cd n
    room := z'
    cut := u.range n
    late hx := late _ (hx.trans h.1.1)
    on hp := a _ ⟨hp.1.trans h.1.2, hp.2.trans h.1.2⟩
    runs := runs }

include s in
lemma getView [Lor.PathCalc] [CausalAPI] [HemAPI] [CurvatureAPI] [Box.Optics] :
    ∃ v : View r, v.L.mode = Z := by
  obtain ⟨R, hR, h, ready⟩ := u.ready s
  let m (n : ℕ) : Model Z r := ⟨s, st n, R, δ n⟩
  have b : closedBand R ⊆ band s.m :=
    fun _ hp => ⟨hp.1.trans_lt h, hp.2.trans_lt h⟩
  have col : Box.Collapse (fun n => (m n).B) R s.l s.h.mat s.A := {
    R_pos := hR
    ell_pos := s.l_pos
    layouts := ready.mono fun _ hn => ⟨hn.layout, rfl, rfl⟩
    short := u.small
    eps := u.small
    metric := fun _ hp => s.F.tendsMetric u (s.on_band _ (b hp)).1
    angles := fun p hp =>
      let a := s.on_band p (b hp)
      a.2.angles a.1.1
    graph := fun x hx =>
      ((s.cd_A (s.center hx).1).tendsCAt.add
        ((u.tends x (hx.trans_lt rad2_pos)).of_le (by decide))).congr
          (Eventually.of_forall fun _ => rfl)
          (Eventually.of_forall fun _ => add_zero _)
    vertical := fun _ hx => ⟨_, s.l_pos.trans (s.steep hx), s.vertical hx⟩ }
  obtain ⟨_, a, c⟩ := (ready.and (Box.Optics.safe col)).exists
  exact a.view c

end Refining
end

/-! ## Smooth refining stamps by mollification -/

open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff
attribute [local irreducible] CdWithinAt

variable {d : Stamp} {Z : Mode}

def rim := ray 0

lemma cdRim (k : ℕ∞ω) : Cd Sky (flat 3) k rim :=
  fun _ => cd_ray cdAt_const (sph.reg _ _).id.cdAt rad2_pos

private lemma rim_extend (hd : Film.Fine Z d) :
    ∃ f : V 3 → ℝ, ContDiff ℝ 4 f ∧ ∀ θ, f (rim θ) = d θ := by
  let z x := 1 - rho x / (radius^2 / 2)
  let f x := Real.smoothTransition (z x) * jump d x
  refine ⟨f, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · have cz : ContDiffAt ℝ 4 z x := contDiffAt_const.sub
      (((cdAt_iff_contDiffAt (flat 3) line).mp cdRho).div_const _)
    by_cases h : rho x < radius^2
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp x cz).mul
        ((cdJump hd h).of_le (le_order1 (by decide)))
    · have b : z x < 0 :=
        sub_neg.mpr ((lt_div_iff₀ (half_pos rad2_pos)).mpr (by linarith [rad2_pos]))
      refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [cz.continuousAt.eventually (gt_mem_nhds b)] with y hy
      simp [f, Real.smoothTransition.zero_of_nonpos hy.le]
  · intro θ
    simp [f, rim, z, rho_ray rad2_pos.le, jump, ang_ray rad2_pos]

private lemma refine_rim (hd : Film.Fine Z d) {f : V 3 → ℝ} {g : ℕ → V 3 → ℝ}
    (b : ∀ θ, f (rim θ) = d θ) (cg : ∀ n, ContDiff ℝ ∞ (g n))
    (tg : TendsCOn 4 atTop g f univ) :
    ∃ st δ, Refining Z d st δ := by
  obtain ⟨δ, _, h, t⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 by norm_num)
  have p (n) : 0 < δ n := (h n).1
  have u (n) : ∃ i ≥ n, ∀ θ, |g i (rim θ) - d θ| < δ n / 6 := by
    refine ((eventually_ge_atTop n).and (skyAll ?_)).exists
    intro θ
    have tr := tendsto_fst (g := 𝓝 θ) (f := (atTop : Filter ℕ))
    have a := (tg (rim θ) trivial).tendsto.comp
      (tr.prodMk (((cdRim 1) θ).continuousAt.tendsto.comp tendsto_snd))
    exact (a.sub ((hd θ).continuousAt.tendsto.comp tendsto_snd)).abs.eventually
      (gt_mem_nhds (by rw [b, sub_self, abs_zero]; linarith [p n]))
  choose i hi e using u
  refine ⟨fun n θ => g (i n) (rim θ) - δ n / 2, δ, hd, ?_, p, t, ?_, ?_⟩
  · exact fun n θ =>
      (((cdAt_iff_contDiffAt (flat 3) line).mpr (cg (i n)).contDiffAt).comp
        (M := Sky) (f := rim) θ ((cdRim _) θ)).sub cdAt_const
  · intro n θ
    obtain ⟨_, _⟩ := abs_lt.mp (e n θ)
    constructor <;> linarith
  · intro x hx
    have ti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
    have c : ContDiffAt ℝ 4 (rim ∘ ang) x :=
      cdAt_flat_iff.mp (((cdRim 4) _).comp (M := flat 3) x (cd_ang hx))
    have a := (c.tendsCAt.andThen ((tg _ trivial).reindex ti)).sub
      (tendsCAt_const (t.div_const 2))
    refine (a.sub
      (cdJump (hd.of_le (le_order1 (by decide) : (4:ℕ∞ω) ≤ Order Z + 1)) hx).tendsCAt).congr
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun y => ?_)
    simp [b, jump]

theorem view_exists [Lor.PathCalc] [Wall.CausalAPI] [Wall.FGAPI] [Wall.HemAPI]
    [CurvatureAPI] [Box.Optics] {X : Universe} {r : Runaway X} (i : Input Z r) :
    ∃ v : View r, v.L.mode = Z := by
  obtain ⟨f, c, b⟩ := rim_extend i.fine
  obtain ⟨g, cg, tg, _⟩ := PDE.smoothApprox (n := 4) c
  obtain ⟨_, _, u⟩ := refine_rim i.fine b cg tg
  obtain ⟨a⟩ := camera_exists i
  obtain ⟨s⟩ := a.shoot
  exact u.getView s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Window
