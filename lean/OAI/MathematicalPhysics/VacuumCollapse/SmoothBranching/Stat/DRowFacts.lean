module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Properties of the vertex coefficients (V.D)

Smoothness, scaling, and variation with the metric jet (for the insertion
argument). Physical-cylinder interpretation. Also supplies the gravitational
algebra prerequisites of the polarization lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace D
open SmoothBranching.Extensions

open _root_.Matrix EAlg WJ Render Render.Gravity _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ

namespace Wave

theorem open_metric : IsOpen {g : G | Sliced (mat g)} := by
  simpa only [Set.preimage_ofPred_eq, isSymm_mat, true_implies] using
    isOpen_sliced.preimage mat.continuous

private theorem transverse {b : Block} {ζ : T} (hb : b.Pos) (hζ : ζ ≠ 0) :
    (gaugeSymbol b ζ * symGauge ζ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (gaugeSymbol_pos hb hζ).isUnit).ne_zero

theorem makePolarBase : PolarBase where
  open_pair := isOpen_iff_mem_nhds.mpr fun _ h =>
    mem_of_superset ((open_metric.prod Block.isOpen_pos).mem_nhds ⟨h.sliced, h.pos⟩)
      (fun _ hz => ⟨hz.1, hz.2⟩)
  wav_spec := Bichar.wav_spec
  raise_wav := Bichar.raise_wav
  wav_smul _ _ hr := Bichar.wav_smul _ _ hr.le
  cd_wav {g ξ} h hξ := (Bichar.cd_wav h hξ).comp
    (f := fun x : G × V 3 => (mat x.1, x.2)) (g, ξ)
    ((mat.contDiff.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
  cd_A := Block.aMap.contDiff
  cd_gauge := contDiff_iff_contDiffAt.mpr fun _ => gaugeSymbol_cd contDiffAt_fst contDiffAt_snd
  transverse := transverse
  sym_tt g b ζ := (sym_eq g b ζ).trans (sum_linA g b ζ)
  semidef h := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, h.transpose_res]) fun _ => by
      rw [res_eq, star_trivial]
      exact TT.residue_nonneg h.sliced.toLorentz (transverse h.pos h.ne) h.det_A h.null _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Wave.makePolarBase

end Wave

namespace RowArg
open scoped SmoothAt

variable {n : ℕ∞ω} {r : RowArg}

theorem wj_cd : ContDiff ℝ n (fun t : RowArg => t.g.toWJ) :=
  (Jets.wjEquiv (K := ℝ)).contDiff.comp contDiff_fst

theorem g0_cd : ContDiff ℝ n g0 := wj_cd.fst.fst

theorem b_cd : ContDiff ℝ n b := contDiff_snd.fst

theorem b0_cd : ContDiff ℝ n b0 := b_cd.fst.fst

theorem isOpen_admissible : IsOpen {t : RowArg | t.Admissible} := by
  simp only [Wave.admissible_iff]
  exact Wave.makePolarBase.open_pair.preimage
    ((g0_cd (n := 1)).prodMk b0_cd).continuous

theorem Regular.A_cd (h : r.Regular) : ContDiffAt ℝ n A r :=
  linA_cd g0_cd.contDiffAt b0_cd.contDiffAt h

theorem Regular.B_cd (h : r.Regular) : ContDiffAt ℝ n B r :=
  linB_cd wj_cd.fst.contDiffAt b_cd.fst.contDiffAt h

theorem Regular.C_cd (h : r.Regular) : ContDiffAt ℝ n C r :=
  (linC_cd contDiffAt_snd.snd.fst wj_cd.contDiffAt b_cd.contDiffAt h).add
    (stressJ_cd g0_cd.contDiffAt contDiffAt_snd.snd.snd h)

theorem scale_cd : ContDiff ℝ n (Function.uncurry scale) := by
  refine contDiff_iff_contDiffAt.mpr fun _ => ?_
  apply ContDiffAt.prodMk
  · exact (Jets.scale_contDiff (K := ℝ)).contDiffAt.comp _
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  · unfold scaleBlock2 scaleBlock1 scaleBlock η b s
    smooth_at

theorem scale_g (r : RowArg) (ε : ℝ) : (r.scale ε).g = r.g.scale ε := rfl

theorem scale_g0 (r : RowArg) (ε : ℝ) : (r.scale ε).g0 = r.g0 := by
  rw [g0, scale_g, Jets.part_scale]
  change ε ^ 0 • r.g0 = _
  rw [pow_zero, one_smul]

theorem scale_b0 (r : RowArg) (ε : ℝ) : (r.scale ε).b0 = scaleBlock ε r.b0 := rfl

theorem Regular.scale (h : r.Regular) (ε : ℝ) : (r.scale ε).Regular :=
  h.reg.scale ε

theorem Admissible.scale (h : r.Admissible) (ε : ℝ) : (r.scale ε).Admissible :=
  ⟨by rw [scale_g0]; exact h.sliced, h.pos⟩

theorem A_scale (r : RowArg) (ε : ℝ) : (r.scale ε).A = r.A := by
  rw [A, A, scale_g0, scale_b0, linA, linA]
  rfl

theorem Regular.B_scale [API] (h : r.Regular) (ε : ℝ) : (r.scale ε).B = ε • r.B := by
  rw [B, scale_g, Jets.toWJ_scale]
  exact API.linB_scale ε (g := r.g.toWJ.1) h r.b.1

theorem Regular.C_scale [API] [StressAPI] (h : r.Regular) (ε : ℝ) :
    (r.scale ε).C = ε ^ 2 • r.C := by
  rw [C, scale_g0, scale_g, Jets.toWJ_scale, C, smul_add]
  exact congrArg₂ (· + ·) (API.linC_scale ε (g := r.g.toWJ) h r.η r.b)
    ((StressAPI.stressJ_linear r.g0).map_smul ..)

end RowArg

variable {r : RowArg}

theorem C1.ext_slot {a b : C1} (h : ∀ d, a.slot d = b.slot d) : a = b :=
  funext fun i => funext fun j => congrArg (fun M => M j i.2) (h i.1)

theorem weight_lin [API] [StressAPI] (h : r.Regular) (ε : ℝ) :
    weight₁ ε (lin r) = lin (r.scale ε) := by
  refine C1.ext_slot fun d => ?_
  rw [C1.slot_weight]
  cases d with
  | val =>
    rw [slot_lin_val, slot_lin_val, h.C_scale, smul_neg]
    rfl
  | grad i =>
    rw [slot_lin_grad, slot_lin_grad, h.B_scale, smul_neg]
    change -(ε ^ 1 • _) = _
    rw [pow_one]
    rfl
  | hess i j =>
    rw [slot_lin_hess, slot_lin_hess, RowArg.A_scale]
    change ε ^ 0 • _ = _
    rw [pow_zero, one_smul]

theorem weight_insertLin [API] [StressAPI] (h : r.Regular) (w : Jets ℝ) (ε : ℝ) :
    weight₁ ε (insertLin r w) = insertLin (r.scale ε) (w.scale ε) :=
  weight_insertLin_of _ _ _ (weight_lin h ε)

theorem lin_cd (h : r.Regular) : ContDiffAt ℝ ω lin r := by
  have hs (d : DiffSlot) : ContDiffAt ℝ ω (fun r => (lin r).slot d) r := by
    cases d <;> simp only [slot_lin_val, slot_lin_grad, slot_lin_hess]
    · exact h.C_cd.neg
    · exact (contDiffAt_pi.mp h.B_cd _).neg
    · exact (contDiffAt_pi.mp (contDiffAt_pi.mp h.A_cd _) _).neg
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hs i.1).matrix_elem j i.2

theorem insertLin_cd (h : r.Regular) (w : Jets ℝ) :
    ContDiffAt ℝ ω (Function.uncurry insertLin) (r, w) := by
  unfold insertLin
  refine (((lin_cd h).comp (r, w) contDiffAt_fst).add
    (contDiffAt_const.fun_smul (contDiffAt_contract ?_ contDiffAt_snd))).add
    (contDiffAt_const.fun_smul
      (contDiffAt_contract (contDiffAt_contract ?_ contDiffAt_snd) contDiffAt_snd))
  · exact (quad_cd h.reg).comp (f := fun y => y.1.1) (r, w) contDiffAt_fst.fst
  · exact (cubic_cd h.reg).comp (f := fun y => y.1.1) (r, w) contDiffAt_fst.fst

theorem lhs_eq [API] {d : Core} {x : T} (hx : x ≠ 0) (hg : (mat (d.g x)).det ≠ 0)
    (hb : ContDiffAt ℝ 2 d.block x) {u : Tensor} (hu : ContDiffAt ℝ 2 u x) :
    lhs d u x = gravLin d.g u x + gaugeZ d.block (gaugeC d.block u) x
      - stressJ (d.g x) (d.stress x) *ᵥ u x := by
  rw [API.lin_expand hx hg hb hu, lhs_apply, act_lin, ← Jets.ofWJ_toWJ (jPhys u x),
    jPhys_toWJ hx hu, RowArg.C, add_mulVec]
  rw [neg_add, neg_add, neg_add]
  rw [RowArg.A, RowArg.B, Core.row]
  symm
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  exact (by intros; abel : ∀ a b c d : G, a+b+c+d = c+d+b+a) _ _ _ _

/-! ## Variation -/

local notation "M" => Mat 10 10

theorem act_val_into (c : M) (u : Jets ℝ) :
    act₁ (C1.build fun | .val => c | _ => 0) u = c *ᵥ u.part .val := by
  rw [act₁_slots_real, C1.slot_build, DiffSlot.sum_split]
  simp only [zero_mulVec, Finset.sum_const_zero, add_zero]

theorem C1.ext_act {a b : C1} (h : ∀ u : Jets ℝ, act₁ a u = act₁ b u) : a = b :=
  funext fun i => by
    simpa only [act₁_real, contract_single, one_smul] using h (Pi.single i 1)

@[expose] def RowArg.shift (r : RowArg) (w : Jets ℝ) : RowArg :=
  (r.g + w, r.b, r.η, r.s)

@[expose] def RowArg.stressPart (r : RowArg) : C1 :=
  C1.build fun
    | .val => stressJ r.g0 r.s
    | _ => 0

theorem lin_decompose_act [API] (h : r.Regular) (u : Jets ℝ) :
    act₁ (lin r) u + act₁ r.stressPart u = act₁ (einLin r.g) u -
      ((fixC r.η r.b *ᵥ u.part .val) +
      (∑ i, fixB r.b.1 i *ᵥ u.part (.grad i)) +
      (∑ i, ∑ j, fixA r.b0 i j *ᵥ u.part (.hess i j))) := by
  rw [act_lin, RowArg.stressPart, act_val_into, act₁_real, ← fderiv_einMap h.reg,
    fderiv_einMap_ein h.reg, API.ein_expand (g := r.g.toWJ) h]
  simp only [RowArg.A, RowArg.B, RowArg.C, linA, linB, linC, prin, Pi.add_apply,
    add_mulVec, Finset.sum_add_distrib]
  exact (by intros; abel :
    ∀ a b c d e f g : G, -(a+b+c+(d+e)+(f+g))+c = -f-d-a-(b+e+g)) _ _ _ _ _ _ _

theorem lin_shift [API] (h : r.Regular) {w : Jets ℝ} (hw : (r.shift w).Regular) :
    lin (r.shift w) + (r.shift w).stressPart + einLin r.g =
    lin r + r.stressPart + einLin (r.g + w) := by
  refine C1.ext_act fun u => ?_
  simp only [add_act₁, lin_decompose_act h, lin_decompose_act hw]
  exact (by intros; abel : ∀ a b c : G, a-b+c = c-b+a) _ _ _

end D
end

open D Ultra Render EAlg WJ Cyl Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4

/-! ## Cylinder estimates -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type} [RCLike K]
  {b : Budget} {p ε A B C : Hy ℝ}
  {x : Hy T} {f g : Hy (T → E)} {u v : Hy (T → Ten K)}

theorem rj2_origin {f : T → E} (hf : f 0 = 0) : rj2 f 0 = 0 := by
  simp only [rj2, scaleJet2, scaleJet1, rad_zero, zero_smul,
    zero_pow (by decide : 2 ≠ 0), j2, j1, hf]
  rfl

theorem phys_wj {u : T → Ten K} (hu : IsCd 2 u) (x : T) :
    (jPhys u x).toWJ = rj2 u x := by
  by_cases hx : x = 0
  · rw [hx, jPhys_origin, rj2_origin hu.at_zero]
    rfl
  exact jPhys_toWJ hx (hu.contDiffAt hx)

theorem rj2_add {f g : T → E} (hf : IsCd 2 f) (hg : IsCd 2 g) (x : T) :
    rj2 (f + g) x = rj2 f x + rj2 g x := by
  by_cases hx : x = 0
  · rw [hx, rj2_origin (hf.add hg).at_zero, rj2_origin hf.at_zero,
      rj2_origin hg.at_zero, add_zero]
  rw [rj2, j2_add (hf.contDiffAt hx) (hg.contDiffAt hx)]
  simp only [scaleJet2, scaleJet1, Prod.fst_add, Prod.snd_add, smul_add]
  rfl

theorem rj2_sub {f g : T → E} (hf : IsCd 2 f) (hg : IsCd 2 g) (x : T) :
    rj2 (f - g) x = rj2 f x - rj2 g x := by
  rw [eq_sub_iff_add_eq, ← rj2_add (hf.sub hg) hg, sub_add_cancel]

theorem CNice.rj2_gen (hf : CNice b p A f) (hp : 1 ≲[b] p)
    (hv : A ≲[b] B) (hg : (ε*p) * A ≲[b] B) (hs : (ε*p)^2 * A ≲[b] B) :
    CNice b p B (fun x => scaleJet2 ε (rj2 f x)) := by
  refine of_niceAt (hf.zero.mono fun he => ?_) fun x hx => ?_
  · rw [rj2_origin he]
    simp only [scaleJet2, scaleJet1, Prod.fst_zero, Prod.snd_zero, smul_zero]
    rfl
  have hr := rad_ne hx
  have hd := hf.niceAt hx
  have hn : Ev (p / rad x ≠ 0) :=
    ((hp.nz (.of_forall one_ne_zero)).and hr).mono fun h => div_ne_zero h.1 h.2
  have ht := niceAt_rad hx hp
  apply NiceAt.prodMk
  · refine (hd.mono hv).prodMk (NiceAt.pi fun i => ?_)
    exact ((ht.smul (hd.pd hn i)).const_smul (.refl ε)).mono (by fgrow [hr, hg])
  · refine NiceAt.pi fun i => NiceAt.pi fun j => ?_
    have ht2 : NiceAt b (p/rad x) (rad x * rad x) (fun y => rad y ^ 2) x := by
      simp only [pow_two]
      exact ht.smul ht
    exact ((ht2.smul ((hd.pd hn j).pd hn i)).const_smul (.refl (ε^2))).mono
      (by fgrow [hr, hs])

protected theorem CNice.rj2 (hf : CNice b 1 A f) : CNice b 1 A (rj2 f) := by
  have hu := hf.rj2_gen (ε := 1) .rfl .rfl (by fgrow []) (by fgrow [])
  simpa only [scaleJet2, scaleJet1, one_pow, one_smul, Prod.mk.eta] using hu

theorem CNice.wj (hu : CNice b p A u) (hp : 1 ≲[b] p) :
    Ev (∀ x, (jPhys u x).toWJ = rj2 u x) :=
  (hu.cd (hp.nz (.of_forall one_ne_zero)) 2).mono phys_wj

theorem CNice.phys_gen (hu : CNice b p A u) (hp : 1 ≲[b] p)
    (hv : A ≲[b] B) (hg : (ε*p) * A ≲[b] B) (hs : (ε*p)^2 * A ≲[b] B) :
    CNice b p B (fun x => (jPhys u x).scale ε) := by
  refine ((hu.rj2_gen hp hv hg hs).map Jets.wjEquiv.symm.toContinuousLinearMap).congr ?_
  refine (hu.wj hp).mono fun he => funext fun x => ?_
  rw [← he, ← Jets.toWJ_scale]
  exact Jets.ofWJ_toWJ _

theorem CNice.phys_scaled (hu : CNice b p A u) (hp : 1 ≲[b] p) (he : ε*p ≲[b] 1) :
    CNice b p A (fun x => (jPhys u x).scale ε) :=
  hu.phys_gen hp .rfl (by fgrow [he]) (by fgrow [he])

theorem CNice.phys_inv (hu : CNice b p A u) (hp : 1 ≲[b] p) :
    CNice b p A (fun x => (jPhys u x).scale p⁻¹) :=
  hu.phys_scaled hp (by fgrow [hp])

protected theorem CNice.jPhys (hu : CNice b p A u) (hp : 1 ≲[b] p) :
    CNice b p (A * p^2) (jPhys u) := by
  simpa only [Jets.scale_one] using hu.phys_gen (ε := 1) (B := A * p^2) hp
    (by fgrow [hp]) (by fgrow [hp]) (by fgrow [])

protected theorem CNice.phys_one (hu : CNice b 1 A u) :
    CNice b 1 A (jPhys u) := by
  simpa only [one_pow, mul_one] using hu.jPhys .rfl

theorem cnice_dir : CNice b 1 1 dir := by
  refine CNice.of_niceAt (.of_forall dir_zero) fun x hx => ?_
  rw [← niceAt_unit, NiceAt.one_iff]
  have hd : AllJetAt b 1 dir (dir x) := by
    refine AllJetAt.of_compact (isCompact_band 0 0)
      (fun _ hy => contDiffAt_dir hy.1) (hx.mono fun hx => ?_)
    rw [mem_band_iff, Real.exp_zero, rad_dir hx]
    exact ⟨le_rfl, le_rfl⟩
  exact hd.congr (hx.mono fun hx => .of_forall (dir_smul (rad_pos_iff.mpr hx)))

namespace D

variable {d : Hy Core}

local instance {m n : ℕ} : ProperSpace (Mat m n) :=
  inferInstanceAs (ProperSpace (Fin m → Fin n → ℝ))

namespace Background

theorem row (h : Background d) : CNice sharp 1 1 d.row := by
  unfold Core.row
  exact ((h.g.rj2).map Jets.wjEquiv.symm.toContinuousLinearMap).prodMk
    (h.block.rj2.prodMk (cnice_dir.prodMk h.stress))

theorem row_halo (h : Background d) (hx : Ev (x ≠ 0)) :
    Halo 2 {r | RowArg.Admissible r} (d.row x) := by
  have hu := Halo.univ_of_norm (h.row.val x)
  have hg := hu.preimage (fun _ _ => (RowArg.g0_cd (n := 1)).continuous.continuousAt)
    (by simp only [Core.row_g0]; exact h.metric hx)
  have ht := hu.preimage (fun _ _ => (RowArg.b0_cd (n := 1)).continuous.continuousAt)
    (by simp only [Core.row_b0]; exact h.blockPos hx)
  exact (hg.inter ht).mono (fun _ hr => ⟨hr.1, hr.2⟩)

theorem row_mem (h : Background d) (hx : Ev (x ≠ 0)) :
    Ev (d.row x).Admissible :=
  (h.row_halo hx).mem RowArg.isOpen_admissible

theorem row_cd (h : Background d) {V : RowArg → E}
    (hV : ∀ r, r.Admissible → ContDiffAt ℝ ∞ V r) :
    CNice sharp 1 1 (puncture (fun y => V (d.row y))) := by
  refine CNice.puncture fun x hx =>
    NiceAt.comp (NiceAt.one_iff.mpr ((h.row_halo hx).allJetAt hV))
      (.of_forall one_ne_zero) ?_
  simp only [inv_one]
  exact h.row.niceAt hx

end Background

theorem RowArg.Admissible.lin_cd {r : RowArg} (h : r.Admissible) :
    ContDiffAt ℝ ∞ lin r :=
  (D.lin_cd h.regular).of_le le_top

theorem RowArg.Admissible.quad_cd {r : RowArg} (h : r.Admissible) :
    ContDiffAt ℝ ∞ (fun y : RowArg => quad y.g) r :=
  ((D.quad_cd h.regular.reg).of_le le_top).comp r contDiffAt_fst

theorem RowArg.Admissible.cubic_cd {r : RowArg} (h : r.Admissible) :
    ContDiffAt ℝ ∞ (fun y : RowArg => cubic y.g) r :=
  ((D.cubic_cd h.regular.reg).of_le le_top).comp r contDiffAt_fst

@[expose] def Core.linField (d : Core) : T → C1 :=
  puncture (fun x => lin (d.row x))

theorem Background.linField (h : Background d) : CNice sharp 1 1 d.linField :=
  h.row_cd fun _ hr => hr.lin_cd

theorem lhs_field (d : Core) (u : T → Ten K) (x : T) :
    lhs d u x =
      act₁ (d.linField x) (jPhys u x) := by
  rw [lhs_apply, Core.linField]
  by_cases hx : x = 0
  · rw [hx, jPhys_origin u, act₁_zero, act₁_zero]
  · rw [puncture_eq _ hx]

@[expose] def Core.quadField (d : Core) : T → C2 :=
  puncture (fun x => quad (d.row x).g)

theorem Background.quadField (h : Background d) : CNice sharp 1 1 d.quadField :=
  h.row_cd fun _ hr => hr.quad_cd

theorem quadOp_field (d : Core) (u v : T → Ten K) (x : T) :
    quadOp d u v x =
      act₂ (d.quadField x) (jPhys u x) (jPhys v x) := by
  rw [quadOp_apply, Core.quadField]
  by_cases hx : x = 0
  · rw [hx, jPhys_origin u, act₂_zero_left, act₂_zero_left]
  · rw [puncture_eq _ hx]

theorem Core.quadField_graded (d : Core) (x : T) : Graded₂ (d.quadField x) := by
  rw [Core.quadField]
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero]
    exact fun _ _ _ => rfl
  · rw [puncture_eq _ hx]
    exact quad_graded _

@[expose] def Core.cubicField (d : Core) : T → C3 :=
  puncture (fun x => cubic (d.row x).g)

theorem Background.cubicField (h : Background d) : CNice sharp 1 1 d.cubicField :=
  h.row_cd fun _ hr => hr.cubic_cd

theorem cubicOp_field (d : Core) (u v w : T → Ten K) (x : T) :
    cubicOp d u v w x =
      act₃ (d.cubicField x) (jPhys u x) (jPhys v x) (jPhys w x) := by
  rw [cubicOp_apply, Core.cubicField]
  by_cases hx : x = 0
  · rw [hx, jPhys_origin u, act₃_zero_left, act₃_zero_left]
  · rw [puncture_eq _ hx]

theorem Core.cubicField_graded (d : Core) (x : T) : Graded₃ (d.cubicField x) := by
  rw [Core.cubicField]
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero]
    exact fun _ _ _ _ => rfl
  · rw [puncture_eq _ hx]
    exact cubic_graded _

end D

variable {d : Hy Core} {w : Hy (T → Ten K)} {M : Hy ℝ}

private theorem single_weight {k : ℕ}
    (hf : CNice b p A f) (he : ε ≲[b] 1) : CNice b p A (ε ^ k • f) := by
  simpa only [one_pow, one_mul] using hf.const_smul (he.pow k)

protected theorem CNice.weight₁ {c : Hy (T → C1)}
    (hc : CNice b p M c) (he : ε ≲[b] 1) :
    CNice b p M (fun x => weight₁ ε (c x)) :=
  .pi fun i =>
    single_weight (hc.apply i) he

protected theorem CNice.act₁ {c : Hy (T → C1)} {u : Hy (T → Jets K)}
    (hc : CNice b p M c)
    (hu : CNice b p A u) :
    CNice b p (A * M) (fun x => act₁ (c x) (u x)) :=
  ⟨hu.zero.mono fun h => by rw [h, act₁_zero],
    fun _ hx => allJetAt_act₁ (hc.at_pt hx) (hu.at_pt hx)⟩

protected theorem CNice.weight₂ {c : Hy (T → C2)}
    (hc : CNice b p M c) (he : ε ≲[b] 1) :
    CNice b p M (fun x => weight₂ ε (c x)) :=
  .pi fun i => .pi fun j =>
    single_weight ((hc.apply i).apply j) he

protected theorem CNice.act₂ {c : Hy (T → C2)} {u v : Hy (T → Jets K)}
    (hc : CNice b p M c)
    (hu : CNice b p A u) (hv : CNice b p B v) :
    CNice b p (A * (B * M)) (fun x => act₂ (c x) (u x) (v x)) :=
  ⟨hu.zero.mono fun h => by rw [h, act₂_zero_left],
    fun _ hx => allJetAt_act₂ (hc.at_pt hx) (hu.at_pt hx) (hv.at_pt hx)⟩

protected theorem CNice.weight₃ {c : Hy (T → C3)}
    (hc : CNice b p M c) (he : ε ≲[b] 1) :
    CNice b p M (fun x => weight₃ ε (c x)) :=
  .pi fun i => .pi fun j => .pi fun k =>
    single_weight (((hc.apply i).apply j).apply k) he

protected theorem CNice.act₃ {c : Hy (T → C3)} {u v w : Hy (T → Jets K)}
    (hc : CNice b p M c)
    (hu : CNice b p A u) (hv : CNice b p B v) (hw : CNice b p C w) :
    CNice b p (A * (B * (C * M))) (fun x => act₃ (c x) (u x) (v x) (w x)) :=
  ⟨hu.zero.mono fun h => by rw [h, act₃_zero_left],
    fun _ hx => allJetAt_act₃ (hc.at_pt hx) (hu.at_pt hx) (hv.at_pt hx) (hw.at_pt hx)⟩

namespace D.Background

protected theorem lhs (hd : Background d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hu : CNice b p A u) :
    CNice b p (A * p^2) (lhs d u) := by
  have he : p⁻¹ ≲[b] 1 := by fgrow [hp]
  have hc := ((hd.linField.mono_budget hb).mono_freq (.of_forall one_ne_zero) hp).weight₁ he
  have ht := hc.act₁ (hu.phys_inv hp)
  refine ((ht.const_smul (.refl (p^2))).mono (by fgrow [])).congr ?_
  refine (hp.nz (.of_forall one_ne_zero)).mono fun hn => funext fun x => ?_
  rw [lhs_field, Pi.smul_apply, act₁_weight, inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ hn)]

protected theorem quadOp (hd : Background d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hu : CNice b p A u) (hv : CNice b p B v) :
    CNice b p (A * B * p^2) (quadOp d u v) := by
  have he : p⁻¹ ≲[b] 1 := by fgrow [hp]
  have hc := ((hd.quadField.mono_budget hb).mono_freq (.of_forall one_ne_zero) hp).weight₂ he
  have ht := hc.act₂ (hu.phys_inv hp) (hv.phys_inv hp)
  refine ((ht.const_smul (.refl (p^2))).mono (by fgrow [])).congr ?_
  refine (hp.nz (.of_forall one_ne_zero)).mono fun hn => funext fun x => ?_
  rw [quadOp_field, Pi.smul_apply, (d.quadField_graded x).act_weight, inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ hn)]

protected theorem cubicOp (hd : Background d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hu : CNice b p A u) (hv : CNice b p B v) (hw : CNice b p C w) :
    CNice b p (A * B * C * p^2) (cubicOp d u v w) := by
  have he : p⁻¹ ≲[b] 1 := by fgrow [hp]
  have hc := ((hd.cubicField.mono_budget hb).mono_freq (.of_forall one_ne_zero) hp).weight₃ he
  have ht := hc.act₃ (hu.phys_inv hp) (hv.phys_inv hp) (hw.phys_inv hp)
  refine ((ht.const_smul (.refl (p^2))).mono (by fgrow [])).congr ?_
  refine (hp.nz (.of_forall one_ne_zero)).mono fun hn => funext fun x => ?_
  rw [cubicOp_field, Pi.smul_apply, (d.cubicField_graded x).act_weight, inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ hn)]

protected theorem insertOp (hd : Background d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hw : CNice b p 1 w) (hu : CNice b p A u) :
    CNice b p (A * p^2) (insertOp d w u) := by
  refine ((hd.lhs hb hp hu).add ?_).add ?_
  · exact ((hd.quadOp hb hp hw hu).const_smul (.refl 2)).mono (by fgrow [])
  · exact ((hd.cubicOp hb hp hw hw hu).const_smul (.refl 3)).mono (by fgrow [])

end D.Background

/-! ## Negligible perturbations -/

variable [Freq]

theorem Tiny.image_jet {x y : Hy E} {f : Hy (E → F)} (h : Tiny (dist x y))
    (hf : ∀ z : Hy E, Tiny (dist z x) → AllJetAt poly 1 f z) :
    Tiny (dist (f x) (f y)) := by
  have hi (z : Hy E) (hz : Ev (z ∈ Metric.closedBall x (dist x y))) :
      AllJetAt poly 1 f z := hf z (h.of_bound (.of_le (.of_forall dist_nonneg) hz))
  obtain ⟨c, hc, hp, hb⟩ := poly.uniform (· ∈ Metric.closedBall x (dist x y))
    (fun z => ‖fderiv ℝ f z‖) (fun _ => 1) fun z hz => (hi z hz).fderiv.val
  simp only [abs_norm, abs_one, mul_one] at hb
  have hd : Ev (∀ z ∈ Metric.closedBall x (dist x y), DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (hi z hz 1).1.mono fun h =>
      h.differentiableAt (by simp)
  refine (h.mul_left (poly.bound_one.mpr hc)).of_bound (.of_le (.of_forall dist_nonneg) ?_)
  filter_upwards [hd, hb] with _ hd hb
  rw [dist_eq_norm, dist_eq_norm x]
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le hd hb
    (dist_comm _ _).le (Metric.mem_closedBall_self dist_nonneg)

theorem Tiny.image_halo [Later] {x y : Hy E} {f : E → F} {S : Set E}
    (h : Tiny (dist x y)) (hx : Halo 2 S x)
    (hf : ∀ z ∈ S, ContDiffAt ℝ ∞ f z) :
    Tiny (dist (f x) (f y)) :=
  let hs := sharp_le.trans subpow_le_poly
  h.image_jet fun _ hz =>
    ((hx.perturb (fun hg => hz (hg.mono hs))).allJetAt hf).mono_budget hs

theorem Fuzz.image_creg {V : Hy (E → F)} (h : f ≋ g) (hf : CReg f)
    (hV : ∀ x : Hy E, ‖x‖ ≲[poly] 1 → AllJetAt poly 1 V x) :
    (fun y => V (f y)) ≋ (fun y => V (g y)) := by
  refine fun y => (h y).image_jet fun z hz => hV z ?_
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_add_norm_sub' ..))) ((hf.val y).add
      (by simpa only [← dist_eq_norm] using hz.bound))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Fuzz.pair_pres {X : Type} {f f' : Hy (X → E)} {g g' : Hy (X → F)}
    (hf : f ≋ f') (hg : g ≋ g') :
    (fun y => (f y, g y)) ≋ (fun y => (f' y, g' y)) :=
  fun y => ((hf y).add (hg y)).of_bound (.of_le (.of_forall dist_nonneg)
    (.of_forall (max_le (le_add_of_nonneg_right dist_nonneg)
      (le_add_of_nonneg_left dist_nonneg))))

theorem Fuzz.clm_pres {X : Type} {f f' : Hy (X → E)} (L : E →L[ℝ] F)
    (hf : f ≋ f') : (fun y => L (f y)) ≋ (fun y => L (f' y)) :=
  fun y => ((hf y).mul_left (x := ‖L‖) (by fgrow [])).of_bound
    (.of_le (.of_forall dist_nonneg) (.of_forall (L.lipschitzWith.dist_le_mul ..)))

private theorem tiny_of_small {r : Hy ℝ} (h : ∀ A : Hy ℝ, Tame A → r ≲ₛ A) :
    Tiny r := by
  intro hr
  have ht : Tame r := ⟨(h 1 .one).mono subpow_le_poly, hr⟩
  apply Freq.large
  fgrow [h (r/Freq.N) (ht.div Freq.tame), ht.nz]

protected theorem Fuzz.rj2 (h : f ≋ g) (hf : CReg f) (hg : CReg g) :
    rj2 f ≋ rj2 g := by
  refine Fuzz.sub_zero_iff.mp (Fuzz.zero_iff.mpr fun y => tiny_of_small fun M hM => ?_)
  have hc : CNice subpow 1 M (f - g) :=
    CReg.cnice_of_tiny (hf.sub hg) (Fuzz.sub_zero_iff.mpr h) hM
  refine .trans (.of_ev_eq ?_) (hc.rj2.val y)
  filter_upwards [hf.cd (.of_forall one_ne_zero) 2, hg.cd (.of_forall one_ne_zero) 2]
    with _ hf hg
  rw [rj2_sub hf hg]
  rfl

protected theorem Fuzz.jPhys (h : u ≋ v) (hu : CReg u) (hv : CReg v) :
    jPhys u ≋ jPhys v := by
  refine (Fuzz.of_eq ?_).trans
    (((h.rj2 hu hv).clm_pres Jets.wjEquiv.symm.toContinuousLinearMap).trans
      (Fuzz.of_eq ?_).symm)
  · refine (hu.wj .rfl).mono fun he => funext fun x => ?_
    rw [← he]
    exact (Jets.ofWJ_toWJ _).symm
  · refine (hv.wj .rfl).mono fun he => funext fun x => ?_
    rw [← he]
    exact (Jets.ofWJ_toWJ _).symm

protected theorem Fuzz.act₁ {c c' : Hy (T → C1)}
    {u u' : Hy (T → Jets K)}
    (hc : c ≋ c') (hu : u ≋ u')
    (kc : CReg c) (ku : CReg u) :
    (fun x => act₁ (c x) (u x)) ≋ (fun x => act₁ (c' x) (u' x)) := by
  refine (hc.pair_pres hu).image_creg
    (V := fun y : C1 × Jets K => act₁ y.fst y.snd)
    (kc.prodMk ku) (fun x hx => ?_)
  have h := AllJetAt.id hx
  simpa only [one_mul] using allJetAt_act₁ h.fst h.snd

protected theorem Fuzz.act₂ {c c' : Hy (T → C2)}
    {u v u' v' : Hy (T → Jets K)}
    (hc : c ≋ c') (hu : u ≋ u') (hv : v ≋ v')
    (kc : CReg c) (ku : CReg u) (kv : CReg v) :
    (fun x => act₂ (c x) (u x) (v x)) ≋ (fun x => act₂ (c' x) (u' x) (v' x)) := by
  refine (hc.pair_pres (hu.pair_pres hv)).image_creg
    (V := fun y : C2 × Jets K × Jets K => act₂ y.fst y.snd.fst y.snd.snd)
    (kc.prodMk (ku.prodMk kv)) (fun x hx => ?_)
  have h := AllJetAt.id hx
  simpa only [one_mul] using allJetAt_act₂ h.fst h.snd.fst h.snd.snd

protected theorem Fuzz.act₃ {c c' : Hy (T → C3)}
    {u v w u' v' w' : Hy (T → Jets K)}
    (hc : c ≋ c') (hu : u ≋ u') (hv : v ≋ v') (hw : w ≋ w')
    (kc : CReg c) (ku : CReg u) (kv : CReg v) (kw : CReg w) :
    (fun x => act₃ (c x) (u x) (v x) (w x)) ≋ (fun x => act₃ (c' x) (u' x) (v' x) (w' x)) := by
  refine (hc.pair_pres (hu.pair_pres (hv.pair_pres hw))).image_creg
    (V := fun y : C3 × Jets K × Jets K × Jets K => act₃ y.fst y.snd.fst y.snd.snd.fst y.snd.snd.snd)
    (kc.prodMk (ku.prodMk (kv.prodMk kw))) (fun x hx => ?_)
  have h := AllJetAt.id hx
  simpa only [one_mul] using allJetAt_act₃ h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd

variable [Later] {d' : Hy Core}

theorem CNice.reg_sharp (hf : CNice sharp 1 1 f) : CReg f :=
  hf.mono_budget (sharp_le.trans subpow_le_poly)

namespace D.Nudge

theorem row (h : Nudge d d') (hd : Background d) (hd' : Background d') :
    d.row ≋ d'.row := by
  unfold Core.row
  exact ((h.g.rj2 hd.g.reg_sharp hd'.g.reg_sharp).clm_pres
    (Jets.wjEquiv (K := ℝ)).symm.toContinuousLinearMap).pair_pres
    ((h.block.rj2 hd.block.reg_sharp hd'.block.reg_sharp).pair_pres
      ((Fuzz.refl (dir (n := 4))).pair_pres h.stress))

theorem row_cd (h : Nudge d d') (hd : Background d) (hd' : Background d')
    {V : RowArg → E} (hV : ∀ r, r.Admissible → ContDiffAt ℝ ∞ V r) :
    puncture (fun y => V (d.row y)) ≋ puncture (fun y => V (d'.row y)) := by
  intro x
  by_cases hx : Ev (x = 0)
  · refine Tiny.of_zero (hx.mono fun hx => ?_)
    beta_reduce
    rw [hx, puncture_at_zero, puncture_at_zero, dist_self]
  have hn := ev_not.mpr hx
  refine ((h.row hd hd' x).image_halo (hd.row_halo hn) hV).of_eq (hn.mono fun hn => ?_)
  beta_reduce
  rw [puncture_eq _ hn, puncture_eq _ hn]

variable {u' v' w' : Hy (T → Ten K)}

theorem linField (h : Nudge d d') (hd : Background d) (hd' : Background d') :
    d.linField ≋ d'.linField :=
  h.row_cd hd hd' fun _ hr => hr.lin_cd

protected theorem lhs (h : Nudge d d') (hd : Background d) (hd' : Background d')
    (hu : u ≋ u')
    (ku : CReg u)
    (ku' : CReg u') :
    lhs d u ≋ lhs d' u' := by
  intro x
  simp only [lhs_field]
  exact (h.linField hd hd').act₁
    (hu.jPhys ku ku')
    hd.linField.reg_sharp ku.phys_one x

theorem quadField (h : Nudge d d') (hd : Background d) (hd' : Background d') :
    d.quadField ≋ d'.quadField :=
  h.row_cd hd hd' fun _ hr => hr.quad_cd

protected theorem quadOp (h : Nudge d d') (hd : Background d) (hd' : Background d')
    (hu : u ≋ u') (hv : v ≋ v')
    (ku : CReg u) (kv : CReg v)
    (ku' : CReg u') (kv' : CReg v') :
    quadOp d u v ≋ quadOp d' u' v' := by
  intro x
  simp only [quadOp_field]
  exact (h.quadField hd hd').act₂
    (hu.jPhys ku ku') (hv.jPhys kv kv')
    hd.quadField.reg_sharp ku.phys_one kv.phys_one x

theorem cubicField (h : Nudge d d') (hd : Background d) (hd' : Background d') :
    d.cubicField ≋ d'.cubicField :=
  h.row_cd hd hd' fun _ hr => hr.cubic_cd

protected theorem cubicOp (h : Nudge d d') (hd : Background d) (hd' : Background d')
    (hu : u ≋ u') (hv : v ≋ v') (hw : w ≋ w')
    (ku : CReg u) (kv : CReg v) (kw : CReg w)
    (ku' : CReg u') (kv' : CReg v') (kw' : CReg w') :
    cubicOp d u v w ≋ cubicOp d' u' v' w' := by
  intro x
  simp only [cubicOp_field]
  exact (h.cubicField hd hd').act₃
    (hu.jPhys ku ku') (hv.jPhys kv kv') (hw.jPhys kw kw')
    hd.cubicField.reg_sharp ku.phys_one kv.phys_one kw.phys_one x

omit [Later] in
private theorem fsc (h : f ≋ g) (r : ℝ) : r • f ≋ r • g :=
  h.clm_pres (ContinuousLinearMap.lsmul ℝ ℝ r : E →L[ℝ] E)

omit [Later] in
private theorem fcombine {f' g' j j' : Hy (T → E)}
    (hf : f ≋ f') (hg : g ≋ g') (hj : j ≋ j') :
    f + (2:ℝ) • g + (3:ℝ) • j ≋ f' + (2:ℝ) • g' + (3:ℝ) • j' :=
  (hf.add (fsc hg 2)).add (fsc hj 3)

protected theorem insertOp (h : Nudge d d') (hd : Background d) (hd' : Background d')
    (hw : w ≋ w') (hu : u ≋ u')
    (kw : CReg w) (ku : CReg u) (kw' : CReg w') (ku' : CReg u') :
    insertOp d w u ≋ insertOp d' w' u' := by
  exact fcombine (h.lhs hd hd' hu ku ku')
    (h.quadOp hd hd' hw hu kw ku kw' ku')
    (h.cubicOp hd hd' hw hw hu kw kw ku kw' kw' ku')

end D.Nudge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
