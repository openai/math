module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge.Hinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge.Loom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import Mathlib.Tactic.ScopedNS

/-!
# Short-wave packet estimates

We propagate the broad frequency bound by estimates on launched packets.
For signature separation we use spacetime Fourier tests on a small patch.
A stationary test recovers a covector from the launching symbol's phase.

Then we treat data at the emitting slice. Our seam test for the impulse
also gives a recovery property for the shifted velocity
(`Tame.recover`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix FilterAll

open Filter Set Topology MeasureTheory
open Ultra Param EAlg Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped Tree.Fast FastInstances.Normed
local notation "X" => V 4
local notation "Y" => V 3
local notation "U" => Ten ℂ

sb_fix_matrix

section
open SmoothBranching.Extensions
open scoped DecArith Ultra.Grow

open WJ SpK
open Micro (ft cis)

/-! ## The launching phase in spacetime -/

def sound (F : Sym) (s : ℝ) (k : Y) (z : X) :=
  F.S s (z 0) (sp z) k

def strength (F : Sym) (i : Bool) (s : ℝ) (k : Y) (z : X) :=
  F.χ (sp z) • F.a i s (z 0) (sp z) k

def voice (F : Sym) (i : Bool) (s : ℝ) (k : Y) (v : U) : CFld :=
  fun z => strength F i s k z *ᵥ v

lemma pack_voice (F : Sym) (i : Bool) (s : ℝ) (k : Y) (v : U) (z : X) :
    pack F i s k v z = cis (sound F s k z) • voice F i s k v z := by
  rw [voice,strength,Matrix.smul_mulVec,smul_comm (cis ..)]
  rfl

def arriving (F : Sym) (s : ℝ) (k : Y) (z : X) : Phase :=
  (sp z,F.S.p s (z 0) (sp z) k)

def tone (F : Sym) (g : Met) (s : ℝ) (k : Y) (z : X) : X :=
  cov g (z 0) (arriving F s k z)

lemma tone_sp (F : Sym) (g : Met) (s : ℝ) (k : Y) (z : X) :
    sp (tone F g s k z) = (arriving F s k z).2 :=
  sp_tx ..

lemma tone_gradient {F : Sym} {g : Met} {s : ℝ} {k : Y} {z : X}
    (h : F.S.Generates g s (z 0) (sp z) k) (d : DifferentiableAt ℝ (sound F s k) z) (j : Fin 4) :
    pd j (sound F s k) z = tone F g s k z j := by
  have a : DifferentiableAt ℝ (sound F s k) (tx (z 0) (sp z)) := by rwa [tx_sp]
  cases j using Fin.cases with
  | zero =>
    have b := (hasDerivAt_tx_left a).deriv
    simp only [sound,tx_sp,sp_tx,tx_zero] at b
    exact b.symm.trans h.stop
  | succ i =>
    have b := pd_tx_right a i
    simp only [sound,tx_sp,sp_tx,tx_zero] at b
    exact b.symm.trans (congrFun (tone_sp F g s k z) i).symm

private lemma slope_upper {r : X → ℝ} {z w : X} (h : ∀ j, pd j r z = w j) :
    ‖fderiv ℝ r z‖ ≤ 4 * ‖w‖ := by
  refine (norm_fderiv_le_sum_pd ..).trans ((Finset.sum_le_sum (fun j _ =>
    show ‖pd j r z‖ ≤ ‖w‖ by rw [h]; exact norm_le_pi_norm w j)).trans ?_)
  simp

private lemma slope_lower {r : X → ℝ} {z w : X} (h : ∀ j, pd j r z = w j)
    (d : DifferentiableAt ℝ r z) (q : X) :
    ‖q - w‖ ≤ ‖fderiv ℝ (fun y => r y - q ⬝ᵥ y) z‖ := by
  change _ ≤ ‖fderiv ℝ (r - ⇑(dotProductB q)) z‖
  rw [norm_sub_rev]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    le_trans ?_ (norm_pd_le i _ _)
  rw [pd_sub d (dotProductB q).differentiableAt,h,pd_clm]
  rw [show (dotProductB q) (Pi.single i 1) = q i from dotProduct_single_one q i]
  exact le_rfl

def mv : Mtx →L[ℝ] U →L[ℝ] U :=
  bundle₂ (fun m v => m *ᵥ v)
    (fun _ _ _ => Matrix.add_mulVec ..) (fun _ _ _ => Matrix.smul_mulVec ..)
    (fun _ _ _ => Matrix.mulVec_add ..) (fun _ _ _ => Matrix.mulVec_smul ..)

section
variable [Scale] [Fact Scale.Ok]

lemma cis_hinge {φ : Hy (X → ℝ)} {z : Hy X} {e : Hy ℝ} (h : CPU.NSPHinge e φ z)
    (g : ‖fderiv ℝ φ z‖ ≲[sub] hh ^ (-e)) : Typed e 0 (fun z => cis (φ z)) z := by
  refine typed_cis ?_
  have a := h.sub (CPU.NSPHinge.const (φ z))
  intro n sn
  refine ⟨a.1 n sn, fun j hj => ?_⟩
  simp only [zero_sub]
  by_cases h0 : Ev (j = 0)
  · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [h0] with _ e
    rw [e,norm_iteratedFDeriv_zero,sub_self,norm_zero]
  by_cases h1 : Ev (j = 1)
  · refine Budget.Bound.trans (.of_ev_eq ?_) (g.trans (.of_ev_eq ?_))
    · filter_upwards [h1] with _ e
      rw [e,norm_iteratedFDeriv_one,fderiv_sub_const]
    · filter_upwards [h1] with _ e
      rw [e,Nat.cast_one,one_mul]
  refine a.2 j (sn.of_le hj) ?_
  filter_upwards [ev_not.mpr h0,ev_not.mpr h1] with _ a b
  omega

private lemma typed_pull {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Hy (Args → A)} {p s : Hy ℝ} {u : Hy Y} {z : Hy X}
    (h : Typed p 0 f (s,z 0,sp z,u)) :
    Typed p 0 (fun w => f (s,w 0,sp w,u)) z := by
  let m : X →L[ℝ] Args := (0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.proj 0).prod
    ((spCLM 3).prod (0 : X →L[ℝ] Y)))
  refine typed_affine m (.of_forall ?_) h
  intro _ y
  exact Prod.ext (sub_self _) (Prod.ext rfl (Prod.ext (sp_sub y z).symm (sub_self _)))

variable [Kit] {z : Hy X} {i : Hy Bool} {k : Hy Y} {s e d : Hy ℝ} {v : Hy U}

/-- Emitting conditions. -/
structure Note (s : Hy ℝ) (k : Hy Y) (e : Hy ℝ) (z : Hy X) : Prop where
  rng : Studio.Range studio ‖k‖ e
  slot : Ev (studio.Slot s (z 0))
  space : Ev (‖sp z‖ ≤ 1)

namespace Note

variable (h : Note s k e z)
include h

lemma tested :
    Tested medium plates ‖k‖ e s (z 0) (sp z) (‖k‖⁻¹ • k) := by
  refine prism.engine.test ⟨h.rng,h.slot,h.space,?_⟩
  simp only [norm_smul,norm_inv,norm_norm]
  ugrow [h.rng.pos]

lemma mul_back : Ev (‖k‖ • ‖k‖⁻¹ • k = k) :=
  h.rng.pos.mono fun h => smul_inv_smul₀ h.ne' _

lemma generates : Ev (plates.S.Generates medium s (z 0) (sp z) k) := by
  filter_upwards [h.tested.generates,h.mul_back] with _ g b
  rwa [b] at g

lemma strength_typed (i : Hy Bool) :
    Typed (0.01 * e) 0 (strength plates i s k) z := by
  have χ : Typed (0.01 * e) 0 (fun z => plates.χ (sp z)) z :=
    typed_affine (spCLM 3) (.of_forall fun y => (sp_sub y z).symm)
      ((prism.engine.χ_typed _).mono_p (h.rng.epos.mono
        (fun a => mul_nonneg (by norm_num) a.le)))
  refine ((χ.smul (typed_pull (h.tested.amp i))).congr_cost (.of_forall (zero_add _))).congr ?_
  filter_upwards [h.mul_back] with _ b
  exact .of_forall (fun y => by simp only [strength,onScale,b])

lemma sound_typed : Typed (0.001 * e) (-e) (sound plates s k) z := by
  have a : Typed (0.001 * e) (-e) (fun _ => ‖k‖) z :=
    .const (by simpa using (h.rng.scale scaleOk).1)
  refine ((a.mul (typed_pull h.tested.phase)).congr_cost (.of_forall (add_zero _))).congr ?_
  filter_upwards [h.mul_back,h.rng.pos] with _ b p
  apply Eventually.of_forall
  intro y
  simp only [sound,phScale,onScale,b,mul_div_cancel₀ _ p.ne']

lemma diff : Ev (DifferentiableAt ℝ (sound plates s k) z) :=
  (h.sound_typed _ (.const 1)).cd.mono fun c => c.differentiableAt (by simp)

lemma hinge : CPU.NSPHinge (0.6 * e) (sound plates s k) z :=
  CPU.NSPHinge.of_typed scaleOk h.sound_typed
    (h.rng.epos.mono (fun a => by darith [a]))
    (h.rng.epos.mono (fun a => by darith [a]))

lemma pd : Ev (∀ j, SmoothBranching.pd j (sound plates s k) z = tone plates medium s k z j) :=
  filter_all _ => tone_gradient ¡h.generates ¡h.diff

lemma near : NearTime studio.lo (z 0) := prism.engine.valid.near_stop h.slot

lemma arrives :
    ‖(arriving plates s k z).2‖ ≐[Budget.level YY] ‖k‖ := by
  let p : Hy Phase := (plates.S.y s (z 0) (sp z) k,k)
  have fq := prism.engine.medium.freq (e := p)
    (prism.engine.valid.near_start h.slot) (prism.engine.valid.short h.slot)
    (h.rng.pos.mono norm_pos_iff.mp)
  change _ ≐[Budget.level YY] ‖k‖ at fq
  vgrow [fq, h.generates.mono (fun g => show (ray medium s p (z 0)).2 =
    (arriving plates s k z).2 from congrArg Prod.snd g.arrival)]

lemma arrives_ne : Ev ((arriving plates s k z).2 ≠ 0) := by
  have p : Ev (0 < ‖(arriving plates s k z).2‖) := by ugrow [h.arrives,h.rng.pos]
  exact p.mono norm_pos_iff.mp

lemma tone_size : ‖tone plates medium s k z‖ ≐[Budget.level YY] ‖(arriving plates s k z).2‖ :=
  prism.engine.medium.norm_cov h.near h.arrives_ne

lemma chirp : Typed e 0 (fun z => cis (sound plates s k z)) z := by
  refine cis_hinge (h.hinge.mono scaleOk (h.rng.epos.mono (fun a => by darith [a]))) ?_
  ugrow [h.pd.mono slope_upper,h.tone_size,h.arrives,h.rng.scale scaleOk,level_le_sub]

lemma voice_typed (hv : ‖v‖ ≲[sub] hh ^ d) :
    Typed (0.01 * e) d (voice plates i s k v) z :=
  ((h.strength_typed i).bilinear mv (.const hv)).congr_cost (.of_forall (zero_add _))

lemma match_tone {q : Hy X}
    (g : ‖fderiv ℝ (fun y => sound plates s k y - q ⬝ᵥ y) z‖ ≲[sub] hh ^ (-(0.6 * e))) :
    ‖q - tone plates medium s k z‖ ≺[Budget.level YY] ‖(arriving plates s k z).2‖ := by
  have gap := scaleOk.strict_rpow (h.rng.std.map (0.4 * ·))
    (h.rng.epos.mono fun a => mul_pos (by norm_num) a)
  have e : Ev (‖q - tone plates medium s k z‖ ≤
      ‖fderiv ℝ (fun y => sound plates s k y - q ⬝ᵥ y) z‖) :=
    filter_all _ => slope_lower ¡h.pd ¡h.diff q
  ugrow [e,g,gap,h.rng.scale scaleOk,h.arrives,level_le_sub,scaleOk.pos]

lemma hue {q : Hy X} {t : Hy ℝ} {x : Hy Y} {a : Hy ℝ} (fq : Freq q a)
    (near : ‖z - tx (mid t) x‖ ≺[Budget.level YY] 1)
    (g : ‖fderiv ℝ (fun y => sound plates s k y - q ⬝ᵥ y) z‖ ≲[sub] hh ^ (-(0.6 * e))) :
    Hue t x q a := by
  have p := h.match_tone g
  refine ⟨⟨fq.std,?_⟩, z 0, arriving plates s k z,h.near,?_,?_,h.arrives_ne,p⟩
  · have e : Ev (‖sp q - (arriving plates s k z).2‖ ≤ ‖q - tone plates medium s k z‖) :=
      .of_forall (by intro; rw [← tone_sp _ medium, ← sp_sub]; exact norm_sp_le _)
    vgrow! [p,e,fq.same,h.tone_size,level_le_sub]
  · exact fun b => near (b.trans (.of_abs_le (.of_forall (by
      intro; rw [abs_norm]; exact norm_le_pi_norm (z - tx (mid t) x) 0))))
  · exact fun b => near (b.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (by
        intro
        have m := norm_sp_le (z - tx (mid t) x)
        rw [sp_sub,sp_tx] at m
        exact m))))

end Note

/-! ## Signature test on a patch -/

omit [Kit] [Scale] [Fact Scale.Ok] in
private lemma patch_supp {r : ℝ} {w z : X} {a : CFld}
    (h : ∀ y, a y ≠ 0 → ‖y-w‖ ≤ r ∧ ‖sp y‖ ≤ 1) (hz : z ∈ tsupport a) :
    ‖z-w‖ ≤ r ∧ ‖sp z‖ ≤ 1 :=
  (closure_minimal (t := {y | ‖y-w‖ ≤ r} ∩ {y | ‖sp y‖ ≤ 1})
    (fun _ hy => h _ hy)
    ((isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
      (isClosed_le continuous_sp.norm continuous_const))) hz

lemma pack_single {t : Hy ℝ} (tr : Trip s t) (rng : Studio.Range studio ‖k‖ e)
    (sd : Std YY d) (hv : ‖v‖ ≲[sub] hh ^ d) :
    Single t (pack plates i s k v) := by
  intro x q p fq _ sig
  let a : Hy CFld := patchOf t x (voice plates i s k v)
  let w : Hy X := tx (mid t) x
  let φ : Hy (X → ℝ) := fun z => sound plates s k z - q ⬝ᵥ z
  have near (z : Hy X) (hz : Ev (z ∈ tsupport a)) :
      Note s k e z ∧ (‖z - w‖ ≺[Budget.level YY] 1) := by
    have em : Ev (‖z-w‖ ≤ hh ^ tin ∧ ‖sp z‖ ≤ 1) := by
      filter_upwards [hz,cut,patch_out t x] with _ hz c o
      refine patch_supp (fun y hy => ⟨le_of_not_gt fun e => hy ?_, le_of_not_gt fun e => hy ?_⟩)
        hz
      · unfold a
        rw [patchOf,o y e,zero_smul]
      · unfold a
        rw [patchOf,voice,strength,c.outer _ ((show (0.35 : ℝ) < 1 by norm_num).trans e),
          zero_smul,Matrix.zero_mulVec,smul_zero]
    have ti : Ev (z 0 ∈ ahead t) :=
      filter_all _ => Ioo_subset_Icc_self ((¡(patch_inner t x)) z (¡em).1)
    exact ⟨⟨rng,tr.ahead_slot ti,em.mono (·.2)⟩,by ugrow [tin_small,em]⟩
  have thick (z : Hy X) (hz : Ev (a z ≠ 0)) : Ev (z ∈ tsupport a) :=
    hz.mono fun h => subset_closure h
  refine Exists.elim (exists_stationary (φ := φ) (a := a) (p := 0.6 * e)
    scaleOk sd w (fun z h => (near z (thick z h)).2.bound.mono level_le_powb)
    (fun z h => ?_) ?_)
    (fun z hg => (near z (thick z hg.1)).1.hue fq (near z (thick z hg.1)).2 hg.2)
  · have le : Ev (tin ≤ 0.6 * e) :=
      rng.lo.mono fun bnd => by unfold tin; darith [bnd,show 0 < b by unfold b; positivity]
    have n := (near z h).1
    exact ⟨n.hinge.sub (CPU.NSPHinge.clm (dotProductB q)),
      (((typed_patch t x z).mono_p le).smul
        ((n.voice_typed hv).mono_p (rng.epos.mono (fun b => by darith [b])))).congr_cost
          (.of_forall (zero_add _))⟩
  · refine sig.trans (.of_ev_eq (.of_forall ?_))
    intro
    unfold Micro.ft
    congr 2
    funext z
    simp only [patchOf]
    rw [pack_voice,smul_comm (patch t x z),smul_smul, ← Micro.cis_add,
      neg_add_eq_sub]
    rfl

lemma pack_typed (rng : Studio.Range studio ‖k‖ e) (slot : Ev (studio.Slot s (z 0)))
    (hv : ‖v‖ ≲[sub] hh ^ d) :
    Typed e d (pack plates i s k v) z := by
  by_cases m : Ev (‖sp z‖ ≤ 1)
  · have n : Note s k e z := ⟨rng,slot,m⟩
    have le : Ev (0.01 * e ≤ e) := rng.epos.mono fun a => by darith [a]
    refine ((n.chirp.bilinear cmul ((n.voice_typed (i := i) hv).mono_p le)).congr_cost
      (.of_forall (zero_add _))).congr ?_
    exact .of_forall (.of_forall (pack_voice _ _ _ _ _))
  · refine Typed.zero.congr ?_
    filter_upwards [cut,ev_not.mpr m] with _ c e
    exact germ_out (c.pack_confined _ _ _ _)
      ((show (0.35 : ℝ) < 1 by norm_num).trans (lt_of_not_ge e))

/-! ## Seam tests for the launched packets -/

variable {x : Hy Y}

lemma range_freq (rng : Studio.Range studio ‖k‖ e) : Freq k e :=
  Freq.of_norm scaleOk rng.std (rng.epos.mono le_of_lt) (rng.scale scaleOk)

private structure Roof (k : Hy Y) (p : Hy ℝ) : Prop where
  std : Std YY p
  le : Ev (floorRate ≤ p)
  above (e : Hy ℝ) : Freq k e → Ev (e ≤ studio.top) → Ev (e ≤ p)

private lemma Roof.pos {p : Hy ℝ} (hk : Roof k p) : Ev (0 ≤ p) :=
  hk.le.mono (floor_pos.le.trans)

private lemma Roof.neg {p : Hy ℝ} (hk : Roof k p) : Roof (-k) p :=
  ⟨hk.std,hk.le,fun e fq => hk.above _ (by simpa using fq.neg)⟩

private lemma tame_roof {B : Hy Reply}
    (h : ∀ ⦃k : Hy Y⦄ ⦃p : Hy ℝ⦄ ⦃v : Hy U⦄,
      Roof k p → Lim ‖v‖ → Low p (B k v)) : Tame B where
  moderate _ _ x hv :=
    (h ⟨prism.engine.valid.std_top,prism.engine.valid.one_le.mono (floor_lt.le.trans),
      fun _ _ le => le⟩ hv).moderate x
  low fq le hv :=
    h ⟨.const _, .of_forall le_rfl, fun _ fq' _ =>
      filter_all _ => Eq.trans_le (¡(fq'.unique scaleOk fq)) ¡le⟩ hv

namespace Port
variable (hs : Port s)
include hs

private lemma settled (fq : Freq k e) (le : Ev (floorRate < e ∧ e ≤ high))
    (hv : Lim ‖v‖) (bx : Ev (‖x‖ ≤ 0.26)) :
    Settle coeffs plates s x k v := by
  refine prism.settle hs.mem (bx.mono fun b => b.trans (by norm_num)) ?_ le hv
  refine ⟨⟨fq.std,?_⟩,?_,?_,?_⟩
  · simpa using fq.same
  · have ep : Ev (0 < e) := le.mono fun h => floor_pos.trans h.1
    ugrow [fq.same_norm scaleOk ep,scaleOk.pos]
  · exact le.mono fun h => le_trans (by unfold floorRate b; norm_num) h.1.le
  · exact filter_all _ => (¡le).2.trans (¡prism.bounds).2

lemma accurate : Accurate (disp plates s) := by
  intro k e v x fq le hv bx
  refine fun p => (hs.settled fq le hv bx).displacement (p.trans (.of_ev_eq ?_))
  filter_upwards [cut,bx] with _ c bx
  simp only [disp,sliceAt,plane,pack,sp_tx,c.inner x (bx.trans (by norm_num)),one_smul]

lemma blurred : Blurred (code coeffs plates s) := by
  intro k e v x fq le hv bx
  refine (hs.settled fq le hv bx).error.congr ?_
  filter_upwards [cut,bx] with _ c bx
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (bx.trans_lt (show (0.26:ℝ) < 0.28 by norm_num)))] with y by'
  have m := c.pack_eq (z := tx s y) (by simpa using by') true s k v
  simp only [ghost,code,sliceAt,afterimage,readout,m.pd_eq]

end Port

variable [EngineTheory] {t : Hy ℝ}

lemma solid (slot : Ev (studio.Slot s t)) {n : Hy ℕ} (sn : Std YY n) :
    Ev (Solid n plates s t) :=
  filter_all _ => ⟨¡cut,(¡(prism.engine.regular (p := 0) .one sn)) s t ¡slot⟩

omit [EngineTheory] in
lemma pack_dark (off : ¬ Ev (k ∈ plates.spectrum)) (i : Hy Bool) (s : Hy ℝ) (v : Hy U) :
    Ev (pack plates i s k v = 0) :=
  (ev_not.mpr off).mono fun a => pack_off _ _ _ a _

namespace Port
variable (hs : Port s)
include hs

lemma firm_stage : Ev (Solid 1 plates s s) := solid hs.trip.slot (.const _)

lemma accurate_jump : Accurate (jump plates s) := by
  intro k e v x fq le hv bx
  refine fun p => (hs.settled fq le hv bx).velocity (p.trans (.of_ev_eq ?_))
  filter_upwards [hs.firm_stage,bx] with _ d bx
  have b : ‖sp (tx s x)‖ < 0.28 := by rw [sp_tx]; exact bx.trans_lt (by norm_num)
  have eq : pack plates true s k v + star (pack plates true s (-k) (star v))
      =ᶠ[𝓝 (tx s x)] double plates s k v := by
    filter_upwards [d.cut.pack_eq b true s k v, d.cut.pack_eq b true s (-k) (star v)]
      with _ e₁ e₂
    simp only [double,Pi.add_apply,Pi.star_apply,e₁,e₂]
  have dif (k : Y) (v : U) : DifferentiableAt ℝ (pack plates true s k v) (tx s x) :=
    (d.pack_at _ _ _ rfl).differentiableAt (by simp)
  have cd : DifferentiableAt ℝ (star (pack plates true s (-k) (star v))) (tx s x) :=
    (starL' ℝ).differentiableAt.comp _ (dif ..)
  rw [← eq.pd_eq,pd_add (dif ..) cd,
    pd_star (dif ..)]
  rfl

private lemma safe {p : Hy ℝ} (hk : Roof k p) (hv : Lim ‖v‖) :
    Typed p 0 (pack plates i s k v) (tx s x) := by
  by_cases m : Ev (k ∈ plates.spectrum)
  · obtain ⟨e,r⟩ := prism.engine.spectrum_band m
    exact (pack_typed r hs.trip.slot (by simpa using hv.mono level_le_sub)).mono_p
      (hk.above _ (range_freq r) r.hi)
  · exact Typed.zero.congr ((pack_dark m i s v).mono fun h => h.eventuallyEq)

lemma tame_disp : Tame (disp plates s) :=
  tame_roof fun _ _ _ hk hv => ⟨0,.const _,fun _ => typed_slice (hs.safe hk hv)⟩

private lemma safe_dr {p : Hy ℝ} (hk : Roof k p) (hv : Lim ‖v‖) :
    Low p (dr plates s k v) :=
  ⟨_,hk.std.map _,fun _ => typed_slice ((hs.safe hk hv).pd 0)⟩

lemma tame_jump : Tame (jump plates s) :=
  tame_roof fun _ _ _ hk hv => (hs.safe_dr hk hv).add
    (hs.safe_dr hk.neg (by simpa using hv)).star

lemma tame_code : Tame (code coeffs plates s) := by
  refine tame_roof ?_
  intro k p v hk hv
  refine ⟨_,hk.std.map (fun p => 0 + (0 - p)),fun x => typed_slice
    (f := readout coeffs (pack plates true s k v)) ?_⟩
  change Typed p _ (fun z => scan (coeffs z) (j1 (pack plates true s k v) z)) (tx s x)
  exact ((prism.glass.typed hs.mem).mono_p (hk.le.mono (b0_lt_floor.le.trans))).bilinear scan
    (typed_j1 (hs.safe hk hv) hk.pos)

end Port

/-! ## Cost of emitting a wave -/

structure Toll (r : Hy ℝ) : Prop where
  std : Std YY r
  tote : Tote (field plates) r

lemma exists_toll (slot : Ev (studio.Slot s t)) : ∃ r : Hy ℝ, Toll r := by
  have c := (solid slot (.const 1)).mono (fun g => g.compact)
  have m (k : Hy Y) (hk : Ev (k ∈ field plates)) : ‖k - 0‖ ≲[powb] 1 := by
    simp only [sub_zero]
    rcases ev_or.mp hk with a|a
    · exact Budget.Bound.trans (.of_ev_eq (a.mono fun e => by rw [e,norm_zero])) .zero
    · obtain ⟨_,h⟩ := prism.engine.spectrum_band a
      exact (h.moderate scaleOk).1
  obtain ⟨_,cp,i,b⟩ := compact_cover_moderate _ m
  have e : volume.real (field plates) ≲[powb] 1 :=
    Budget.Bound.trans (.of_le (.of_forall measureReal_nonneg)
      (filter_all _ => measureReal_mono ¡i (¡cp).measure_lt_top.ne)) b
  obtain ⟨r,sr,w⟩ := scaleOk.moderate_iff.mp (e.add Budget.Bound.rfl)
  exact ⟨r,sr,c,.of_forall ⟨_,mem_insert ..⟩,w⟩

/-- Explicit uniform cost for input. -/
structure Emit (f : Hy VecFld) (d : Hy ℝ) : Prop where
  std : Std YY d
  typed (x : Hy Y) : Typed high d f x

namespace Emit
variable {f : Hy VecFld} (h : Emit f d)
include h

omit [EngineTheory] in
lemma low : Low high f := ⟨_,h.std,h.typed⟩

omit [EngineTheory] in
private lemma bounded (k : Hy Y) : ‖seed plates f k‖ ≲[sub] hh ^ d := by
  obtain ⟨x,e⟩ := (tucked_lip f).pop_ft (u := sub) k
  simp only [seed,norm_smul]
  ugrow [e,(typed_lip (h.typed x)).val]

private lemma manner (slot : Ev (studio.Slot s (z 0))) :
    Typed high d (mote plates i s f k) z := by
  by_cases m : Ev (k ∈ plates.spectrum)
  swap
  · exact Typed.zero.congr ((pack_dark m _ _ _).mono fun e => e.eventuallyEq)
  obtain ⟨e,r⟩ := prism.engine.spectrum_band m
  by_cases le : Ev (e ≤ high)
  · exact (pack_typed r slot (h.bounded k)).mono_p le
  have a : ‖seed plates f k‖ ≺[powb] 1 := by
    have v : ‖ft (lip plates f) k‖ ≺[powb] 1 :=
      fun b => le (h.low.lipped.ft_ceiling (tucked_lip _) high_std high_pos (range_freq r) b)
    simp only [seed,norm_smul]
    ugrow [v]
  intro n sn
  refine ⟨((pack_typed r slot (h.bounded k)).jet sn).cd,fun j hj => ?_⟩
  have sj := sn.of_le hj
  have sd := ((h.std.map₂ (sj.map₂ high_std (fun j p => (j:ℝ)*p)) (· - ·)).map₂
    (sj.map₂ r.std (fun j p => (j:ℝ)*p)) (· + ·))
  simpa only [add_sub_cancel_right,mote] using
    ((pack_typed (i := i) r slot (scaleOk.negl_iff.mp a _ sd)).jet sn).2 j hj

variable {r : Hy ℝ}

private lemma wound (slot : Ev (studio.Slot s (z 0))) (n : Hy ℕ) (sn : Std YY n) :
    Ev (Wound n (field plates) (mote plates i s f) z) :=
  filter_all _ => (¡(solid slot sn)).wound (¡h.low.continuous) i rfl

lemma cost (w : Toll r) (slot : Ev (studio.Slot s (z 0))) :
    Typed high (d+r) (flit plates i s f) z := by
  simp only [flit_mix]
  exact w.tote.typed (h.wound slot) (fun _ _ => h.manner slot)

lemma single (tr : Trip s t) :
    Single t (flit plates i s f) := by
  simp only [flit_mix]
  obtain ⟨_,w⟩ := exists_toll tr.slot
  refine w.tote.single w.std
    (fun _ hz => h.wound (tr.ahead_slot hz) _ (.const _)) ?_
  intro k _
  by_cases m : Ev (k ∈ plates.spectrum)
  · obtain ⟨_,r⟩ := prism.engine.spectrum_band m
    exact pack_single tr r h.std (h.bounded k)
  · intro x q _ _ _ sig
    have off : Ev (‖ft (patchOf t x (mote plates i s f k)) q‖ = 0) := by
      have d : Ev (mote plates i s f k = 0) := pack_dark m _ _ _
      filter_upwards [d] with _ o
      simp [Micro.ft,patchOf,o]
    exfalso; ugrow [off,sig]

omit h [EngineTheory] [Scale] [Fact Scale.Ok] [Kit] in
private lemma res_smul {u : CFld} {z : X} (cu : ContDiffAt ℝ 2 u z) (r : ℝ) (c : Coeff) :
    slate c (r • u) z = r • slate c u z := by
  have m := Tree.residual_smul (c := c) (r : ℂ) cu
  simpa only [Complex.coe_smul] using! m

private lemma quiet (slot : Ev (studio.Slot s (z 0))) (bx : Ev (‖sp z‖ ≤ 0.27)) :
    ‖slate coeffs (mote plates i s f k) z‖ ≺[powb] 1 := by
  by_cases m : Ev (k ∈ plates.spectrum)
  swap
  · have off : Ev (mote plates i s f k = 0) := pack_dark m _ _ _
    have a : Ev (‖slate coeffs (mote plates i s f k) z‖ = 0) :=
      off.mono fun e => by rw [e]; exact norm_eq_zero.mpr Tree.residual_zero
    ugrow [a]
  obtain ⟨_,r⟩ := prism.engine.spectrum_band m
  let v : Hy U := dose plates f k
  have a := prism.wave (v := v) i slot bx r (dose_lim f k)
  simp only [tx_sp] at a
  have b : Ev (slate coeffs (mote plates i s f k) z =
      ‖ft (lip plates f) k‖ • slate coeffs (raylet plates i s k v) z) := by
    filter_upwards [solid slot (.const 2),bx] with _ d bx
    have cd : ContDiffAt ℝ 2 (pack plates i s k v) z :=
      by simpa using d.pack_at i k v (z := z) rfl
    have e : seed plates f k = ‖ft (lip plates f) k‖ • v := by
      by_cases q : ft (lip plates f) k = 0
      · simp [seed,q]
      · unfold v dose
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr q),one_smul]
    rw [mote,e,pack_smul,res_smul cd,slate_congr _
      (d.cut.pack_eq (bx.trans_lt (by norm_num)) i s k v)]
  vgrow [a,b,h.low.lipped.moderate_ft (tucked_lip _) k]

lemma inside (slot : Ev (studio.Slot s (z 0))) (bx : Ev (‖sp z‖ ≤ 0.27)) :
    ‖slate coeffs (flit plates i s f) z‖ ≺[powb] 1 := by
  simp only [flit_mix]
  obtain ⟨_,w⟩ := exists_toll slot
  exact w.tote.residual w.std (h.wound slot _ (.const _)) (fun _ _ => h.quiet slot bx)

end Emit

variable {f : Hy VecFld}

omit [EngineTheory] in
lemma Low.emit (hf : Low high f) : ∃ d : Hy ℝ, Emit f d :=
  let ⟨_,sd,h⟩ := hf; ⟨_,sd,h⟩

lemma exposed_flit (hf : Low high f) (slot : Ev (studio.Slot s t)) :
    Exposed t (flit plates i s f) := by
  obtain ⟨_,h⟩ := hf.emit
  obtain ⟨_,w⟩ := exists_toll slot
  exact ⟨cut.mono (fun c => c.flit_confined _ _ _), _,h.std.map₂ w.std _, fun _ => h.cost w slot⟩

lemma flit_send (slot : Ev (studio.Slot s t)) (hf : Low high f) :
    Ev (sliceAt (flit plates i s f) t = (plates.kernel 1 i s t).send f) :=
  filter_all _ => (¡(solid slot (.const 1))).flit_send ¡hf.continuous i

end

/-! ## Negligible tails of short waves

A launch from the core has negligible amplitude out beyond a strictly
larger cube; on the emitting slice, even appreciably beyond the core.
To apply this to the wave residual right through the emitting slice,
we first give a device (using squared time) to discard derivatives at
a one-sided edge without appealing to a priori estimates before the edge.
-/

namespace Lip
open scoped RealArith

def aheadOf (z w : Hy X) : Prop := (‖w-z‖ ≺[Budget.level YY] 1) ∧ Ev (z 0 ≤ w 0)

private def jumpBy (i : Fin 4) (y : X) : X :=
  (y 0 * y 0) • Pi.single i 1

private lemma jump_pd (i : Fin 4) {u : CFld} {z : X} (c : ContDiffAt ℝ 2 u z) :
    pd 0 (pd 0 (fun y => u (z + jumpBy i y))) 0 = (2:ℝ) • pd i u z := by
  let f := fun y => z + jumpBy i y
  have d (y : X) : DifferentiableAt ℝ f y := by unfold f jumpBy; fun_prop
  have ez : f 0 = z := by simp [f,jumpBy]
  have a (y : X) : pd 0 f y = (y 0 + y 0) • Pi.single i 1 := by
    let g := fun y : X => y 0
    have dg : DifferentiableAt ℝ g y := by unfold g; fun_prop
    have p : pd (0 : Fin 4) g y = 1 := (pd_proj _).trans (ite_eq_left rfl)
    rw [pd_const_add]
    change pd 0 ((g * g) • fun _ : X => (Pi.single i 1 : X)) _ = _
    rw [pd_smul (dg.mul dg) (differentiableAt_const _),pd_mul dg dg,pd_const,p,smul_zero,
      add_zero,one_mul,mul_one]
  have eq : pd 0 (u ∘ f) =ᶠ[𝓝 0] ((fun y : X => y 0 + y 0) • (pd i u ∘ f)) := by
    have c0 : ContDiffAt ℝ 2 u (f 0) := by rwa [ez]
    filter_upwards [(d 0).continuousAt.eventually (c0.eventually (by decide))] with y c
    rw [pd_comp (c.differentiableAt (by decide)) (d y), a, map_smul]
    rfl
  have b : DifferentiableAt ℝ (pd i u ∘ f) 0 := by
    refine DifferentiableAt.comp _ ?_ (d 0)
    rw [ez]
    exact (c.fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide) |>.clm_apply (differentiableAt_const _)
  have g : DifferentiableAt ℝ (fun y : X => y 0) 0 := by fun_prop
  refine eq.pd_eq.trans ((pd_smul (g.add g) b).trans ?_)
  rw [pd_add g g,pd_proj]
  simp [ez,one_add_one_eq_two]

variable {z y w : Hy X}

lemma here : aheadOf z z := ⟨by simp only [sub_self,norm_zero]; ugrow [],.of_forall le_rfl⟩

lemma aheadOf.trans (a : aheadOf z y) (b : aheadOf y w) : aheadOf z w :=
  have e : Ev (w - z = w - y + (y - z)) := .of_forall (sub_add_sub_cancel ..).symm
  ⟨by vgrow [e,b.1,a.1],filter_all _ => (¡a.2).trans ¡b.2⟩

variable [Scale] [Fact Scale.Ok] [Kit] {u : Hy CFld}

private lemma jump_typed (z : Hy X) (i : Hy (Fin 4)) (hy : Mic high 0 y) :
    aheadOf z (z + jumpBy i y) ∧ Typed high high (jumpBy i) y := by
  simp only [Mic,sub_zero] at hy
  have norm : Ev (‖(Pi.single i 1 : X)‖ = 1) := .of_forall (by intro; rw [Pi.norm_single,norm_one])
  constructor
  · constructor
    · simp only [add_sub_cancel_left,jumpBy]
      have e : Ev (‖y 0‖ ≤ ‖y‖) := .of_forall (norm_le_pi_norm ..)
      vgrow [hy,norm,e]
    · apply Ev.of_forall
      intro
      simp only [jumpBy,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      exact le_add_of_nonneg_right (mul_nonneg (mul_self_nonneg _) (by split <;> norm_num))
  have a : Typed high high (fun w => w) y := by
    have c : Typed high high (fun _ => y) y := .const hy.2
    simpa only [sub_add_cancel] using Typed.id_sub.add c
  have p := a.map (ContinuousLinearMap.proj 0)
  have v : Typed high 0 (fun _ => (Pi.single i 1 : X)) y :=
    .const (by simp only [Real.rpow_zero]; ugrow [norm])
  exact ((p.mul p).smul v).mono_cost (high_pos.mono fun h => by rarith [h])

def Gone (u : Hy CFld) (z : Hy X) :=
  ∃ d : Hy ℝ, Std YY d ∧ ∀ w : Hy X, aheadOf z w →
    Typed high d u w ∧ (‖u w‖ ≺[powb] 1)

namespace Gone
variable (h : Gone u z)
include h

lemma val : ‖u z‖ ≺[powb] 1 :=
  let ⟨_,_,c⟩ := h; (c z here).2

lemma derivative (i : Hy (Fin 4)) : Gone (pd i u) z := by
  obtain ⟨d,sd,c⟩ := h
  refine ⟨_,sd.map₂ high_std _,fun w hw => ⟨(c w hw).1.pd i,?_⟩⟩
  let f : Hy CFld := fun y => u (w + jumpBy i y)
  have eq : Ev (pd 0 (pd 0 f) 0 = (2:ℝ) • pd i u w) :=
    ((c w hw).1.jet (.const 2)).cd.mono fun g => jump_pd i (by simpa using g)
  refine scaleOk.negl_iff.mpr fun a sa => ?_
  have b : Jet 2 0 a f 0 := by
    refine jet_negl (.const _) high_std sd ?_
      (fun y hy => (c _ (hw.trans (jump_typed w i hy).1)).2) sa
    intro y hy
    obtain ⟨a,b⟩ := jump_typed w i hy
    exact ((c _ (hw.trans a)).1.shift.comp b).jet (.const _)
  have v := ((b.pd 0 (.const 1)).pd 0 (.const 0)).val
  simp only [sub_zero] at v
  vgrow [v,eq]

omit h [Kit] [Fact Scale.Ok] in
private lemma negl_pi {E : Type} [NormedAddCommGroup E] {f : Hy (Fin 4 → E)}
    (g : ∀ i : Hy (Fin 4), ‖f i‖ ≺[powb] 1) : ‖f‖ ≺[powb] 1 := by
  have m : Ev (∃ i, ‖f‖ ≤ ‖f i‖) := by
    apply Ev.of_forall
    intro
    obtain ⟨i,_,b⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f i‖) Finset.univ_nonempty
    exact ⟨i,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => b j (Finset.mem_univ j)⟩
  obtain ⟨i,b⟩ := ev_exists.mp m
  ugrow [b,g i]

lemma residual (m : Ev (z 0 ∈ Icc studio.lo studio.hi)) :
    ‖slate coeffs u z‖ ≺[powb] 1 := by
  have j : ‖j2 u z‖ ≺[powb] 1 := by
    have g : ‖grad u z‖ ≺[powb] 1 := negl_pi fun i => (h.derivative i).val
    have k : ‖hess u z‖ ≺[powb] 1 :=
      negl_pi fun i => negl_pi fun j => ((h.derivative j).derivative i).val
    unfold j2 j1
    vgrow [h.val,g,k]
  have b := (prism.glass.typed m).val.mono sub_le_powb
  simp only [Real.rpow_zero] at b
  change ‖Tree.action _ (coeffs z) (j2 u z)‖ ≺[powb] 1
  vgrow [b,j]

end Gone
end Lip

/-! ### Tail via elementary point trace -/

private def span (s t : ℝ) : Grid :=
  ⟨fun | 0 => s | _+1 => t,0,1⟩

def Shadow (s t : Hy ℝ) (x : Hy Y) : Prop :=
  Past 0.2 x ∨ (Wide x ∧ t - s ≺[Budget.level YY] 1)

variable {s t : Hy ℝ} {x y : Hy Y} {z w : Hy X}

lemma Shadow.move (h : Shadow s (z 0) (sp z)) (e : Lip.aheadOf z w) :
    Shadow s (w 0) (sp w) := by
  have m : ‖sp w - sp z‖ ≺[Budget.level YY] 1 :=
    fun b => e.1 (b.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (by intro; rw [← sp_sub]; exact norm_sp_le ..))))
  rcases h with h|⟨h,a⟩
  · exact .inl (h.move m)
  refine .inr ⟨h.move m,?_⟩
  have d : Ev (w 0 - s = (w-z) 0 + (z 0 - s)) := .of_forall (sub_add_sub_cancel ..).symm
  vgrow [e.1,a,d]

variable [Scale] [Fact Scale.Ok] [Kit] {i : Hy Bool} {f : Hy VecFld}

private lemma good_span (slot : Ev (studio.Slot s t)) :
    Grid.Good (span s t) studio := by
  refine Grid.good_short ?_ (Budget.Bound.const ((1-0:ℕ):ℝ))
  filter_upwards [slot] with _ slot
  refine ⟨Nat.zero_lt_one,fun n hn => ?_⟩
  obtain rfl : n = 0 := Nat.lt_one_iff.mp ((Grid.mem_steps _).mp hn).2
  exact slot

variable [EngineTheory]

private lemma Shadow.backward (h : Shadow s t x) (slot : Ev (studio.Slot s t))
    (p : 1 ≲[powb] ‖plates.chain 1 i (span s t) x y‖) : Wide y := by
  obtain ⟨w,d⟩ := prism.engine.trace_point (good_span slot) AllowsAt.one p
  let q : Hy Phase := w.first (span s t)
  obtain ⟨_,r⟩ := prism.engine.walk_band (d.mono fun g => g.walk) (i := 0)
    (.of_forall ((Grid.mem_steps _).mpr ⟨le_rfl,Nat.zero_lt_one⟩))
  have p : Ev (q.2 ≠ 0) := r.pos.mono norm_pos_iff.mp
  have e : Ev ((ray medium s q t).1 = x) := d.mono fun g => g.last
  have tiny : ‖y-q.1‖ ≺[Budget.level YY] 1 := by
    have a : Ev (‖y-q.1‖ ≤ ‖q.2‖ ^ (-0.45 : ℝ)) :=
      d.mono fun g => (norm_sub_rev ..).trans_le g.first
    have b : 1 ≺[Budget.level YY] ‖q.2‖ :=
      fun e => r.huge scaleOk (e.mono level_le_sub)
    ugrow [a,b]
  refine Past.move ?_ tiny
  rcases h with h|⟨h,n⟩
  · refine Past.of_le (show (0.15:ℝ) < 0.16 by norm_num) ?_
    filter_upwards [slot,h.1,p,e,prism.small] with _ sl b p e sm
    have a := sm s t sl q p
    rw [e] at a
    darith [norm_sub_norm_le x q.1,b,a]
  · refine h.move ?_
    have a := prism.engine.medium.disp (prism.engine.valid.near_start slot) n.bound p
    refine fun b => n (b.trans (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) a))
    filter_upwards [e] with _ e
    rw [phaseErr,e,norm_sub_rev]
    exact le_add_of_nonneg_right (by positivity)

lemma Firm.shadow (hf : Firm f) (slot : Ev (studio.Slot s t)) (h : Shadow s t x) :
    ‖flit plates i s f (tx t x)‖ ≺[powb] 1 := by
  let k : Hy SpK := plates.chain 1 i (span s t)
  let g : Hy VecFld := fun y => mv (k x y) (f y)
  have a : Ev (flit plates i s f (tx t x) = ∫ y, g y) := by
    filter_upwards [flit_send (i := i) slot hf.low,hf.low.continuous,solid slot (.const 0)]
      with _ e cf d
    have eq : k = plates.kernel 1 i s t := plates.chain_one _ _ _ rfl
    unfold g
    rw [eq]
    exact (congrFun e x).trans ((d.reg.nice i).send_eq cf x)
  have b : Tucked g := by
    refine ⟨0,?_⟩
    filter_upwards [hf.supp] with _ hf y hy
    rw [sub_zero] at hy
    unfold g
    rw [hf y ((show (0.35:ℝ) < 1 by norm_num).trans hy),map_zero]
  obtain ⟨y,p⟩ := b.pop (u := powb)
  intro m
  have v : 1 ≲[powb] ‖g y‖ := m.trans
    (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (a.mono fun e => by rw [e]; exact norm_integral_le_integral_norm _)) p)
  unfold g at v
  have sy : Wide y :=
    h.backward (i := i) slot (by change 1 ≲[powb] ‖k x y‖; vgrow [v,hf.low.moderate y])
  have u : ‖k x y‖ ≲[powb] 1 := prism.engine.crude (good_span slot) AllowsAt.one i x y
  apply hf.fade sy
  vgrow [u,v]

lemma Firm.tail (hf : Firm f) (tr : Trip s t) (hz : Ev (z 0 ∈ ahead t))
    (h : Shadow s (z 0) (sp z)) :
    Lip.Gone (flit plates i s f) z := by
  obtain ⟨_,w⟩ := exists_toll tr.slot
  obtain ⟨_,c⟩ := hf.low.emit
  refine ⟨_,c.std.map₂ w.std (·+·), fun y e => ?_⟩
  have slot : Ev (studio.Slot s (y 0)) := by
    have n : Ev ((y-z) 0 ≤ studio.step / 4) := by
      vgrow [e.1,prism.step_pos,(prism.step_std.map (·⁻¹)).level_bound]
    exact filter_all _ => (¡(tr.margin hz)) _ ¡e.2 (sub_le_iff_le_add'.mp ¡n)
  exact ⟨c.cost w slot,by simpa using hf.shadow (i := i) slot (h.move e)⟩

lemma Firm.clear_flit (hf : Firm f) (hs : Port s) :
    Clear s (flit plates i s f) := by
  have h (x : Hy Y) (hx : Wide x) : Lip.Gone (flit plates i s f) (tx s x) :=
    hf.tail hs.trip (ahead_left s) (.inr ⟨by simpa using hx,by simp only [tx_zero,sub_self]; ugrow []⟩)
  exact (exposed_flit hf.low hs.trip.slot).clear (fun x hx => (h x hx).val)
    (fun x hx => ((h x hx).derivative 0).val)

lemma Firm.flare {d r : Hy ℝ} (hf : Firm f) (tr : Trip s t)
    (e : Emit f d) (w : Toll r) :
    Flare t (d+r) (flit plates i s f) where
  supp := cut.mono fun c => c.flit_confined _ _ _
  cost _ hz := e.cost w (tr.ahead_slot hz)
  single := e.single tr
  residual z hz := by
    by_cases bx : Ev (‖sp z‖ ≤ 0.27)
    · exact e.inside (tr.ahead_slot hz) bx
    have sh : Past 0.2 (sp z) := Past.of_le (by norm_num)
      ((ev_not.mpr bx).mono le_of_not_ge)
    exact (hf.tail tr hz (.inl sh)).residual
      (filter_all _ => Ioo_subset_Icc_self ((¡tr.stop.ahead_inner) ¡hz))

lemma Firm.gleam (hf : Firm f) (tr : Trip s t) :
    Gleam t (flit plates i s f) :=
  let ⟨_,e⟩ := hf.low.emit
  let ⟨_,w⟩ := exists_toll tr.slot
  (hf.flare tr e w).gleam (e.std.map₂ w.std _) tr.stop

end

/-!
# Signed displacement recurrence

Here we finish the proof of the hinge interface. We say data is dim
at a time if both its displacement and velocity have low frequency
then. A signed gleam is a controlled solution germ, approximately
homogeneous, with definite high-frequency signature. A pair
of such represents a field at a time when it accounts for all but
dim data. We record the main uniqueness steps:

* Two pairs representing the same thing agree in data, modulo dim,
  **componentwise** (`Panel.same`; frequency separation after briefly
  advancing the fields).
* Given some confinement in position, for one gleam with low displacement
  even its velocity must be low (`Clear.unique`; compare with an impulse,
  use the preceding result, and use that a signed impulse detects its input
  up to low frequencies).
* Thus a gleam can be restarted from its displacement, modulo dim, using
  the short-wave symbol.
* Comparing at two times now gives a recurrence with a signed Duhamel term.

Full-time telescope/integral estimates are deliberately left out of this
step; in particular constants and losses here need not be iterated.
-/

open WJ

section
variable [Scale] [Fact Scale.Ok] [Kit]
variable {t s : Hy ℝ} {u v w : Hy CFld} {f : Hy VecFld}

/-! ## Signed data comparison -/

structure Panel (t : Hy ℝ) (u v w : Hy CFld) : Prop where
  first : Gleam t v
  last : Gleam t w
  error : Dim t (u - (v + star w))

lemma Panel.same [Gate.StressAPI] {v' w' : Hy CFld}
    (a : Panel t u v w) (b : Panel t u v' w') (ht : Port t) :
    Dim t (v-v') ∧ Dim t (w-w') := by
  have d : Dim t ((v-v') + star (w-w')) :=
    (b.error.sub a.error).congr (.of_forall (by intro; rw [star_sub]; abel))
  have fst := (a.first.sub b.first).one_side (a.last.sub b.last) ht d
  exact ⟨fst,(d.sub fst).star.congr (.of_forall (by intro; rw [add_sub_cancel_left,star_star]))⟩

local notation "launch" => flit plates false
local notation "kick" => flit plates true

def thrust : Hy (ℝ → VecFld → CFld) :=
  fun t f => kick t f + star (kick t (star f))

lemma thrust_null :
    Ev (∀ t ∈ Icc studio.lo studio.hi, ∀ f, sliceAt (thrust t f) t = 0) :=
  filter_all _ => fun t h f => funext (fun x => (¡cut).flit_null ((¡prism.zero) t h) f x)

lemma Port.coeff_cont (ht : Port t) : Ev (Continuous (fun x => coeffs (tx t x))) :=
  (show Low b0 (fun x => coeffs (tx t x)) from
    ⟨_,.const 0,fun _ => typed_slice (prism.glass.typed ht.mem)⟩).continuous

variable [EngineTheory]

namespace Firm

variable (hf : Firm f)
include hf

lemma seam (ht : Port t) : Low floorRate (sliceAt (launch t f) t - f) :=
  ht.tame_disp.correct ht.accurate
    (filter_all _ => (¡ht.firm_stage).disp_weft ¡hf.low.continuous) hf (hf.clear_flit ht).slice

lemma detected (ht : Port t) (d : Dim t (kick t f)) : Low floorRate f :=
  ht.tame_code.recover ht.blurred
    (filter_all _ => (¡ht.firm_stage).code_weft ¡hf.low.continuous coeffs ¡ht.coeff_cont)
    hf (d.low_readout ht)

lemma thrust_lit (ht : Port t) : Lit t (thrust t f) :=
  (hf.clear_flit ht).lit.add (hf.star.clear_flit ht).lit.star

lemma jump_low (ht : Port t) : Low floorRate (velocity (thrust t f) t - f) := by
  have l := hf.clear_flit (i := true) ht
  have r := hf.star.clear_flit (i := true) ht
  have low : Low floorRate (strike plates t f - f) :=
    ht.tame_jump.correct ht.accurate_jump
      (filter_all _ => (¡ht.firm_stage).jump_weft ¡hf.low.continuous)
      hf (l.vel.add r.vel.star)
  refine low.congr ?_
  filter_upwards [l.lit.vel_add r.lit.star,r.lit.vel_star] with _ e e'
  rw [thrust,e,e']
  rfl

end Firm

lemma fill (ht : Port t) (hu : Lit t u)
    (l : Low floorRate (sliceAt u t)) (hf : Firm (velocity u t)) :
    Dim t (thrust t (velocity u t) - u) := by
  have g := hf.thrust_lit ht
  refine ⟨g.sub hu, l.neg.congr ?_, (hf.jump_low ht).congr ((g.vel_sub hu).mono Eq.symm)⟩
  filter_upwards [thrust_null,ht.mem] with _ e m
  rw [slice_sub,e t m,zero_sub]

lemma Clear.unique [Gate.StressAPI] (a : Clear t u) (ht : Port t)
    (g : Gleam t u) (l : Low floorRate (sliceAt u t)) : Dim t u := by
  have h := fill ht a.lit l a.vel
  have p := a.vel.gleam (i := true) ht.trip
  have n := a.vel.star.gleam (i := true) ht.trip
  have d := n.one_side (p.sub g) ht (h.star.congr (.of_forall (by
    intro
    rw [thrust,star_sub,star_add,star_star,star_sub]
    abel)))
  exact ⟨a.lit,l,(a.vel.star.detected ht d).star.congr (.of_forall (star_star _))⟩

lemma Clear.restart [Gate.StressAPI] (a : Clear t u) (ht : Port t) (g : Gleam t u) :
    Dim t (launch t (sliceAt u t) - u) :=
  ((a.slice.clear_flit ht).sub a).unique ht ((a.slice.gleam ht.trip).sub g)
    (a.slice.seam ht)

/-- Signed displacement seeds at a time. -/
structure Letters (t : Hy ℝ) (u : Hy CFld) (f g : Hy VecFld) : Prop where
  first : Firm f
  last : Firm g
  dim : Dim t (u - (launch t f + star (launch t g)))

lemma Panel.letters [Gate.StressAPI] (a : Panel t u v w)
    (b : Clear t v) (c : Clear t w) (ht : Port t) :
    Letters t u (sliceAt v t) (sliceAt w t) :=
  ⟨b.slice,c.slice,
    (a.error.sub ((b.restart ht a.first).add (c.restart ht a.last).star)).congr
      (.of_forall (by intro; rw [star_sub]; abel))⟩

variable {g : Hy VecFld}

lemma Letters.low (a : Letters t u f g) (ht : Port t) :
    Low floorRate (sliceAt u t - f - star g) :=
  ((a.dim.low.add (a.first.seam ht)).add (a.last.seam ht).star).congr
    (.of_forall (by intro; rw [slice_sub,slice_add,slice_star,star_sub]; abel))

lemma Letters.panel (a : Letters t u f g) (ht : Port t) :
    Panel t u (launch t f) (launch t g) :=
  ⟨a.first.gleam ht.trip,a.last.gleam ht.trip,a.dim⟩

lemma Letters.echo (a : Letters s u f g) (tr : Trip s t) :
    Echo coeffs t (launch s f + star (launch s g)) :=
  ((a.first.gleam tr).echo _ (ahead_left _)).add
    ((a.last.gleam tr).echo _ (ahead_left _)).star

/-! ## Explicit displacement seeds -/

def start : Hy (CFld → ℝ → CFld) := fun u t => launch t (sliceAt u t)

def gap : Hy (CFld → ℝ → VecFld) := fun u t => velocity (u - start u t) t

def upper : Hy (CFld → ℝ → VecFld) :=
  fun u t => sliceAt (start u t + kick t (gap u t)) t

def lower : Hy (CFld → ℝ → VecFld) :=
  fun u t => sliceAt (kick t (star (gap u t))) t

omit [EngineTheory] in
lemma blank (h : Ev (sliceAt u t = 0 ∧ velocity u t = 0)) :
    Ev (upper u t = 0 ∧ lower u t = 0) := by
  filter_upwards [h] with _ h
  simp only [upper,lower,gap,start,h.1,h.2,flit_zero,sub_zero,star_zero,add_zero]
  exact ⟨rfl,rfl⟩

lemma Clear.letters [Gate.StressAPI] (a : Clear t u) (ht : Port t) :
    Letters t u (upper u t) (lower u t) := by
  have b : Clear t (start u t) := a.slice.clear_flit ht
  have l : Low floorRate (sliceAt (u - start u t) t) :=
    (a.slice.seam ht).neg.congr (.of_forall (neg_sub ..))
  have d : Firm (gap u t) := (a.sub b).vel
  have p : Panel t u (start u t + kick t (gap u t)) (kick t (star (gap u t))) :=
    ⟨(a.slice.gleam ht.trip).add (d.gleam ht.trip), d.star.gleam ht.trip,
      (fill ht (a.lit.sub b.lit) l d).neg.congr
        (.of_forall (by intro; unfold thrust gap; abel))⟩
  exact p.letters (b.add (d.clear_flit ht)) (d.star.clear_flit ht) ht

/-! ## Signed source -/

def drip : Hy (CFld → ℝ → CFld) :=
  fun f r => kick r (sliceAt f r)

def rain : Hy (ℝ → ℝ → CFld → CFld) :=
  fun s t v => spool s t (drip v)

structure Pour (s t : Hy ℝ) (v : Hy CFld) : Prop where
  trip : Trip s t
  lit (r : Hy ℝ) : Ev (r ∈ Icc s t) → Lit r v
  firm (r : Hy ℝ) : Ev (r ∈ Icc s t) → Firm (sliceAt v r)

namespace Pour
variable (p : Pour s t v)
include p

omit [EngineTheory] in
lemma mirror : Pour s t (star v) :=
  ⟨p.trip,fun r h => (p.lit r h).star,fun r h => (p.firm r h).star⟩

omit [EngineTheory] in
lemma cd (r : Hy ℝ) (hr : Ev (r ∈ Icc s t)) {n : Hy ℕ} (sn : Std YY n) :
    Ev (∀ y, ContDiffAt ℝ n (fun q : ℝ × Y => v (tx q.1 q.2)) (r,y)) :=
  ((p.lit r hr).cd sn).mono fun c y => (c y).comp (f := ⇑(txCLE 3)) (r,y) (txCLE 3).contDiff.contDiffAt

lemma wound (z : Hy X) (mz : Ev (z 0 ∈ ahead t)) (n : Hy ℕ) (sn : Std YY n) :
    Ev (Wound n (Icc s t) (drip v) z) := by
  have c : Ev (∀ r ∈ Icc s t,
      ContDiffAt ℝ n (fun y : X × ℝ => drip v y.2 y.1) (z,r)) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    exact filter_all _ => (¡(solid ((p.trip.right hr).ahead_slot mz) sn)).joint
      (f := sliceAt v) (¡(p.cd r hr sn)) true rfl
  exact c.mono fun c => ⟨isCompact_Icc,c⟩

lemma stream : Stream s t (drip v) := by
  obtain ⟨_,w⟩ := exists_toll p.trip.slot
  obtain ⟨_,sd,d⟩ := Low.uniform _ _ high_pos (fun r hr => (p.firm r hr).low)
  exact p.trip.stream (sd.map₂ w.std _)
    (cut.mono fun c r => c.flit_confined _ _ _) p.wound
    (fun k m => (p.firm k m).flare (p.trip.right m) ⟨sd,d k m⟩ w)

lemma torrent : Torrent s t (drip v) (drip (star v)) (sliceAt v t) where
  trip := p.trip
  front := p.stream
  back := p.mirror.stream
  zero x := by
    filter_upwards [thrust_null,p.trip.stop.inner] with _ e m
    filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually
      (Icc_mem_nhds m.1 m.2)] with y hy
    have eq := congrFun (e (y 0) hy (sliceAt v (y 0))) (sp y)
    rw [sliceAt,tx_sp] at eq
    exact eq
  jump := (p.firm t (p.trip.le.mono right_mem_Icc.mpr)).jump_low p.trip.stop

lemma pump_eq : Ev (sliceAt (rain s t v) t = pump plates s t v) := by
  have e : Ev (∀ r ∈ Icc s t, sliceAt (drip v r) t =
      (plates.kernel 1 true r t).send (sliceAt v r)) :=
    ev_forall.mpr fun r => ev_imp.mpr fun hr =>
      flit_send (p.trip.right hr).slot (p.firm r hr).low
  filter_upwards [e,p.trip.le] with _ e le
  funext x
  rw [pump,intervalIntegral.integral_of_le le,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc (fun r hr => congrFun (e r hr) x)

lemma cont :
    Ev (ContinuousOn (fun z : ℝ × Y =>
      (plates.kernel 1 true z.1 t).send (sliceAt v z.1) z.2) (Icc s t ×ˢ univ)) := by
  unfold ContinuousOn
  refine ev_forall.mpr fun z => ev_imp.mpr fun h => ?_
  have hr := h.mono (fun h => h.1)
  filter_upwards [solid (p.trip.right hr).slot (.const 1),
    (p.lit z.1 hr).cd (.const 1)] with _ d c
  exact (smooth_pump_arg d.reg c z.2).continuousAt.continuousWithinAt

end Pour

/-! ## The recurrence -/

structure Step (l r s t : Hy ℝ) : Prop where
  trip : Trip s t
  fits : Ev (Icc s t ⊆ Icc l r)

variable {l r : Hy ℝ}

omit [EngineTheory] in
lemma Step.left (d : Step l r s t) {k : Hy ℝ} (hk : Ev (k ∈ Icc s t)) :
    Step l r s k :=
  ⟨d.trip.left hk,filter_all _ => (Icc_subset_Icc_right (¡hk).2).trans ¡d.fits⟩

omit [EngineTheory] in
lemma Step.mem (d : Step l r s t) {k : Hy ℝ} (hk : Ev (k ∈ Icc s t)) :
    Ev (k ∈ Icc l r) :=
  filter_all _ => (¡d.fits) ¡hk

lemma advance (hf : Firm f) (hg : Firm g) (p : Pour s t v)
    (h : Dim t (launch t g - (launch s f + rain s t v))) :
    Low floorRate (g - (plates.kernel 1 false s t).send f - pump plates s t v) := by
  refine (h.low.sub (hg.seam p.trip.stop)).congr ?_
  filter_upwards [flit_send (i := false) p.trip.slot hf.low,p.pump_eq] with _ e₁ e₂
  rw [slice_sub,slice_add,e₁,e₂]
  abel

namespace Scene

variable (h : Scene studio high l r u)
include h

omit [EngineTheory] in
lemma step (m : Ev (l ≤ s ∧ s ≤ t ∧ t ≤ r ∧ 2*(t-s) ≤ studio.step)) :
    Step l r s t := by
  have fits := m.mono fun d => Icc_subset_Icc d.1 d.2.2.1
  exact ⟨⟨h.port (m.mono fun d => ⟨d.1,d.2.1.trans d.2.2.1⟩),
    h.port (m.mono fun d => ⟨d.1.trans d.2.1,d.2.2.1⟩),
    m.mono fun d => ⟨d.2.1,d.2.2.2⟩⟩,fits⟩

omit [EngineTheory] in
lemma pour (d : Step l r s t) : Pour s t (slate coeffs u) :=
  ⟨d.trip, fun _ hk => (h.force (d.mem hk)).lit, fun _ hk => (h.force (d.mem hk)).slice⟩

variable [Gate.StressAPI]

lemma letters (m : Ev (t ∈ Icc l r)) : Letters t u (upper u t) (lower u t) :=
  (h.clear m).letters (h.port m)

lemma carry (d : Step l r s t) (a : Letters s u f g) :
    Panel t u
      (launch s f + rain s t (slate coeffs u))
      (launch s g + rain s t (star (slate coeffs u))) := by
  have p := h.pour d
  refine ⟨(a.first.gleam d.trip).add p.stream.gleam,
    (a.last.gleam d.trip).add p.mirror.stream.gleam,?_⟩
  have g := d.trip.duhamel (fun _ hk => (h.clear (d.mem hk)).lit)
    (fun _ hk => (h.pour (d.left hk)).torrent)
    (fun _ hk => a.echo (d.trip.left hk)) a.dim
  exact g.congr (.of_forall (by intro; unfold rain; rw [star_add]; abel))

lemma twin (d : Step l r s t) :
    Low floorRate (upper u t - (plates.kernel 1 false s t).send (upper u s) -
      pump plates s t (slate coeffs u)) ∧
    Low floorRate (lower u t - (plates.kernel 1 false s t).send (lower u s) -
      pump plates s t (star (slate coeffs u))) :=
  let p := h.pour d
  let a := h.letters (d.mem (d.trip.le.mono left_mem_Icc.mpr))
  let b := h.letters (d.mem (d.trip.le.mono right_mem_Icc.mpr))
  let z := (b.panel d.trip.stop).same (h.carry d a) d.trip.stop
  ⟨advance a.first b.first p z.1, advance a.last b.last p.mirror z.2⟩

lemma diptych : Diptych plates coeffs high studio.step l r u (upper u) (lower u) where
  first :=
    ⟨fun m => (h.letters m).first.low, fun m => (h.letters m).first.supp,
      fun m => (h.pour (h.step m)).cont, fun m => (h.twin (h.step m)).1⟩
  second :=
    ⟨fun m => (h.letters m).last.low, fun m => (h.letters m).last.supp,
      fun m => (h.pour (h.step m)).mirror.cont, fun m => (h.twin (h.step m)).2⟩
  vanishes _ := blank
  low m := (h.letters m).low (h.port m)

end Scene

end

public theorem makeTheory [EngineTheory] [Gate.StressAPI] : Theory := by
  constructor
  intro _ C c g F P l r u p h
  let : Fact Scale.Ok := ⟨p.engine.ok⟩
  let : Kit := ⟨C,c,g,F,P,p⟩
  exact ⟨_,_,Scene.diptych h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Hinge.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge
