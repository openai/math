module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Verify
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Lab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SmoothGas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Spherical linear response: launch and transmission

Here are the actual launch reconstruction and the logic of the two-panel
solve. We define the input/output interface of a single-panel call
(`Solvers`) and prove that it's sufficient to obtain ModeAPI, TangentAPI.
In particular we verify the coverage and transmission of estimates needed
for steering. The remaining work in the linear solver is all on one panel
at a time.

Because we may work at the double-root stage, it isn't necessary to
solve through the two-simple-root interface or use the full gauge-splicing
construction for the panel transition. We use launch reconstruction with
both panels taken all the way through launch, solving one at a time against
the corrected source. The second correction is inactive all through the
first horizon **including** for brightness, by transport comparison. So
the layer estimates can be transmitted using only low norm bounds for this
algorithm.

For deep (through-turning) corrections the steering estimates aren't
needed; for steering corrections the hypothesis on early forcing lets us
stick entirely to the crossing-slab algorithm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open _root_.Matrix Cyl Render Half Real
open scoped PipeFast RowFast

variable {n k m : ℕ} {S : Stage} {w : ℝ}

/-! ## Launch chart and polynomial test -/

lemma LabPoly.launch {F : Launch} {r : ℕ} (h : LabPoly m S F)
    (b : S.Valid n) (hp : ∀ x, Gas.Profile r (F x)) : LaunchPoly m F := by
  intro x p
  by_cases ha : S.OnBand univ x p
  · obtain ⟨s,g,e,-,hsg⟩ := ha
    refine (((h.1 s e).rot_right g).const_smul (Gas.chi (rad p) ^ r)).congr fun R => ?_
    rw [b.lab_spin,hsg,hp _ (R.1 *ᵥ p), dir,dir,SO.rad_mulVec, ← mulVec_smul]
    rfl
  · exact (IsPoly.const (0 : ℝ)).congr (fun R => (h.2 _ _ ((b.onBand_spin ..).not.mpr ha)).symm)

/-! ## Smooth cutoff -/

structure Strip (a b c d : ℝ) where
  val : ℝ → ℝ
  cd : ContDiff ℝ ∞ val
  one : ∀ x ∈ Icc b c, val x = 1
  norm : ∀ x, |val x| ≤ 1
  zero : ∀ x, x ∉ Icc a d → val x = 0

namespace Strip
variable {a b c d : ℝ}

def get (hl : a < b) (hr : c < d) : Strip a b c d where
  val x := smoothTransition ((x-a)/(b-a)) * smoothTransition ((d-x)/(d-c))
  cd := (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  one x hx := by
    rw [smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hl)).mpr
      (sub_le_sub_right hx.1 a)),one_mul,
      smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hr)).mpr
        (sub_le_sub_left hx.2 d))]
  norm x := by
    rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
    exact (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)
  zero x hx := by
    rcases show x < a ∨ d < x from (not_and_or.mp hx).imp lt_of_not_ge lt_of_not_ge with h|h
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
        (sub_nonneg.mpr hl.le)),zero_mul]
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
        (sub_nonneg.mpr hr.le)),mul_zero]

end Strip

/-! ## Back to launch

A grid profile at launch is only needed on the energy band.
Positive-energy labels use the grid frame directly; negative-energy labels
use the opposite meridian and a signed-z point.
-/

namespace LaunchPad

@[no_expose] def band : Strip 1.5 1.7 2000 2100 := Strip.get (by norm_num) (by norm_num)

def patch (f : ℝ × ℝ → Fv m) (y z s t : ℝ) (g : SO) (e : ℝ) : Duo ℝ :=
  spin (t*s) (band.val e • (FG m).dval g (f (y,z)))

abbrev ShotF (m : ℕ) := ℝ × ℝ → Fv m

def slip (S : Stage) (w : ℝ) (f : ShotF m) (s : ℝ) (g : SO) (e : ℝ) : Duo ℝ :=
  patch f S.mid (zPlus (S.qI S.mid) e) s (-w) g e +
  patch f S.mid (-zPlus (S.qI S.mid) e) s (-w) (g * (SO.phase π)⁻¹) (-e)

def burst (S : Stage) (w : ℝ) (f : ShotF m) : Duo Launch :=
  fun i => S.roll fun s g e => slip S w f s g e i

variable {y z e : ℝ} {f : ShotF m}

lemma patch_zero (h : e ∉ Ray.band) (s t g) :
    patch f y z s t g e = 0 := by rw [patch,band.zero _ h,zero_smul,map_zero]

lemma patch_poly (f : ShotF m) (y z s t e i) :
    APoly m (fun g => patch f y z s t g e i) := by
  simp_rw [patch, ← map_smul (FG m |>.dval _), ← Grid.dval_spin]
  exact (FG m).poly ((FG m).law _)

lemma slip_zero (h : e ∉ Ray.band) (h' : -e ∉ Ray.band) (s g) :
    slip S w f s g e = 0 := by rw [slip,patch_zero h,patch_zero h',add_zero]

lemma slip_support {s g i} (h : slip S w f s g e i ≠ 0) : |e| ≤ 2100 := by
  by_contra! hh
  have h' {a} (ha : 2100 < |a|) : a ∉ Ray.band := by
    intro hn; rw [abs_of_pos (Ray.band_pos hn)] at ha; exact ha.not_ge hn.2
  rw [slip_zero (h' hh) (h' (by rwa [abs_neg]))] at h
  exact h rfl

lemma slip_poly (f : ShotF m) (s e i) :
    APoly m (fun g => slip S w f s g e i) :=
  (patch_poly ..).add ((patch_poly ..).rot_right _)

lemma slip_shift (s t g) :
    slip S w f (s + -t) g e = spin (w*t) (slip S w f s g e) := by
  rw [slip,slip,map_add]
  simp_rw [patch, show -w*(s+ -t) = w*t + -w*s by ring, spin_add]

variable (b : S.Valid n)
include b

lemma area {x p} (h : ProbeArea S x p) (i) : burst S w f i x p = 0 := by
  obtain ⟨s,g,e,⟨hl,hu⟩,he⟩ := h
  rw [burst,b.roll_eq _ he,slip_zero
    (fun ha => (ha.1.trans_lt hu).not_ge (by norm_num))
    (fun ha => (Ray.band_pos ha).not_ge (neg_nonpos.mpr hl.le))]
  exact mul_zero _

lemma at_lab (s g e i) :
    Function.uncurry (burst S w f i) (S.lab s g e) = slip S w f s g e i :=
  b.roll_lab (fun s g e => slip S w f s g e i) s g e

lemma poly (i) : LaunchPoly m (burst S w f i) := by
  refine LabPoly.launch ⟨fun s e => (slip_poly (S := S) (w := w) f s e i).congr fun g => ?_, fun _ _ h =>
    Stage.roll_zero h _⟩ b (S.roll_profile _)
  exact (at_lab b s g e i).symm

lemma wave : Wave w (burst S w f) := by
  apply wave_field.mpr
  intro t i x; ext p
  unfold burst
  rw [spin_eval, ← neg_neg t]
  rw [b.roll_shift]
  by_cases h : S.OnBand univ x p
  · obtain ⟨s,g,e,-,he⟩ := h
    simp_rw [b.roll_eq _ he,slip_shift,neg_neg]
    exact congrFun (map_smul (spin (w*t)) (Gas.chi (rad p)) (slip S w f s g e)).symm i
  · simp_rw [Stage.roll_zero h]
    change _ = spin _ (0 : Duo ℝ) i
    rw [map_zero]; rfl

lemma burst_zero (i) : burst S w f i 0 = 0 := by
  funext p
  refine Stage.roll_zero (fun ⟨s,g,e,_,he⟩ => b.lab_fst_ne s g e ?_) _
  exact congrArg Prod.fst he

open Radial (energy energy_neg)

lemma read (h : Ray.Peak (S.qI S.mid) z) (g i) :
    burst S w f i (sp (past.point S S.mid g)) (past.pos S (S.mid,z) g).2 =
      (FG m).dval g (f (S.mid,z)) i := by
  let e := energy (S.qI S.mid) z
  have c : band.val e = 1 := band.one e h
  have c' : -e ∉ Ray.band :=
    fun he => (Ray.band_pos he).not_ge (neg_nonpos.mpr (Ray.band_pos h.live).le)
  change Function.uncurry (burst S w f i) (sp (past.point S S.mid g),_) = _
  rcases h.live.ne.lt_or_gt with hn|hp
  · have hz : zPlus (S.qI S.mid) (-e) = -z := by
      rw [show -e = energy _ (-z) from (energy_neg _ _).symm]
      exact zPlus_energy_of_pos b.qI_mid (neg_pos.mpr hn)
    have he : S.lab 0 (g * SO.phase π) (-e) =
        (sp (past.point S S.mid g),(past.pos S (S.mid,z) g).2) := by
      rw [Stage.lab,Stage.labX,Stage.labP,Panel.atFrame_phase,
        (b.regLab 0 g).momentum_phase,hz,polarW_pi,neg_neg]; rfl
    rw [← he,at_lab b,slip,patch_zero c',zero_add,mul_inv_cancel_right,
      hz,neg_neg,neg_neg,patch,c,one_smul,mul_zero,spin_zero]
  · have hz : zPlus (S.qI S.mid) e = z := zPlus_energy_of_pos b.qI_mid hp
    have he : S.lab 0 g e = (sp (past.point S S.mid g),(past.pos S (S.mid,z) g).2) := by
      rw [Stage.lab,Stage.labP,hz]; rfl
    rw [← he,at_lab b,slip,patch_zero c',add_zero,hz,patch,c,one_smul,mul_zero,spin_zero]

omit b in
lemma trace [Gas.CoreAPI] {H : Duo Seed} (t : Trial n m S w H)
    (h : ∀ i, (H i).2 = burst S w f i) :
    Traced past S H f S.mid := by
  apply t.launch_test
  intro z hz i j
  rw [h]
  exact (read t.base.valid hz _ _).trans (FG_row _ _ _)

end LaunchPad

/-! ## Regularity and bounds of the launch reconstruction -/

namespace LaunchPad

variable {F : ℝ → Stage} {a : ℝ} {f : ℝ → ShotF m}

lemma cd_patch {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {v : L} {p y z s e : L → ℝ} {g : L → SO} (dp : ContDiffAt ℝ k p v)
    (dy : ContDiffAt ℝ k y v) (dz : ContDiffAt ℝ k z v) (ds : ContDiffAt ℝ k s v)
    (dg : ContDiffAt ℝ k (fun u => (g u).1) v) (de : ContDiffAt ℝ k e v)
    (h : e v ∈ Ray.band → ContDiffAt ℝ k (Function.uncurry f) (p v,y v,z v)) (t) :
    ContDiffAt ℝ k (fun u => patch (f (p u)) (y u) (z u) (s u) t (g u) (e u)) v := by
  by_cases he : e v ∈ Ray.band
  · exact cd_spin (contDiffAt_const.mul ds)
      (((band.cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp v de).smul (((FG m).cd_dval dg).clm_apply
        (cda (h he) (dp.prodMk (dy.prodMk dz)) rfl)))
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [de.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds he)] with u hu
    exact patch_zero hu _ _ _

variable (fam : Family n F) (le : k ≤ n)
  (hf : ∀ z, Ray.Live ((F a).qI (F a).mid) z →
    ContDiffAt ℝ k (Function.uncurry f) (a,(F a).mid,z))
include fam le hf

lemma cd {x p} (hx : x ≠ 0) (w i) :
    ContDiffAt ℝ k (fun v => burst (F v.1) w (f v.1) i v.2.1 v.2.2) (a,x,p) := by
  have hle : (k : ℕ∞ω) ≤ n := by exact_mod_cast le
  have b := (fam.base a).valid
  refine (fam.smooth a).cd_roll_family (.of_forall fun p => (fam.base p).valid) hle hx
    (f := fun a s g e => slip (F a) w (f a) s g e i)
    (.of_forall fun _ _ _ _ => slip_support) ?_
  intro s g e ds dg de
  have dp : ContDiffAt ℝ k Prod.fst (a,x,p) := contDiffAt_fst
  have dy := (fam.smooth a).cd_mid hle dp
  have dz := cd_zPlus_of_pos ((fam.smooth a).cd_qMid b hle dp) de b.qI_mid
  apply contDiffAt_pi.mp _ i
  refine (cd_patch dp dy dz ds dg de (fun h => hf _ ?_) _).add
    (cd_patch dp dy dz.neg ds (dg.matrix_mul contDiffAt_const) de.neg (fun h => hf _ ?_) _)
  · rwa [Ray.Live,energy_zPlus_of_pos b.qI_mid]
  · rw [Ray.Live,Radial.energy_neg,energy_zPlus_of_pos b.qI_mid]
    exact h

lemma phase (w i) : Gas.IsPhase 1 k (burst (F a) w (f a) i) where
  at_zero := burst_zero (fam.base _).valid i
  profile := (F a).roll_profile _
  contDiffAt hx := cda (cd fam le hf hx w i) (contDiffAt_const.prodMk contDiffAt_id) rfl

end LaunchPad

namespace LaunchPad

lemma patch_bound {f : ShotF m} {y z e D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hb : ∀ g, ‖(FG m).dval g‖ ≤ D)
    (h : e ∈ Ray.band → ‖f (y,z)‖ ≤ r) (s t g) :
    ‖patch f y z s t g e‖ ≤ 2 * (D*r) := by
  by_cases he : e ∈ Ray.band
  · refine (norm_spin_le ..).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (band.norm _)).trans
      (((FG m).dval g).le_of_opNorm_le_of_le (hb g) (h he))
  · rw [patch_zero he,norm_zero]; positivity

lemma bound (b : S.Valid n) (m : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ (f : ShotF m) (r : ℝ), 0 ≤ r →
      (∀ z, Ray.Live (S.qI S.mid) z → ‖f (S.mid,z)‖ ≤ r) →
      ∀ w i x p, ‖burst S w f i x p‖ ≤ D*r := by
  obtain ⟨D,h⟩ := FrameAt.bound (k := 0) (f := fun _ => (FG m).dval)
    (isCompact_singleton (x := (0 : ℝ))) (fun _ _ g =>
      (FG m).cd_dval (cda (cd_snap g) contDiffAt_snd rfl))
  have hb := h 0 rfl
  have hD := (norm_nonneg _).trans (hb 1)
  refine ⟨4*D,by positivity,?_⟩
  intro f r hr hf w i x p
  by_cases ha : S.OnBand univ x p
  · obtain ⟨s,g,e,-,he⟩ := ha
    rw [burst,b.roll_eq _ he,norm_mul,norm_eq_abs,abs_of_nonneg (Gas.chi_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Gas.chi_le_one _)).trans
      ((norm_le_pi_norm (slip S w f s g e) i).trans ?_)
    rw [slip, show 4*D*r = _ + _ from show _ = 2*(D*r) + 2*(D*r) by ring]
    refine norm_add_le_of_le (patch_bound hD hr hb (fun h => hf _ ?_) ..)
      (patch_bound hD hr hb (fun h => hf _ ?_) ..)
    · rwa [Ray.Live,energy_zPlus_of_pos b.qI_mid]
    · rwa [Ray.Live,Radial.energy_neg,energy_zPlus_of_pos b.qI_mid]
  · rw [burst, Stage.roll_zero ha, norm_zero]; positivity

end LaunchPad

/-! ## Family tools for sources in individual modes -/

variable {F : ℝ → Stage} {p : ℝ} {j : ℕ} {x : V 4}

/-- Joint regularity of a family of sources. -/
def Joint (k : ℕ) (T : ℝ → Duo Tensor) (p : ℝ) : Prop :=
  ∀ i x, x ≠ 0 → ContDiffAt ℝ k (fun z => T z.1 i z.2) (p,x)

variable {T U : ℝ → Duo Tensor}

lemma Joint.of_le (ht : Joint k T p) (hj : j ≤ k) : Joint j T p :=
  fun i x hx => (ht i x hx).of_le (by exact_mod_cast hj)

lemma Joint.sub (ht : Joint k T p) (hu : Joint k U p) : Joint k (T-U) p :=
  fun i x hx => (ht i x hx).sub (hu i x hx)

lemma Source.joint {T : Duo Tensor} (t : Source k m w S T) : Joint k (fun _ => T) p :=
  fun i _ hx => cda ((t.cd i).contDiffAt hx) contDiffAt_snd rfl

lemma Family.seedAt (fam : Family n F) (le : k ≤ n) (p) :
    SeedAt 1 k (fun a => (F a).seed) p :=
  ((fam.smooth p).seedAt (.of_forall fun a => (fam.base a).valid)).of_le le

/-- How much regularity to allow for feedback in a CSS mode. -/
def Reserve (k l : ℕ) : Prop :=
  k+2 ≤ l ∧ ∃ j ≤ l, SmoothGasLevel k j

lemma exists_reserve [SmoothGas] (k : ℕ) : ∀ᶠ l : ℕ in atTop, Reserve k l := by
  obtain ⟨j,-,hj⟩ := SmoothGas.exists_order k
  filter_upwards [eventually_ge_atTop (k+2), eventually_ge_atTop j] with l h₁ h₂
  exact ⟨h₁,j,h₂,hj⟩

private lemma joint_jet {g : ℝ → Tensor} (h : RegAt j g p) (hk : k+2 ≤ j) (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun z => rj2 (g z.1) z.2) (p,x) := by
  have h₂ := (h.smooth hx).of_le (by exact_mod_cast hk : (k : ℕ∞ω) + 1 + 1 ≤ j)
  have h₁ := h₂.of_le le_self_add
  have h₀ := h₁.of_le le_self_add
  have hr : ContDiffAt ℝ k (fun z => rad z.2) (p,x) := cda (contDiffAt_rad hx) contDiffAt_snd rfl
  exact (h₀.prodMk (hr.smul (contDiffAt_pi.mpr fun i => cd_pd_uncurry (f := g) i h₁))).prodMk
    ((hr.pow 2).smul (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun i' =>
      cd_pd_uncurry i (cd_pd_uncurry (f := g) i' h₂)))

lemma Family.joint_feedback (fam : Family n F) (r : Reserve k j) (le : j ≤ n)
    {H : ℝ → Duo Seed} (hh : ∀ i, SeedAt 1 j (fun a => H a i) p) :
    Joint k (fun a => feedback (F a) (H a)) p := by
  intro i x hx
  have s := fam.seedAt le p
  have h := hh i
  have b := fam.base p
  obtain ⟨l,hl,r'⟩ := r.2
  have d : RegAt k (fun a => Gas.dStressSeed (F a).seed (H a i)) p :=
    r'.dStress ((SeedAt.pair s.fst s.snd.sq).of_le hl)
      ((SeedAt.pair h.fst ((s.snd.mul h.snd).smul contDiffAt_const)).of_le hl)
      (b.gentle.of_le (hl.trans le))
  simp only [feedback,stressLin,Pi.sub_apply]
  refine ContDiffAt.sub ?_ (d.smooth hx)
  refine ((Gravity.ein_fderiv_cd (joint_jet s.fst r.1 hx)
    (b.det hx)).clm_apply (joint_jet h.fst r.1 hx)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hx)] with z hz
  rw [gravLin,puncture_eq _ hz]

/-! ## Turning steering inputs into sources -/

/-- Probe-brightness forcing. -/
def force (S : Stage) (Fd D : Launch) : Duo Tensor :=
  fun _ => Gas.stressField S.g (combined S Fd D)

/-- Add the prescribed root launch to the solver-generated seed. -/
def reply (Fd : Launch) (e : Seed) : Seed :=
  (e.1,e.2+Fd)

variable {Fd D : ℝ → Launch}

lemma reply_seed {e : ℝ → Seed} (h : SeedAt 1 k e p) (hf : PhaseAt 1 k Fd p) :
    SeedAt 1 k (fun a => reply (Fd a) (e a)) p := ⟨h.fst,h.snd.add hf⟩

/-- The unit of regularity in a primary call to the mode solver. -/
def Request (k l : ℕ) : Prop := 100 + k ≤ l ∧ Reserve k l

lemma exists_request [SmoothGas] (k : ℕ) : ∀ᶠ l : ℕ in atTop, Request k l :=
  (eventually_ge_atTop (100+k)).and (exists_reserve k)

structure Ticket (k m : ℕ) (S : Stage) (Fd D : Launch) : Prop where
  source : Source k m 0 S (force S Fd D)
  exact : ∀ x ∈ lease, ∀ i, painted S (force S Fd D i) x = direct S Fd D x
  tangent {e} : (Gas.srcG 1 8).mem e → ∀ i,
    Cap (cut 0.206) (stressLin S.seed e - force S Fd D i) → Tangent S (reply Fd e) D
  early : EarlyI S (direct S Fd D) (S.height 0.09) 0

namespace BaseShot
variable [Gas.CoreAPI] (b : BaseShot n S) (le : 8 ≤ n)
include b le

open Render.Gas

lemma field_add {X Y : Launch} (hx : (phaseGauge 2 8).mem X) (hy : (phaseGauge 2 8).mem Y) :
    stressField S.g (X+Y) = stressField S.g X + stressField S.g Y := by
  have hv : (cdGauge 8).mem (0 : Tensor) := (RegAt.zero (p := (0:ℝ))).mem
  have law := (b.sound le).law₂ hx
  have h := law.add (e := (0,X)) (f := (0,Y)) (srcG_mem.mpr ⟨hv,hx⟩) (srcG_mem.mpr ⟨hv,hy⟩)
  simpa only [dOutput_two,Prod.fst_add,Prod.snd_add,add_zero,dStress_zero_metric]
    using congrArg Prod.snd h

lemma reply_lin {X Y : Launch} (hx : (phaseGauge 1 8).mem X)
    (hy : (phaseGauge 2 8).mem Y)
    (hm : (phaseGauge 2 8).mem ((2 : ℝ) • (S.launch * X)))
    {e : Seed} (he : (srcG 1 8).mem e) (i) :
    stressLin S.seed (reply X e) - stressField S.g Y =
      stressLin S.seed e - force S X Y i := by
  have hv : (cdGauge 8).mem (0 : Tensor) := (RegAt.zero (p := (0:ℝ))).mem
  have ei : stressLin S.seed (0,X) = -stressField S.g ((2 : ℝ) • (S.launch * X)) := by
    rw [stressLin,(gravLin_linear S.seed.1).zero,zero_sub,dStressSeed,dStress_zero_metric]
    rfl
  rw [show reply X e = e+(0,X) from Prod.ext (add_zero _).symm rfl,
    (b.stress_linear le).add he (srcG_mem.mpr ⟨hv,hx⟩), ei,
    force, combined, b.field_add le hm hy, ← sub_eq_add_neg, sub_sub]

end BaseShot

namespace Input
variable (t : Input j F p m Fd D) (fam : Family n F)
  (le : j ≤ n) (req : Request k j)
include t fam le

lemma mix : PhaseAt 2 j (fun a => (2:ℝ) • ((F a).launch * Fd a)) p :=
  ((fam.seedAt le p).snd.mul t.phaseFd).smul contDiffAt_const

lemma phase : PhaseAt 2 j (fun a => combined (F a) (Fd a) (D a)) p :=
  (t.mix fam le).add t.phaseD

include req

lemma joint : Joint k (fun a => force (F a) (Fd a) (D a)) p := by
  obtain ⟨_,hl,r⟩ := req.2.2
  have h := (SeedAt.pair (fam.seedAt le p).fst (t.phase fam le)).of_le hl
  exact fun _ _ hx => (r.stress h ((fam.base p).gentle.of_le (hl.trans le))).smooth hx

lemma tickets [Gas.CoreAPI] [VaryAPI] :
    ∀ᶠ a in 𝓝 p, Ticket k m (F a) (Fd a) (D a) := by
  have h₁ : 100 ≤ j := (Nat.le_add_right ..).trans req.1
  have h₈ : 8 ≤ j := (by decide : 8 ≤ 100).trans h₁
  filter_upwards [(t.phase fam le).eventually (by decide), t.poly,t.early,
    (t.mix fam le).eventually (by decide), t.phaseFd.eventually (by decide),
    t.phaseD.eventually (by decide)] with a hc hp h hm hf hd
  have b := fam.base a
  refine ⟨VaryAPI.source_direct b (req.1.trans le) (hc.of_le req.1).isPhase hc.css
    (hp.launch b.valid hc.profile),fun x hx _ =>
    VaryAPI.paint_direct b (h₁.trans le) ((hc.of_le h₁).mem (by decide)) x hx,?_,h⟩
  intro e he i
  rw [Tangent,b.reply_lin (h₈.trans le) ((hf.of_le h₈).mem (by decide))
    ((hd.of_le h₈).mem (by decide)) ((hm.of_le h₈).mem (by decide)) he i]
  exact id

end Input

/-! ## Launch overlaps

Use both panels through launch (so comparison of brightness with the
rendered variation is simply a comparison starting at launch). For
past-to-late transmission we pass a *new source*. These conventions,
in terms of I height, will suffice:
* Past solver covers everything below launch+5; past reconstructed seed
  supported below launch+9.
* Late solver requires vanishing forcing on the early side through
  launch+4; seed supported above launch+2.
-/

open World

def elevation (S : Stage) (x : V 4) := S.height (rad (sp (toI x)))

def splitI (S : Stage) : Set ℝ := Iio (S.mid+1)
def floorE (S : Stage) : ℝ := S.e.height 0.206

def Half.window (d : Half) (S : Stage) : Set ℝ := match d with
  | past => Iio (S.mid+5)
  | late => Ioo (floorE S) (S.Y-S.c)

def Half.pocket (d : Half) (S : Stage) : Set ℝ := match d with
  | past => Iic (S.mid+9)
  | late => Ici (S.mid+2)

/-- Metric support condition in elevation. -/
def Pocket (d : Half) (S : Stage) (H : Duo Seed) : Prop :=
  ∀ i x, elevation S x ∉ d.pocket S → (H i).1 x = 0

lemma Half.open_window (d : Half) (S : Stage) : IsOpen (d.window S) := by
  cases d
  · exact isOpen_Iio
  · exact isOpen_Ioo

lemma splitI_subset (S) : splitI S ⊆ past.window S :=
  Iio_subset_Iio (by linarith)

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma floor_neg : floorE S < 0 := by
  rw [floorE, ← b.dry.radius_e_lt (by norm_num), b.dry.radius_zero]
  norm_num

lemma floor_room : S.e.height 0.209 < floorE S := by
  rw [floorE, ← b.dry.radius_e_lt (by norm_num), b.dry.sound_e.radius_height (by norm_num)]
  norm_num

lemma late_big : 100 < late.launch S := by
  rw [launch]
  linarith only [b.dry.length_large]

lemma past_room : S.mid+9 < S.Y-S.h := by
  rw [b.h_zero]; linarith only [b.late_big, launch_flip S]

lemma window (d : Half) : Segment d S (d.window S) := by
  cases d
  · exact ⟨Iio_subset_Iio (by linarith only [b.past_room]), ordConnected_Iio,
      show S.mid < S.mid + 5 from lt_add_of_pos_right _ (by norm_num), fun _ =>
      Iic_subset_Iio.mpr (by linarith only [b.dry.mid_lo])⟩
  · exact ⟨Ioo_subset_Ioo b.floor_room.le le_rfl, ordConnected_Ioo,
      ⟨b.floor_neg.trans (b.launch_order late), (b.launch_mem late).2⟩,
      fun h => by contradiction⟩

lemma window_hor (d : Half) : d.horizon S ∈ d.window S := by
  cases d
  · exact (b.window past).past rfl (show S.c ≤ S.c from le_rfl)
  · exact ⟨b.floor_neg,(b.horizon_mem late).2⟩

lemma splitter : Segment past S (splitI S) where
  subset := (splitI_subset S).trans (b.window past).subset
  connected := ordConnected_Iio
  launch := show S.mid < S.mid + 1 from lt_add_of_pos_right _ zero_lt_one
  past _ := Iic_subset_Iio.mpr (by linarith only [b.dry.mid_lo])

lemma elevI (s y g) : elevation S (S.I.atFrame (s,y) g) = y := by
  rw [elevation,Stage.atFrameI,toI_ofI,b.dry.sound_i.rad_atFrame]
  exact b.dry.height_radius y

lemma elevE (s y g) : elevation S (S.E.atFrame (s,y) g) = S.Y-y := by
  rw [elevation,Stage.atFrameE,ofE,toI_ofI,sp_switch,b.dry.sound_e.rad_atFrame]
  exact b.dry.height_radius _

lemma split_mem {x} (hx : x ∈ region (cut 0.206)) (hne : sp x ≠ 0) :
    x ∈ past.image S (splitI S) ∨ x ∈ late.image S (late.window S) := by
  have hI := ofI_toI (p := x) (.inl hne)
  have ne : sp (toI x) ≠ 0 := fun he =>
    hne (by rw [← hI,sp_ofI,he,smul_zero])
  obtain ⟨⟨s,y⟩,g,h⟩ : ∃ t g, S.i.panel.atFrame t g = toI x :=
    ⟨_, b.dry.sound_i.exists_atFrame ne⟩
  have hi : S.I.atFrame (s,y) g = x := by rw [Stage.atFrameI,h,hI]
  by_cases hy : y < S.mid+1
  · exact .inl ⟨y,hy,s,g,hi⟩
  right
  obtain ⟨⟨s',z⟩,g',h'⟩ : ∃ t g, S.e.panel.atFrame t g = toE x :=
    ⟨_, b.dry.sound_e.exists_atFrame (by rwa [toE,sp_switch])⟩
  have he : S.E.atFrame (s',z) g' = x := by
    rw [Stage.atFrameE,h',ofE_toE (.inl hne)]
  have eq : y = S.Y-z := by rw [← b.elevI s y g,hi, ← he,b.elevE]
  refine ⟨z,⟨?_,by linarith only [hy,eq,b.dry.mid_lo]⟩,s',g',he⟩
  have hlt := hx.2.not_ge
  rw [← he,Stage.atFrameE,le_lat_ofE
    (radiusAt_half.le.trans (by norm_num)),b.dry.sound_e.rad_atFrame,
    not_le,b.dry.radius_e_lt (by norm_num)] at hlt
  exact hlt

lemma split_cap {f : Tensor} (hf : IsCd 1 f)
    (hi : ∀ x ∈ past.image S (splitI S), f x = 0)
    (he : ∀ x ∈ late.image S (late.window S), f x = 0) :
    Cap (cut 0.206) f := by
  have aux x hx hn := (b.split_mem (x := x) hx hn).elim (hi x) (he x)
  intro x hx
  by_cases hn : sp x ≠ 0
  · exact aux x hx hn
  have eq : tx (x 0) 0 = x := by rw [← not_ne_iff.mp hn,tx_sp]
  have ht : Tendsto (tx (x 0)) (𝓝[≠] 0) (𝓝 x) := by
    nth_rw 2 [← eq]
    exact (continuousAt_const.tx continuousAt_id).continuousWithinAt
  refine tendsto_nhds_unique ((hf.contDiffAt hx.1).continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [ht (isOpen_region.mem_nhds hx), self_mem_nhdsWithin] with z hz hz'
  exact (aux _ hz (by rw [sp_tx]; exact hz')).symm

end BaseShot

/-! ## Single-panel interface -/

variable {d : Half} {y : ℝ}

def Half.entrance (d : Half) (S : Stage) : Set ℝ := match d with
  | past => Iic (S.height 0.09)
  | late => Ico (late.launch S - 4) (S.Y-S.c)

/-- Input condition for entering a slab; the non-slab case
(past solver including the turn region) uses a weaker condition. -/
def Clean (d : Half) (S : Stage) (T : Duo Tensor) : Prop :=
  ∀ y ∈ d.entrance S, ink d S T y = 0

/-- Solution on a half (with witnessing profiles). -/
structure Track (d : Half) (n k m : ℕ) (S : Stage) (w : ℝ)
    (T : Duo Tensor) (H : Duo Seed) where
  t : ℝ → Tv m
  f : ℝ × ℝ → Fv m
  base : BaseShot n S
  level : 101 ≤ k
  le : k ≤ n
  play : Playback d k S w T H t f (d.window S)
  source : Source k m w S T
  seed : PolySeed k m w H
  pocket : Pocket d S H
  area : ∀ i x v, ProbeArea S x v → (H i).2 x v = 0
  blank : d = late → ∀ i, (H i).2 = 0

def Half.edge (d : Half) (S : Stage) (l : ℝ) := d.horizon S + -d.sign*l

def Half.front (d : Half) (S : Stage) (l : ℝ) := match d with
  | past => Iic (past.edge S l)
  | late => Icc (late.edge S l) (late.launch S)

/-- Ink sup norm bound through an edge. -/
def Low (d : Half) (S : Stage) (T : Duo Tensor) (B : Set ℝ) (P : ℝ) : Prop :=
  ∀ y ∈ B, ∀ g i, ‖ink d S T y g i‖ ≤ P

namespace Track
variable {V : Duo Tensor} {H : Duo Seed}

def Frugal (t : Track d n k m S w V H) (C : ℝ) : Prop :=
  ∀ l ∈ Icc (0:ℝ) 0.001, ∀ P ≥ 0, Low d S V (d.front S l) P →
    ‖t.t (d.edge S l)‖ ≤ C*P ∧ ∀ z, Ray.Live (d.q S (d.edge S l)) z →
      ‖t.f (d.edge S l,z)‖ ≤ C*P

variable (t : Track d n k m S w V H)
include t

lemma trial : Trial n m S w H := ⟨t.base,t.level.trans t.le,t.seed.of_le t.level⟩

lemma weak : Source 1 m w S V := t.source.of_le ((by decide : 1 ≤ 101).trans t.level)

lemma one : ModeSeed 8 w H :=
  t.seed.toModeSeed.of_le ((by decide : 8 ≤ 101).trans t.level)

end Track

/-- Cost of transmission to the late panel. -/
def Fare (S : Stage) (T : Duo Tensor) (H : Duo Seed) (D : ℝ) : Prop :=
  ∀ P ≥ 0, Low past S T (Iic (S.mid+9)) P →
    Low late S (feedback S H) (Icc 0 (late.launch S)) (D*P)

/-- Family slab solver, local in the parameter. -/
def Service (d : Half) (n k m : ℕ) (F : ℝ → Stage) (p w C D : ℝ) : Prop :=
  ∀ T, Joint k T p →
    (∀ᶠ a in 𝓝 p, Source k m w (F a) (T a) ∧ Clean d (F a) (T a)) →
    ∃ H : ℝ → Duo Seed,
      (∀ᶠ a in 𝓝 p, ∃ t : Track d n k m (F a) w (T a) (H a), t.Frugal C) ∧
      (w = 0 → ∀ i, SeedAt 1 k (fun a => H a i) p) ∧
      (w = 0 → d = past → Fare (F p) (T p) (H p) D)

/-! ## Transmission of the exact solution -/

def relay (S : Stage) (V : Duo Tensor) (H : Duo Seed) := V - feedback S H

variable {V : Duo Tensor} {H G : Duo Seed}

section
variable [VaryAPI] [Gas.CoreAPI]

lemma Track.source_relay (t : Track d n k m S w V H) (hj : 100+j ≤ k) (hp : 1 ≤ j) :
    Source j m w S (relay S V H) :=
  (t.source.of_le (by omega)).less ((t.seed.of_le hj).source t.base (hj.trans t.le)) hp

variable [PlayAPI]

lemma Track.clean_relay (t : Track past n k m S w V H) :
    Clean late S (relay S V H) := by
  rintro y ⟨hl,hu⟩
  have b := t.base
  have hy : 0 < y := by linarith only [b.late_big,hl]
  apply ((t.source_relay (j := 1) t.level le_rfl).ink_zero (d := late) (y := y) b
    ⟨b.e_floor.trans hy,hu⟩).mpr
  intro s g i
  apply sub_eq_zero.mpr
  refine (t.play.solves t.trial t.weak ?_ i).symm
  exact ⟨S.Y-y, show S.Y-y < S.mid + 5 by linarith only [hl,launch_flip S],
    _,g,(b.flip hy hu s g).symm⟩

end

/-- Record one round. -/
structure Round (n k j m : ℕ) (S : Stage) (w : ℝ) (V : Duo Tensor) (H G : Duo Seed) where
  left : Track past n k m S w V H
  right : Track late n j m S w (relay S V H) G
  le : j ≤ k

namespace Round
variable (r : Round n k j m S w V H G)
include r

lemma base : BaseShot n S := r.left.base

lemma mode : ModeSeed j w (H + G) :=
  (r.left.seed.toModeSeed.of_le r.le).add r.right.seed.toModeSeed

lemma no_right (hx : x ∈ past.image S (splitI S)) (i) : (G i).1 x = 0 := by
  refine r.right.pocket _ _ ?_
  obtain ⟨y,hy,s,g,rfl⟩ := hx
  rw [panel,r.base.elevI]
  exact not_le.mpr (lt_trans (show y < S.mid+1 from hy) (by linarith))

theorem solution [Gas.CoreAPI] [VaryAPI] [PlayAPI] (i) :
    Cap (cut 0.206) (stressLin S.seed (H i + G i) - V i) := by
  have hn : 8 ≤ n := (by decide : 8 ≤ 101).trans (r.left.level.trans r.left.le)
  rw [(r.base.stress_linear hn).add (r.left.one.src i) (r.right.one.src i)]
  change Cap _ (feedback S H i + feedback S G i - V i)
  refine r.base.split_cap (((r.left.trial.source.cd i).add (r.right.trial.source.cd i)).sub
    (r.left.weak.cd i)) ?_ ?_
  · intro x hx
    have hz := r.right.trial.empty (r.right.blank rfl) r.base.splitter isOpen_Iio
      (fun _ => r.no_right) _ hx i
    obtain ⟨y,h,s,g,e⟩ := hx
    rw [Pi.sub_apply, Pi.add_apply,hz,add_zero,
      r.left.play.solves r.left.trial r.left.weak ⟨y,splitI_subset S h,s,g,e⟩, sub_self]
  · intro x hx
    rw [Pi.sub_apply,Pi.add_apply, r.right.play.solves r.right.trial r.right.weak hx,
      relay,Pi.sub_apply,Pi.sub_apply, add_sub_cancel,sub_self]

lemma picI {y} (hy : y ∈ splitI S) (i) :
    metricI S (H i + G i).1 =ᶠ[𝓝 y] past.picture S (H i).1 := by
  filter_upwards [(show IsOpen (splitI S) from isOpen_Iio).mem_nhds hy] with y hy
  funext g
  have hz : (G i).1 (S.I.atFrame (0,y) g) = 0 := r.no_right ⟨y,hy,0,g,rfl⟩ i
  rw [pictureI]
  simp only [metricI,fieldI,field,met,Prod.fst_add,Pi.add_apply,hz,add_zero]

lemma picE {y} (hy : y < 1) (i) :
    metricE S (H i + G i).1 =ᶠ[𝓝 y] late.picture S (G i).1 := by
  filter_upwards [gt_mem_nhds hy] with y hy
  funext g
  have hz : (H i).1 (S.E.atFrame (0,y) g) = 0 := by
    apply r.left.pocket
    rw [r.base.elevE]
    change y < 1 at hy
    exact not_le.mpr (show S.mid+9 < S.Y-y by linarith only [hy,r.base.late_big,launch_flip S])
  rw [pictureE]
  simp only [metricE,fieldE,field,met,Prod.fst_add,Pi.add_apply,hz,zero_add]

end Round

/-! ## Transmission of layer estimates -/

variable {X Y : Launch} {P l : ℝ}

namespace Ticket
variable (s : Ticket k m S X Y) (b : BaseShot n S)
include s b

lemma ink (hy : y ∈ d.span S) (g i) :
    Linear.ink d S (force S X Y) y g i = field (d.panel S) (direct S X Y) y g :=
  congrArg (fun v => pull v _) (s.exact _ (b.leased hy 0 g) i)

lemma low {a} (ha : a < S.Y-S.h) (h : EarlyI S (direct S X Y) a P) :
    Low past S (force S X Y) (Iic a) P := by
  intro y hy g i
  rw [s.ink b (d := past) (lt_of_le_of_lt hy ha)]
  exact h y hy g

lemma clean : Clean past S (force S X Y) := by
  have ha : S.height 0.09 < S.Y-S.h := by
    rw [b.dry.height_mark (show (0.09 : ℝ) ∈ Icc _ _ from ⟨by norm_num,by norm_num⟩)]
    linarith only [b.dry.mid_lo,b.dry.mid_hi]
  intro y hy
  funext g i
  exact norm_le_zero_iff.mp (s.low b ha s.early y hy g i)

lemma paid {D} (h : Fare S (force S X Y) H D)
    (hp : 0 ≤ P) (he : EarlyE S (direct S X Y) l P) :
    Low late S (feedback S H) (Icc 0 (late.launch S)) (D*P) := by
  refine h P hp (s.low b b.past_room (fun y hy => he.1 y (le_trans hy ?_)))
  rw [Stage.mid]; linarith only [b.dry.length_large]

lemma low_relay {D} (h : Fare S (force S X Y) H D)
    (hp : 0 ≤ P) (he : EarlyE S (direct S X Y) l P) (hl : 0 ≤ l) :
    Low late S (relay S (force S X Y) H) (Icc l (late.launch S)) ((1+D)*P) := by
  intro y hy g i
  have n := hl.trans hy.1
  have ym : y ∈ late.span S :=
    ⟨b.e_floor.trans_le n,hy.2.trans_lt (b.launch_mem late).2⟩
  rw [relay,ink_sub,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply, s.ink b ym, add_mul,one_mul]
  exact (norm_sub_le ..).trans
    (add_le_add (he.2 y hy g) (s.paid b h hp he y ⟨n,hy.2⟩ g i))

end Ticket

lemma edgeI (S l) : past.edge S l = S.c-l := by simp [edge,horizon,sign,sub_eq_add_neg]

lemma edgeE (S l) : late.edge S l = l := by simp [edge,horizon,sign]

/-- One probe solve. -/
structure Pass (n k j m : ℕ) (S : Stage) (X Y : Launch) (H G : Duo Seed)
    (A B : ℝ) extends Round n k j m S 0 (force S X Y) H G where
  ticket : Ticket k m S X Y
  smallI : left.Frugal A
  smallE : right.Frugal B

variable {A B C D r : ℝ}

namespace Pass
variable (t : Pass n k j m S X Y H G A B)
include t

lemma area (hx : ∀ x v, ProbeArea S x v → X x v = 0) (i x v) (h : ProbeArea S x v) :
    (reply X (H i + G i)).2 x v = 0 := by
  change (H i).2 x v + (G i).2 x v + X x v = 0
  rw [t.left.area i _ _ h,t.right.area i _ _ h,hx x v h,add_zero,add_zero]

lemma reachI (i) (hl : l ∈ Icc (0:ℝ) 0.001) (hp : 0 ≤ P)
    (he : EarlyI S (direct S X Y) (S.c-l) P) (ha : 0 ≤ A) :
    Nonempty (Tender past n m S (past.edge S l) (A*P)
      (fieldI S (direct S X Y)) (metricI S (H i+G i).1)) := by
  have front : Low past S (force S X Y) (past.front S l) P := by
    rw [Half.front,edgeI]
    exact t.ticket.low t.base ((sub_le_self _ hl.1).trans_lt (t.base.horizon_mem past)) he
  obtain ⟨a,b⟩ := t.smallI l hl P hp front
  have win : uIcc (past.edge S l) (past.horizon S) ⊆ splitI S := by
    rw [edgeI,horizon,uIcc_of_le (sub_le_self _ hl.1)]
    exact fun _ hy => t.base.splitter.past rfl hy.2
  refine ⟨⟨_,_,_,_,_,_,i,t.left.play,t.left.trial,t.left.weak,win.trans (splitI_subset S),
    fun _ hy => t.picI (win hy) i,a,b,fun y hy g => ?_⟩⟩
  rw [t.ticket.ink t.base (t.base.splitter.subset (win hy)),panel,fieldI,sub_self,norm_zero]
  exact mul_nonneg ha hp

lemma reachE (hf : Fare S (force S X Y) H D) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (i) (hl : l ∈ Icc (0:ℝ) 0.001) (hp : 0 ≤ P)
    (he : EarlyE S (direct S X Y) l P) :
    Nonempty (Tender late n m S (late.edge S l) ((B*(1+D)+D)*P)
      (fieldE S (direct S X Y)) (metricE S (H i+G i).1)) := by
  have front := t.ticket.low_relay t.base hf hp he hl.1
  obtain ⟨a,b⟩ := t.smallE l hl ((1+D)*P) (by positivity)
    (by rw [Half.front, edgeE]; exact front)
  have win : ∀ y ∈ uIcc (late.edge S l) (late.horizon S),
      y ∈ late.window S ∧ y < 1 ∧ y ∈ Icc 0 (late.launch S) := by
    rw [edgeE,horizon,uIcc_of_ge hl.1]
    rintro y ⟨lo,hi⟩
    have sm : y < 1 := hi.trans_lt (hl.2.trans_lt (by norm_num))
    have hi' : y ≤ late.launch S := by linarith only [sm,t.base.late_big]
    exact ⟨⟨t.base.floor_neg.trans_le lo,hi'.trans_lt (t.base.launch_mem late).2⟩,
      sm,lo,hi'⟩
  rw [add_mul,mul_assoc]
  refine ⟨⟨_,_,_,_,_,_,i,t.right.play,t.right.trial,t.right.weak,fun _ hy => (win _ hy).1,
    fun _ hy => t.picE (win _ hy).2.1 i,a.trans (le_add_of_nonneg_right (by positivity)),
    fun _ hz => (b _ hz).trans (le_add_of_nonneg_right (by positivity)),fun y hy g => ?_⟩⟩
  rw [relay,ink_sub,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    t.ticket.ink t.base ((t.base.window late).subset (win _ hy).1),panel,fieldE,
    sub_sub_cancel_left,norm_neg]
  exact (t.ticket.paid t.base hf hp he _ (win _ hy).2.2 g i).trans
    (le_add_of_nonneg_left (by positivity))

variable [Gas.CoreAPI] [PlayAPI] [VaryAPI]

lemma tangible (i) : Tangent S (reply X (H i + G i)) Y :=
  t.ticket.tangent
    ((t.mode.of_le ((by decide : 8 ≤ 101).trans t.right.level)).src i)
    i (t.solution i)

lemma markI (i) : AtMark m (metricI S (reply X (H i+G i)).1) S.c :=
  t.left.play.mark t.left.trial (t.base.window_hor past) i
    (t.picI (t.base.splitter.past rfl (le_refl S.c)) i)

lemma markE (i) : AtMark m (metricE S (reply X (H i+G i)).1) 0 :=
  t.right.play.mark t.right.trial (t.base.window_hor late) i (t.picE zero_lt_one i)

lemma quiet (i) (hi : EarlyI S (direct S X Y) S.c 0) :
    Steer.Layer.response (metricI S (reply X (H i+G i)).1) S.c = 0 := by
  have hz := (t.smallI 0 (left_mem_Icc.mpr (by norm_num)) 0 le_rfl
    (by rw [Half.front,edgeI,sub_zero]; exact t.ticket.low t.base (t.base.horizon_mem past) hi)).1
  rw [edgeI,sub_zero,mul_zero,norm_le_zero_iff] at hz
  have dr := ((t.left.play.echo t.left.trial
    (t.base.window_hor past)).repeat t.base i).drawn t.base
      (fun _ => t.picI (t.base.splitter.past rfl (le_refl S.c)) i)
  funext g
  change Steer.Layer.response (metricI S (H i+G i).1) (past.horizon S) g = 0
  rw [Steer.Layer.response,dr.val g 0,dr.dx_eq g 0,Cell.value,Cell.velocity,horizon,hz]
  simp; rfl

end Pass

section
variable [Gas.CoreAPI] [PlayAPI] [VaryAPI]

lemma BaseShot.layers (b : BaseShot n S) (hn : 101 ≤ n) (k j m)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ {X Y H G},
      Pass n k j m S X Y H G A B → Fare S (force S X Y) H D →
      ∀ i, Layers S C r (direct S X Y) (reply X (H i+G i)).1 := by
  obtain ⟨a,ha',r,hr,hi⟩ := b.allowance hn past m ha
  obtain ⟨c,_,s,hs,he⟩ := b.allowance hn late m
    (show 0 ≤ B*(1+D)+D by positivity)
  refine ⟨max a c,ha'.trans_le (le_max_left ..), min (min r s) 0.001, by positivity, ?_⟩
  intro X Y H G t hf i
  constructor
  · rintro l ⟨hl,l'⟩ P hp hx
    obtain ⟨u⟩ := t.reachI i ⟨hl.le, le_of_le_min_right l'⟩ hp hx ha
    have h := (hi.mono (le_max_left _ c) le_rfl) l
      ⟨hl, le_of_le_min_left (le_of_le_min_left l')⟩ P hp _ _ u
    rwa [b.rateI] at h
  · rintro l ⟨hl,l'⟩ P hp hx
    obtain ⟨u⟩ := t.reachE hf hd hb i ⟨hl.le, le_of_le_min_right l'⟩ hp hx
    have h := (he.mono (le_max_right a _) le_rfl) l
      ⟨hl, le_of_le_min_right (le_of_le_min_left l')⟩ P hp _ _ u
    rwa [b.rateE, sub_zero, sign,neg_neg] at h

end

/-! ## Reduction of the mode and steering problems -/

/-- The two kinds of solver calls. -/
structure Solvers : Prop where
  slab {n k : ℕ} : 101 ≤ k → 100+k ≤ n →
    ∀ {F}, Family n F → ∀ p, (F p).ε ≤ threshold k →
      ∀ d m w, ∃ A ≥ 0, ∃ D ≥ 0, Service d n k m F p w A D
  deep {n k : ℕ} : 101 ≤ k → 100+k ≤ n →
    ∀ {S}, BaseShot n S → S.ε ≤ threshold k →
      ∀ {m w V}, Source k m w S V → (∀ᶠ y in atBot, ink past S V y = 0) →
        ∃ H, Nonempty (Track past n k m S w V H)

lemma Service.single (g : Service d n k m (fun _ => S) p w A D)
    (s : Source k m w S V) (h : Clean d S V) :
    ∃ H, Nonempty (Track d n k m S w V H) := by
  obtain ⟨H,t,-⟩ := g _ s.joint (.of_forall fun _ => ⟨s,h⟩)
  obtain ⟨track,-⟩ := t.self_of_nhds
  exact ⟨H p,⟨track⟩⟩

namespace Solvers

variable (v : Solvers) [PlayAPI] [VaryAPI] [Gas.CoreAPI]
include v

theorem mode : ModeAPI where
  mode l := by
    let j := 101+l
    let k := 100+j
    filter_upwards [eventually_ge_atTop (100+k)] with n hn
    refine ⟨threshold k,threshold_pos k,?_⟩
    intro S hε b m w V s hv
    have hz : ∀ᶠ y in atBot, ink past S V y = 0 := by
      obtain ⟨r,hr,h⟩ := hv
      filter_upwards [eventually_lt_atBot (S.height r)] with y hy
      funext g i
      simp only [ink,field,painted,panel,Stage.atFrameI]
      rw [h, map_zero, zero_pull]
      · rfl
      rw [b.dry.sound_i.rad_atFrame]
      exact (b.dry.radius_lt hr).mpr hy
    obtain ⟨H,⟨t⟩⟩ := v.deep (by omega) hn b hε (s.of_le (by omega)) hz
    obtain ⟨_,-,_,-,g⟩ := v.slab (k := j) (by omega) (by omega) b.const 0
      (hε.trans (threshold_anti (by omega))) late m w
    obtain ⟨G,⟨t'⟩⟩ := g.single (t.source_relay le_rfl (by omega)) t.clean_relay
    let r := Round.mk t t' (by omega)
    exact ⟨H+G,r.mode.of_le (by omega),r.solution⟩

theorem call {l L : ℕ} (rI : Request k L) (rE : Request j k)
    (hj : 101+l ≤ j) (hn : L ≤ n)
    (fam : Family n F) (he : ∀ p, (F p).ε ≤ threshold k) :
    TangentSolver l L F := by
  intro p m
  have hI := rI.1
  have hE := rE.1
  have jk : j ≤ k := by omega
  obtain ⟨A,ha,D,hd,gi⟩ := v.slab (by omega) (by omega) fam p (he p) past m 0
  obtain ⟨B,hb,_,-,ge⟩ := v.slab (by omega) (by omega) fam p
    ((he p).trans (threshold_anti jk)) late m 0
  obtain ⟨C,hC,r,hr,c⟩ := (fam.base p).layers (by omega) k j m ha hb hd
  refine ⟨C,hC,r,hr,?_⟩
  intro X Y u
  have tu := u.tickets fam hn rI
  have ju := u.joint fam hn rI
  obtain ⟨H,pt,ih,hf⟩ := gi _ ju
    (tu.mono fun a h => ⟨h.source,h.clean (fam.base a)⟩)
  obtain ⟨G,pt',eh,-⟩ := ge _ ((ju.of_le jk).sub
    (fam.joint_feedback rE.2 (by omega) (ih rfl)))
    (pt.mono fun _ ⟨t,_⟩ => ⟨t.source_relay hE (by omega), t.clean_relay⟩)
  have st : ∀ᶠ a in 𝓝 p, Nonempty (Pass n k j m (F a) (X a) (Y a) (H a) (G a) A B) := by
    filter_upwards [tu,pt,pt'] with _ s ⟨t,ht⟩ ⟨t',ht'⟩
    exact ⟨⟨⟨t,t',jk⟩,s,ht,ht'⟩⟩
  exact ⟨fun a => reply (X a) (H a 0 + G a 0), {
    seedAt := reply_seed ((((ih rfl 0).of_le jk).add (eh rfl 0)).of_le (by omega))
      (u.phaseFd.of_le (by omega))
    tangent := st.mono fun _ ⟨t⟩ => t.tangible 0
    area := (st.and u.area).mono fun _ ⟨⟨t⟩,h⟩ => t.area h 0
    markI := st.mono fun _ ⟨t⟩ => t.markI 0
    markE := st.mono fun _ ⟨t⟩ => t.markE 0
    quietI := st.mono fun _ ⟨t⟩ => t.quiet 0
    layers := c st.self_of_nhds.some (hf rfl rfl) 0 }⟩

theorem tangent [SmoothGas] : TangentAPI where
  tangent_solver l := by
    obtain ⟨k,rE⟩ := (exists_request (101+l)).exists
    obtain ⟨L,rI⟩ := (exists_request k).exists
    refine ⟨L,?_⟩
    filter_upwards [eventually_ge_atTop L] with n hn
    refine ⟨threshold k,threshold_pos k,?_⟩
    intro ε he δ W h
    exact v.call rI rE le_rfl hn
      ⟨fun p => ⟨W.valid_zero p,W.m_eq p 0,(h p).1,(h p).2⟩, W.smooth_zero⟩
      (fun p => (W.ε_eq p 0).trans_le he.2)

end Solvers

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
