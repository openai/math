module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecODE

/-!
# Computing spin

At safe momenta (`SafeBeam`, `SafePatch`), execution of pointwise
formulas and of screen transport. The shadow has sliced metric and
nonzero characteristic; for derivatives in the pointwise calculations
we may perturb even with nonsymmetric matrices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open CPU Feas Param Ultra Bichar _root_.Filter _root_.Set Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Time" G:arg T:arg => Cone.time (Cone.ofSlice G) T

section General

variable {P : Plan} {W : Work} {G F : Var (Mat 4 4)}
  {p : Var (V 3)} {x y z T : Var (V 4)} {e f : Var Pair} {w : Var ℂ}

local notation "C" => Comp P W

lemma comp_tx {t : Var ℝ} (ht : C t) (hp : C p) : C (tx t p) := by
  apply Comp.pi_fixed
  intro i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => exact hp.app i

lemma comp_single {n : ℕ} (i : Fin n) {a : Var ℝ} (ha : C a) :
    C (Pi.single i a : Var (V n)) := by
  apply Comp.pi_fixed
  intro j
  simp only [Pi.single_apply]
  split_ifs
  · exact ha
  · exact .zero

lemma comp_sp (hx : C x) : C (sp x) := .pi_fixed fun i => hx.app i.succ

lemma comp_transpose (hF : C F) : C (Fᵀ) := .matrix_fixed fun i j => hF.entry j i

lemma comp_bil (hG : C G) (hx : C x) (hy : C y) : C (bil G x y) :=
  hx.dot (hG.mulVec hy)

lemma comp_pull (hG : C G) (hF : C F) : C (pull G F) :=
  ((comp_transpose hF).mat_mul hG).mat_mul hF

lemma comp_cis {t : Var ℝ} (ht : C t) : C (cis t) := by
  apply Comp.complex
  · simpa only [cis_re] using ht.cos
  · simpa only [cis_im] using ht.sin

lemma comp_vec (he : C e) (hw : C w) : C (vec e w) :=
  (hw.re.smul (he.app 0)).add (hw.im.smul (he.app 1))

lemma comp_rot (he : C e) (hw : C w) : C (rot e w) := by
  apply Comp.pi_fixed
  intro i; fin_cases i
  · exact comp_vec he hw
  · exact comp_vec he (hw.mul_complex .I)

lemma comp_coord (hG : C G) (he : C e) (hx : C x) : C (coord G e x) :=
  .complex (comp_bil hG (he.app 0) hx) (comp_bil hG (he.app 1) hx)

lemma comp_ratio (hG : C G) (he : C e) (hf : C f) : C (ratio G e f) :=
  comp_coord hG he (hf.app 0)

lemma comp_size (hG : C G) (hT : C T) : C (size G T) :=
  (comp_bil hG hT hT).neg.sqrt

lemma comp_cols (hT : C T) (hx : C x) (hy : C y) (hz : C z) :
    C (cols T x y z) := by
  apply Comp.matrix_fixed
  intro i j; fin_cases j
  · exact hT.app i
  · exact hx.app i
  · exact hy.app i
  · exact hz.app i

lemma comp_pilot : C pilot := by
  apply Comp.pi_fixed
  intro i; fin_cases i
  · exact Comp.zero
  · exact Comp.zero
  · exact Comp.one.neg

lemma comp_pilotPair : C pilotPair := by
  apply Comp.pi_fixed
  intro i; fin_cases i
  · exact comp_single _ .one
  · exact (comp_single _ .one).neg

end General

/-! ## Working near standard arguments -/

local notation "ybd" => Budget.level YY
local notation "u₀" => (Pi.single (0 : Fin 4) (1 : ℝ) : V 4)

private theorem yy_le : ybd ≤ Budget.level TicketLvl :=
  Budget.level_mono YY_le_TicketLvl

private theorem yy_poly [Session] [Point] (b : Precision) : ybd ≤ (plan b).poly :=
  yy_le.trans (plan b).stage_le_poly

/-- Near a YY-standard tuple with property `R`. -/
def ShadowYY {E : Type} [TopologicalSpace E] (R : E → Prop) (x : Hy E) : Prop :=
  ∃ x₀ : Hy E, Ev (R x₀) ∧ NearStd YY x₀ x

namespace ShadowYY

section

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
  {R : E → Prop} {x : Hy E}

theorem map (h : ShadowYY R x) {S : F → Prop} (f : E → F)
    (c : ∀ z, R z → ContinuousAt f z) (s : ∀ z, R z → S (f z)) : ShadowYY S (f x) := by
  obtain ⟨x₀, h₀, hx⟩ := h
  exact ⟨f x₀, h₀.mono (s _), hx.map (.const f) (h₀.mono (c _))⟩

theorem sep [Session] [Point] {b : Precision} (h : ShadowYY R x)
    (f : E → ℝ) (c : ∀ z, R z → ContinuousAt f z) (s : ∀ z, R z → f z ≠ 0) :
    1 ≲[(plan b).poly] f x := by
  obtain ⟨a, ha, hn⟩ := h.map f c (S := (· ≠ 0)) s
  exact (hn.order_one ha).2.mono (yy_poly _)

end

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R : E → Prop}

theorem add {x y : Hy E} (h : ShadowYY R x) (hy : ‖y‖ ≺[Budget.level TicketLvl] 1) :
    ShadowYY R (x + y) := by
  obtain ⟨x₀, h₀, hx⟩ := h
  refine ⟨x₀, h₀, hx.of_close ?_⟩
  simpa only [dist_eq_norm, add_sub_cancel_left] using
    (show ‖y‖ ≺[ybd] 1 from fun h => hy (h.mono yy_le))

theorem comp_fderiv [NormedSpace ℝ E] [NormedSpace ℝ F]
    [Coords E] [CoordSpace E] [Coords F] [CoordSpace F]
    [Session] {b : Precision} {W : Work} {x v : Var E}
    (f : E → F) (cd : ∀ z, R z → ContDiffAt ℝ (2 : ℕ) f z)
    (sample : ∀ z : Var E, Comp (plan b) W z → (∀ [Point], Active W → ShadowYY R z) →
      Comp (plan b) W (f z))
    (cx : Comp (plan b) W x) (hx : ∀ [Point], Active W → ShadowYY R x) (cv : Comp (plan b) W v) :
    Comp (plan b) W (fderiv ℝ f x v) := by
  refine cv.fderiv f ?_ (fun y cy h => sample _ (cx.add cy) fun a => (hx a).add (h a))
  intro _ a y hy
  obtain ⟨z, hz, hn⟩ := (hx a).add hy
  exact (hn.nearJet (.const 2) (.const f) (hz.mono (cd _))).jet.mono_budget (yy_poly _)

end ShadowYY

abbrev SafeBeam (G : Hy (Mat 4 4)) (p : Hy (V 3)) : Prop :=
  ShadowYY (fun a => Beam a.1 a.2) (G, p)

abbrev SafePatch (k : Fin 3) (G : Hy (Mat 4 4)) (p : Hy (V 3)) : Prop :=
  ShadowYY (fun a => Sliced a.1 ∧ a.2 k ≠ 0) (G, p)

abbrev SafeObserver (G : Hy (Mat 4 4)) (p : Hy (V 3)) (T : Hy (V 4)) : Prop :=
  ShadowYY (fun a => Beam a.1 a.2.1 ∧ Time a.1 a.2.2) (G, p, T)

abbrev SafeInit (G : Hy (Mat 4 4)) (p : Hy (V 3)) (T x y : Hy (V 4)) : Prop :=
  ShadowYY (fun a => Sliced a.1 ∧ Time a.1 a.2.2.1 ∧
    InitOK a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) (G, p, T, x, y)

abbrev SafeRepair (G F : Hy (Mat 4 4)) : Prop :=
  ShadowYY (fun a => RepairOK a.1 a.2) (G, F)

section

variable {k : Fin 3} {G : Hy (Mat 4 4)} {p : Hy (V 3)} {T : Hy (V 4)}

lemma SafeBeam.slice (h : SafeBeam G p) : ShadowYY Sliced G :=
  h.map Prod.fst (fun _ _ => continuousAt_fst) fun _ => Beam.sliced

lemma SafePatch.beam (h : SafePatch k G p) : SafeBeam G p :=
  h.map id (fun _ _ => continuousAt_id) fun _ a => ⟨a.1, ne_zero_of_patch a.2⟩

lemma SafeObserver.beam (h : SafeObserver G p T) : SafeBeam G p :=
  h.map (fun a => (a.1, a.2.1))
    (fun _ _ => continuousAt_fst.prodMk continuousAt_snd.fst) fun _ => And.left

lemma SafeBeam.of_slice (h : SafeSlice G) (hp : rad p ≐[ybd] 1) : SafeBeam G p :=
  let ⟨_, a, b⟩ := h.shadow
  let ⟨_, c, d⟩ := rad_order_iff.mp hp
  ⟨_, filter_all _ => ⟨¡a, ¡c⟩, b.prod d⟩

lemma SafePatch.of_slice (h : SafeSlice G) (hp : ‖p‖ ≲[ybd] 1) (hk : 1 ≲[ybd] p k) :
    SafePatch k G p := by
  obtain ⟨_, a, b⟩ := h.shadow
  obtain ⟨p₀, d⟩ := NearStd.of_bounded hp
  refine ⟨_, ev_and.mpr ⟨a, ?_⟩, b.prod d⟩
  have h := d.map_const (continuous_apply k)
  rw [ev_not]
  intro e
  have : p k ≺[ybd] 1 := by ugrow [e, (nearAt_real_iff h.std).mp h.near]
  exact this hk

lemma SafePatch.patch (h : SafePatch k G p) : Ev (Patch k G p) :=
  let ⟨_, ha, hn⟩ := h
  hn.ev (.const (fun a => Patch k a.1 a.2))
    (ha.mono fun a => (Spin.patch a.1 a.2).eventually)

end

section
variable [Session] {b : Precision} {W : Work} {G F : Var (Mat 4 4)}
    {p : Var (V 3)} {T x y : Var (V 4)} {e : Var Pair} {k : Fin 3}

local notation "C" => Comp (plan b) W

/-! ## Characteristic data -/

lemma comp_inverse (cG : C G) (h : ∀ [Point], Active W → ShadowYY Sliced G) : C G⁻¹ :=
  cG.mat_inv fun a => (h a).sep (fun g => ‖g.det‖)
    (fun _ _ => continuous_id.matrix_det.norm.continuousAt)
      fun _ hg => norm_ne_zero_iff.mpr hg.det_ne

lemma comp_ham (cG : C G) (cp : C p) (h : ∀ [Point], Active W → ShadowYY Sliced G) :
    C (ham G p) := by
  have i := comp_inverse cG h
  have u : C (id u₀) := comp_single _ .one
  have v := comp_tx .zero cp
  have a := comp_bil i u u
  have z := comp_bil i v u
  refine (z.add (((z.pow 2).sub (a.mul (comp_bil i v v))).sqrt)).div a fun act =>
    (h act).sep (fun g => bil g⁻¹ u₀ u₀)
      (fun _ hg => (continuousAt_id.matrix_inv hg.det_ne).bil continuousAt_const
        continuousAt_const)
      fun _ hg => by simpa [bil] using hg.inv_neg.ne

omit [Session] in
private lemma aff_eq (G p) :
    u₀ ⬝ᵥ (G⁻¹ *ᵥ (tx 0 p - ham G p • u₀)) = aff G p := by
  have e : tx 0 p - ham G p • u₀ = wav G p := by
    ext i; cases i using Fin.cases <;> simp [wav]
  simp [e, aff]

lemma comp_tang (cG : C G) (cp : C p) (h : ∀ [Point], Active W → SafeBeam G p) :
    C (tang G p) := by
  have s : ∀ [Point], Active W → ShadowYY Sliced G := fun a => (h a).slice
  have u : C (id u₀) := comp_single _ .one
  have n := (comp_inverse cG s).mulVec ((comp_tx .zero cp).sub ((comp_ham cG cp s).smul u))
  refine comp_tx .one (comp_sp (((u.dot n).inv ?_).smul n))
  intro _ a
  simpa only [← aff_eq] using! (h a).sep (b := b) (fun x => aff x.1 x.2)
    (fun _ ha => (cd_aff (n := 0) ha.sliced ha.ne).continuousAt)
    fun _ ha => ha.aff_neg.ne

lemma comp_proj (cG : C G) (cp : C p) (cx : C x)
    (h : ∀ [Point], Active W → SafeBeam G p) : C (proj G p x) :=
  cx.sub ((cx.app 0).smul (comp_tang cG cp h))

lemma comp_sent (cG : C G) (cp : C p) (cF : C F) (ce : C e)
    (h : ∀ [Point], Active W → SafeBeam G p) : C (sent G p F e) :=
  .pi_fixed fun i => comp_proj cG cp (cF.mulVec (ce.app i)) h

/-! ## Pairs and frames -/

lemma comp_normal (cG : C G) (cx : C x)
    (h : ∀ [Point], Active W → ShadowYY (fun a => 0 < bil a.1 a.2 a.2) (G, x)) :
    C (normal G x) :=
  ((comp_bil cG cx cx).sqrt.inv fun a =>
    (h a).sep (fun v => Real.sqrt (bil v.1 v.2 v.2))
      (fun _ _ => (continuousAt_fst.bil continuousAt_snd continuousAt_snd).sqrt)
      fun _ hz => (Real.sqrt_pos.mpr hz).ne').smul cx

private def GSOK (a : Mat 4 4 × V 4 × V 4) : Prop :=
  0 < bil a.1 a.2.1 a.2.1 ∧
    0 < bil a.1 (rest a.1 a.2.1 a.2.2) (rest a.1 a.2.1 a.2.2)

private lemma comp_gs (cG : C G) (cx : C x) (cy : C y)
    (h : ∀ [Point], Active W → ShadowYY GSOK (G, x, y)) : C (gs G x y) := by
  have cn := comp_normal cG cx fun a =>
    (h a).map (fun z => (z.1, z.2.1))
      (fun _ _ => continuousAt_fst.prodMk continuousAt_snd.fst) fun _ hz => hz.1
  have cr : C (rest G x y) := cy.sub ((comp_bil cG cy cn).smul cn)
  apply Comp.pi_fixed
  intro i; fin_cases i
  · exact cn
  · exact comp_normal cG cr fun a =>
      (h a).map (fun z => (z.1, rest z.1 z.2.1 z.2.2))
        (fun _ hz => continuousAt_fst.prodMk
          (contDiffAt_rest (m := 0) hz.1 _).continuousAt) fun _ hz => hz.2

lemma comp_std (cG : C G) (cp : C p) (h : ∀ [Point], Active W → SafePatch k G p) :
    C (std k G p) := by
  have ax (j) : C (axis k j p) :=
    comp_tx .zero ((comp_single _ .one).sub (comp_single k ((cp.app j).div (cp.app k)
      fun a => (h a).sep (fun z => z.2 k)
        (fun _ _ => continuousAt_pi.mp continuousAt_snd _) (fun _ hz => hz.2))))
  exact comp_gs cG (ax _) ((cp.app k).smul (ax _)) fun a =>
    (h a).map (fun z => (z.1, axis k (k+1) z.2, z.2 k • axis k (k+2) z.2))
      (fun z hz =>
        let c j := ((contDiffAt_axis (m := 0) hz.2 j).continuousAt.comp
          (x := z) continuousAt_snd)
        continuousAt_fst.prodMk ((c _).prodMk
          ((continuousAt_pi.mp continuousAt_snd k).smul (c _))))
      fun _ hz => gs_sizes hz.1 (axis_trans hz.2 _) ((axis_trans hz.2 _).smul _)
        (vol_axis_pos hz.2).ne'

omit [Session] in
private lemma ct (z : Mat 4 4 × V 3 × V 4) (hz : Beam z.1 z.2.1) :
    ContinuousAt (fun a => tang a.1 a.2.1) z := by
  have c := (hz.cd_tang (m := 0)).continuousAt.comp_of_eq (x := z)
    (continuousAt_fst.prodMk continuousAt_snd.fst) rfl
  exact c

lemma comp_adjust (cG : C G) (cp : C p) (cT : C T) (cx : C x)
    (h : ∀ [Point], Active W → SafeObserver G p T) : C (adjust G p T x) :=
  let ctan := comp_tang cG cp fun a => (h a).beam
  cx.sub (((comp_bil cG cT cx).div (comp_bil cG cT ctan)
    fun a => (h a).sep (fun z => bil z.1 z.2.2 (tang z.1 z.2.1))
      (fun z hz => continuousAt_fst.bil continuousAt_snd.snd (ct z hz.1))
      fun _ hz => (hz.1.freq hz.2).ne).smul ctan)

lemma comp_frame (cG : C G) (cp : C p) (cT : C T) (ce : C e)
    (h : ∀ [Point], Active W → SafeObserver G p T) : C (frame G p T e) := by
  have col (i : Fin 2) := (comp_size cG cT).smul (comp_adjust cG cp cT (ce.app i) h)
  unfold frame
  exact comp_cols cT (col 0) (col 1).neg (comp_adjust cG cp cT cT h).neg

lemma comp_seat (cG : C G) (cp : C p) (cT : C T) (cx : C x)
    (h : ∀ [Point], Active W → SafeObserver G p T) : C (seat G p T x) := by
  have hb : ∀ [Point], Active W → SafeBeam G p := fun a => (h a).beam
  have ctan := comp_tang cG cp hb
  unfold seat
  exact comp_proj cG cp (cx.sub (((comp_bil cG ctan cx).div (comp_bil cG ctan cT)
    fun a => (h a).sep (fun z => bil z.1 (tang z.1 z.2.1) z.2.2)
      (fun z hz => continuousAt_fst.bil (ct z hz.1) continuousAt_snd.snd)
      fun _ hz => (hz.1.freq' hz.2).ne).smul cT)) hb

lemma comp_init (cG : C G) (cp : C p) (cT : C T) (cx : C x) (cy : C y)
    (h : ∀ [Point], Active W → SafeInit G p T x y) : C (init G p T x y) := by
  have ho : ∀ [Point], Active W → SafeObserver G p T := fun a =>
    (h a).map (fun z => (z.1, z.2.1, z.2.2.1))
      (fun _ _ => continuousAt_fst.prodMk
        (continuousAt_snd.fst.prodMk continuousAt_snd.snd.fst))
      fun _ hz => ⟨⟨hz.1, hz.2.2.ne⟩, hz.2.1⟩
  unfold init
  refine comp_gs cG (comp_seat cG cp cT cx ho) (comp_seat cG cp cT cy ho) fun a =>
    (h a).map (fun z => (z.1, seat z.1 z.2.1 z.2.2.1 z.2.2.2.1,
        seat z.1 z.2.1 z.2.2.1 z.2.2.2.2))
      (fun z hz => ?_)
      fun z hz =>
        let b : Beam z.1 z.2.1 := ⟨hz.1, hz.2.2.ne⟩
        gs_sizes hz.1 (b.trans_seat hz.2.1 _) (b.trans_seat hz.2.1 _) hz.2.2.ne'
  have b : Beam z.1 z.2.1 := ⟨hz.1, hz.2.2.ne⟩
  have c w := (b.cd_seat (n := 0) hz.2.1 w).continuousAt
  have d := continuousAt_snd (p := z)
  have e := (c _).comp_of_eq (continuousAt_fst.prodMk (d.fst.prodMk
    (d.snd.fst.prodMk d.snd.snd.fst))) rfl
  have f := (c _).comp_of_eq (continuousAt_fst.prodMk (d.fst.prodMk
    (d.snd.fst.prodMk d.snd.snd.snd))) rfl
  have t := continuousAt_fst.prodMk (e.prodMk f)
  exact t

lemma comp_repair (cG : C G) (cF : C F)
    (h : ∀ [Point], Active W → SafeRepair G F) : C (repair G F) := by
  have co : ∀ [Point], Active W → SafeObserver (pull G F) pilot (id u₀) := fun a =>
    (h a).map (fun z => (pull z.1 z.2, pilot, u₀))
      (fun _ _ => (continuousAt_fst.pull continuousAt_snd).prodMk continuousAt_const)
      fun _ hz => ⟨⟨hz.sliced, pilot_ne⟩, hz.time_pull⟩
  have ca : ∀ [Point], Active W → SafePatch 2 (pull G F) pilot := fun a =>
    (h a).map (fun z => (pull z.1 z.2, pilot))
      (fun _ _ => (continuousAt_fst.pull continuousAt_snd).prodMk continuousAt_const)
      fun _ hz => ⟨hz.sliced, pilot_two⟩
  have p := comp_pull cG cF
  simp only [repair]
  exact cF.mat_mul (comp_frame p comp_pilot (comp_single _ .one) (comp_std p comp_pilot ca) co)

/-! ## Connection and turn -/

local notation "Jet" => V 4 →L[ℝ] Mat 4 4

variable {D : Var (Jet)}

lemma comp_kick (cG : C G) (cp : C p)
    (cd : ∀ v : Var (V 4), C v → C (D v))
    (h : ∀ [Point], Active W → SafeBeam G p) : C (kick G D p) := by
  unfold kick
  apply Comp.pi_fixed; intro i
  exact (ShadowYY.comp_fderiv (R := fun a : Mat 4 4 × V 3 => Beam a.1 a.2) (fun z => ham z.1 z.2)
    (fun _ hz => cd_ham hz.sliced hz.ne)
    (fun _ cz hz => comp_ham cz.fst cz.snd fun a => SafeBeam.slice (hz a))
    (cG.pair cp) h ((cd _ (comp_single i.succ .one)).pair .zero)).neg

lemma comp_connection (cG : C G)
    (cd : ∀ v : Var (V 4), C v → C (D v))
    (cx : C x) (cy : C y) (h : ∀ [Point], Active W → ShadowYY Sliced G) :
    C (connection G D x y) := by
  have u : C (2⁻¹ : Var ℝ) := by
    simpa only [Rat.cast_inv, Rat.cast_ofNat] using Comp.rat (P := plan b) (W := W) (2⁻¹)
  have a (i : Fin 4) := cd _ (comp_single i .one)
  apply Comp.pi_fixed
  intro i
  unfold connection
  refine .sum_univ _ fun j => .sum_univ _ fun k => ?_
  refine Comp.mul (?_ : C _) (cy.app k)
  refine Comp.mul (?_ : C _) (cx.app j)
  refine Comp.mul u (.sum_univ _ fun l => ?_)
  exact ((comp_inverse cG h).entry i l).mul
    ((((a j).entry k l).add ((a k).entry j l)).sub ((a l).entry j k))

omit [Session] in
lemma turnJet_formula {G : Mat 4 4} {p : V 3} (h : Patch k G p) (D : Jet) :
    turnJet k G D p =
      bil G (fderiv ℝ (fun x => std k x.1 x.2 1) (G, p) (D (tang G p), kick G D p) +
        connection G D (tang G p) (std k G p 1)) (std k G p 0) := by
  let g : Met := fun v => G + D v
  have d : HasFDerivAt g D 0 := D.hasFDerivAt.const_add G
  have e : g 0 = G := by simp [g]
  have h : Patch k (g 0) p := e.symm ▸ h
  change turn k g 0 p = _
  rw [turn, force_eq_kick d.differentiableAt (h.ham.differentiableAt (by simp)),
      ← connection_jet, d.fderiv, e]

lemma comp_turnJet (cG : C G) (cp : C p)
    (cd : ∀ v : Var (V 4), C v → C (D v))
    (h : ∀ [Point], Active W → SafePatch k G p) :
    C (turnJet k G D p) := by
  have hb : ∀ [Point], Active W → SafeBeam G p := fun a => (h a).beam
  have cs := comp_std cG cp h
  have ct := comp_tang cG cp hb
  have f := ShadowYY.comp_fderiv (R := fun a : Mat 4 4 × V 3 => Sliced a.1 ∧ a.2 k ≠ 0)
    (fun x => std k x.1 x.2 1)
    (fun _ hz => contDiffAt_pi.mp (contDiffAt_std hz.1 hz.2) _)
    (fun _ cz hz => (comp_std cz.fst cz.snd hz).app 1)
    (cG.pair cp) h ((cd _ ct).pair (comp_kick cG cp cd hb))
  have conn := comp_connection cG cd ct (cs.app 1) fun a => (hb a).slice
  exact (comp_bil cG (f.add conn) (cs.app 0)).congr
    (.of fun a => (h a).patch.mono fun hp => (turnJet_formula hp _).symm)

/-! ## Parallel transport along a short ray -/

section

variable [ExecRayAPI] {g : Var Met} {s t : Var ℝ} {a : Var Phase}
    (h : ExecFlight b W g s a t)
include h

lemma comp_event : C (event g s a t - tx s 0) := by
  simpa only [event, ← tx_sub, sub_zero] using comp_tx h.duration h.comp_ray.fst

lemma comp_metric : C (g (event g s a t)) :=
  h.metric .rfl _ (comp_event h) fun _ => .at_time (.of_forall right_mem_uIcc)

lemma comp_coeff : C (coeff g s a t) := by
  have beam : ∀ [Point], Active W → SafeBeam (g (event g s a t)) (momentum g s a t) :=
    fun act => .of_slice
      ((h.tight act).safe _ (.at_time (.of_forall right_mem_uIcc))).slice
      (h.tight act).final_order
  have ct := comp_tang (comp_metric h) h.comp_ray.snd beam
  unfold coeff parCoeff
  simp only [← connection_jet]
  exact .matrix_fixed fun i j =>
    ((comp_connection (comp_metric h) (fun _ cv =>
      h.comp_gradient (comp_event h) (fun _ => .at_time (.of_forall right_mem_uIcc)) cv)
      ct (comp_single j .one) fun act => (beam act).slice).app i).neg

end
end

section

variable {g : Hy Met} {s t : Hy ℝ} {a : Hy Phase}

local notation "J" => JetAt ybd 1 1

private lemma jet_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → E)} {v : Hy E} {t : Hy ℝ}
    (c : Ev (ContDiffAt ℝ 1 f t)) (d : Ev (HasDerivAt f v t))
    (fv : ‖f t‖ ≲[ybd] 1) (dv : ‖v‖ ≲[ybd] 1) : J f t := by
  refine JetAt.of_bound (fv.max dv) (filter_all _ => ⟨by simpa using ¡c, by
    rw [jnorm_succ', jnorm_zero, ← norm_deriv_eq_norm_fderiv, (¡d).deriv]⟩)

private lemma cpow : Budget.PowClosed ybd 1 := .const _

lemma coeff_jet [ShortRayAPI] (h : RayTight g s a t) : J (coeff g s a) t := by
  let z : Hy (ℝ → V 4) := event g s a
  let p : Hy (ℝ → V 3) := momentum g s a
  have hs := h.safe (z t) (.at_time (.of_forall right_mem_uIcc))
  have hb := SafeBeam.of_slice hs.slice h.final_order
  obtain ⟨w, hb, hn⟩ := hb
  have cd : Ev (ContDiffAt ℝ 1 (ray g s a) t) :=
    h.lives.mono fun l =>
      l.cd1.comp (f := fun u => (s, a, u)) t
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have ej : J (fun r => z r - z t) t :=
    jet_one (cd.mono fun c => (contDiffAt_id.tx c.fst).sub (contDiffAt_const (c := z t)))
      (v := tang (g (z t)) (p t)) (h.lives.mono fun l => l.base_deriv.sub_const (z t))
      (by simp only [sub_self, norm_zero]; exact .zero)
      (hn.map (.const (fun w : Mat 4 4 × V 3 => tang w.1 w.2))
        (hb.mono fun h => (h.cd_tang (m := 0)).continuousAt)).bound_norm
  have pj : J p t := jet_one (v := (field g (t, ray g s a t)).2) (cd.mono fun c => c.snd)
    (h.lives.mono fun l => l.deriv.snd)
    hn.snd.bound_norm (hs.field_jet (t := t) (x := (ray g s a t).1) h.final_order).snd.val
  have gj : J g (z t) := hs.jet.of_le (.of_forall (by intro; decide))
  have dj : J (fderiv ℝ g) (z t) := hs.jet.fderiv
  obtain ⟨D, hd⟩ := NearStd.of_bounded dj.val
  let F (y : Mat 4 4 × (V 4 →L[ℝ] Mat 4 4) × V 3) : Mat 4 4 :=
    Matrix.of fun i j => -connection y.1 y.2.1 (tang y.1 y.2.2) (Pi.single j 1) i
  have jf := ((hn.fst.prod (hd.prod hn.snd)).nearJet (.const 1) (.const F)
    (hb.mono fun hv => cd_coeffJet hv.sliced hv.ne D)).jet
  have v := ((gj.comp_centered (f := z) ej cpow).prodMk
    ((dj.comp_centered (f := z) ej cpow).prodMk pj)).comp_left jf cpow
  exact v

private abbrev mm : Mat 4 4 →L[ℝ] Mat 4 4 →L[ℝ] Mat 4 4 := matrixMulB

private lemma par_bound_of_coeff {g : Met} {s t : ℝ} {a : Phase}
    (h : Lives g s a t) {K : ℝ} (b : ∀ u ∈ uIcc s t, ‖mm (coeff g s a u)‖ ≤ K) :
    ‖par g s a t‖ ≤ ‖(1 : Mat 4 4)‖ * Real.exp (K * |t-s|) := by
  rw [← gronwallBound_ε0]
  exact norm_le_gronwall
    (fun u hu => (par_deriv (h.sub hu)).hasDerivWithinAt) (by simp)
    fun u hu => (mm (coeff g s a u) |>.le_opNorm _).trans
      (by rw [add_zero]; exact mul_le_mul_of_nonneg_right (b u hu) (norm_nonneg _))

lemma par_bound [ShortRayAPI] (h : RayTight g s a t) : ‖par g s a t‖ ≲[ybd] 1 := by
  obtain ⟨K, hK, _, hb⟩ := Budget.uniform ybd (fun u => u ∈ uIcc s t)
    (fun u => ‖mm (coeff g s a u)‖) (fun _ => 1)
    (fun _ hu => ((coeff_jet (h.restrict hu)).map mm).val)
  simp only [abs_norm, abs_one, mul_one] at hb
  have v : ‖K * |t - s|‖ ≲[ybd] 1 := by ugrow [(Budget.bound_one _).mpr hK, h.short]
  obtain ⟨_, d⟩ := NearStd.of_bounded v
  have b := h.lives.and hb |>.mono fun ⟨hl, k⟩ => par_bound_of_coeff hl k
  ugrow [b, (d.map_const Real.continuous_exp).bound]

private lemma rhs_jet [ShortRayAPI] (h : RayTight g s a t) {X : Hy (Mat 4 4)}
    (hx : ‖X - par g s a t‖ ≺[ybd] 1) :
    J (fun y => coeff g s a y.1 * y.2) (t, X) := by
  have b : ‖X‖ ≲[ybd] 1 := by
    have e : Ev (‖X‖ ≤ ‖X - par g s a t‖ + ‖par g s a t‖) :=
      .of_forall (norm_le_norm_sub_add _ _)
    ugrow [e, hx, par_bound h]
  have d : J Prod.snd (t, X) := .of_clm (L := ContinuousLinearMap.snd ℝ ℝ (Mat 4 4)) (.const _) b
  have dt : J (fun x => x.1 - t) (t, X) := by
    refine JetAt.of_hasFDerivAt (k := 0) (.const (c := ContinuousLinearMap.fst ℝ ℝ (Mat 4 4))
      (.const _)) (by simp only [sub_self, norm_zero]; exact .zero) ?_
    exact .of_forall (Eventually.of_forall fun _ => (hasFDerivAt_fst ..).sub_const _)
  have c := (coeff_jet h).comp_centered (f := Prod.fst) (x := (t, X)) dt cpow
  have v := c.bilinear mm d cpow
  simp only [one_mul] at v
  exact v

end

section

variable [Session] [ShortRayAPI] [ExecRayAPI] {b : Precision} {W : Work}
    {g : Var Met} {s t : Var ℝ} {a : Var Phase}
    (h : ExecFlight b W g s a t)

include h

lemma comp_par : Comp (plan b) W (par g s a t) := by
  refine Comp.ode_jet (plan b) (k := YY) (s := s) YY_le_TicketLvl (par g s a)
    (fun y => coeff g s a y.1 * y.2) ?_ h.duration (fun act => (h.tight act).short)
    ?_ ?_ ?_
  · simp only [par_self]
    apply Comp.matrix_fixed
    intro i j; simp only [Matrix.one_apply]; split_ifs
    · exact .one
    · exact .zero
  · exact .of fun act => (h.tight act).lives.mono fun hl _ hu =>
      (par_deriv (hl.sub hu)).hasDerivWithinAt
  · exact fun act _ _ hu => rhs_jet ((h.tight act).restrict hu)
  · exact fun _ r _ _ cu cX hu _ =>
      (comp_coeff ((h.mono r).restrict cu (fun act => hu.ev act))).mat_mul cX

lemma comp_move {x : Var (V 4)} (cx : Comp (plan b) W x) :
    Comp (plan b) W (move g s a t x) := by
  unfold move
  exact comp_proj (comp_metric h) h.comp_ray.snd ((comp_par h).mulVec cx) fun act =>
    .of_slice ((h.tight act).safe _ (.at_time (.of_forall right_mem_uIcc))).slice
      (h.tight act).final_order

lemma comp_moved {e : Var Pair} (ce : Comp (plan b) W e) :
    Comp (plan b) W (moved g s a t e) :=
  .pi_fixed fun i => comp_move h (ce.app i)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin
