module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment.TrialSetup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureSmoothTopology
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEinstein
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Spacetime to data to spacetime: supplying the trial experiments

For the trial experiment (An2–An3):
* Data coordinates (`D`) computed from a spacetime metric at the seam,
  and their first variation.
* Decoding data to Cauchy fields (including the gauge covector as input).
* Constraint residuals as a smooth function of the setting, spacetime metric,
  and spacetime residuals at the seam point.
* Smooth little-o comparisons and thus the solution/tracking principle
  (`Stage.Comparison.solve`).
* Setting up experiments near Minkowski space, assembling the solution family
  for each and thus proving `supply`.

The proof uses An3's strategy (our tracking formulation takes the place of a
separate differentiability and linearized-solution argument). `Comparison`
may be thought of as testing an oscillatory variation supported in a post-side
tube, built into a candidate spacetime tensor. In the candidate's constraint
residual, replace the spacetime errors by the old ones at tiny cost by smooth
projection. This recovers the OLD constraint residual: off the tube nothing
changed; on it the old errors vanish. With this exact-old trick and
`Seed.sharp` (directed solver estimate), the data comparison with the new
control survives correcting the constraints. The Cauchy decoder respects
this comparison even though the test variation did not necessarily preserve
lapse-shift or solve the gauge condition exactly. Wave evolution tracks on
smaller slabs; uniqueness upgrades to any existing run on the full open slab.

Here one often only has metric nondegeneracy at the seam and not the whole open
slab (e.g. while using an approximate solution).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Constraint PDE PDE.Ein
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {I : Set ℝ} {g h : Grid} {σ : V 4 → Settings}
    {ι : Type} {l : Filter ι} {t : ι → ℝ}

local notation "M" => Mat 4 4

/-! ## Computing data -/

abbrev Jet := M × (Fin 3 → M) × M

def jet (g : Grid) (x : V 3) : Jet :=
  (seam g x, grad (seam g) x, dot g x)

def rawJet (j : Jet) :=
  (sliceMetric j.1, kJet j.1 j.2.1 j.2.2)

def forms (g : Grid) : Pair := fun x => rawJet (jet g x)

def readJet (j : Jet) : Control := (enc (rawJet j), j.1 0)

/-- Free data coordinates on the seam (see `Control`). -/
def D (g : Grid) : Dial := fun x => readJet (jet g x)

def dD (g h : Grid) : Dial := fun x => fderiv ℝ readJet (jet g x) (jet h x)

theorem OnSeam.jet_regular (hg : OnSeam g) : Regular (jet g) :=
  hg.reg.prodMk (hg.reg.grad.prodMk hg.reg_dot)

@[elab_without_expected_type]
theorem tends_jet {f : ι → Grid} (h0 : 0 ∈ I) (hf : TendsCOn ∞ l f g (slab I)) :
    TendsCOn ∞ l (fun i => jet (f i)) (jet g) univ := by
  intro x hx
  have hs := tends_seam h0 hf x hx
  exact hs.prodMk ((tends_grad hs).prodMk
    (tends_seam h0 (fun y hy => tends_pd (hf y hy) 0) x hx))

section
variable [CauchyAPI]

theorem cd_raw {j : Jet} (h : Sliced j.1) : ContDiffAt ℝ ∞ rawJet j :=
  contDiffAt_id.fst.sliceMetric.prodMk (CauchyAPI.contDiffAt_kJet h)

theorem OnSeam.forms_regular (hg : OnSeam g) : Regular (forms g) :=
  hg.jet_regular.post _ (fun x => cd_raw (hg.sliced x))

theorem OnSeam.forms_valid (hg : OnSeam g) : Constraint.Valid (forms g) := by
  refine ⟨fun x => ⟨?_, CauchyAPI.isSymm_dataK (seam g) (H := dot g) (x := x) (hg.dot_symm x)⟩,
    fun x => (hg.sliced x).sliceMetric_posDef⟩
  exact (hg.sliced x).sliceMetric_posDef.isHermitian

theorem OnSeam.D_valid (hg : OnSeam g) : Constraint.Valid (pair (D g)) :=
  Change.encode_valid hg.forms_valid

variable [Change.API]

theorem cd_read {j : Jet} (h : Sliced j.1) : ContDiffAt ℝ ∞ readJet j := by
  have he := Change.API.enc (z := rawJet j) h.sliceMetric_posDef.det_pos
  refine (he.comp j (cd_raw h)).prodMk ?_
  fun_prop

theorem OnSeam.D_regular (hg : OnSeam g) : Regular (D g) :=
  hg.jet_regular.post _ (fun x => cd_read (hg.sliced x))

@[elab_without_expected_type]
theorem tends_D {f : ι → Grid} (h0 : 0 ∈ I) (hg : OnSeam g)
    (hf : TendsCOn ∞ l f g (slab I)) :
    TendsCOn ∞ l (fun i => D (f i)) (D g) univ :=
  fun x hx => (tends_jet h0 hf x hx).post (cd_read (hg.sliced x))

end

/-! ### First variation -/

theorem jet_add (h0 : 0 ∈ I) (hg : Field I g) (hh : Field I h) (s : ℝ) (x : V 3) :
    jet (g + s • h) x = jet g x + s • jet h x := by
  have ha := (hg.cd _ (seam_mem h0 x)).differentiableAt (by simp)
  have hb := (hh.cd _ (seam_mem h0 x)).differentiableAt (by simp)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    change pd j (seam g + s • seam h) x = pd j (seam g) x + s • pd j (seam h) x
    have ht := cd_tx.differentiable (by simp) x
    have h₁ : DifferentiableAt ℝ (seam g) x := ha.comp x ht
    have h₂ : DifferentiableAt ℝ (seam h) x := hb.comp x ht
    rw [pd_add h₁ (h₂.const_smul s), pd_const_smul]
  · change pd 0 _ _ = pd 0 g (tx 0 x) + s • pd 0 h (tx 0 x)
    rw [pd_add ha (hb.const_smul s), pd_const_smul]

@[elab_without_expected_type]
theorem tends_add_smul {f : ι → Grid} (hf : TendsCOn ∞ l f g (slab I))
    (hh : Field I h) (ht : Tendsto t l (𝓝 0)) :
    TendsCOn ∞ l (fun i => f i + t i • h) g (slab I) := by
  intro x hx
  have H := (hf x hx).add ((tendsCAt_const ht).smul (hh.tends x hx))
  simp only [zero_smul, add_zero] at H
  exact H

theorem slope_D [CauchyAPI] [Change.API] {f : ι → Grid} (h0 : 0 ∈ I) (hg : OnSeam g)
    (hf : TendsCOn ∞ l f g (slab I)) (hf' : ∀ᶠ i in l, Field I (f i))
    (hh : Field I h) (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ i in l, t i ≠ 0) :
    TendsCOn ∞ l (fun i => (t i)⁻¹ • (D (f i + t i • h) - D (f i))) (dD g h) univ := by
  intro x hx
  refine (tends_jet h0 hf x hx).smul_sub_post (c := fun i => (t i)⁻¹) (d := jet h)
    (tends_jet h0 (tends_add_smul hf hh ht) x hx)
    ?_ (cd_read (hg.sliced x)).tendsCAt (by simp) (by simp)
  refine (tends_jet h0 hh.tends x hx).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually (hf'.and hn)] with z hz
  rw [jet_add h0 hz.1 hh, add_sub_cancel_left, inv_smul_smul₀ hz.2]

theorem grad_zero {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : V n) : grad (0 : V n → E) x = 0 := funext fun _ => pd_zero

theorem jet_zero {x : V 3} (hh : h =ᶠ[𝓝 (tx 0 x)] 0) : jet h x = 0 := by
  have hs : seam h =ᶠ[𝓝 x] 0 := hh.comp_tendsto cd_tx.continuous.continuousAt
  exact Prod.ext hh.eq_of_nhds (Prod.ext ((grad_congr hs).trans (grad_zero _))
    (congrFun ((grad_congr hh).trans (grad_zero _)) 0))

theorem dD_zero (g : Grid) {x : V 3} (hh : h =ᶠ[𝓝 (tx 0 x)] 0) : dD g h x = 0 := by
  rw [dD, jet_zero hh, map_zero]

theorem allowed_dD [CauchyAPI] [Change.API] (ho : IsOpen I) (h0 : 0 ∈ I) (hg : Sound I g)
    (hh : Field I h) (hs : ∀ x ∉ strip 0, h =ᶠ[𝓝 (tx 0 x)] 0) :
    Allowed (dD g h) := by
  have hgs := hg.onSeam ho h0
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine Allowed.closed ?_ (slope_D h0 hgs hg.tends (.of_forall fun _ => hg.toField) hh ht
    eventually_mem_nhdsWithin)
  filter_upwards [eventually_onSeam ho h0 (tends_add_smul hg.tends hh ht) hgs
    (.of_forall fun t => hg.add_smul hh t)] with t ht
  refine Allowed.smul ⟨ht.D_regular.sub hgs.D_regular,
    ht.D_valid.1.sub hgs.D_valid.1, fun x hx => ?_⟩ _
  rw [Pi.sub_apply, D, D, jet_add h0 hg.toField hh, jet_zero (hs x hx), smul_zero, add_zero,
    sub_self]

/-! ## Decoding -/

def pos (b : Dial) (x : V 3) : M :=
  assemble (b x).2 (decode (pair b) x).1

def vel (σ : V 4 → Settings) (b : Dial) (c : V 3 → V 4) :=
  velocity (seam σ) (pos b) (snd (decode (pair b))) c

/-- Good data coordinates. -/
structure Good (b : Dial) : Prop where
  regular : Regular b
  valid : Constraint.Valid (pair b)
  sliced : ∀ x, Sliced (pos b x)

variable {b : Dial} {c : V 3 → V 4}

/-! ### Inverse identities -/

section
variable [CauchyAPI]

namespace OnSeam

theorem decode_D (hg : OnSeam g) : decode (pair (D g)) = forms g :=
  Change.decode_encode hg.forms_valid

theorem pos_D (hg : OnSeam g) : pos (D g) = seam g := by
  funext x
  rw [pos, hg.decode_D]
  exact CauchyAPI.assemble_sliceMetric (hg.sliced x).isSymm

theorem D_good [Change.API] (hg : OnSeam g) : Good (D g) := by
  refine ⟨hg.D_regular, hg.D_valid, ?_⟩
  rw [hg.pos_D]
  exact hg.sliced

theorem seam_C (hg : OnSeam g) (σ : V 4 → Settings) :
    seam (C σ g) = dataC (seam σ) (seam g) (dot g) :=
  funext fun x => (CauchyAPI.dataC_slice σ (hg.d x)).symm

theorem vel_D (hg : OnSeam g) (σ : V 4 → Settings) :
    vel σ (D g) (seam (C σ g)) = dot g := by
  rw [vel, hg.pos_D, hg.decode_D, hg.seam_C]
  exact funext fun x => CauchyAPI.velocity_data _ (hg.sliced x) (hg.dot_symm x)

end OnSeam

theorem Good.recover (hb : Good b) (hg : OnSeam g)
    (hp : seam g = pos b) (hv : dot g = vel σ b c) : D g = b ∧ seam (C σ g) = c := by
  have hf : forms g = decode (pair b) := by
    funext x
    change (dataH (seam g) x, dataK (seam g) (dot g) x) = _
    rw [hp, hv, vel, CauchyAPI.dataK_velocity _ _ _ (hb.sliced x), dataH, pos,
      CauchyAPI.sliceMetric_assemble]
    rfl
  constructor
  · funext x
    change (encode (forms g) x, seam g x 0) = _
    rw [hf, Change.encode_decode hb.valid, hp, pos, CauchyAPI.assemble_zero]
    rfl
  · rw [hg.seam_C, hp, hv]
    exact funext fun x => CauchyAPI.dataC_velocity _ _ _ (hb.sliced x)

/-- Agreement to first order. -/
theorem OnSeam.agree (hg : OnSeam g) (hh : OnSeam h) {U : Set (V 3)} (ho : IsOpen U)
    (hd : EqOn (D g) (D h) U) (hc : seam (C σ g) = seam (C σ h))
    {x} (hx : x ∈ closure U) :
    g (tx 0 x) = h (tx 0 x) ∧ grad g (tx 0 x) = grad h (tx 0 x) := by
  have he : EqOn (decode (pair (D g))) (decode (pair (D h))) U :=
    fun _ hy => congrArg (fun v : Control => dec v.1) (hd hy)
  have hp : EqOn (pos (D g)) (pos (D h)) U := by
    intro y hy
    rw [pos, pos, hd hy, he hy]
  refine hg.same hh ho ?_ ?_ hx
  · rwa [← hg.pos_D, ← hh.pos_D]
  · rw [← hg.vel_D σ, ← hh.vel_D σ, hc]
    intro y hy
    exact CauchyAPI.velocity_congr rfl (hp.eventuallyEq_of_mem (ho.mem_nhds hy))
      (congrArg Prod.snd (he hy)) rfl

end

/-! ### Regularity and smooth comparison -/

theorem pos_symm [CauchyAPI] (hb : Constraint.Valid (pair b)) (x : V 3) :
    (pos b x).IsSymm :=
  CauchyAPI.isSymm_assemble _ (((Change.decode_valid hb).1 x).1)

theorem Good.vel_symm [CauchyAPI] (hb : Good b) (σ : V 4 → Settings) (c : V 3 → V 4)
    (x : V 3) : (vel σ b c x).IsSymm :=
  CauchyAPI.isSymm_velocity _ _ (k := snd _) _ (((Change.decode_valid hb.valid).1 x).2)

section

variable [CauchyAPI] [Change.API]

private def place (v : Control) : M := assemble v.2 (dec v.1).1

private theorem cd_place (hb : Constraint.Valid (pair b)) (x : V 3) :
    ContDiffAt ℝ ∞ place (b x) := by
  have hd := (Change.API.dec (z := (b x).1) (hb.2 x).det_pos).comp (b x) contDiffAt_id.fst
  exact CauchyAPI.contDiff_assemble.contDiffAt.comp _ (contDiffAt_id.snd.prodMk hd.fst)

theorem Good.pos_regular (hb : Good b) : Regular (pos b) :=
  hb.regular.post place (cd_place hb.valid)

@[elab_without_expected_type]
theorem Match.position {a a' : ι → Dial} (h : Match l t a a' b univ) (hb : Good b) :
    Match l t (fun i => pos (a i)) (fun i => pos (a' i)) (pos b) univ :=
  h.post place (fun x _ => cd_place hb.valid x)

theorem eventually_good {a : ι → Dial} (hb : Good b) (ht : TendsCOn ∞ l a b univ)
    (ha : ∀ᶠ i in l, Regular (a i) ∧ IsSymm (pair (a i))) :
    ∀ᶠ i in l, Good (a i) := by
  have hv : ∀ᶠ i in l, Constraint.Valid (pair (a i)) :=
    eventually_valid hb.valid (fun x hx => (ht x hx).fst)
      (ha.mono fun _ hi => ⟨hi.1.fst.per, hi.2⟩)
  have hp : TendsCOn ∞ l (fun i => pos (a i)) (pos b) univ :=
    fun x hx => (ht x hx).post (cd_place hb.valid x)
  have hs := eventually_sliced_pair hp hb.sliced ((ha.and hv).mono fun _ hi =>
    ⟨hi.1.1.per.comp place, pos_symm hi.2⟩)
  filter_upwards [ha, hv, hs] with _ hr hv hs using ⟨hr.1, hv, hs⟩

private def kpart (v : Control) := (dec v.1).2

omit [CauchyAPI] in
private theorem cd_kpart (hb : Good b) (x : V 3) : ContDiffAt ℝ ∞ kpart (b x) :=
  ((Change.API.dec (z := (b x).1) (hb.valid.2 x).det_pos).comp _ contDiffAt_id.fst).snd

private def speed (z : Settings × M × (Fin 3 → M) × Mat 3 3 × V 4) :=
  velocityJet z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem Good.vel_regular (hb : Good b) (hs : Regular (seam σ)) (hc : Regular c) :
    Regular (vel σ b c) := by
  have hp := hb.pos_regular
  have hk := hb.regular.post kpart (cd_kpart hb)
  exact (hs.prodMk (hp.prodMk (hp.grad.prodMk (hk.prodMk hc)))).post speed
    (fun x => CauchyAPI.contDiffAt_velocityJet (hb.sliced x))

@[elab_without_expected_type]
theorem Match.velocity {a a' : ι → Dial} {d d'} (h : Match l t a a' b univ) (hb : Good b)
    (hs : Regular (seam σ)) (hd : Match l t d d' c univ) :
    Match l t (fun i => vel σ (a i) (d i)) (fun i => vel σ (a' i) (d' i)) (vel σ b c) univ := by
  have hp := h.position hb
  have hk := h.post kpart (fun x _ => cd_kpart hb x)
  have hall := (Match.refl hs.tends).prodMk (hp.prodMk (hp.grad.prodMk (hk.prodMk hd)))
  exact hall.post speed (fun x _ => CauchyAPI.contDiffAt_velocityJet (hb.sliced x))

end

/-! ## Constraint projection -/

def R (Λ : ℝ) (σ : V 4 → Settings) (g : Grid) (x : V 4) :=
  (FΛ Λ σ g x, C σ g x)

abbrev Errors := M × V 4 × (Fin 4 → V 4)

def errors (Λ : ℝ) (σ : V 4 → Settings) (g : Grid) (x : V 4) : Errors :=
  (FΛ Λ σ g x, C σ g x, grad (C σ g) x)

def reverse (a r : M) : M :=
  r - (2⁻¹ * ∑ i, ∑ j, a⁻¹ i j * r i j) • a

def project (a e : M) : ℝ × V 3 :=
  let h := sliceMetric a
  let n := sliceNormal a
  (-h.det * (2 * bil e n n),
    h⁻¹ *ᵥ (fun i => bil e n (Pi.single i.succ 1)))

/-- Errors to constraint residuals. -/
def asConstraint (z : Settings × M × Errors) : ℝ × V 3 :=
  project z.2.1 (reverse z.2.1 (ricExpr z.1 z.2.1 z.2.2.2.1 z.2.2.2.2 z.2.2.1))

theorem asConstraint_zero (s : Settings) (a : M) : asConstraint (s, a, 0) = 0 := by
  have he (v w : V 4) : bil 0 v w = 0 := by simp [bil]
  have hr : ricExpr s a 0 0 0 = 0 := by
    rw [ricExpr, feed_zero, symGrad_linear.map_zero, smul_zero, sub_zero, sub_zero]
  change project a (reverse a (ricExpr s a 0 0 0)) = _
  simp [hr, reverse, project, he]
  exact Matrix.mulVec_zero _

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a r : E → M} {x : E}

private theorem cd_reverse (ha : ContDiffAt ℝ ∞ a x) (hr : ContDiffAt ℝ ∞ r x)
    (hs : Sliced (a x)) : ContDiffAt ℝ ∞ (fun y => reverse (a y) (r y)) x := by
  have hi := ha.matrix_inv hs.det_ne
  exact hr.sub ((contDiffAt_const.mul (.sum fun i _ => .sum fun j _ =>
    (hi.matrix_elem i j).mul (hr.matrix_elem i j))).smul ha)

private theorem cd_project (ha : ContDiffAt ℝ ∞ a x) (hr : ContDiffAt ℝ ∞ r x)
    (hs : Sliced (a x)) : ContDiffAt ℝ ∞ (fun y => project (a y) (r y)) x := by
  have hh := ha.sliceMetric
  have hn := ha.sliceNormal hs
  exact (hh.matrix_det.neg.mul (contDiffAt_const.mul (hr.bil hn hn))).prodMk
    ((hh.matrix_inv hs.sliceMetric_posDef.det_pos.ne').matrix_mulVec
      (contDiffAt_pi.mpr fun _ => hr.bil hn contDiffAt_const))
end

theorem cd_asConstraint {z} (hs : Sliced z.2.1) :
    ContDiffAt ℝ ∞ asConstraint z := by
  have hz : ContDiffAt ℝ ∞ id z := contDiffAt_id
  have ha := hz.snd.fst
  have e := hz.snd.snd
  exact cd_project ha (cd_reverse ha
    (((symGrad_cd e.snd.snd).sub (feed_cd hz.fst ha e.snd.fst hs.det_ne)).sub
      ((contDiffAt_const (c := (1/2 : ℝ))).smul e.fst)) hs) hs

section
variable [CauchyAPI] [Change.API]
namespace OnSeam

theorem Φ_forms (hg : OnSeam g) (Λ : ℝ) :
    Φ Λ (pair (D g)) = Res Λ (forms g) := by
  obtain ⟨_, ha⟩ := hg.forms_regular.pair_ball 6
  exact (Change.API.identity Λ hg.forms_valid ha).symm

theorem Φ_project (hg : OnSeam g) (Λ : ℝ) (x : V 3) :
    Φ Λ (pair (D g)) x =
      project (seam g x) (Coord.einstein g (tx 0 x) + Λ • g (tx 0 x)) := by
  obtain ⟨hc, hm⟩ := CauchyAPI.gcΛ Λ ((hg.metric x).of_le (by decide)) (hg.sliced x)
  rw [hg.Φ_forms]
  exact Prod.ext (congrArg (-(dataH (seam g) x).det * ·) hc)
    (congrArg ((dataH (seam g) x)⁻¹ *ᵥ ·) (funext hm))

theorem Φ_asConstraint [Reduction] (hg : OnSeam g) (Λ : ℝ) (x : V 3)
    (hs : ContDiffAt ℝ ∞ σ (tx 0 x)) :
    Φ Λ (pair (D g)) x =
      asConstraint (seam σ x, seam g x, seam (errors Λ σ g) x) := by
  rw [hg.Φ_project, (hg.metric x).einstein_add_smul Λ,
    ricci_sub_eq Λ (hs.of_le (by decide)) ((hg.metric x).of_le (by decide))]
  rfl

theorem Φ_of_errors [Reduction] (hg : OnSeam g) (Λ : ℝ) (x : V 3)
    (hs : ContDiffAt ℝ ∞ σ (tx 0 x))
    (he : errors Λ σ g (tx 0 x) = 0) :
    Φ Λ (pair (D g)) x = 0 := by
  change seam (errors Λ σ g) x = 0 at he
  rw [hg.Φ_asConstraint Λ x hs, he, asConstraint_zero]

theorem errors_of_Φ (hg : OnSeam g) (Λ : ℝ) (x : V 3)
    (hs : ContDiffAt ℝ ∞ σ (tx 0 x))
    (hc : seam (C σ g) = 0) (hf : FΛ Λ σ g (tx 0 x) = 0)
    (hp : Φ Λ (pair (D g)) =ᶠ[𝓝 x] 0) :
    errors Λ σ g (tx 0 x) = 0 := by
  rw [hg.Φ_forms] at hp
  rw [hg.seam_C] at hc
  obtain ⟨hc, hd⟩ := CauchyAPI.vanish_of_constrainedAtΛ
    ((hg.metric x).of_le (by decide)) (hg.sliced x) (hs.of_le (by decide)) hf
    (hp.mono fun y hy => ⟨congrFun hc y, (res_zero Λ hg.forms_valid y).mp hy⟩)
  exact Prod.ext hf (Prod.ext hc hd)

end OnSeam
end

/-! ## Solution and comparison -/

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ι → X → E} {z : X → E} {Ω : Set X}

theorem Tiny.congrOn (hf : Tiny l t f Ω) (ho : IsOpen Ω) (he : ∀ᶠ i in l, EqOn (f i) (g i) Ω) :
    Tiny l t g Ω := by
  refine ⟨hf.out.congr (fun x hx => ?_) (fun _ _ => .rfl)⟩
  filter_upwards [tendsto_fst.eventually he,
    tendsto_snd.eventually (ho.eventually_mem hx)] with y hy hy'
  exact congrArg _ (hy hy')

theorem Tiny.left (hd : Tiny l t (fun i => g i - f i) Ω) (ht : Scale l t)
    (hg : TendsCOn ∞ l g z Ω) :
    TendsCOn ∞ l f z Ω :=
  (Match.of_right hg hd ht).left

end

theorem tends_C {f : ι → Grid} {x}
    (hs : ContDiffAt ℝ ∞ σ x) (hg : Sliced (g x)) (hf : TendsCAt ∞ l f g x) :
    TendsCAt ∞ l (fun i => C σ (f i)) (C σ g) x :=
  (hs.tendsCAt.prodMk (hf.prodMk (tends_grad hf))).post
    (gauge_cd contDiffAt_id.fst contDiffAt_id.snd.fst contDiffAt_id.snd.snd hg.det_ne)

theorem Field.cont (hg : Field I g) : ContDiffOn ℝ ∞ g (slab I) :=
  fun x hx => (hg.cd x hx).contDiffWithinAt

theorem Scale.bound (ht : Scale l t) : ∃ b, ∀ᶠ i in l, t i ≠ 0 ∧ |t i| ≤ b := by
  obtain ⟨c, hc⟩ := ht.converges
  obtain ⟨b, hb⟩ := exists_gt |c|
  exact ⟨b, ht.ne.and (hc.abs.eventually (ge_mem_nhds hb))⟩

structure Stage extends Seed where
  σ : V 4 → Settings
  src : Grid

namespace Stage

variable (s : Stage)

structure OK (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  zero : 0 ∈ I
  σ_cd : ∀ x ∈ slab I, ContDiffAt ℝ ∞ s.σ x
  σ_per : PerOn I s.σ
  field : Field I s.src

/-- Successful run for controls `u`. -/
structure Run (I : Set ℝ) (u : Dial) (g : Grid) : Prop where
  ready : s.Ready u
  sound : Sound I g
  eqn : EqOn (FΛ s.Λ s.σ g) s.src (slab I)
  gauge : seam (C s.σ g) = 0
  data : D g = s.target u

variable {s}

/-- Patch condition against a candidate: values agreed unless all old residuals
vanish there (only needed at the seam). -/
def Patch (s : Stage) (h f : Grid) : Prop :=
  ∀ x, seam h x = seam f x ∨ seam (errors s.Λ s.σ h) x = 0

theorem Run.mono {J : Set ℝ} {w} (hg : s.Run I w g) (h : J ⊆ I) : s.Run J w g :=
  ⟨hg.ready, hg.sound.mono h, fun _ hx => hg.eqn (h hx), hg.gauge, hg.data⟩

theorem Run.onSeam {w} (hg : s.Run I w g) (hs : s.OK I) : OnSeam g :=
  hg.sound.onSeam hs.isOpen hs.zero

theorem Field_mono {J : Set ℝ} (hg : Field I g) (h : J ⊆ I) : Field J g :=
  ⟨fun x hx => hg.cd x (h hx), hg.per.mono h, fun x hx => hg.symm x (h hx)⟩

theorem OK.mono {J : Set ℝ} (hs : s.OK I) (ho : IsOpen J) (h0 : 0 ∈ J) (h : J ⊆ I) :
    s.OK J :=
  ⟨ho, h0, fun x hx => hs.σ_cd x (h hx), hs.σ_per.mono h, Field_mono hs.field h⟩

theorem OK.regular (hs : s.OK I) : Regular (seam s.σ) :=
  regular_seam hs.zero hs.σ_cd hs.σ_per

theorem Run.unique [CauchyAPI] [Evolution] {w} (hg : s.Run I w g) (hh : s.Run I w h)
    (hs : s.OK I) (hc : I.OrdConnected) :
    EqOn g h (slab I) := by
  have hg' := hg.onSeam hs
  have hh' := hh.onSeam hs
  refine Evolution.unique_slab s.Λ hc hs.zero (fun x hx => (hs.σ_cd x hx).of_le (by decide))
    (fun x hx => (hg.sound.cd x hx).of_le (by decide))
    (fun x hx => (hh.sound.cd x hx).of_le (by decide))
    hg.sound.sliced hh.sound.sliced (hg.eqn.trans hh.eqn.symm) hg.sound.per ?_ ?_
  · change seam g = seam h
    rw [← hg'.pos_D, ← hh'.pos_D, hg.data, hh.data]
  · change dot g = dot h
    rw [← hg'.vel_D s.σ, ← hh'.vel_D s.σ, hg.gauge, hh.gauge, hg.data, hh.data]

/-- A comparison test for the control change `u → v`, with `h` old solution,
`f` candidate new solution, and `g` limit. -/
structure Comparison (s : Stage) (I : Set ℝ) (l : Filter ι) (t : ι → ℝ)
    (w : Dial) (g : Grid) (u v : ι → Dial) (h f : ι → Grid) : Prop where
  ok : s.OK I
  scale : Scale l t
  limit : s.Run I w g
  old : ∀ᶠ i in l, s.Run I (u i) (h i)
  new : ∀ᶠ i in l, s.Ready (v i)
  tu : TendsCOn ∞ l u w univ
  tv : TendsCOn ∞ l v w univ
  field : ∀ᶠ i in l, Field I (f i)
  patch : ∀ᶠ i in l, s.Patch (h i) (f i)
  tf : TendsCOn ∞ l f g (slab I)
  resid : Tiny l t (fun i => R s.Λ s.σ (f i) - R s.Λ s.σ (h i)) (slab I)
  data : Tiny l t (fun i => D (f i) - D (h i) - (v i - u i)) univ

namespace Comparison

variable {w : Dial} {u v : ι → Dial} {h f : ι → Grid}
  (hc : s.Comparison I l t w g u v h f)

include hc

theorem seam_limit : OnSeam g := hc.limit.onSeam hc.ok

theorem seam_new : ∀ᶠ i in l, OnSeam (f i) :=
  eventually_onSeam hc.ok.isOpen hc.ok.zero hc.tf hc.seam_limit hc.field

theorem match_C : Match l t (fun i => C s.σ (h i)) (fun i => C s.σ (f i)) (C s.σ g) (slab I) :=
  Match.of_right (fun x hx => tends_C (hc.ok.σ_cd x hx)
    (hc.limit.sound.sliced x hx) (hc.tf x hx)) hc.resid.snd hc.scale

theorem tiny_F : Tiny l t (fun i => FΛ s.Λ s.σ (f i) - s.src) (slab I) := by
  refine hc.resid.fst.congrOn (isOpen_slab hc.ok.isOpen)
    (hc.old.mono fun _ hi _ hx => ?_)
  exact congrArg (_ - ·) (hi.eqn hx)

theorem match_F : Match l t (fun i => FΛ s.Λ s.σ (h i)) (fun i => FΛ s.Λ s.σ (f i))
    s.src (slab I) :=
  .of_right (hc.tiny_F.flip.left hc.scale hc.ok.field.tends) hc.resid.fst hc.scale

theorem match_gauge :
    Match l t (fun _ => 0) (fun i => seam (C s.σ (f i))) (seam (C s.σ g)) univ := by
  have hm := hc.match_C.pre (tx 0) cd_tx (Ω' := univ) (fun x _ => seam_mem hc.ok.zero x)
  refine .of_right hm.right (hm.diff.congr (hc.old.mono fun _ hi => ?_)) hc.scale
  exact congrArg (_ - ·) hi.gauge

variable [CauchyAPI] [Change.API] [Reduction]

/-- Candidate induces tiny change in constraints, by projection, residual control
and patching. -/
theorem tiny_Φ :
    Tiny l t (fun i =>
      Φ s.Λ (pair (D (f i))) - Φ s.Λ (pair (s.target (u i)))) univ := by
  -- Apply the projection, using candidate metric on **both** sides.
  have he := hc.match_F.prodMk (hc.match_C.prodMk hc.match_C.grad)
  have hs : TendsCOn ∞ l (fun _ => s.σ) s.σ (slab I) :=
    fun x hx => (hc.ok.σ_cd x hx).tendsCAt
  have ha := ((Match.refl hs).prodMk ((Match.refl hc.tf).prodMk he)).post asConstraint
    (fun x hx => cd_asConstraint (hc.limit.sound.sliced x hx))
  have hd := (ha.pre (tx 0) cd_tx (Ω' := univ) (fun x _ => seam_mem hc.ok.zero x)).diff
  refine hd.congr ?_
  filter_upwards [hc.old, hc.patch, hc.seam_new] with i hi hp hf
  rw [← hi.data]
  funext x
  have hσ := hc.ok.σ_cd _ (seam_mem hc.ok.zero x)
  rw [Pi.sub_apply, Pi.sub_apply, hf.Φ_asConstraint s.Λ x hσ,
    (hi.onSeam hc.ok).Φ_asConstraint s.Λ x hσ]
  refine congrArg (_ - ·) ?_
  change asConstraint (seam s.σ x, seam (f i) x, seam (errors s.Λ s.σ (h i)) x) = _
  rcases hp x with he|he
  · rw [he]
  · rw [he, asConstraint_zero, asConstraint_zero]

theorem match_target :
    Match l t (fun i => s.target (v i)) (fun i => D (f i)) (D g) univ := by
  refine .of_right (tends_D hc.ok.zero hc.seam_limit hc.tf)
    (s.toSeed.sharp hc.scale hc.limit.ready (hc.old.mono fun _ hi => hi.ready)
      hc.tu hc.new hc.tv (hc.seam_new.mono fun _ hi => ⟨hi.D_regular.per, hi.D_valid.1⟩)
      ?_ hc.tiny_Φ) hc.scale
  exact hc.data.congr (hc.old.mono fun _ hi => by dsimp only; rw [hi.data])

theorem good : ∀ᶠ i in l, Good (s.target (v i)) :=
  eventually_good hc.seam_limit.D_good hc.match_target.left
    (hc.new.mono fun _ hi => ⟨hi.target_regular, hi.target_symm⟩)

theorem tiny_pos : Tiny l t (fun i => pos (s.target (v i)) - seam (f i)) univ :=
  (hc.match_target.position hc.seam_limit.D_good).diff.flip.congr
    (hc.seam_new.mono fun _ hi => congrArg (_ - ·) hi.pos_D)

theorem tiny_vel : Tiny l t (fun i => vel s.σ (s.target (v i)) 0 - dot (f i)) univ :=
  (hc.match_target.velocity hc.seam_limit.D_good hc.ok.regular hc.match_gauge).diff.flip.congr
    (hc.seam_new.mono fun _ hi => congrArg (_ - ·) (hi.vel_D s.σ))

variable [Evolution]

/-- On smaller slabs we get actual runs tracking the candidate. -/
theorem solve {a b : ℝ} (hsub : Icc a b ⊆ I) (hz : 0 ∈ Ioo a b) :
    ∃ z : ι → Grid, Tiny l t (fun i => z i - f i) (slab (Ioo a b)) ∧
      ∀ᶠ i in l, s.Run (Ioo a b) (v i) (z i) := by
  obtain ⟨_, hb⟩ := hc.scale.bound
  obtain ⟨z, ht, he⟩ := Evolution.solve_smooth s.Λ (n := ∞) (by decide) le_rfl (.inl rfl)
    (S := fun _ => s.σ) (S₀ := s.σ) (r := fun _ => s.src)
    (d := fun i => pos (s.target (v i))) (e := fun i => vel s.σ (s.target (v i)) 0)
    hc.ok.isOpen hsub hz (fun x hx => (hc.ok.σ_cd x hx).tendsCAt)
    hc.tf hc.limit.sound.sliced hb hc.tiny_pos.out hc.tiny_vel.out hc.tiny_F.flip.out
    (.of_forall fun _ => ⟨hc.ok.σ_per, fun x hx => (hc.ok.σ_cd x hx).contDiffWithinAt⟩)
    (hc.field.mono fun _ hi => ⟨hi.per, hi.symm⟩)
    (hc.good.mono fun _ hi => ⟨hi.pos_regular.per, hi.pos_regular.cd,
      fun x => (hi.sliced x).isSymm⟩)
    (hc.good.mono fun _ hi =>
      have hr := hi.vel_regular hc.ok.regular Regular.zero
      ⟨hr.per, hr.cd, hi.vel_symm _ _⟩)
    (.of_forall fun _ => ⟨hc.ok.field.per, hc.ok.field.cont, hc.ok.field.symm⟩)
  refine ⟨z, ⟨ht⟩, ?_⟩
  filter_upwards [he, hc.new, hc.good] with i hi hn hg
  obtain ⟨hp, hcd, hs, heq, h₁, h₂⟩ := hi
  have hz' : Sound (Ioo a b) (z i) :=
    ⟨⟨fun _ hx => hcd.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx), hp,
      fun x hx => (hs x hx).isSymm⟩, hs⟩
  obtain ⟨hd, he⟩ := hg.recover (σ := s.σ) (c := 0) (hz'.onSeam isOpen_Ioo hz) h₁ h₂
  exact ⟨hn, hz', heq, he, hd⟩

theorem track {z : ι → Grid} (hI : I.OrdConnected)
    (hz : ∀ᶠ i in l, s.Run I (v i) (z i)) :
    Tiny l t (fun i => z i - f i) (slab I) := by
  refine ⟨fun x hx => ?_⟩
  have hm : min 0 (x 0) ∈ I ∧ max 0 (x 0) ∈ I := by
    rcases le_total 0 (x 0) with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨hc.ok.zero, hx⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨hx, hc.ok.zero⟩
  have ha : ∀ᶠ y in 𝓝[<] (min 0 (x 0)), y ∈ I :=
    mem_nhdsWithin_of_mem_nhds (hc.ok.isOpen.mem_nhds hm.1)
  have hb : ∀ᶠ y in 𝓝[>] (max 0 (x 0)), y ∈ I :=
    mem_nhdsWithin_of_mem_nhds (hc.ok.isOpen.mem_nhds hm.2)
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ I, a < min 0 (x 0) := (ha.and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ I, max 0 (x 0) < b := (hb.and eventually_mem_nhdsWithin).exists
  rw [lt_min_iff] at ha'
  rw [max_lt_iff] at hb'
  have h0 : 0 ∈ Ioo a b := ⟨ha'.1, hb'.1⟩
  have hsub := Ioo_subset_Icc_self.trans (hI.out ha hb)
  obtain ⟨z', ht, he⟩ := hc.solve (hI.out ha hb) h0
  suffices h : Tiny l t (fun i => z i - f i) (slab (Ioo a b)) from h.out x ⟨ha'.2, hb'.2⟩
  refine ht.congrOn (isOpen_slab isOpen_Ioo) ?_
  filter_upwards [he, hz] with i hi hz
  exact fun _ hx => congrArg (· - _) (hi.unique (hz.mono hsub)
    (hc.ok.mono isOpen_Ioo h0 hsub) ordConnected_Ioo hx)

end Comparison

/-! ### Existence and continuity by comparison at fixed controls -/

variable {w : Dial} {v : ι → Dial}

theorem fixed (hs : s.OK I) (hg : s.Run I w g) (hv : ∀ᶠ i in l, s.Ready (v i))
    (ht : TendsCOn ∞ l v w univ) :
    s.Comparison I l (fun _ => 1) w g (fun _ => w) v (fun _ => g) (fun _ => g) := by
  have hw := hg.ready.allowed.regular.tends (l := l)
  refine ⟨hs, .one, hg, .of_forall fun _ => hg, hv, hw, ht,
    .of_forall fun _ => hg.sound.toField, ?_, hg.sound.tends, ?_, ?_⟩
  · exact .of_forall fun _ _ => .inl rfl
  · simp only [sub_self]
    exact Tiny.zero
  · simp only [sub_self, zero_sub, neg_sub]
    have h : TendsCOn ∞ l (fun i => w - v i) (w - w) univ := hw.sub ht
    rw [sub_self] at h
    exact .one h

variable [CauchyAPI] [Change.API] [Reduction] [Evolution]

theorem solve (hs : s.OK I) (hg : s.Run I w g) (hv : ∀ᶠ i in l, s.Ready (v i))
    (ht : TendsCOn ∞ l v w univ) {a b : ℝ} (hsub : Icc a b ⊆ I) (hz : 0 ∈ Ioo a b) :
    ∃ z, TendsCOn ∞ l z g (slab (Ioo a b)) ∧ ∀ᶠ i in l, s.Run (Ioo a b) (v i) (z i) := by
  obtain ⟨z, hd, he⟩ := (fixed hs hg hv ht).solve hsub hz
  exact ⟨z, hd.flip.left .one
    (hg.mono (Ioo_subset_Icc_self.trans hsub)).sound.tends, he⟩

theorem tend (hs : s.OK I) (hI : I.OrdConnected) (hg : s.Run I w g)
    {z : ι → Grid} (hz : ∀ᶠ i in l, s.Run I (v i) (z i))
    (ht : TendsCOn ∞ l v w univ) : TendsCOn ∞ l z g (slab I) :=
  ((fixed hs hg (hz.mono fun _ hi => hi.ready) ht).track hI hz).flip.left .one hg.sound.tends

end Stage

/-! ## Preparing an experiment -/

variable {τ Λ : ℝ} {m : Grid} {P : Grid → Prop}

/-- Input vanishes outside the positive-depth part of the local box
(and its periodic copies). -/
def Localized (τ : ℝ) (u : Dial) : Prop :=
  ∀ x, tx 0 x ∉ copies4 {p ∈ box 50 τ | 0 < depth p} → u x = 0

/-- The concrete data perturbation feature. A single evolution `Stage`
is fixed (including directed correction operator and gauge source). For
every small control, the actual data coordinates are `Seed.target` (apply
that control to ambient data, then correct), evolved by the same system. -/
def Concrete (e : Trial τ Λ m P) : Prop :=
  e.a.D = D ∧ ∃ s : Stage, s.Λ = Λ ∧ s.μ = D m ∧ s.σ = e.σ ∧ s.OK wide ∧
    ∀ u, e.u.Small u → Localized τ u ∧ s.Run wide u (e.a.g u)

def large := Ioo (-2 : ℝ) 2

theorem large_zero : 0 ∈ large := ⟨by norm_num, by norm_num⟩

theorem large_margin : Icc (-1 : ℝ) 1 ⊆ large :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

theorem wide_zero : 0 ∈ wide := ⟨by norm_num, by norm_num⟩

theorem wide_sub : wide ⊆ large := Ioo_subset_Icc_self.trans large_margin

theorem Field.wide (hg : Field wide g) : Wide g :=
  ⟨hg.cont, hg.per, hg.symm⟩

def Stable (m : Grid) (P : Grid → Prop) :=
  ∀ᶠ g in cSmooth ∞ (slab wide) m, Wide g → P g

theorem Stable.at_limit (hs : Stable m P) : Wide m → P m :=
  eventually_pure.mp (pure_le_cSmooth hs)

theorem eventually_stable {u : ι → Grid} (hP : NearFlat P)
    (ht : TendsCOn ∞ l u mink (slab wide)) : ∀ᶠ i in l, Stable (u i) P := by
  have hs : Stable mink P := by
    change ∀ᶠ g in _, g ∈ {g | Wide g} → P g
    rw [← eventually_inf_principal]
    refine hP (g := id) (by rw [eventually_inf_principal]; exact .of_forall fun _ h => h) ?_
    exact (tendsto_cSmooth (isOpen_slab isOpen_wide) contDiffOn_const).mp
      (tendsto_id.mono_left inf_le_left)
  refine ht.tendsto_cSmooth.eventually (p := fun m => Stable m P) ?_
  let : TopologicalSpace Grid := .generateFrom (SmoothTest ∞ (slab wide))
  exact (eventually_eventually_nhds (X := Grid)).mpr hs

def config (m : Grid) (x : V 4) :=
  target (-gaugePrincipal (m x) (grad m x))

theorem config_C (m : Grid) : C (config m) m = 0 := by
  funext x
  rw [C, config, gauge_target, add_neg_cancel]
  rfl

theorem Sound.config_cd (hm : Sound I m) (x : V 4) (hx : x ∈ slab I) :
    ContDiffAt ℝ ∞ (config m) x := by
  have hd := hm.cd x hx
  exact (gaugePrincipal_cd hd (contDiffAt_pi.mpr fun i => hd.pd i (by simp)) (hm.sliced x hx).det_ne).neg.prodMk
    contDiffAt_const

theorem per_grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (ho : IsOpen I) (hf : PerOn I f) : PerOn I (grad f) :=
  PerOn.pi (fun i => hf.pd ho i)

theorem config_per (ho : IsOpen I) (hm : PerOn I m) : PerOn I (config m) :=
  hm.comp₂ (per_grad ho hm) (fun a da => target (-gaugePrincipal a da))

theorem F_per (ho : IsOpen I) (hs : PerOn I σ) (hg : PerOn I g) (Λ : ℝ) :
    PerOn I (FΛ Λ σ g) := by
  refine PerOn.mk fun x hx n => ?_
  rw [← FΛ_translate]
  exact FΛ_congr Λ (hs.eventuallyEq ho hx n) (hg.eventuallyEq ho hx n)

theorem errors_per (ho : IsOpen I) (hs : PerOn I σ) (hg : PerOn I g) (Λ : ℝ) :
    PerOn I (errors Λ σ g) :=
  have hc : PerOn I (C σ g) :=
    hs.comp₂ (hg.prodMk (per_grad ho hg)) (fun s p => gauge s p.1 p.2)
  (F_per ho hs hg Λ).prodMk (hc.prodMk (per_grad ho hc))

theorem Sound.source (hm : Sound I m) (ho : IsOpen I) (Λ : ℝ) :
    Field I (FΛ Λ (config m) m) :=
  ⟨fun x hx => FΛ_regular Λ (hm.config_cd x hx) (hm.cd x hx) (hm.sliced x hx).det_ne,
    F_per ho (config_per ho hm.per) hm.per Λ,
    fun x hx => FΛ_symm Λ _ (hm.metric ho x hx).eventually_isSymm⟩

structure Width (τ a : ℝ) : Prop where
  pos : 0 < τ
  narrow : τ ≤ 1/2
  front : 300 * τ ≤ a
  chart : 300 * τ ≤ 1/4

theorem eventually_width (a : ℝ) (ha : 0 < a) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Width τ a := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hm := ht.const_mul 300
  rw [mul_zero] at hm
  filter_upwards [eventually_mem_nhdsWithin, (ht.eventually (ge_mem_nhds
    (by norm_num : (0 : ℝ) < 1/2))), hm.eventually (ge_mem_nhds ha),
    hm.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with τ h hp ha hc
  exact ⟨h, hp, ha, hc⟩

/-- Setup calibrated on the large slab. -/
structure Lab (s : Stage) (τ : ℝ) (m : Grid) (P : Grid → Prop) : Prop where
  width : Width τ s.a
  stable : Stable m P
  ok : s.OK large
  base : s.Run large 0 m
  errors : ∀ x ∈ box 300 τ, Experiment.errors s.Λ s.σ m x = 0

theorem prepare [CauchyAPI] [Change.API] [Reduction]
    (k : Kit) (hw : Width τ k.a)
    (hP : Stable m P) (hm : Mother τ Λ m) (hs : Sound large m)
    (hl : |Λ - 0| ≤ k.δ) (hd : PairBall 7 (pair (D m) - k.flat) (k.δ/2)) :
    ∃ s : Stage, s.Λ = Λ ∧ Lab s τ m P := by
  have h := hs.onSeam isOpen_Ioo large_zero
  let d : Seed := ⟨k, Λ, D m, hd, hl, h.D_regular, h.D_valid⟩
  let s : Stage := ⟨d, config m, FΛ Λ (config m) m⟩
  have hc : C s.σ m = 0 := config_C m
  refine ⟨s, rfl, hw, hP,
    ⟨isOpen_Ioo, large_zero, hs.config_cd, config_per isOpen_Ioo hs.per,
      hs.source isOpen_Ioo Λ⟩,
    ⟨d.ready_zero, hs, fun _ _ => rfl, by rw [hc]; rfl, d.target_zero.symm⟩, ?_⟩
  intro x hx
  have hx' : x ∈ slab large := wide_sub (window_subset_wide hw.narrow hx.1)
  have hf : FΛ Λ s.σ m x = 0 :=
    (ricci_iff (S := s.σ) Λ ((hs.config_cd x hx').of_le (by decide))
      ((hs.metric isOpen_Ioo x hx').of_le (by decide))
      (.of_forall fun y => congrFun hc y)).mp (hm.vac x hx)
  rw [errors, hc, grad_zero]
  exact Prod.ext hf rfl

namespace Lab

variable {s : Stage} (L : Lab s τ m P)

-- Keep the setup available via dot notation (the proof `L` fixes all parameters).

include L

theorem sub : window τ ⊆ wide := window_subset_wide L.width.narrow

theorem ok_wide : s.OK wide := L.ok.mono isOpen_wide wide_zero wide_sub

theorem ok_window : s.OK (window τ) :=
  L.ok_wide.mono isOpen_window (zero_mem_window L.width.pos) L.sub

theorem datum : D m = s.μ := L.base.data.trans s.toSeed.target_zero

/-! ### Collar conclusions for any run -/

variable {u v : Dial}

theorem inside (x : V 4) (hx : x ∈ box 300 τ) : x ∈ slab wide := L.sub hx.1

theorem reduced (hg : s.Run wide u g) (x : V 4) (hx : x ∈ box 300 τ) :
    FΛ s.Λ s.σ g x = 0 := by
  have hx' := L.inside x hx
  rw [hg.eqn hx', ← L.base.eqn (show x ∈ slab large from wide_sub hx')]
  exact congrArg Prod.fst (L.errors x hx)

omit L in
theorem depth_tx (x : V 3) : depth (tx 0 x) = x 0 := by
  unfold depth
  rw [tx_zero, zero_add]
  exact tx_succ 0 x 0

theorem chart {x : V 3} (hx : tx 0 x ∈ box 300 τ) : |x 0| < 1/4 := by
  have h := hx.2.trans_le L.width.chart
  rw [sp_tx] at h
  exact (norm_le_pi_norm x 0).trans_lt h

omit L in
theorem is_seam {x : V 4} (hx : x 0 = 0) : ∃ y, x = tx 0 y :=
  ⟨sp x, by rw [← hx, tx_sp]⟩

theorem agree [CauchyAPI] (hg : s.Run wide u g) (hh : s.Run wide v h) {b : ℝ}
    (hb : b ∈ levels) (hd : u - v ∈ raised b) (x : V 4)
    (hx : x ∈ box 300 τ) (hz : x 0 = 0) (hb' : depth x ≤ b) :
    g x = h x ∧ grad g x = grad h x := by
  obtain ⟨y, rfl⟩ := is_seam hz
  rw [depth_tx] at hb'
  refine (hg.onSeam L.ok_wide).agree (hh.onSeam L.ok_wide)
    (strip_closed hb).isOpen_compl ?_ (hg.gauge.trans hh.gauge.symm)
    (pre_strip hb (L.chart hx) hb')
  rw [hg.data, hh.data]
  exact hg.ready.agree hh.ready hb hd

section
variable [CauchyAPI] [Change.API] [Reduction]

theorem zero_Φ (hg : s.Run wide u g) (y : V 3) (hx : tx 0 y ∈ box 300 τ) :
    Φ s.Λ (pair (D g)) y = 0 := by
  have h := hx.2.trans_le L.width.front
  rw [sp_tx] at h
  rw [hg.data, hg.ready.target_Φ h, ← L.datum]
  exact (L.base.onSeam L.ok).Φ_of_errors s.Λ y (L.ok.σ_cd _ (seam_mem large_zero y))
    (L.errors _ hx)

theorem collar (hg : s.Run wide u g) (x : V 4) (hx : x ∈ box 300 τ) (hz : x 0 = 0) :
    Experiment.errors s.Λ s.σ g x = 0 := by
  obtain ⟨y, rfl⟩ := is_seam hz
  exact (hg.onSeam L.ok_wide).errors_of_Φ s.Λ y
    (L.ok_wide.σ_cd _ (seam_mem wide_zero y)) hg.gauge (L.reduced hg _ hx)
    ((cd_tx.continuous.continuousAt.eventually (isOpen_box.eventually_mem hx)).mono
      (L.zero_Φ hg))

theorem valid (hg : s.Run wide u g) (hp : P g) :
    Zone.Valid τ s.Λ m P s.σ g := by
  refine ⟨hg.sound.wide, (hg.sound.mono L.sub).sliced, hp, L.reduced hg, ?_,
    L.agree hg (L.base.mono wide_sub) zero_level ?_⟩
  · intro x hx hz
    have h := congrArg Prod.snd (L.collar hg x hx hz)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rw [sub_zero]
    exact fun x hx => hg.ready.allowed.outside x hx

end

/-! ### Test fields -/

structure Test (τ : ℝ) (K : Set (V 4)) (h : Grid) : Prop where
  conf : Confined τ K
  supp : S (window τ) K h
  field : Field (window τ) h

variable {K : Set (V 4)}

theorem patch [CauchyAPI] [Change.API] [Reduction]
    (hg : s.Run wide u g) (hh : Test τ K h) (t : ℝ) :
    s.Patch g (g + t • h) := by
  intro y
  have hz : tx 0 y ∈ slab (window τ) := seam_mem L.ok_window.zero y
  by_cases hy : tx 0 y ∈ K
  · right
    obtain ⟨n, hn⟩ := hh.conf.sub ⟨hy, hz⟩
    have hp := errors_per isOpen_wide L.ok_wide.σ_per hg.sound.per s.Λ
    rw [seam, ← hp.add_latt4 (seam_mem wide_zero y) n]
    exact L.collar hg _ (box_mono (by norm_num) hn) ((time_add_latt4 ..).trans (tx_zero ..))
  · left
    have he : h (tx 0 y) = 0 := (hh.supp.van _ hz hy).self_of_nhds
    rw [seam, seam, Pi.add_apply, Pi.smul_apply, he, smul_zero, add_zero]

theorem vanishes {b : ℝ} (hb : b ∈ levels)
    (hs : K ∩ {p | p 0 = 0} ⊆ copies4 {p ∈ box 50 τ | b < depth p})
    (hh : Test τ K h) (y : V 3) (hy : y ∉ strip b) :
    h =ᶠ[𝓝 (tx 0 y)] 0 := by
  refine hh.supp.van _ (seam_mem L.ok_window.zero y) ?_
  intro hk
  obtain ⟨n, hn⟩ := hs ⟨hk, tx_zero ..⟩
  rw [← tx_add_latt] at hn
  apply hy
  apply (strip_periodic y n).to_iff.mp
  apply (mem_strip_iff hb (L.chart (box_mono (by norm_num) hn.1))).mpr
  rw [← depth_tx (y + latt n)]
  exact hn.2.le

/-! ### Trial assembly -/

def Small (τ : ℝ) (s : Stage) (P : Grid → Prop) (u : Dial) : Prop :=
  Localized τ u ∧ ∃ g, s.Run wide u g ∧ P g

theorem ambient : P m := L.stable.at_limit (L.base.sound.mono wide_sub).wide

theorem small_zero : Small τ s P 0 := ⟨fun _ _ => rfl, m, L.base.mono wide_sub, L.ambient⟩

theorem choose : ∃ z : Dial → Grid, z 0 = m ∧ ∀ u, Small τ s P u →
    s.Run wide u (z u) ∧ P (z u) := by
  classical
  choose! z hz using show ∀ u, Small τ s P u → ∃ g, s.Run wide u g ∧ P g from fun _ h => h.2
  refine ⟨fun u => if u = 0 then m else z u, ite_eq_left rfl, fun u hu => ?_⟩
  dsimp only
  split
  · subst u; exact ⟨L.base.mono wide_sub, L.ambient⟩
  · exact hz u hu

variable [CauchyAPI] [Change.API] [Reduction] [Evolution]

theorem eventually_small {u : ι → Dial} (hu : ∀ᶠ i in l, Allowed (u i) ∧ Localized τ (u i))
    (ht : TendsCOn ∞ l u 0 univ) :
    ∀ᶠ i in l, Small τ s P (u i) := by
  obtain ⟨z, hz, he⟩ := Stage.solve L.ok L.base
    (s.toSeed.eventually_ready (hu.mono fun _ h => h.1) ht) ht large_margin wide_zero
  have hp : ∀ᶠ i in l, Wide (z i) → P (z i) := hz.tendsto_cSmooth.eventually L.stable
  filter_upwards [hu, he, hp] with i hu hi hp
  exact ⟨hu.2, z i, hi, hp hi.sound.wide⟩

private def controls : Controls Control where
  Allowed u := Allowed u ∧ Localized τ u
  Small := Small τ s P
  small_zero := L.small_zero
  allowed := by rintro u ⟨hu, _, h, _⟩; exact ⟨h.ready.allowed, hu⟩
  smooth hu := hu.1.regular.cd
  add_allowed hu hv := ⟨hu.1.add hv.1, fun x hx => by
    rw [Pi.add_apply, hu.2 x hx, hv.2 x hx, add_zero]⟩
  smul_allowed t hu := ⟨hu.1.smul t, fun x hx => by
    rw [Pi.smul_apply, hu.2 x hx, smul_zero]⟩
  closed hu ht := ⟨Allowed.closed (hu.mono fun _ h => h.1) ht, fun x hx =>
    tendsto_nhds_unique_of_eventuallyEq ((ht x trivial).tendsto_apply tendsto_const_nhds)
      tendsto_const_nhds (hu.mono fun _ hi => hi.2 x hx)⟩
  eventually_small := L.eventually_small

variable (z : Dial → Grid) (hz : ∀ u, Small τ s P u → s.Run wide u (z u) ∧ P (z u))

include hz

theorem tend {f : ι → Dial} (hu : Small τ s P u) (hf : ∀ᶠ i in l, Small τ s P (f i))
    (ht : TendsCOn ∞ l f u univ) :
    TendsCOn ∞ l (fun i => z (f i)) (z u) (slab (window τ)) :=
  Stage.tend L.ok_window ordConnected_Ioo ((hz u hu).1.mono L.sub)
    (hf.mono fun _ hi => (hz _ hi).1.mono L.sub) ht

private def tracking : L.controls.Tracking (slab (window τ)) M (M × V 4) where
  g := z
  R := R s.Λ s.σ
  D := D
  dD := dD
  Test := Test τ
  continuous_g := L.tend z hz
  dD_allowed hu hh :=
    ⟨allowed_dD isOpen_window L.ok_window.zero ((hz _ hu).1.sound.mono L.sub) hh.field
      (L.vanishes zero_level hh.conf.seam hh), fun x hx => dD_zero _ <|
      hh.supp.van _ (seam_mem L.ok_window.zero x) (fun h => hx (hh.conf.seam ⟨h, tx_zero ..⟩))⟩
  dD_slope hu hf ht ht' hn hh :=
    slope_D L.ok_window.zero ((hz _ hu).1.onSeam L.ok_wide) (L.tend z hz hu hf ht)
      (hf.mono fun _ hi => ((hz _ hi).1.sound.mono L.sub).toField) hh.field ht' hn
  track := by
    intro ι l u v w t K f hw hu hu' hv hv' ht hn hh hf hr hd
    suffices hc : s.Comparison (window τ) l t w (z w) u v (fun i => z (u i)) f from
      (hc.track ordConnected_Ioo (hv.mono fun _ hi => (hz _ hi).1.mono L.sub)).out
    refine ⟨L.ok_window, ⟨hn, _, ht⟩, (hz w hw).1.mono L.sub,
      hu.mono fun _ hi => (hz _ hi).1.mono L.sub, hv.mono fun _ hi => (hz _ hi).1.ready,
      hu', hv', ?_, ?_, hf, ⟨hr⟩, ⟨hd⟩⟩
    · filter_upwards [hu, hh] with i hi hh
      obtain ⟨_, hh, he⟩ := hh
      rw [he]
      exact ((hz _ hi).1.sound.mono L.sub).add_smul hh.field _
    · filter_upwards [hu, hh] with i hi hh
      obtain ⟨_, hh, he⟩ := hh
      rw [he]
      exact L.patch (hz _ hi).1 hh _

omit hz

theorem trial : ∃ e : Trial τ s.Λ m P, Concrete e := by
  obtain ⟨z, h0, hz⟩ := L.choose
  refine ⟨{
    u := L.controls
    a := L.tracking z hz
    σ := s.σ
    σ_ok := ⟨fun x hx => (L.ok_window.σ_cd x hx).contDiffWithinAt, L.ok_window.σ_per,
      fun _ _ h => (h trivial).elim⟩
    residual := rfl
    mom := L.valid (L.base.mono wide_sub) L.ambient
    valid hu := L.valid (hz _ hu).1 (hz _ hu).2
    test hc hh hs := ⟨hc, hh, ⟨fun _ hx =>
      hh.cd.contDiffAt ((isOpen_slab isOpen_window).mem_nhds hx), hh.per, hs⟩⟩
    base := h0
    agree hb hu hv hd := L.agree (hz _ hu).1 (hz _ hv).1 hb hd
    support hb hs hh := fun x hx => dD_zero m (L.vanishes hb hs hh x hx)
  }, rfl, s, rfl, L.datum.symm, rfl, L.ok_wide, fun u hu => ⟨hu.1, (hz u hu).1⟩⟩

end Lab

/-! ## Producing trials -/

variable [CauchyAPI] [Change.API] [Reduction] [Evolution]

theorem calibrated (k : Kit) (hk : k.flat = pair (D mink)) (hw : Width τ k.a)
    (m : ι → Grid) (Λ : ι → ℝ) (hm : ∀ i, Mother τ (Λ i) (m i))
    (ht : TendsCOn ∞ l m mink univ) (hl : Tendsto Λ l (𝓝 0)) (hp : NearFlat P) :
    ∀ᶠ i in l, ∃ e : Trial τ (Λ i) (m i) P, Concrete e := by
  have hflat := sound_mink.onSeam isOpen_wide wide_zero
  have hs : ∀ᶠ i in l, Sound large (m i) := by
    have h : ∀ᶠ i in l, Sound (Icc (-2) 2) (m i) :=
      eventually_sound isCompact_Icc (ht.mono (subset_univ _)) sound_mink
        (.of_forall fun i => ⟨fun _ _ => (hm i).cd.contDiffAt, (hm i).per.mono (subset_univ _),
          fun x _ => (hm i).symm x⟩)
    exact h.mono fun _ hi => hi.mono Ioo_subset_Icc_self
  have hd : TendsCOn ∞ l (fun i => pair (D (m i))) k.flat univ := by
    rw [hk]
    exact fun x hx => (tends_D large_zero hflat (ht.mono (subset_univ _)) x hx).fst
  have hb := hd.shrinks_hBall_sub (le_inf 8)
    (hs.mono fun _ hi => (hi.onSeam isOpen_Ioo large_zero).D_regular.fst.per) _
    (half_pos k.δ_pos)
  have HL := Metric.tendsto_nhds.mp hl _ k.δ_pos
  filter_upwards [hs, hb, HL, eventually_stable hp (ht.mono (subset_univ _))]
    with i hs hb hl hp
  obtain ⟨s, he, h⟩ := prepare k hw hp (hm i) hs hl.le (.of_both hb)
  rw [← he]
  exact h.trial

variable [Encoded.API]

def concreteSet : TrialSet := fun _ _ _ _ => {e | Concrete e}

/-- Concrete trial experiments for all sufficiently small windows. -/
theorem supply : Supplies concreteSet := by
  have h := sound_mink.onSeam isOpen_wide wide_zero
  obtain ⟨k, hk⟩ := Kit.exists h.D_valid h.D_regular.fst
  exact (eventually_width k.a k.a_pos).mono fun _ hw m Λ _ => calibrated k hk hw m Λ

theorem makeTrialAPI : TrialAPI := ⟨_, supply⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.Zone.Experiment.makeTrialAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment
