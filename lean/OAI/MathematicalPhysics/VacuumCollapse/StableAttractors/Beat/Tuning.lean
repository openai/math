module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Venue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z

/-!
# The probe graph and reading in a gauge

Fixed-field computations re-used on both sides of the listening
argument (high-frequency and fixed).

* `Bow`: on a probe segment with eikonal, the shadow = restriction
  of phase variation to the eikonal graph. Legitimate even in
  distributions by horizontality of wavefront. Compute the phase
  equation restricted here (`Bow.scan`).
* `Held`: choice of gauge, longitudinal component pinned by the shadow.
* `ripple`: vertical probe derivative of phase variation with this
  choice of gauge. The central listening argument will show its
  vanishing at resonance (`vibrance` zero).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak

open ER
open scoped Accelerate FastAdditive

variable {x : ST} {z : Z} {u : Dark} {φ ψ : ScalF}

lemma grad_congr (e : φ =ᶠ[𝓝 x] ψ) : grad4 φ x = grad4 ψ x :=
  funext fun i => pd_congr i e

/-! ## Restriction to the graph -/

lemma grad_reg (h : CAt ⊤ φ x) : CAt ⊤ (grad4 φ) x :=
  contDiffAt_pi.mpr fun _ => h.pd _ le_top

lemma back_reg (h : CAt ⊤ φ x) : CAt ⊤ (backRay φ) x :=
  contDiffAt_id.prodMk (contDiffAt_pi.mpr fun i => (h.pd i.succ le_top).neg)

lemma Eik.invariant {G : ST → Mat 4} (h : Eik G φ x) (hg : TemporalAt ⊤ G x)
    (hn : (backRay φ x).2 ≠ 0) :
    fderiv ℝ (backRay φ) x ((backRay φ x).ray G).1 = (backRay φ x).ray G := by
  have hz : ((backRay φ x).ray G).1 0 = 1 := rfl
  have reg := h.self_of_nhds.1
  have d (i) : pd i (backRay φ) x = (axis ST i, fun j => -pd i (pd j.succ φ) x) := by
    have f : backRay φ = fun y => (y, fun j => -pd j.succ φ y) := rfl
    have a j := (reg.pd j (l := ⊤) le_top).diff le_top
    have b (j : Fin 3) : DifferentiableAt ℝ (fun y => -pd j.succ φ y) x := (a _).neg
    rw [f, pd_prod, pd_pi i b]
    · simp only [pd_neg]
      simp [pd]
    · exact differentiableAt_id
    · exact differentiableAt_pi.mpr b
  have hg' : TemporalAt ⊤ G (backRay φ x).1 := hg
  ext j
  · simp [fderiv_eq_sum, d, Prod.fst_sum, Finset.sum_apply, axis_apply]
  · have he : pd (0 : Fin 4) φ =ᶠ[𝓝 x] (fun y => hamilton G (backRay φ y)) :=
      h.mono fun y t => by
        change grad4 φ y 0 = _
        rw [t.2]
        exact neg_neg _
    -- Chain rule on ∂₀φ: change of H in direction j, plus vertical correction.
    let z := backRay φ x
    have e : pd 0 (pd j.succ φ) x = pd (hx j.succ) (hamilton G) z -
        ∑ i, pd (vp i) (hamilton G) z * pd i.succ (pd j.succ φ) x := by
      rw [pd_comm 0 _ (reg.lower le_top), pd_congr _ he, pd_chain _
        ((ham_reg hg' hn).diff le_top) ((back_reg reg).diff le_top), d, fderiv_eq_sum]
      simp only [smul_eq_mul, Fintype.sum_sum_type, Axes.coord_inl, Axes.coord_axis, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Axes.coord_inr,
        Axes.coord_pi, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [pd_comm _ _ (reg.lower le_top)]
      exact mul_comm ..
    rw [fderiv_eq_sum, Fin.sum_univ_succ]
    simpa only [Axes.coord_pi, hz, d, one_smul, ray_coords hg' hn, Prod.smul_mk, Prod.snd_add,
      Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, neg_add] using
      congrArg Neg.neg (eq_sub_iff_add_eq.mp e)

lemma Dark.Valid.clear (h : u.Valid z) : Clear u.y z := ⟨h.transform, h.horizontal⟩

lemma Dark.Reads.clear_qX {V : 𝒲 VecF} (h : u.Reads z) (hv : WAt V z.1) :
    Clear (qX u.g V) z :=
  Clear.sum fun i => ((Clear.lift hv).clm (.proj i)).smul
    (h.near_venue.mono fun _ e => contDiffAt_pi.mp e.q_reg i)

lemma Dark.Valid.clear_D (h : u.Valid z) : Clear (D u.g u.y) z := by
  unfold D
  simp only [fderiv_eq_sum]
  exact Clear.sum fun i => (h.clear.pd i).smul
    (h.near_venue.mono fun _ r => (Z.reg_ray r.temporal r.nz).clm (Axes.coord i))

lemma Dark.Reads.clear_bil (h : u.Reads z) :
    Clear (fun p => (phys u.w p.1).bil (tangent u.g p) (tangent u.g p)) z := by
  have ht i := h.near_venue.mono fun _ r => contDiffAt_pi.mp r.t_reg i
  refine Clear.sum fun i => Clear.sum fun j => ?_
  have g := Clear.lift (z := z) (h.field.smul (Eventually.of_forall fun _ => size_reg))
  exact (((g.clm (leaf i j)).smul (ht i)).smul (ht j)).congr (Eventually.of_forall fun _ _ => by
    rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (tangent _ _ i)]
    rfl)

/-- Eikonal and validity of phase variation on its graph. -/
structure Bow (u : Dark) (φ : ScalF) (x : ST) : Prop where
  valid : u.Valid (backRay φ x)
  eik : Eik u.G φ x

def shadow (u : Dark) (φ : ScalF) : 𝒲 ScalF := fun x => u.y (backRay φ x)

namespace Bow

variable (h : Bow u φ x)

include h

lemma reg_back : ∀ᶠ y in 𝓝 x, CAt ⊤ (backRay φ) y :=
  h.eik.mono fun _ e => back_reg e.1

lemma null : ∀ᶠ y in 𝓝 x,
    (phys u.g y).inv.bil (grad4 φ y) (grad4 φ y) = 0 := by
  filter_upwards [h.eik, h.reg_back.self_of_nhds.continuousAt.eventually h.valid.near]
    with y f r
  rw [f.2, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]
  exact q_phys_null (z := backRay φ y) (g := u.g) r.temporal.self_of_nhds.temporal r.nonzero

lemma valid_shadow : WAt (shadow u φ) x := h.valid.clear.restrict h.reg_back

lemma scan :
    WEq (fun x => 2 * fderiv ℝ (shadow u φ) x (tangent u.g (backRay φ x)))
      (fun x => (phys u.w x).bil (tangent u.g (backRay φ x)) (tangent u.g (backRay φ x))) x := by
  have t := h.valid.clear_D.smul (h.valid.near_venue.mono fun _ r =>
    (contDiffAt_const (c := (2 : ℝ))).mul (contDiffAt_pi.mp r.t_reg 0))
  have e := t.restrict_eq h.reg_back h.valid.clear_bil h.valid.scan
  refine (e.left.eq ?_).symm.trans e
  filter_upwards [h.reg_back, h.reg_back.self_of_nhds.continuousAt.eventually h.valid.near,
    h.eik.eventually_nhds] with x g r he
  intro
  have ht := r.temporal.self_of_nhds
  conv_rhs =>
    rw [← tangent_ray ht r.nonzero]
  unfold shadow
  rw [fderiv_fun_comp _ (r.transform.smooth.diff le_top) (g.diff le_top),
    ContinuousLinearMap.comp_apply, map_smul, map_smul, Eik.invariant he ht r.nonzero]
  simp only [D, smul_eq_mul, mul_assoc]

end Bow

/-- Choosing longitudinal gauge on a probe. -/
structure Held (u : Dark) (φ : ScalF) (V : 𝒲 VecF) (x : ST) : Prop where
  valid : WAt V x
  eqn : WEq (fun x => grad4 φ x ⬝ᵥ V x) (shadow u φ) x

variable {V : 𝒲 VecF}

lemma Held.near (g : Held u φ V x) : ∀ᶠ y in 𝓝 x, Held u φ V y :=
  (g.valid.near.and g.eqn.near).mono fun _ e => ⟨e.1, e.2⟩

lemma Held.congr (g : Held u φ V x) (e : φ =ᶠ[𝓝 x] ψ) : Held u ψ V x := by
  have h : grad4 φ =ᶠ[𝓝 x] grad4 ψ := e.eventually_nhds.mono fun _ h => grad_congr h
  refine ⟨g.valid, ((g.eqn.left.eq (h.mono fun _ h _ => congrArg (· ⬝ᵥ _) h)).symm.trans g.eqn).trans
    (g.eqn.right.eq ?_)⟩
  filter_upwards [h] with _ h
  intro
  unfold shadow backRay
  rw [h]

lemma Bow.fit (h : Bow u φ x) (t : u.Tuned (backRay φ x) V) : Held u φ (-V) x := by
  have e := h.valid.clear.restrict_eq h.reg_back (h.valid.clear_qX t.valid) t.eqn
  refine ⟨t.valid.neg, (e.trans (e.right.eq ?_)).symm⟩
  filter_upwards [h.eik] with _ g
  intro
  simp only [qX, g.2, Pi.neg_apply, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl

/-! ## Line and ripple -/

variable {a : ℝ}

lemma grad_scale (h : CAt ⊤ φ x) (a : ℝ) : grad4 (a • φ) x = a • grad4 φ x := by
  funext i
  simp only [grad4, Pi.smul_apply, smul_eq_mul]
  exact pd_clm i (a • ContinuousLinearMap.id ℝ ℝ) (h.diff le_top)

def line (g : TenF) (φ : ScalF) (x : ST) : ST :=
  (phys g x).inv.mv (grad4 φ x)

lemma line_scale (g : TenF) (h : CAt ⊤ φ x) (a : ℝ) :
    line g (a • φ) x = a • line g φ x := by
  unfold line
  rw [grad_scale h, Mat.mv_smul]

lemma line_eik {g : TenF} (e : grad4 φ x = -(backRay φ x).q (tensor g)) :
    line g φ x = -tangent g (backRay φ x) := by
  unfold line
  rw [e, Mat.mv_neg]
  rfl

lemma Bow.line_neg (h : Bow u φ x) : line u.g φ x 0 < 0 := by
  rw [line_eik h.eik.self_of_nhds.2]
  exact neg_lt_zero.mpr h.valid.venue.t_pos

lemma Bow.scaled_ne (h : Bow u φ x) (ha : a ≠ 0) : line u.g (a • φ) x 0 ≠ 0 := by
  rw [line_scale _ h.eik.self_of_nhds.1]
  exact mul_ne_zero ha h.line_neg.ne

/-- Frequency heard along the listener, in affine units. -/
def vibrance (u : Dark) (φ : ScalF) (z : Z) : ℝ :=
  grad4 φ z.1 ⬝ᵥ tangent u.g z

/-- Phase variation after gauge. -/
def readout (u : Dark) (V : 𝒲 VecF) : 𝒲 (Z → ℝ) := u.y + qX u.g V

lemma Dark.Valid.clear_readout (h : u.Valid z) (hv : WAt V z.1) : Clear (readout u V) z :=
  h.clear.add (h.clear_qX hv)

lemma Dark.Tuned.silent (h : u.Tuned z V) : WEq (readout u (-V)) 0 z := by
  have e : ∀ [Tick], readout u (-V) = u.y - qX u.g V := by
    intro; funext p; simp [readout, qX, sub_eq_add_neg]
  simp only [e]
  simpa using h.eqn.sub h.eqn.right.refl

/-- Vertical derivative in direction k. -/
def sweep (k : Z → X 3) (f : Z → ℝ) (z : Z) :=
  ∑ i, k z i * pd (Sum.inr i) f z

/-- Spatial covector. -/
def spanOf (φ : ScalF) (z : Z) := X.tail (grad4 φ z.1)

def ripple (u : Dark) (V : 𝒲 VecF) (φ : ScalF) : 𝒲 (Z → ℝ) :=
  sweep (spanOf φ) (readout u V)

lemma Clear.sweep {f : 𝒲 (Z → ℝ)} (hf : Clear f z)
    {k : Z → X 3} (hk : ∀ i, ∀ᶠ w in 𝓝 z, CAt ⊤ (fun p => k p i) w) :
    Clear (sweep k f) z :=
  Clear.sum fun i => (hf.pd _).smul (hk i)

lemma Dark.Valid.clear_ripple (g : u.Valid z) (v : WAt V z.1) {φ : ScalF}
    (r : ∀ᶠ x in 𝓝 z.1, CAt ⊤ φ x) :
    Clear (ripple u V φ) z :=
  (g.clear_readout v).sweep fun i =>
    (continuousAt_fst.eventually r).mono fun _ h =>
      (h.pd i.succ le_top).chain contDiffAt_fst

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
