module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Angular differentiation

Calculus of the operators introduced in `Defs`. See `IBP` for the adjoint identities.

`rot i j` acts by `xᵢ ∂ⱼ − xⱼ ∂ᵢ`; `angLap` is the Laplacian of the unit
sphere, acting on angular slices (no radius factor). Both defined on
ambient functions in Cartesian coordinates. Regularity assumptions
are on these functions; `rot_congr` (in `Basic`) and `angLap_congr`
say the outputs on the sphere do not depend on the regular extension.

* Basic calculus (e.g. regularity `CAt.rot`, naturality `angLap_clm`,
  product rule `angLap_smul`).
* `angLap_eq`/`angLap_trace` express the sum of squares of rotation
  fields via the ambient Hessian. We deduce orthogonal invariance
  (`angLap_map`), the polar Laplacian formula (`lap_polar`), and
  a one-variable reduction (`angLap_zonal`).
* `angLap_interchange` commutation with a parameter derivative;
  `axisTurn` rotation flow; `angLap_rot` commutation with rotation fields.
* Spacetime analogues acting on the spatial coordinates (`T` suffix);
  e.g. `angLap_slice`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open _root_.Filter Topology

variable {d : ℕ} {k l : ℕ∞}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (i j : Fin d) {x : X d} {f g : X d → E}

/-! ## Basic rotation calculus -/

@[simp] lemma rot_self (f : X d → E) (x : X d) : rot i i f x = 0 := sub_self _

lemma rot_swap (f : X d → E) (x : X d) : rot j i f x = -rot i j f x :=
  (neg_sub _ _).symm

@[simp] lemma rots_nil (f : X d → E) : rots [] f = f := rfl

lemma rots_cons (p : Fin d × Fin d) (w : List (Fin d × Fin d)) (f : X d → E) :
    rots (p::w) f = rot p.1 p.2 (rots w f) := rfl

lemma rots_append (w v : List (Fin d × Fin d)) (f : X d → E) :
    rots (w++v) f = rots w (rots v f) := by simp [rots]

def rotVecL : X d →L[ℝ] X d :=
  (ContinuousLinearMap.proj i).smulRight (axis _ j) -
    (ContinuousLinearMap.proj j).smulRight (axis _ i)

lemma rotVecL_apply (x : X d) : rotVecL i j x = rotVec i j x := rfl

@[fun_prop] lemma contDiff_rotVec {n : WithTop ℕ∞} : ContDiff ℝ n (rotVec i j) :=
  (rotVecL i j).contDiff

@[fun_prop] lemma differentiable_rotVec : Differentiable ℝ (rotVec i j) :=
  (rotVecL i j).differentiable

lemma CAt.rot (hf : CAt k f x) (i j : Fin d) (hl : l + 1 ≤ k) :
    CAt l (rot i j f) x := by
  simp only [funext (rot_eq i j f)]
  exact (hf.fderiv_c hl).clm_apply (contDiff_rotVec i j).contDiffAt

lemma CAt.rots (hf : CAt k f x) (w : List (Fin d × Fin d)) (hl : l + w.length ≤ k) :
    CAt l (rots w f) x := by
  induction w generalizing l with
  | nil => exact hf.lower (by simpa using hl)
  | cons p w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc] at hl
    exact (ih hl).rot _ _ le_rfl

lemma CAt.angLap (hf : CAt k f x) (hl : l + 2 ≤ k) :
    CAt l (angLap f) x := by
  rw [show (2 : ℕ∞) = 1 + 1 from rfl, ← add_assoc] at hl
  exact (CAt.const _).smul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hf.rot i j hl).rot i j le_rfl)

lemma COn.rot {s} (hf : COn k f s) (i j : Fin d) (hl : l + 1 ≤ k) :
    COn l (rot i j f) s := fun x hx => (hf x hx).rot i j hl

lemma COn.rots {s} (hf : COn k f s) (w) (hl : l + w.length ≤ k) :
    COn l (rots w f) s := fun x hx => (hf x hx).rots w hl

lemma COn.angLap {s} (hf : COn k f s) (hl : l + 2 ≤ k) :
    COn l (angLap f) s := fun x hx => (hf x hx).angLap hl

lemma rot_of {L : X d →L[ℝ] E} (hf : HasFDerivAt f L x) :
    rot i j f x = L (rotVec i j x) := by rw [rot_eq, hf.fderiv]

@[simp] lemma rot_const (c : E) (x : X d) : rot i j (fun _ => c) x = 0 :=
  rot_of i j (hasFDerivAt_const c x)

lemma rot_id (x : X d) : rot i j (fun y => y) x = rotVec i j x :=
  rot_of i j (hasFDerivAt_id x)

lemma rot_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rot i j (fun y => f y + g y) x = rot i j f x + rot i j g x := by
  rw [rot_eq i j f, rot_eq i j g]
  exact rot_of i j (hf.hasFDerivAt.add hg.hasFDerivAt)

lemma rot_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rot i j (fun y => f y - g y) x = rot i j f x - rot i j g x := by
  rw [rot_eq i j f, rot_eq i j g]
  exact rot_of i j (hf.hasFDerivAt.sub hg.hasFDerivAt)

lemma rot_neg : rot i j (fun y => -f y) x = -rot i j f x := by
  rw [rot, rot, pd_neg, pd_neg, smul_neg, smul_neg, neg_sub_neg, neg_sub]

lemma rot_clm (A : E →L[ℝ] F) (hf : DifferentiableAt ℝ f x) :
    rot i j (fun y => A (f y)) x = A (rot i j f x) := by rw [rot_eq, fderiv_clm A hf, rot_eq]

lemma rot_smul {a : X d → ℝ} (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    rot i j (fun y => a y • f y) x = rot i j a x • f x + a x • rot i j f x := by
  rw [rot_eq i j a, rot_eq i j f, add_comm]
  exact rot_of i j (ha.hasFDerivAt.smul hf.hasFDerivAt)

lemma rot_mul {a b : X d → ℝ} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    rot i j (fun y => a y * b y) x = rot i j a x * b x + a x * rot i j b x :=
  rot_smul i j ha hb

lemma rot_const_smul (a : ℝ) (hf : DifferentiableAt ℝ f x) :
    rot i j (fun y => a • f y) x = a • rot i j f x := by
  rw [rot_smul i j (differentiableAt_const a) hf, rot_const, zero_smul, zero_add]

lemma rot_sum {ι : Type*} {s : Finset ι} {f : ι → X d → E}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    rot i j (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, rot i j (f a) x := by
  simp only [rot_eq]
  rw [(HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt).fderiv, sum_apply]

lemma rot_chain {g : E → F} (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    rot i j (fun y => g (f y)) x = fderiv ℝ g (f x) (rot i j f x) := by
  rw [rot_eq, fderiv_chain hg hf, rot_eq]

lemma rot_coord (k : Fin d) (x : X d) :
    rot i j (fun y => y k) x = rotVec i j x k :=
  rot_of i j (ContinuousLinearMap.proj k).hasFDerivAt

lemma rot_local (h : f =ᶠ[𝓝 x] g) : rot i j f x = rot i j g x := by
  rw [rot_eq, rot_eq, h.fderiv_eq]

lemma rot_local_ev (h : f =ᶠ[𝓝 x] g) : rot i j f =ᶠ[𝓝 x] rot i j g :=
  h.eventuallyEq_nhds.mono fun _ => rot_local i j

lemma rot_congr_ev (hf : CAt 1 f x) (hg : CAt 1 g x) (h : f =ᶠ[𝓝[shell d] x] g) :
    rot i j f =ᶠ[𝓝[shell d] x] rot i j g := by
  filter_upwards [self_mem_nhdsWithin, (hf.ev (by decide)).filter_mono nhdsWithin_le_nhds,
    (hg.ev (by decide)).filter_mono nhdsWithin_le_nhds, eventually_eventually_nhdsWithin.mpr h]
    with y hy hf hg h
  exact rot_congr i j hy hf.diff1 hg.diff1 h

lemma rots_congr_ev (w) (hf : CAt w.length f x) (hg : CAt w.length g x)
    (h : f =ᶠ[𝓝[shell d] x] g) : rots w f =ᶠ[𝓝[shell d] x] rots w g := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] at hf hg
    exact rot_congr_ev _ _ (hf.rots w le_rfl) (hg.rots w le_rfl)
      (ih (hf.lower le_add_self) (hg.lower le_add_self))

/-! ## Basic Laplacian calculus -/

private lemma angLap_congr_aux
    (h : ∀ i j, rot i j (rot i j f) x = rot i j (rot i j g) x) :
    angLap f x = angLap g x := by simp only [angLap, h]

lemma angLap_congr (hx : x ∈ shell d) (hf : CAt 2 f x) (hg : CAt 2 g x)
    (h : f =ᶠ[𝓝[shell d] x] g) : angLap f x = angLap g x :=
  angLap_congr_aux fun i j => (rots_congr_ev [(i, j), (i, j)] hf hg h).eq_of_nhdsWithin hx

lemma angLap_local (h : f =ᶠ[𝓝 x] g) : angLap f x = angLap g x :=
  angLap_congr_aux fun i j => rot_local i j (rot_local_ev i j h)

@[simp] lemma angLap_const (c : E) (x : X d) : angLap (fun _ => c) x = 0 := by
  simp only [angLap, show ∀ i j (a : E), rot (d := d) i j (fun _ => a) = fun _ => 0
    from fun _ _ _ => funext (rot_const _ _ _), Finset.sum_const_zero, smul_zero]

lemma angLap_clm (A : E →L[ℝ] F) (hf : CAt 2 f x) :
    angLap (fun y => A (f y)) x = A (angLap f x) := by
  have h (i j) :
      rot i j (rot i j (fun y => A (f y))) x = A (rot i j (rot i j f) x) :=
    (rot_local i j ((hf.ev (by decide)).mono fun _ hy =>
      rot_clm i j A (hy.diff (by decide)))).trans (rot_clm i j A (hf.rot i j le_rfl).diff1)
  simp only [angLap, h, map_smul, map_sum]

lemma angLap_add (hf : CAt 2 f x) (hg : CAt 2 g x) :
    angLap (fun y => f y + g y) x = angLap f x + angLap g x := by
  let A := ContinuousLinearMap.fst ℝ E E
  let B := ContinuousLinearMap.snd ℝ E E
  have h : CAt 2 (fun y => (f y, g y)) x := hf.prodMk hg
  exact (angLap_clm (A + B) h).trans
    (congrArg₂ (· + ·) (angLap_clm A h).symm (angLap_clm B h).symm)

lemma angLap_const_smul (a : ℝ) (hf : CAt 2 f x) :
    angLap (fun y => a • f y) x = a • angLap f x :=
  angLap_clm (a • ContinuousLinearMap.id ℝ E) hf

lemma angLap_neg : angLap (fun y => -f y) x = -angLap f x := by
  have h (i j) : rot i j (fun y => -f y) = fun y => -rot i j f y := funext fun _ => rot_neg ..
  simp only [angLap, h, rot_neg, Finset.sum_neg_distrib, smul_neg]

lemma angLap_sub (hf : CAt 2 f x) (hg : CAt 2 g x) :
    angLap (fun y => f y - g y) x = angLap f x - angLap g x := by
  simp only [sub_eq_add_neg]
  rw [angLap_add hf (show CAt 2 (fun y => -g y) x from hg.neg), angLap_neg]

lemma angLap_sum {ι : Type*} {s : Finset ι} {f : ι → X d → E}
    (hf : ∀ a ∈ s, CAt 2 (f a) x) :
    angLap (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, angLap (f a) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ a ∈ s, CAt 2 (f a) x := fun _ h => hf _ (Finset.mem_insert_of_mem h)
    simp only [Finset.sum_insert ha]
    rw [angLap_add (hf a (Finset.mem_insert_self ..)) (ContDiffAt.sum hs), ih hs]

lemma angLap_smul {a : X d → ℝ} (ha : CAt 2 a x) (hf : CAt 2 f x) :
    angLap (fun y => a y • f y) x =
      angLap a x • f x + a x • angLap f x +
        ∑ i, ∑ j, rot i j a x • rot i j f x := by
  have da := ha.diff (by decide)
  have df := hf.diff (by decide)
  have h (i j) :
      rot i j (rot i j (fun y => a y • f y)) x =
        rot i j (rot i j a) x • f x + a x • rot i j (rot i j f) x +
          (2 : ℝ) • (rot i j a x • rot i j f x) := by
    have da' := (ha.rot i j le_rfl).diff1
    have df' := (hf.rot i j le_rfl).diff1
    have e : rot i j (fun y => a y • f y) =ᶠ[𝓝 x]
        fun y => rot i j a y • f y + a y • rot i j f y := by
      filter_upwards [ha.ev (by decide), hf.ev (by decide)] with _ ha hf
      exact rot_smul i j (ha.diff (by decide)) (hf.diff (by decide))
    rw [rot_local i j e, rot_add i j (da'.fun_smul df) (da.fun_smul df'),
      rot_smul i j da' df, rot_smul i j da df', two_smul ℝ]
    abel
  simp only [angLap, h, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, smul_add]
  module

/-! ## Trace formula -/

lemma X.sum_axis (x : X d) : ∑ i, x i • axis (X d) i = x := Axes.expansion x

lemma sum_rotVec (v x : X d) :
    ∑ i, v i • rotVec i j x = (v ⬝ᵥ x) • axis (X d) j - x j • v := by
  simp only [rotVec, smul_sub, smul_comm _ (x j), Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, X.sum_axis, dotProduct, Finset.sum_smul]
  simp only [smul_smul]

lemma sum_rot (f : X d → E) (v x : X d) :
    ∑ i, v i • rot i j f x =
      (v ⬝ᵥ x) • pd j f x - x j • fderiv ℝ f x v := by
  simp only [rot_eq, ← map_smul, ← map_sum]
  rw [sum_rotVec, map_sub, map_smul]
  rfl

lemma fderiv_tan_rot (hx : x ∈ shell d) (f : X d → E) (v : X d) :
    fderiv ℝ f x (tanPart x v) = ∑ j, v j • ∑ i, x i • rot i j f x := by
  simp only [sum_rot, dot_of_mem_shell hx, one_smul, smul_sub, smul_smul,
    Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [tanPart, map_sub, map_smul, fderiv_eq_sum f _ v, dotProduct_comm x v]
  rfl

lemma fderiv_rot (hf : CAt 2 f x) (v : X d) :
    fderiv ℝ (rot i j f) x v =
      fderiv ℝ (fderiv ℝ f) x v (rotVec i j x) + fderiv ℝ f x (rotVec i j v) := by
  rw [funext (rot_eq i j f)]
  rw [fderiv_eval (hf.fderiv_c le_rfl).diff1 (differentiable_rotVec i j x)]
  have : fderiv ℝ (rotVec i j) x v = rotVec i j v :=
    (rotVecL i j).hasFDerivAt.fderiv_apply v
  rw [this]

lemma fderiv_rot_comm (hf : CAt 2 f x) (v : X d) :
    fderiv ℝ (rot i j f) x v =
      rot i j (fun y => fderiv ℝ f y v) x + fderiv ℝ f x (rotVec i j v) := by
  rw [fderiv_rot i j hf, rot_eq, fderiv_eval_const (hf.fderiv_c le_rfl).diff1,
    hf.isSymmSndFDerivAt (by simp) v]

lemma pd_rot (hf : CAt 2 f x) (k : Fin d) :
    pd k (rot i j f) x =
      rot i j (pd k f) x +
        ((if i = k then pd j f x else 0) - (if j = k then pd i f x else 0)) := by
  rw [pd, fderiv_rot_comm i j hf, rotVec, map_sub, map_smul, map_smul]
  simp only [axis_apply, ite_smul, one_smul, zero_smul]
  rfl

lemma angLap_pd_rot (f : X d → E) (x : X d) :
    angLap f x = ∑ j, ∑ i, x i • pd j (rot i j f) x := by
  have h (i j) :
      rot i j (rot i j f) x =
        x i • pd j (rot i j f) x + x j • pd i (rot j i f) x := by
    rw [rot, funext (rot_swap i j f), pd_neg, smul_neg, sub_eq_add_neg]
  simp only [angLap, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  module

lemma pd_pd_eq_fderiv (hf : CAt 2 f x) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (axis _ i) (axis _ j) :=
  fderiv_eval_const (hf.fderiv_c le_rfl).diff1 _ _

lemma angLap_eq (hf : CAt 2 f x) :
    angLap f x = len x ^ 2 • (∑ i, pd i (pd i f) x)
      - fderiv ℝ (fderiv ℝ f) x x x
      - ((d : ℝ) - 1) • fderiv ℝ f x x := by
  have h₁ : ∑ i, x i • pd i f x = fderiv ℝ f x x := (fderiv_eq_sum f x x).symm
  have h₂ (i) : fderiv ℝ (pd i f) x x =
      fderiv ℝ (fderiv ℝ f) x x (axis _ i) := fderiv_eval_const (hf.fderiv_c le_rfl).diff1 _ _
  have h₃ (L : X d →L[ℝ] E) : ∑ i, x i • L (axis _ i) = L x := by
    simp only [← map_smul, ← map_sum, X.sum_axis]
  -- Expand as ∑ⱼ ∑ᵢ xᵢ ∂ⱼ(rot i j f), commute ∂ⱼ in, then do the i sum.
  simp only [angLap_pd_rot, pd_rot _ _ hf, ite_true, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_rot, ← len_sq_dot, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, h₁, h₂]
  -- Now contract the j sums; commutator contribution (1-d) Df(x)x.
  rw [← Finset.smul_sum, h₃, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    sub_smul, one_smul, Nat.cast_smul_eq_nsmul, sub_eq_add_neg _ (_ - _), neg_sub]

lemma angLap_trace (hf : CAt 2 f x) :
    angLap f x =
      len x ^ 2 • (∑ i, fderiv ℝ (fderiv ℝ f) x (axis _ i) (axis _ i))
      - fderiv ℝ (fderiv ℝ f) x x x - ((d : ℝ) - 1) • fderiv ℝ f x x := by
  simp only [angLap_eq hf, pd_pd_eq_fderiv _ _ hf]

/-! ## Orthogonal invariance -/

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (U : E →L[ℝ] F) {f : F → G} {x : E}

lemma fderiv_comp_clm (hf : DifferentiableAt ℝ f (U x)) (v : E) :
    fderiv ℝ (fun y => f (U y)) x v = fderiv ℝ f (U x) (U v) :=
  (hf.hasFDerivAt.comp x U.hasFDerivAt).fderiv_apply v

lemma fderiv₂_comp_clm (hf : CAt 2 f (U x)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (U y))) x v w =
      fderiv ℝ (fderiv ℝ f) (U x) (U v) (U w) := by
  have g := (hf.chain U.contDiff.contDiffAt)
  rw [← fderiv_eval_const (g.fderiv_c le_rfl).diff1,
    ← fderiv_eval_const (hf.fderiv_c le_rfl).diff1]
  have e : (fun p => fderiv ℝ (fun y => f (U y)) p w) =ᶠ[𝓝 x]
      (fun p => fderiv ℝ f (U p) (U w)) :=
    ((U.continuous.tendsto x).eventually (hf.ev (by decide))).mono
      fun _ hp => fderiv_comp_clm U (hp.diff (by decide)) w
  rw [e.fderiv_eq]
  exact fderiv_comp_clm U ((hf.fderiv_c le_rfl).diff1.clm_apply (differentiableAt_const _)) v

end

section
variable (U : X d →L[ℝ] X d) (hU : ∀ x, len (U x) = len x)
include hU

lemma sum_smul_map_axis (x : X d) :
    ∑ i, (x ⬝ᵥ U (axis _ i)) • U (axis _ i) = x := by
  obtain ⟨y, rfl⟩ := (bijective_of_len U hU).2 x
  simp only [dot_map_of_len U hU, dot_axis, ← map_smul, ← map_sum, X.sum_axis]

lemma trace_map_axis (B : X d →L[ℝ] X d →L[ℝ] E) :
    ∑ i, B (U (axis _ i)) (U (axis _ i)) = ∑ i, B (axis _ i) (axis _ i) := by
  calc
    _ = ∑ i, ∑ j, (axis _ j ⬝ᵥ U (axis _ i)) • B (axis _ j) (U (axis _ i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => arg 1; arg 2; rw [← X.sum_axis (U _)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, axis_dot]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← map_smul (B _), ← map_sum (B _), sum_smul_map_axis U hU]

lemma angLap_map (hf : CAt 2 f (U x)) :
    angLap (fun y => f (U y)) x = angLap f (U x) := by
  rw [angLap_trace (hf.chain U.contDiff.contDiffAt), angLap_trace hf]
  simp only [fderiv₂_comp_clm U hf, fderiv_comp_clm U (hf.diff (by decide)),
    trace_map_axis U hU, hU]

end

lemma angLap_neg_input (hf : CAt 2 f (-x)) :
    angLap (fun y => f (-y)) x = angLap f (-x) :=
  angLap_map (-ContinuousLinearMap.id ℝ _) len_neg hf

/-! ## Polar formula -/

lemma rot_scale (r : ℝ) (hf : DifferentiableAt ℝ f (r • x)) :
    rot i j (fun y => f (r • y)) x = rot i j f (r • x) := by
  have h : rotVec i j (r • x) = r • rotVec i j x := map_smul (rotVecL i j) _ _
  rw [rot_eq, rot_eq, h]
  exact fderiv_comp_clm (r • ContinuousLinearMap.id ℝ (X d)) (x := x) hf _

lemma angLap_scale (r : ℝ) (hf : CAt 2 f (r • x)) :
    angLap (fun y => f (r • y)) x = angLap f (r • x) := by
  have t : ContinuousAt (fun y => r • y) x := by fun_prop
  have e (i j) : rot i j (fun y => f (r • y)) =ᶠ[𝓝 x] fun y => rot i j f (r • y) :=
    (t.eventually (hf.ev (by decide))).mono fun _ h => rot_scale i j r (h.diff (by decide))
  simp only [angLap, rot_local _ _ (e _ _), rot_scale _ _ r (hf.rot _ _ le_rfl).diff1]

lemma deriv_ray {r : ℝ} (hf : DifferentiableAt ℝ f (r • x)) :
    deriv (fun t : ℝ => f (t • x)) r = fderiv ℝ f (r • x) x := by
  have h : HasDerivAt (fun t : ℝ => t • x) x r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const x
  exact (hf.along_path h rfl).deriv

lemma deriv_deriv_ray {r : ℝ} (hf : CAt 2 f (r • x)) :
    deriv (deriv (fun t : ℝ => f (t • x))) r =
      fderiv ℝ (fderiv ℝ f) (r • x) x x := by
  have t : ContinuousAt (fun t : ℝ => t • x) r := by fun_prop
  have e : deriv (fun t : ℝ => f (t • x)) =ᶠ[𝓝 r] fun t => fderiv ℝ f (t • x) x :=
    (t.eventually (hf.ev (by decide))).mono fun _ h => deriv_ray (h.diff (by decide))
  have d := (hf.fderiv_c le_rfl).diff1
  rw [e.deriv_eq, deriv_ray (d.clm_apply (differentiableAt_const x)), fderiv_eval_const d]

lemma lap_polar {r : ℝ} (hr : r ≠ 0) (hx : x ∈ shell d) (hf : CAt 2 f (r • x)) :
    ∑ i, pd i (pd i f) (r • x) =
      deriv (deriv (fun t : ℝ => f (t • x))) r +
      (((d : ℝ) - 1) / r) • deriv (fun t : ℝ => f (t • x)) r +
      (r ^ 2)⁻¹ • angLap (fun y => f (r • y)) x := by
  rw [angLap_scale r hf, angLap_eq hf, len_smul, len_of_mem_shell hx, mul_one, sq_abs,
    deriv_deriv_ray hf, deriv_ray (hf.diff (by decide))]
  simp only [map_smul, smul_apply]
  match_scalars <;> field_simp <;> ring

/-! ## Zonal formula -/

def X.dotL (x : X d) : X d →L[ℝ] ℝ :=
  ((dotProductBilin ℝ ℝ) x).toContinuousLinearMap

lemma X.dotL_apply (x y : X d) : dotL x y = x ⬝ᵥ y := rfl

lemma fderiv₂_eq_deriv {a : ℝ → E} {t : ℝ} (ha : CAt 2 a t) (v w : ℝ) :
    fderiv ℝ (fderiv ℝ a) t v w = (v * w) • deriv (deriv a) t := by
  have h : fderiv ℝ (fderiv ℝ a) t v 1 = fderiv ℝ (deriv a) t v :=
    (fderiv_eval_const (ha.fderiv_c le_rfl).diff1 v 1).symm
  rw [mul_comm, mul_smul, ← fderiv_eq_smul_deriv, ← h, ← map_smul, smul_eq_mul, mul_one]

lemma angLap_zonal (z : X d) {a : ℝ → E} (ha : CAt 2 a (z ⬝ᵥ x)) :
    angLap (fun y => a (z ⬝ᵥ y)) x =
      (len x ^ 2 * len z ^ 2 - (z ⬝ᵥ x) ^ 2) • deriv (deriv a) (z ⬝ᵥ x) -
        (((d : ℝ) - 1) * (z ⬝ᵥ x)) • deriv a (z ⬝ᵥ x) := by
  change angLap (fun y => a (X.dotL z y)) x = _
  change CAt 2 a (X.dotL z x) at ha
  rw [angLap_trace (ha.chain (X.dotL z).contDiff.contDiffAt),
    fderiv_comp_clm _ (ha.diff (by decide)), fderiv_eq_smul_deriv (X.dotL z x)]
  simp only [fderiv₂_comp_clm _ ha, fderiv₂_eq_deriv ha]
  simp only [X.dotL_apply, dot_axis, ← Finset.sum_smul, smul_smul]
  rw [sub_smul, len_sq_dot z, sq (z ⬝ᵥ x)]
  rfl

/-! ## Smooth family -/

lemma CAt.rot_snd {f : F × X d → E} {z : F} (hf : CAt k f (z, x)) (i j : Fin d)
    (hl : l + 1 ≤ k) :
    CAt l (fun p => StableAttractors.rot i j (fun y => f (p.1, y)) p.2) (z, x) := by
  simp only [rot_eq]
  exact (hf.fderiv_snd hl).clm_apply
    ((contDiff_rotVec i j).contDiffAt.comp _ contDiffAt_snd)

lemma CAt.angLap_snd {f : F × X d → E} {z : F} (hf : CAt k f (z, x)) (hl : l + 2 ≤ k) :
    CAt l (fun p => StableAttractors.angLap (fun y => f (p.1, y)) p.2) (z, x) := by
  rw [show (2 : ℕ∞) = 1 + 1 from rfl, ← add_assoc] at hl
  exact (CAt.const _).smul (.sum fun i _ => .sum fun j _ =>
    (hf.rot_snd i j hl).rot_snd i j le_rfl)

lemma rot_interchange (f : F → X d → E) {z : F}
    (hf : CAt 2 (fun p => f p.1 p.2) (z, x)) (v : F) :
    fderiv ℝ (fun a => rot i j (f a) x) z v =
      rot i j (fun y => fderiv ℝ (fun a => f a y) z v) x := by
  simp only [rot_eq]
  exact fderiv_interchange f hf v _

lemma angLap_interchange (f : F → X d → E) {z : F}
    (hf : CAt 3 (fun p => f p.1 p.2) (z, x)) (v : F) :
    fderiv ℝ (fun a => angLap (f a) x) z v =
      angLap (fun y => fderiv ℝ (fun a => f a y) z v) x := by
  have h (i j : Fin d) :
      DifferentiableAt ℝ (fun a => rot i j (rot i j (f a)) x) z :=
    ((hf.rot_snd i j le_rfl).rot_snd i j le_rfl).left.diff1
  have hs (i : Fin d) : DifferentiableAt ℝ (fun a => ∑ j, rot i j (rot i j (f a)) x) z :=
    .fun_sum fun j _ => h i j
  unfold angLap
  change fderiv ℝ ((1/2 : ℝ) • fun a => ∑ i, ∑ j, rot i j (rot i j (f a)) x) z v = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    fderiv_fun_sum (fun i _ => hs i), sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_sum (fun j _ => h i j), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rot_interchange i j (fun a => rot i j (f a)) (hf.rot_snd i j le_rfl)]
  refine rot_local i j ?_
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hf.ev (by decide))]
    with y hy
  exact rot_interchange i j f (hy.lower (by decide)) v

/-! ## Rotation flow -/

/-- Rotation by angle t in the positive i-to-j direction. -/
def axisTurn (t : ℝ) (x : X d) : X d :=
  x + Real.sin t • rotVec i j x + (1 - Real.cos t) • rotVec i j (rotVec i j x)

def axisTurnL (t : ℝ) : X d →L[ℝ] X d :=
  .id ℝ _ + Real.sin t • rotVecL i j + (1 - Real.cos t) • (rotVecL i j).comp (rotVecL i j)

lemma axisTurnL_apply (t : ℝ) (x : X d) : axisTurnL i j t x = axisTurn i j t x := rfl

@[simp] lemma axisTurn_zero (x : X d) : axisTurn i j 0 x = x := by simp [axisTurn]

@[fun_prop] lemma contDiff_axisTurn {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ × X d => axisTurn i j x.1 x.2) := by
  unfold axisTurn; fun_prop

@[fun_prop] lemma differentiable_axisTurn :
    Differentiable ℝ (fun x : ℝ × X d => axisTurn i j x.1 x.2) :=
  (contDiff_axisTurn (n := 1) i j).differentiable (by trivial)

@[fun_prop] lemma continuous_axisTurn :
    Continuous (fun x : ℝ × X d => axisTurn i j x.1 x.2) := (differentiable_axisTurn i j).continuous

lemma rotVec_cube (x : X d) :
    rotVec i j (rotVec i j (rotVec i j x)) = -rotVec i j x := by
  by_cases h : i = j
  · simp [rotVec, h]
  · have a (v) : rotVec i j v i = -v j := by simp [rotVec, h]
    have b (v) : rotVec i j v j = v i := by simp [rotVec, Ne.symm h]
    rw [rotVec, a, b, b, a, rotVec, neg_smul, neg_smul, neg_sub, neg_sub_neg]

lemma hasDerivAt_axisTurn (t : ℝ) (x : X d) :
    HasDerivAt (fun s => axisTurn i j s x) (rotVec i j (axisTurn i j t x)) t := by
  unfold axisTurn
  convert! ((hasDerivAt_const t x).add ((Real.hasDerivAt_sin t).smul_const (rotVec i j x))).add
    (((Real.hasDerivAt_cos t).const_sub 1).smul_const (rotVec i j (rotVec i j x))) using 1
  rw [← rotVecL_apply, map_add, map_add, map_smul, map_smul]
  simp only [rotVecL_apply, rotVec_cube]
  module

lemma deriv_axisTurn (t : ℝ) (x : X d) :
    deriv (fun s => axisTurn i j s x) t = rotVec i j (axisTurn i j t x) :=
  (hasDerivAt_axisTurn i j t x).deriv

lemma len_axisTurn (t : ℝ) (x : X d) : len (axisTurn i j t x) = len x := by
  have hd : Differentiable ℝ (fun t => axisTurn i j t x) := by fun_prop
  have h (t) : deriv (fun t => axisTurn i j t x ⬝ᵥ axisTurn i j t x) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, fderiv_dot (hd _) (hd _),
      fderiv_apply_one_eq_deriv, deriv_axisTurn, dot_rotVec, dotProduct_comm, dot_rotVec, add_zero]
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [len_sq_dot, len_sq_dot]
  simpa only [axisTurn_zero] using is_const_of_deriv_eq_zero (by fun_prop) h t 0

lemma dot_axisTurn (t : ℝ) (x y : X d) :
    axisTurn i j t x ⬝ᵥ axisTurn i j t y = x ⬝ᵥ y :=
  dot_map_of_len (axisTurnL i j t) (len_axisTurn i j t) x y

lemma axisTurn_mem (t : ℝ) (hx : x ∈ shell d) : axisTurn i j t x ∈ shell d :=
  (len_axisTurn i j t x).trans hx

lemma deriv_comp_axisTurn {t : ℝ} (hf : DifferentiableAt ℝ f (axisTurn i j t x)) :
    deriv (fun s => f (axisTurn i j s x)) t = rot i j f (axisTurn i j t x) := by
  rw [rot_eq]
  exact (hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_axisTurn i j t x)).deriv

lemma deriv_axisTurn_zero (hf : DifferentiableAt ℝ f x) :
    deriv (fun s => f (axisTurn i j s x)) 0 = rot i j f x := by
  rw [deriv_comp_axisTurn, axisTurn_zero]
  rwa [axisTurn_zero]

/-- Differentiate `angLap_map` in the `axisTurn` flow parameter at 0. -/
lemma angLap_rot (hf : CAt 3 f x) :
    angLap (rot i j f) x = rot i j (angLap f) x := by
  have h₁ : (fun y => deriv (fun s => f (axisTurn i j s y)) 0) =ᶠ[𝓝 x] rot i j f :=
    (hf.ev (by decide)).mono fun _ hy => deriv_axisTurn_zero i j (hy.diff (by decide))
  have h₂ : (fun s => angLap (fun y => f (axisTurn i j s y)) x) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => angLap f (axisTurn i j s x)) := by
    have ht : ContinuousAt (fun s => axisTurn i j s x) 0 := by fun_prop
    simp only [ContinuousAt, axisTurn_zero] at ht
    filter_upwards [ht.eventually (hf.ev (by decide))] with s hs
    simp only [← axisTurnL_apply] at hs ⊢
    exact angLap_map _ (len_axisTurn i j s) (hs.lower (by decide))
  rw [← deriv_axisTurn_zero i j (hf.angLap le_rfl).diff1, ← h₂.deriv_eq,
    ← angLap_local h₁]
  refine (angLap_interchange (fun s y => f (axisTurn i j s y)) ?_ (1 : ℝ)).symm
  exact CAt.chain (by simpa only [axisTurn_zero]) (contDiff_axisTurn i j).contDiffAt

/-! ## Extra leading coordinate -/

variable {f g : X (d+1) → E} {t : ℝ} {z : X (d+1)}

lemma rot_slice (hf : DifferentiableAt ℝ f (X.cons t x)) :
    rot i j (fun y => f (X.cons t y)) x = rotT i j f (X.cons t x) := by
  simp only [rotT, rot, pd_slice _ hf, X.cons_succ]

lemma CAt.rotT (hf : CAt k f z) (i j : Fin d) (hl : l + 1 ≤ k) :
    CAt l (rotT i j f) z := hf.rot _ _ hl

lemma rotsT_cons (p : Fin d × Fin d) (w : List (Fin d × Fin d)) (f : X (d+1) → E) :
    rotsT (p::w) f = rotT p.1 p.2 (rotsT w f) := rfl

@[simp] lemma rotsT_nil (f : X (d+1) → E) : rotsT [] f = f := rfl

lemma CAt.rotsT (hf : CAt k f z) (w : List (Fin d × Fin d)) (hl : l + w.length ≤ k) :
    CAt l (rotsT w f) z := by
  let v := w.map (fun p => (p.1.succ, p.2.succ))
  have hv : l + v.length ≤ k := by simpa only [v, List.length_map]
  simpa only [StableAttractors.rotsT, StableAttractors.rotT, StableAttractors.rots, v, List.foldr_map] using hf.rots v hv

lemma CAt.angLapT (hf : CAt k f z) (hl : l + 2 ≤ k) :
    CAt l (angLapT f) z := by
  rw [show (2 : ℕ∞) = 1 + 1 from rfl, ← add_assoc] at hl
  exact (CAt.const _).smul (.sum fun i _ => .sum fun j _ =>
    (hf.rotT i j hl).rotT i j le_rfl)

lemma pd_rotT (hf : CAt 2 f z) :
    pd 0 (rotT i j f) z = rotT i j (pd 0 f) z := by simp [rotT, pd_rot _ _ hf]

lemma rots_slice (w : List (Fin d × Fin d)) (hf : CAt w.length f (X.cons t x)) :
    rots w (fun y => f (X.cons t y)) x = rotsT w f (X.cons t x) := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    rw [rots_cons, rotsT_cons]
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℕ∞)] at hf
    rw [← rot_slice p.1 p.2 (hf.rotsT w le_rfl).diff1]
    apply rot_local
    have h : ContinuousAt (X.cons t) x := by fun_prop
    exact (h.eventually (hf.ev (by simp))).mono fun y hy => ih (hy.lower le_add_self)

lemma angLap_slice (hf : CAt 2 f (X.cons t x)) :
    angLap (fun y => f (X.cons t y)) x = angLapT f (X.cons t x) := by
  unfold angLap angLapT
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact rots_slice [(i, j), (i, j)] hf

lemma shellT_tendsto_slice (t : ℝ) (x : X d) :
    Tendsto (X.cons t) (𝓝[shell d] x) (𝓝[shellT d] (X.cons t x)) :=
  (show ContinuousWithinAt (X.cons t) (shell d) x by fun_prop).tendsto_nhdsWithin
    fun _ h => cons_mem_shellT.mpr h

lemma shellT_tendsto_time (t : ℝ) (hx : x ∈ shell d) :
    Tendsto (fun s => X.cons s x) (𝓝 t) (𝓝[shellT d] (X.cons t x)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨show ContinuousAt (fun s => X.cons s x) t by fun_prop,
      Eventually.of_forall fun _ => cons_mem_shellT.mpr hx⟩

lemma shellT_pd_congr (hz : z ∈ shellT d)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h : f =ᶠ[𝓝[shellT d] z] g) : pd 0 f z = pd 0 g z := by
  obtain ⟨t, x, rfl⟩ : ∃ t x, X.cons t x = z := ⟨_, _, X.cons_tail z⟩
  rw [← deriv_time hf, ← deriv_time hg]
  exact (h.comp_tendsto (shellT_tendsto_time t (cons_mem_shellT.mp hz))).deriv_eq

lemma rotT_congr (hz : z ∈ shellT d)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h : f =ᶠ[𝓝[shellT d] z] g) : rotT i j f z = rotT i j g z := by
  obtain ⟨t, x, rfl⟩ : ∃ t x, X.cons t x = z := ⟨_, _, X.cons_tail z⟩
  rw [← rot_slice i j hf, ← rot_slice i j hg]
  refine rot_congr i j (cons_mem_shellT.mp hz) ?_ ?_ (h.comp_tendsto (shellT_tendsto_slice t x))
  · exact hf.comp x (by fun_prop)
  · exact hg.comp x (by fun_prop)

lemma angLapT_congr (hz : z ∈ shellT d)
    (hf : CAt 2 f z) (hg : CAt 2 g z)
    (h : f =ᶠ[𝓝[shellT d] z] g) : angLapT f z = angLapT g z := by
  obtain ⟨t, x, rfl⟩ : ∃ t x, X.cons t x = z := ⟨_, _, X.cons_tail z⟩
  rw [← angLap_slice hf, ← angLap_slice hg]
  exact angLap_congr (cons_mem_shellT.mp hz) hf.slice hg.slice
    (h.comp_tendsto (shellT_tendsto_slice t x))

lemma rotVec_succ (z : X (d+1)) :
    rotVec i.succ j.succ z = X.cons 0 (rotVec i j (X.tail z)) := by
  rw [rotVec, X.axis_succ, X.axis_succ]
  apply X.ext_tail
  · simp
  · simp only [X.tail_sub, X.tail_smul, X.tail_cons]
    rfl

lemma axisTurn_succ (t : ℝ) (z : X (d+1)) :
    axisTurn i.succ j.succ t z = X.cons (z 0) (axisTurn i j t (X.tail z)) := by
  apply X.ext_tail <;> simp [axisTurn, rotVec_succ]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
