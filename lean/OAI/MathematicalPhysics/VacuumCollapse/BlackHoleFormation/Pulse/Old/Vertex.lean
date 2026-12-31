module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Filling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.StressProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart
-- Reuse the spatial chart and Jacobian lemmas (internal to SB).
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Energy.Integral

/-!
# Repair near the cone: ramified control of the chopped approximations

The SB vertex energy estimate is conormal, while to continue from the
old solution we want ordinary jet convergence up to scri. We bridge this
by precomposing with a suitably high power in the depth variable. We
carry along two ordinary derivatives of the wave fields.

* `Paid.sup`: weighted Sobolev on a normalized slice.
* `Paid.low`: spend one ordinary derivative to remove the weight.
* `weighted`: the conormal chain rule gives ordinary jets after ramification.
* `vertex_ram`: this applies starting with SB's conormal costs through
  three translations. We obtain the following estimate: at points with
  spatial radius comparable to the unit, including right on the cone,
  all required jet norms cost the perturbation size `ε`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Vertex

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.FilterAll SmoothBranching.KArith SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra SmoothBranching.NP SmoothBranching.NP.CE SmoothBranching.NP.CE.Chamber _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open SmoothBranching.Past
open Filling (ram)

local notation "B" => vertex.Ω

/-!
## Local charts for conormal Sobolev

Reuse the spatial charts of SB's interior vector-field argument.
In these coordinates, one can differentiate conormally at bounded
cost. Near the boundary they have volume comparable to depth.
-/

def depth (x : Space) : ℝ := 1 - rad x

lemma ball {x : Space} : x ∈ B ↔ rad x ≤ 1 := by
  change (-1 ≤ rad x ∧ rad x ≤ 1) ↔ _
  exact and_iff_right (by karith [rad_nonneg x])

lemma slice (x) : vertex.X x = tx 1 x := by simp [X, sign, shift]

/-- `f` viewed in a ball chart around `x` on the normalized slice. -/
def onBall (x : Space) (f : V 4 → ℝ) : Space → ℝ := fun y =>
  f (LR.Energy.patch (vertex.X x) ((1/4 : ℝ) • y))

section
open SmoothBranching.Past.LR SmoothBranching.Past.LR.Energy

local notation "c" => (1/4 : ℝ)

def patchMap (x : Space) : Space → Space := pathSpace (vertex.X x) c

lemma t_X (x) : t (vertex.X x) = 1 := by rw [slice, t_tx]

lemma patch_eq (x y) :
    patch (vertex.X x) (c • y) = vertex.X (patchMap x y) :=
  t_sp_ext (by rw [time_patch, t_X, t_X]) (by rw [slice (patchMap x y), sp_tx]; rfl)

def D (x y : Space) : ℝ := baseD (vertex.X x) (c • y)

variable {x : Space} (hx : 0 < depth x)
include hx

lemma inside : Inside (vertex.X x) := by
  rw [Inside, slice, t_tx, sp_tx]; exact sub_pos.mp hx

lemma onBall_zero (f) : onBall x f 0 = f (vertex.X x) := by
  rw [onBall, smul_zero, patch_zero (inside hx)]

lemma transport : Transport B B (patchMap x) where
  cd y _ := ((inside hx).cd_chart.comp _
    (contDiffAt_const.tx (contDiffAt_const.fun_smul contDiffAt_id))).sp
  maps y _ := ball.mpr (by
    have h := patch_inside (inside hx) (c • y)
    rw [Inside, time_patch, t_X] at h
    exact h.le)
  inj := (path_inj (inside hx) (by karith)).injOn

lemma D_bounds {y} (hy : y ∈ B) : (1/2 : ℝ) ≤ D x y ^ 2 ∧ D x y ^ 2 ≤ 2 := by
  rw [D, baseD, (inside hx).den_sq, sp_tx, θ, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_comm y (n _), ← rad_sq y]
  simp only [smul_eq_mul]
  obtain ⟨hl, hh⟩ := abs_le.mp ((abs_dotProduct_le (n _) y).trans
    ((mul_le_of_le_one_left (rad_nonneg _) ((inside hx).rad_n).le).trans (ball.mp hy)))
  exact ⟨by karith [hl, sq_nonneg (rad y)],
    by karith [hh, pow_le_one₀ (rad_nonneg y) (ball.mp hy) (n := 2)]⟩

lemma determinant (y) :
    detJ (patchMap x) y =
      c^3 * (Q (vertex.X x) / D x y ^ 2 / D x y ^ 3) := by
  rw [detJ, ← det_eq, patchMap, det_path (inside hx), vol, time_patch,
    t_X, one_pow, one_mul, Q_patch (inside hx), D]

omit hx in
lemma gen_succ (f : V 4 → ℝ) (q) (i : Fin 3) :
    LR.Z i.succ f q = CE.Z (some (i.succ, 0)) f q := by
  rw [LR.Z, CE.Z, field_succ, vec, normal, eta_mulVec_apply, eta_mulVec_apply,
    ite_eq_right (Fin.succ_ne_zero i), ite_eq_left rfl, neg_smul, sub_neg_eq_add]
  congr 1
  ext j
  cases j using Fin.cases <;> simp [t, sp, Pi.single_apply]

omit hx in
lemma pd_small {g : V 4 → ℝ} {y : Space}
    (hg : DifferentiableAt ℝ g (tx 0 (c • y))) (i : Fin 3) :
    pd i (fun z => g (tx 0 (c • z))) y = c * pd i.succ g (tx 0 (c • y)) := by
  rw [← pd_tx_right hg, pd, fderiv_comp_smul (f := fun w => g (tx 0 w))]
  rfl

lemma diff_patch_pd {y} {f : V 4 → ℝ}
    (hf : DifferentiableAt ℝ f (vertex.X (patchMap x y))) (i : Fin 3) :
    pd i (onBall x f) y =
      c * ((D x y)⁻¹ *
        (onBall x (CE.Z (some (i.succ, 0)) f) y -
          n (vertex.X (patchMap x y)) i * onBall x (CE.Z none f) y)) := by
  rw [← patch_eq] at hf ⊢
  unfold patch at hf
  have hp := hf.comp _ ((inside hx).diff_chart (z := tx 0 (c • y)))
  refine (pd_small hp i).trans ?_
  unfold Function.comp
  rw [(inside hx).pd_succ_chart (by simp) hf i, gen_succ]
  rfl

end

section
open SmoothBranching.Ultra.Extensions

variable {x y : Hy Space}

section
variable (hx : Ev (0 < depth x)) (hy : Ev (y ∈ B))
include hx hy

lemma D_unit : D x y ≐ 1 := by
  ugrow [show Ev ((1/2 : ℝ) ≤ D x y ^ 2 ∧ D x y ^ 2 ≤ 2) from
    filter_all _ => D_bounds ¡hx ¡hy]

lemma jacobian : depth x ≲ detJ (patchMap x) y := by
  have q : Ev (depth x ≤ LR.Q (vertex.X x)) := filter_all _ => by
    rw [slice, LR.Q, LR.t_tx, sp_tx, ← rad_sq, div_one, depth]
    karith [sub_pos.mp ¡hx * rad_nonneg x]
  have e : Ev (detJ (patchMap x) y =
      (1/4 : ℝ)^3 * (LR.Q (vertex.X x) / D x y ^ 2 / D x y ^ 3)) :=
    filter_all _ => determinant ¡hx y
  ugrow [hx, q, e, D_unit hx hy]

/-- Coordinate derivatives are paid for by bounded combinations of
conormal derivatives, by `diff_patch_pd`. -/
lemma grad {f : Hy (V 4 → ℝ)}
    (hf : Ev (DifferentiableAt ℝ f (vertex.X (patchMap x y))))
    {v : Hy Space} (hv : ‖v‖ ≲ 1) {p : ℕ} (he : Even p) (hp : p ≠ 0) :
    fderiv ℝ (onBall x f) y v ^ p ≲ ∑ g : Gen, onBall x (Z g f) y ^ p := by
  simp only [fderiv_apply_eq_sum_pd, smul_eq_mul]
  apply pow_bound_sum hp
  intro i
  have mul {s t u : Hy ℝ} (hs : s ≲ 1) (ht : t ^ p ≲ u) : (s*t)^p ≲ u := by
    simp only [mul_pow]
    exact coeff (by simpa using hs.pow p) ht
  obtain ⟨_, near⟩ := hv.shadowOne_norm
  apply mul (near.apply i).boundOne
  have term (g) := one_term (f := fun g => onBall x (Z g f) y ^ p)
    (.of_forall (fun _ => he.pow_nonneg _)) g
  have n : LR.n (vertex.X (patchMap x y)) i ≲ 1 :=
    Bound.of_abs_le <| filter_all _ => by
      rw [← patch_eq, ← Real.norm_eq_abs, abs_one]
      exact (norm_le_pi_norm _ _).trans ((LR.Energy.patch_inside (inside ¡hx) _).norm_n.le)
  exact (Bound.of_ev_eq (filter_all _ => congrArg (·^p) (diff_patch_pd ¡hx ¡hf i))).trans
    (mul (by ugrow []) (mul (by ugrow [D_unit hx hy])
      (pow_bound_sub (term _) (mul n (term _)))))

end

/-!
## Pointwise estimates on the normalized slice

`Paid r k n` gives L² bounds for up to `k` conormal and `n` ordinary
differentiations, in arbitrary order. We encode these in a frequency
as in SB; importantly, the commutation calculus comes for free.

With two spare conormal derivatives, the slice Sobolev inequality
applied in our local coordinates gives pointwise estimates with inverse
square root loss in the depth (coming from the volume scaling). One
extra ordinary derivative thus suffices to remove this loss by integration
along radial segments.
-/

def Paid (r : Hy ℝ) (k n : ℕ) (f : Hy (V 4 → ℝ)) : Prop :=
  ∃ p, Cheap vertex p ∧ ∀ x : Hy Space, Ev (x ∈ B) →
    Cost (p.pitch (vertex.X x)) k n n (r * p.D (vertex.X x)^2) f (vertex.X x)

namespace Paid

variable {k n : ℕ} {r : Hy ℝ} {f : Hy (V 4 → ℝ)}

lemma lower (hf : Paid r k n f) {k'} (h : k' ≤ k) : Paid r k' n f := by
  obtain ⟨p, c, hf⟩ := hf
  exact ⟨p, c, fun x hx => (hf x hx).lower h⟩

lemma step (hf : Paid r (k+1) n f) (g) : Paid r k n (Z g f) := by
  obtain ⟨p, c, hf⟩ := hf
  exact ⟨p, c, fun x hx => (hf x hx).z g⟩

lemma ordinary (hf : Paid r k (n+1) f) (i) : Paid r k n (pd i f) := by
  obtain ⟨p, c, hf⟩ := hf
  exact ⟨p, c, fun x hx => (hf x hx).pd_free i⟩

lemma cd (hf : Paid r k n f) : Ev (∀ x ∈ B, ContDiffAt ℝ 1 f (vertex.X x)) := by
  obtain ⟨p, c, hf⟩ := hf
  exact ev_forall.mpr fun x => ev_imp.mpr fun hx => (hf x hx).sm 1

lemma mass (hf : Paid r k n f) : Lp vertex 2 r f := by
  have cd := hf.cd
  obtain ⟨p, c, hf⟩ := hf
  have m := Mass.mul_left c (.of_forall (sq_nonneg _)) (.refl (r^2))
  simp only [mul_one] at m
  refine m.control ?_ (.of_forall (fun _ _ => sq_nonneg _)) ?_
  · exact filter_all _ => fun _ hx =>
      ((((¡cd) _ hx).continuousAt.comp (cont_X hx)).pow _).continuousWithinAt
  · intro x hx
    have h := (hf x hx).val
    ugrow [h]

lemma cd_ball (hf : Paid r k n f) (hx : Ev (0 < depth x)) :
    Ev (∀ y ∈ B, ContDiffAt ℝ 1 (onBall x f) y) := by
  filter_upwards [hf.cd, hx] with _ hf hx y hy
  have hb := (transport hx).maps hy
  unfold onBall
  simp only [patch_eq]
  exact (hf _ hb).comp y
    (((cd_X hb).of_le (by simp)).comp y ((transport hx).cd y hy))

def LBall (p : ℕ) (r : Hy ℝ) (x : Hy Space) (f : Hy (V 4 → ℝ)) : Prop :=
  Mass B ((r / √(depth x))^p) (fun y => onBall x f y ^ p)

lemma two (hf : Paid r k n f) (hx : Ev (0 < depth x)) : LBall 2 r x f := by
  have m := Mass.jacobian hf.mass vertex.compact
    (filter_all _ => transport ¡hx)
  have m' : Mass B (r^2) (fun y => |detJ (patchMap x) y| * onBall x f y ^ 2) := by
    simp only [onBall, patch_eq]; exact m
  refine (m'.mul_left (filter_all _ => (inv_pos.mpr ¡hx).le)
    (.refl ((depth x)⁻¹))).mono (t := (r / √(depth x))^2) ?_ |>.control ?_ ?_ ?_
  · ugrow [hx]
  · exact filter_all _ => fun _ hy =>
      (((¡(hf.cd_ball hx)) _ hy).continuousAt.pow _).continuousWithinAt
  · exact .of_forall (fun _ _ => sq_nonneg _)
  · intro y hy
    ugrow [jacobian hx hy, hx]

lemma sob (hf : Paid r k n f) (hx : Ev (0 < depth x)) {p : ℕ} (he : Even p) (hp : p ≠ 0)
    (hz : ∀ g, LBall p r x (Z g f)) :
    W vertex p (r / √(depth x)) (onBall x f)
      (fun y => ∑ g, onBall x (Z g f) y ^ p) where
  valid := trivial
  cd := hf.cd_ball hx
  mass := hf.two hx
  grad := Mass.sum _ vertex.compact hz
  rule hy hv :=
    grad hx hy (filter_all _ =>
      ((¡hf.cd) _ ((transport ¡hx).maps ¡hy)).differentiableAt one_ne_zero) hv he hp

lemma four (hf : Paid r 1 n f) (hx : Ev (0 < depth x)) : LBall 4 r x f :=
  (hf.sob hx even_two (by decide) (fun g => (hf.step g).two hx)).fourth

/-- Sharp inverse-square-root loss. (The estimate is vacuous at nonpositive depth.) -/
lemma sup (hf : Paid r 2 n f) :
    √(depth x) * f (vertex.X x) ≲ r := by
  by_cases hp : Ev (0 < depth x)
  · have est := (hf.sob hp (by decide : Even (4 : ℕ)) (by decide)
      (fun g => (hf.step g).four hp)).sup (x := 0) (.of_forall (by simp [ball]))
    have eq : Ev (onBall x f 0 = f (vertex.X x)) :=
      filter_all _ => onBall_zero ¡hp f
    ugrow [eq, est, hp]
  · ugrow [hp]

end Paid

/-! ### Integrating the loss -/

/-- Quadratically parametrized to cancel the inverse-square-root
singularity at the boundary. -/
def path (x : Space) (t : ℝ) := (1 - t^2) • x

lemma path_depth {x : Space} (hx : x ∈ B) {t : ℝ} (ht : t ∈ Icc 0 1) :
    t^2 ≤ depth (path x t) := by
  have h := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := 2))
  rw [depth, path, rad_smul, abs_of_nonneg h]
  exact le_sub_comm.mp (mul_le_of_le_one_right h (ball.mp hx))

lemma path_deriv (x t) : HasDerivAt (vertex.X ∘ path x) (-(2*t) • tx 0 x) t := by
  rw [funext slice, ← tx_smul, mul_zero]
  apply HasDerivAt.tx (hasDerivAt_const _ _)
  simpa using! ((((hasDerivAt_id' t).pow 2).const_sub 1).smul_const x)

lemma radial_mvt {x : Space} (hx : x ∈ B)
    {f : V 4 → ℝ} (hf : ∀ y ∈ B, DifferentiableAt ℝ f (vertex.X y)) :
    ∃ t ∈ Icc 0 1,
      f (vertex.X 0) - f (vertex.X x) =
        ∑ i, (-(2*t) • tx 0 x) i * pd i f (vertex.X (path x t)) := by
  have d (t) (ht : t ∈ Icc 0 1) : HasDerivAt (f ∘ vertex.X ∘ path x)
      (fderiv ℝ f (vertex.X (path x t)) (-(2*t) • tx 0 x)) t :=
    have mem := ball.mpr (sub_nonneg.mp ((sq_nonneg _).trans (path_depth hx ht)))
    (hf _ mem).hasFDerivAt.comp_hasDerivAt t (path_deriv x t)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  have a : path x 0 = x := by simp [path]
  have b : path x 1 = 0 := by simp [path]
  simp only [Function.comp_apply, a, b, sub_zero, div_one,
    fderiv_apply_eq_sum_pd, smul_eq_mul] at he
  exact ⟨t, Ioo_subset_Icc_self ht, he.symm⟩

/-- With an ordinary derivative: bounded through the boundary. -/
lemma Paid.low {r : Hy ℝ} {n : ℕ} {f : Hy (V 4 → ℝ)}
    (hf : Paid r 2 (n+1) f) (hx : Ev (x ∈ B)) :
    f (vertex.X x) ≲ r := by
  have he : Ev (∃ t ∈ Icc 0 1,
      f (vertex.X 0) - f (vertex.X x) =
        ∑ i, (-(2*t) • tx 0 x) i * pd i f (vertex.X (path x t))) :=
    filter_all _ => radial_mvt ¡hx (fun _ hy => ((¡hf.cd) _ hy).differentiableAt one_ne_zero)
  obtain ⟨t, h⟩ := ev_exists.mp he
  obtain ⟨ht, eq⟩ := ev_and.mp h
  have d : Ev (t^2 ≤ depth (path x t)) := filter_all _ => path_depth ¡hx ¡ht
  obtain ⟨_, _, nx⟩ := vertex.compact.exists_near hx
  have v := nx.map_nhds (f := tx 0) (continuousAt_const.tx continuousAt_id)
  have sub : f (vertex.X 0) - f (vertex.X x) ≲ r := by
    refine (Bound.of_ev_eq eq).trans (Bound.sum ?_)
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ugrow [d, (hf.ordinary i).sup (x := path x t), (v.apply i).boundOne]
  have center : f (vertex.X 0) ≲ r := by simpa [depth] using hf.sup (x := 0)
  simpa using center.sub sub

end

/-!
## From the slice bounds to ramified jets

Chain rule at points where one ordinary derivative is allowed with
inverse-square-root loss. We return to the original scale (comparable
to the slice scale) and use induction. A time differentiation of
`f ∘ ram` produces the factor `t^(m-1)`, which more than pays
for the loss. Each further time differentiation spends just one power:
the pushed-forward `t ∂t` is conormal. Spatial differentiation is
also conormal and doesn't touch the factor.
-/

section

variable {k m n : ℕ} {r : Hy ℝ} {f : Hy (V 4 → ℝ)}
  {z : Hy (V 4)} {d : Hy ℝ}

/-- The observation is on the slice after zooming. -/
structure OnSlice (m : ℕ) (z : Hy (V 4)) (d : Hy ℝ) : Prop where
  unit : d ≐ 1
  obs : ∃ x : Hy Space, Ev (x ∈ B) ∧ Ev (d • vertex.X x = ram m z) ∧
    Ev (d * depth x = z 0 ^ m)

/-- Smoothness and control after zooming to the unit slice.
Keep two spare conormal derivatives. -/
structure Read (q : Hy (V 4)) (d r : Hy ℝ) (k n : ℕ)
    (f : Hy (V 4 → ℝ)) : Prop where
  sm : Sm f q
  zoom : ∃ a, Paid r (k+2) n (scaleFn d a f)

namespace Read

variable {q : Hy (V 4)}

lemma lower (h : Read q d r k n f) {k'} (hk : k' ≤ k) : Read q d r k' n f := by
  obtain ⟨sm, a, paid⟩ := h
  exact ⟨sm, a, paid.lower (by omega)⟩

lemma step (h : Read q d r (k+1) n f) (g) : Read q d r k n (Z g f) := by
  obtain ⟨sm, a, paid⟩ := h
  exact ⟨sm.z g, a, by simpa only [Z_scale] using paid.step g⟩

lemma ordinary (h : Read q d r k (n+1) f) (i) : Read q d r k n (pd i f) := by
  obtain ⟨sm, a, paid⟩ := h
  exact ⟨sm.pd i, a+1, by simpa only [pd_scale] using paid.ordinary i⟩

lemma translations (h : Read q d r k n f) (l : List I) (hl : l.length ≤ n) :
    Read q d r k (n - l.length) (pds l f) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [List.length_cons] at *
    simp only [pds_cons]
    refine ordinary ?_ i
    simpa only [show n - (l.length + 1) + 1 = n - l.length by omega] using ih (by omega)

lemma val (obs : OnSlice m z d) (ht : z 0 ≲ 1)
    (h : Read (ram m z) d r k n f)
    {p : ℕ} (hp : n = 0 → m ≤ 2*p) :
    z 0 ^ p * f (ram m z) ≲ r := by
  obtain ⟨x, hx, eq, dep⟩ := obs.obs
  obtain ⟨a, hf⟩ := h.zoom
  have e : Ev (scaleFn d a f (vertex.X x) = d^a * f (ram m z)) :=
    filter_all _ => by rw [scaleFn_apply, ¡eq]
  have dn : 1 ≲ d^a := by simpa using obs.unit.2.pow a
  have paid := hf.lower (show 2 ≤ k+2 by omega)
  cases n with
  | succ n =>
    have tp : z 0 ^ p ≲ 1 := by simpa using ht.pow p
    ugrow [e, dn, tp, paid.low hx]
  | zero =>
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (hp rfl)
    have tp : (z 0 ^ p)^2 ≲ z 0 ^ m := by
      simp only [← pow_mul, mul_comm p, hb, pow_add]
      simpa using (Bound.refl (z 0 ^ m)).mul (ht.pow b)
    have dp : Ev (0 ≤ depth x) :=
      filter_all _ => sub_nonneg.mpr (ball.mp ¡hx)
    ugrow [e, dn, tp, dp, dep, obs.unit, paid.sup (x := x)]

end Read
end

section
open scoped SmoothBranching.KArith.Vector

variable {k m : ℕ} {r : Hy ℝ} {f : Hy (V 4 → ℝ)}
  {x : Hy (V 4)} {y : V 4}

/-! ### Generators in the ramified chart -/

def timePow (m : ℕ) (y : V 4) : ℝ := y 0 ^ m

lemma pow_cd (m) : ContDiff ℝ ∞ (timePow m) := (contDiff_apply ℝ ℝ 0).pow m

lemma pow_diff (m) : DifferentiableAt ℝ (timePow m) y :=
  (pow_cd m).contDiffAt.differentiableAt (by simp)

lemma pow_pd (m) (i) :
    pd i (timePow m) y =
      if 0 = i then m * y 0 ^ (m-1) else (0 : ℝ) := by
  rw [pd]
  unfold timePow
  rw [fderiv_fun_pow _ (differentiableAt_apply _ y), smul_apply,
    ← pd, pd_proj, nsmul_eq_mul, smul_eq_mul]
  split <;> simp

public lemma ram_cd (m) (hy : sp y ≠ 0) : ContDiffAt ℝ ∞ (ram m) y :=
  ((contDiffAt_rad_sp hy).add (pow_cd m).contDiffAt).tx contDiff_sp.contDiffAt

lemma ram_pd (m) (hy : sp y ≠ 0) (i) :
    pd i (ram m) y = tx
      (dir (sp y) ⬝ᵥ sp (Pi.single i 1) + pd i (timePow m) y)
      (sp (Pi.single i 1)) := by
  have ds : DifferentiableAt ℝ sp y := contDiff_sp.contDiffAt.differentiableAt one_ne_zero
  have hr := (differentiableAt_rad hy).comp y ds
  change pd i (fun z => tx ((rad ∘ sp) z + timePow m z) (sp z)) y = _
  rw [pd_tx (hr.fun_add (pow_diff m)) ds,
    pd_fun_add hr (pow_diff m), pd_comp (differentiableAt_rad hy) ds,
    pd_sp, fderiv_rad hy]

lemma ram_time (m) (hy : sp y ≠ 0) :
    pd 0 (ram m) y =
      ((m : ℝ) * y 0 ^ (m-1)) • (Pi.single 0 1 : V 4) := by
  rw [ram_pd m hy, pow_pd, ite_eq_left rfl, sp_single_zero, dotProduct_zero, zero_add,
    ← tx_single_zero, ← tx_smul, smul_zero, mul_one]

lemma ram_ne (m) (hy : sp y ≠ 0) : ram m y ≠ 0 := by
  intro h; apply hy
  simpa [ram] using congrArg sp h

/-- A sufficient condition for a vector field `v` along the ramification
to lie in this smooth span: the normal component is smoothly divisible
by the depth (`m`th power of the new time coordinate). -/
lemma ram_spans {v : V 4 → V 4} {d : V 4 → ℝ}
    (he : Even m) (hy : sp y ≠ 0)
    (hv : ContDiffAt ℝ ∞ v y)
    (hd : ContDiffAt ℝ ∞ d y)
    (h : ∀ z, sp z ≠ 0 → normal (ram m z) ⬝ᵥ v z = z 0 ^ m * d z) :
    Spans (ram m) y v := by
  have hr := ram_cd m hy
  have cd := (contDiffAt_pi.mp hr 0).add (contDiffAt_rad_sp hy)
  have hn (z : V 4) (hz : sp z ≠ 0) : -(ram m z 0 + rad (sp z)) ≠ 0 := by
    rw [ram, tx_zero]
    exact (neg_neg_of_pos (by karith [rad_pos_iff.mpr hz, he.pow_nonneg (z 0)])).ne
  refine spans_of_division hr (ram_ne m hy) hv (hd.div cd.neg (hn y hy)) ?_
  filter_upwards [continuous_sp.continuousAt.eventually_ne hy] with z hz
  rw [h z hz, quad_eq vertex]
  have edge' : vertex.edge (ram m z) = z 0 ^ m := by
    simp [edge, ram, sign]
  rw [edge', other, show sp (ram m z) = sp z from sp_tx .., sign, one_mul,
    Pi.div_apply, mul_assoc, mul_div_cancel₀ _ (hn z hz)]

lemma spans_time (he : Even m) (hy : sp y ≠ 0) :
    Spans (ram m) y (fun z => z 0 ^ m • (Pi.single 0 1 : V 4)) := by
  refine ram_spans he hy ((pow_cd m).contDiffAt.fun_smul contDiffAt_const)
    (contDiffAt_pi.mp (cd_normal.contDiffAt.comp y (ram_cd m hy)) 0) ?_
  intro z _
  rw [dotProduct_smul, dotProduct_single, mul_one]; rfl

lemma spans_space (he : Even m) (hy : sp y ≠ 0) (i : Fin 3) :
    Spans (ram m) y (pd i.succ (ram m)) := by
  refine ram_spans he hy ((ram_cd m hy).pd _ (by simp))
    (contDiffAt_pi.mp ((contDiffAt_dir hy).comp y contDiff_sp.contDiffAt) i).neg ?_
  intro z hz
  rw [ram_pd m hz, sp_single_succ, pow_pd, ite_eq_right (Fin.succ_ne_zero i).symm,
    add_zero, dotProduct_single, mul_one, normal, ram, dotProduct_comm,
    ← bil, bil_eta_tx, single_dotProduct, one_mul]
  change _ = z 0 ^ m * -(dir (sp z) i)
  have hi : rad (sp z) * dir (sp z) i = sp z i :=
    congrFun (rad_smul_dir (sp z)) i
  karith [hi]

/-! ### Jet estimates -/

def weight (m p : ℕ) (f : V 4 → ℝ) (z : V 4) : ℝ :=
  timePow p z • f (ram m z)

lemma weight_space {z} {u : V 4 → ℝ} (p)
    (hz : sp z ≠ 0) (hu : DifferentiableAt ℝ u (ram m z)) (i : Fin 3) :
    pd i.succ (weight m p u) z =
      timePow p z • fderiv ℝ u (ram m z) (pd i.succ (ram m) z) := by
  have d := (ram_cd m hz).differentiableAt (by simp)
  change pd i.succ (fun t => timePow p t • (u ∘ ram m) t) z = _
  rw [pd_fun_smul (pow_diff p) (hu.comp z d), pow_pd,
    ite_eq_right (Fin.succ_ne_zero i).symm, zero_smul, zero_add, pd_comp hu d]

lemma weight_time {z} {u : V 4 → ℝ} (p : ℕ) (hm : 0 < m)
    (hz : sp z ≠ 0) (hu : DifferentiableAt ℝ u (ram m z)) :
    pd 0 (weight m (p+1) u) z =
      ((p+1 : ℕ) : ℝ) • weight m p u z +
      (m : ℝ) • (timePow p z • fderiv ℝ u (ram m z)
        (z 0 ^ m • (Pi.single 0 1 : V 4))) := by
  have d := (ram_cd m hz).differentiableAt (by simp)
  change pd 0 (fun t => timePow (p+1) t • (u ∘ ram m) t) z = _
  rw [pd_fun_smul (pow_diff _) (hu.comp z d), pow_pd,
    ite_eq_left rfl, Nat.add_sub_cancel, pd_comp hu d, ram_time m hz, weight]
  obtain _ | m := m
  · omega
  simp only [map_smul, timePow, pow_succ, Nat.add_sub_cancel, Function.comp_apply]
  kmodule ℝ

lemma ram_sm (hn : Near (𝓝 y) x) (hy : sp y ≠ 0)
    (hf : Sm f (ram m x)) : Sm (f ∘ ram m) x := fun j =>
  filter_all _ => (¡(hf j)).comp _ ((ram_cd m
    ¡(hn.ev (continuous_sp.continuousAt.eventually_ne hy))).of_le CE.top_le)

lemma ram_germ (hn : Near (𝓝 y) x) (hy : sp y ≠ 0)
    (hf : Sm f (ram m x)) :
    Ev (∀ᶠ z in 𝓝 x, sp z ≠ 0 ∧ DifferentiableAt ℝ f (ram m z)) := by
  filter_upwards [hn.ev (continuous_sp.continuousAt.eventually_ne hy), hf.diff] with _ hx hf
  exact (continuous_sp.continuousAt.eventually_ne hx).and
    ((ram_cd m hx).continuousAt.eventually hf)

lemma weight_zero_time {z} {u : V 4 → ℝ}
    (hz : sp z ≠ 0) (hu : DifferentiableAt ℝ u (ram m z)) :
    pd 0 (weight m 0 u) z =
      (m : ℝ) • weight m (m-1) (pd 0 u) z := by
  have d := (ram_cd m hz).differentiableAt (by simp)
  have h : weight m 0 u = u ∘ ram m := by ext; simp [weight, timePow]
  rw [h, pd_comp hu d, ram_time m hz, map_smul, mul_smul]
  rfl

/-- Weighted jet bound. If no ordinary derivative remains we need
`m/2` powers for the value estimate, and `k` more to differentiate. -/
lemma weighted {P : Pitch} (hm : 2*k+1 ≤ m) (he : Even m)
    (hn : Near (𝓝 y) x) (hy : sp y ≠ 0)
    {d : Hy ℝ} (obs : OnSlice m x d)
    {f : Hy (V 4 → ℝ)} {p n : ℕ} (hf : Read (ram m x) d r k n f)
    (hp : n = 0 → m + 2*k ≤ 2*p) :
    Cost P 0 k k r (weight m p f) x := by
  induction k using Nat.strong_induction_on generalizing p n f with
  | h k ih =>
    apply Cost.of_pd_base
    · intro j
      exact filter_all _ => (((pow_cd p).contDiffAt.of_le CE.top_le).fun_smul
        ¡(ram_sm hn hy hf.sm j))
    · exact (hf.val obs (hn.apply 0).boundOne (by omega)).abs
    · rintro k rfl i
      simp only [Pitch.fee, Nat.add_sub_cancel, Nat.sub_eq_zero_of_le (Nat.succ_pos k), pow_zero, mul_one]
      have ih := @ih k k.lt_succ_self (by omega)
      have germ := ram_germ hn hy hf.sm
      refine Fin.cases ?_ (fun i => ?_) i
      · cases p with
        | zero =>
          obtain _ | n := n
          · omega
          have jt := ih ((hf.lower k.le_succ).ordinary 0) (p := m-1) (by omega)
          refine (jt.std_smul (a := fun _ => m) contDiffAt_const hn).congr ?_
          exact filter_all _ => (¡germ).mono fun _ h => weight_zero_time h.1 h.2
        | succ p =>
          have first := ih (hf.lower k.le_succ) (p := p) (by omega)
          have second := Cost.spans_weight (spans_time he hy) hn (w := timePow p) (f := f)
            (fun g => ih (hf.step g) (by omega))
          refine ((first.std_smul (a := fun _ => ((p+1 : ℕ) : ℝ)) contDiffAt_const hn).add
            (second.std_smul (a := fun _ => (m : ℝ)) contDiffAt_const hn)).congr ?_
          exact filter_all _ => (¡germ).mono fun _ h => weight_time p (by omega) h.1 h.2
      · refine (Cost.spans_weight (spans_space he hy i) hn (w := timePow p) (f := f)
          (fun g => ih (hf.step g) (by omega))).congr ?_
        exact filter_all _ => (¡germ).mono fun _ h => weight_space _ h.1 h.2 i

end

/-!
## Applying to vertex solutions

`Leg.bound` and `Leg.control` provide, on any normalized slice,
a frequency `p` with the L² norm of `p.D^2` bounded (`Cheap`),
and field estimates through standard conormal orders and three
ordinary derivatives. These estimates cost at worst (the zoom price
times) `p.D^2`. Thus each slot is `Paid`. When the zoom is of unit
size we can apply the ramified jet estimate with scale `ε`.

-/

section

open SmoothBranching.Gate

variable {ε d : Hy ℝ} {r : Hy Run} {k m : ℕ}

lemma leg_jet (he : ε ≺ 1) (h : Leg vertex r ε)
    (even : Even m) (hm : 2*k+1 ≤ m)
    (hd : Ev (r.Time vertex d))
    {z : Hy (V 4)} {z₀ : V 4} (near : Near (𝓝 z₀) z) (ne : sp z₀ ≠ 0)
    (obs : OnSlice m z d) {l : List I} (hl : l.length ≤ 2) :
    JetAt .base k ε (pds l r.u ∘ ram m) z := by
  let : StressAPI := makeStressAPI
  obtain ⟨p, cheap, high⟩ := h.control hd (h.bound he (k+2))
  have cd : Ev (ContDiffAt ℝ ∞ r.u (ram m z)) := by
    obtain ⟨x, hx, eq, -⟩ := obs.obs
    exact filter_all _ => by
      rw [← ¡eq]
      exact ((¡h.good).smooth _ ((¡hd).mem ((X_mem h.valid).mpr ¡hx))).1
  refine JetAt.pi fun i => ?_
  have read : Read (ram m z) d ε k 3 (compSlot r.u i) := by
    refine ⟨Sm.of_inf (cd.mono fun h => cd_slot h i), (grade i).val, p, cheap, ?_⟩
    intro x hx
    have hs := high _ (hx.mono fun hx => (X_mem h.valid).mpr hx) i
    simp only [Run.scale, slot_zoom] at hs
    have price : (h.base hd).s i ≲ ε := by
      simpa using! (Bound.refl ε).mul (rpow_unit (h.base hd).pos obs.unit (vertex.weight i)).1
    refine ⟨hs.sm, fun w l' hw hl' => ?_⟩
    simp only [Nat.sub_eq_zero_of_le hl', pow_zero, mul_one]
    exact (hs.bound w l' hw hl').trans
      (price.mul ((p.pitch (vertex.X x)).less (n := 2) (by omega)))
  let fee : Pitch := ⟨1, .of_forall le_rfl⟩
  have paid := weighted (P := fee) hm even near ne obs (read.translations l (by omega))
    (p := 0) (by omega)
  refine (paid.jet near (.inl (le_min le_rfl le_rfl))).congr ?_
  have nz := near.ev (continuous_sp.continuousAt.eventually_ne ne)
  filter_upwards [nz, (Sm.of_inf cd).germ l.length] with _ nz cd
  filter_upwards [(ram_cd m nz).continuousAt.eventually cd] with y h
  simpa only [Function.comp_apply, weight, timePow, pow_zero, one_smul] using!
    (pds_apply h i).symm

public theorem vertex_ram {ε : Hy ℝ} {r : Hy Run}
    (he : ε ≺ 1) (hr : Input .vertex r ε) (hv : Ev (r.lo = 0 ∧ 0 < r.hi ∧ r.Vertex))
    (hhi : r.hi ≲ 1) {k m : ℕ} {l : List (Fin 4)} (ev : Even m) (hm : 4*k+4 ≤ m)
    (hl : l.length ≤ 2) {z : Hy (V 4)} {y : V 4} (near : Near (𝓝 y) z) (ne : sp y ≠ 0)
    (hz' : Ev (ram m z 0 ≤ r.hi)) :
    JetAt .base k ε (pds l r.u ∘ ram m) z := by
  let d : Hy ℝ := rad (sp z) + z 0 ^ m
  let x : Hy Space := d⁻¹ • sp z
  have nd : Near (𝓝 (rad (sp y) + y 0 ^ m)) d := near.map_nhds
    ((continuous_rad.comp continuous_sp).add ((continuous_apply 0).pow m)).continuousAt
  have pos := add_pos_of_pos_of_nonneg (rad_pos_iff.mpr ne) (ev.pow_nonneg (y 0))
  have ord := nd.orderOne pos.ne'
  have dp := nd.ev_pos pos
  have dh : Ev (d ≤ r.hi) := by simpa only [ram, tx_zero] using hz'
  have hd : Ev (r.Time CE.Chamber.vertex d) :=
    filter_all _ => by
      refine ⟨¡dp, ?_⟩
      rw [sign, mul_one, (¡hv).1]
      exact ⟨(¡dp).le, ¡dh⟩
  have dl : Ev (rad (sp z) ≤ d) :=
    .of_forall (le_add_of_nonneg_right (ev.pow_nonneg _))
  have txd : Ev (d • CE.Chamber.vertex.X x = ram m z) :=
    filter_all _ => by
      dsimp only [x]
      rw [slice, ← tx_smul, mul_one, smul_smul,
        mul_inv_cancel₀ (¡dp).ne', one_smul]
      rfl
  have dx : Ev (d * rad x = rad (sp z)) :=
    filter_all _ => by
      dsimp only [x]
      rw [rad_smul, abs_of_pos (inv_pos.mpr ¡dp), mul_inv_cancel_left₀ (¡dp).ne']
  have hx : Ev (x ∈ B) :=
    filter_all _ => ball.mpr ((mul_le_mul_iff_right₀ ¡dp).mp
      (by rw [¡dx, mul_one]; exact ¡dl))
  have distance : Ev (d * depth x = z 0 ^ m) :=
    filter_all _ => by
      rw [depth, mul_sub, mul_one, ¡dx]
      exact add_sub_cancel_left _ _
  exact leg_jet he (vertex_leg hr hv hhi) ev (by omega) hd near ne
    ⟨ord, x, hx, txd, distance⟩ hl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Vertex
