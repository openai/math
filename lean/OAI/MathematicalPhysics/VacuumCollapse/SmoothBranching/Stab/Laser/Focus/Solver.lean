module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Home
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNormal

/-!
# Auxiliary wave solver

[V] L5, estimates for Q and Q₀. These operators have divergence
form, with lower order terms common to both. Their difference is
also in divergence form.

* `Short` : a negative norm bound on a forcing term.
* `Yard` wave estimates: `launch`, energy solution on an
  early time interval; `test`, displacement bound via the
  negative norm (using an adjoint problem); resolvent
  comparison by these same estimates.

We allow generic operators here, requiring only pointwise
coefficient bounds near the focus. `Yard.Motor` is our
assumption on one such triple of coefficients (principal,
divergence-form drift, potential). Both operator and formal
adjoint enjoy the `RadarAPI` estimate. We use spatially
compact solutions with time cuts at various multiples of δ,
pairing forward and backward waves so neither sees the cut
of the other. `green` gives the conserved current. Finally
`Returns` describes the auxiliary inverse, allowed to cut
again at time about 20δ, hence enjoying a global L² bound
no worse than on the slab. This amounts to a version of the
text's X estimate with no terminal boundary condition needed on the
negative norm.

`Venue` sets up the coefficient package on which these
estimates apply; `Venue.quick` and `Venue.pair` are the
resulting guarantees we will use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Gauge MeasureTheory
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} [Fintype I]
local notation "U" => (I → ℝ)
variable {W : Scale} {Y : Yard W}
variable {P : Hy X → Prop} {n m : ℕ∞ω}

/-! ### Divergence -/

section
variable {f g : X → Current E} {x : X}

lemma flux_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    flux (fun y => f y + g y) x = flux f x + flux g x := by
  simp only [flux, grad_add hf hg, map_add]

lemma flux_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    flux (fun y => f y - g y) x = flux f x - flux g x := by
  have e : grad (fun y => f y - g y) x = grad f x - grad g x :=
    congrArg Prod.snd (j1_sub hf hg)
  simp only [flux, e, map_sub]

lemma flux_zero : flux (fun _ => (0 : Current E)) x = 0 := by
  rw [flux, grad_const, map_zero]

lemma flux_congr (h : f =ᶠ[𝓝 x] g) : flux f x = flux g x := by
  rw [flux, flux, grad_congr h]

lemma cd_flux (h : ContDiffAt ℝ n f x) (le : m + 1 ≤ n) :
    ContDiffAt ℝ m (flux f) x :=
  (divFlux (E := E)).contDiff.comp_contDiffAt _ (h.grad le)

end

lemma Loc.flux_lower {f : Hy (X → Current E)} (hf : Loc P n f) (le : m + 1 ≤ n) :
    Loc P m (flux f) :=
  (hf.grad_lower le).map divFlux

lemma integral_flux {f : X → Current ℝ} (hs : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : ∫ x, flux f x = 0 := by
  have e : flux f = currentDiv (fun i x => f x i) := by
    funext x
    simp only [flux_eq, currentDiv, pd_apply (hs.differentiable (by decide) x)]
  rw [e]
  exact integral_currentDiv (fun i => (contDiff_apply ℝ ℝ i).comp hs)
    (fun i => hc.comp_left (g := fun v : Current ℝ => v i) rfl)

lemma Loc.subtract_flux {g : Hy (X → ℝ)} {F : Hy (X → Current ℝ)} {Q : Hy X → Prop}
    (hg : Loc P n g) (hf : Loc Q 1 F) :
    Ev ((∫ x, g x) = ∫ x, g x - flux F x) := by
  filter_upwards [hg.int, (hf.flux_lower (m := 0) (by decide)).int, hf.sm, hf.cp]
    with i gi fi fs fc
  rw [integral_sub gi fi, integral_flux fs fc, sub_zero]

lemma Loc.one {f : Hy (X → E)} (hf : Loc P ∞ f) : Loc P 1 f :=
  hf.lower (by decide)

lemma Loc.cd2 {f : Hy (X → E)} (hf : Loc P ∞ f) (x : Hy X) :
    Ev (ContDiffAt ℝ 2 f x) :=
  (hf.lower (by decide)).cd x

lemma Loc.diff {f : Hy (X → E)} (hf : Loc P n f) (x : Hy X)
    (h : n ≠ 0 := by decide) : Ev (DifferentiableAt ℝ f x) :=
  (hf.cd x).mono fun t => t.differentiableAt h

variable {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma Loc.both {u : Hy (X → E)} {v : Hy (X → F)} {Q : Hy X → Prop}
    (hf : Loc P n v) (hg : Loc Q n u) (L : E →L[ℝ] F →L[ℝ] G) :
    Loc P n (fun x => L (u x) (v x)) :=
  hf.bil L (fun x _ => hg.cd x)

/-! ### Negative norm -/

/-- Small relative to M in a negative norm. -/
def Short (W : Scale) (f : Hy (X → E)) (M : Hy ℝ) : Prop :=
  ∃ J : Hy (X → Current E), Loc Global 1 J ∧
    RingMajor W fun x A =>
      (rr W.K x ^ 2 * ‖J x‖ ≺₀[W.sub] A * M) ∧
      rr W.K x ^ 3 * ‖f x - flux J x‖ ≺₀[W.sub] A * M

namespace Short
variable {f g : Hy (X → E)} {M N : Hy ℝ}

lemma mono (hf : Short W f M) (le : M ≲[W.sub] N) : Short W f N := by
  obtain ⟨J, h, a⟩ := hf
  refine ⟨J, h, ?_⟩
  ring_maj [a] with x A k
  ugrow [k, le]

lemma direct (h : RingMajor W fun x A => rr W.K x ^ 3 * ‖f x‖ ≺₀[W.sub] A * M) :
    Short W f M := by
  refine ⟨fun _ => 0, Loc.zero, ?_⟩
  ring_maj [h] with x A k
  simp only [flux_zero, sub_zero]
  vgrow [k]

lemma add (hf : Short W f M) (hg : Short W g M) : Short W (fun x => f x + g x) M := by
  obtain ⟨J, j, a⟩ := hf
  obtain ⟨K, k, b⟩ := hg
  refine ⟨_, j.add k, ?_⟩
  ring_maj [a, b] with x A p q
  have e : Ev (f x + g x - flux (fun y => J y + K y) x =
      f x - flux J x + (g x - flux K x)) := by
    filter_upwards [j.diff x, k.diff x] with i u v
    rw [flux_add u v]; abel
  vgrow [p, q, e]

lemma congr (hf : Short W f M) (he : Ev (f = g)) : Short W g M := by
  obtain ⟨J, j, a⟩ := hf
  refine ⟨J, j, ?_⟩
  ring_maj [a] with x A p
  have e : Ev (g x - flux J x = f x - flux J x) := he.mono fun h => by rw [h]
  vgrow [p, e]

lemma of_flux {J : Hy (X → Current E)} (hj : Loc P 1 J)
    (h : RingMajor W fun x A => rr W.K x ^ 2 * ‖J x‖ ≺₀[W.sub] A * M) :
    Short W (flux J) M := by
  refine ⟨J, hj.loose, ?_⟩
  ring_maj [h] with x A k
  simp only [sub_self]
  vgrow [k]

end Short

/-! ### Adjoint identity -/

def raise : Mat 4 4 →L[ℝ] Current U →L[ℝ] Current U :=
  bundle₂ (fun a v i => ∑ j, a i j • v j)
    (by intros; funext i; simp [add_smul, Finset.sum_add_distrib])
    (by intros; funext i; simp [mul_smul, Finset.smul_sum])
    (by intros; funext i; simp [smul_add, Finset.sum_add_distrib])
    (by intros; funext i; simp only [Pi.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm ..)

lemma raise_apply (a : Mat 4 4) (v : Current U) (i : Fin 4) :
    raise a v i = ∑ j, a i j • v j := rfl

def mark : Current U →L[ℝ] U →L[ℝ] Current ℝ :=
  bundle₂ (fun f v i => f i ⬝ᵥ v)
    (fun _ _ _ => funext fun _ => add_dotProduct ..)
    (fun f r v => funext fun i => smul_dotProduct r (f i) v)
    (fun _ _ _ => funext fun _ => dotProduct_add ..)
    (fun _ _ _ => funext fun _ => dotProduct_smul ..)

def strike : Current U →L[ℝ] Current U →L[ℝ] ℝ :=
  bundle₂ (fun f v => ∑ i, f i ⬝ᵥ v i)
    (by intros; simp [add_dotProduct, Finset.sum_add_distrib])
    (by intros; simp [smul_dotProduct, Finset.mul_sum])
    (by intros; simp [dotProduct_add, Finset.sum_add_distrib])
    (by intros; simp [dotProduct_smul, Finset.mul_sum])

lemma strike_eq (f v : Current U) : strike f v = ∑ i, f i ⬝ᵥ v i := rfl

lemma flux_mark {f : X → Current U} {v : X → U} {x : X}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    flux (fun y => mark (f y) (v y)) x = flux f x ⬝ᵥ v x + strike (f x) (grad v x) := by
  simp only [flux_eq, pd_bilinear mark hf hv, Pi.add_apply,
    Finset.sum_add_distrib, sum_dotProduct]
  rfl

def dualize : Drift I →L[ℝ] Drift I :=
  ContinuousLinearMap.pi fun i =>
    FCalc.tr.comp (ContinuousLinearMap.proj i : Drift I →L[ℝ] Square I)

lemma dot_transpose (c : Square I) (u v : U) :
    (cᵀ *ᵥ v) ⬝ᵥ u = (c *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

lemma strike_transfer (b : Drift I) (v : U) (u : Current U) :
    strike (transfer (dualize b) v) u = advect b u ⬝ᵥ v := by
  change (∑ i, ((b i)ᵀ *ᵥ v) ⬝ᵥ u i) = (∑ i, b i *ᵥ u i) ⬝ᵥ v
  simp only [sum_dotProduct, dot_transpose]

lemma strike_raise {a : Mat 4 4} (hs : a.IsSymm) (u v : Current U) :
    strike (raise a u) v = strike (raise a v) u := by
  simp only [strike_eq, raise_apply, sum_dotProduct, smul_dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs.apply i j, dotProduct_comm]

variable [DecidableEq I]

section
variable (a : X → Mat 4 4) (b : X → Drift I) (c : X → Square I) (u v : X → I → ℝ)

def momentum (x : X) := raise (a x) (grad u x)

def adjPotential (x : X) : Square I := (c x)ᵀ - flux (fun y => dualize (b y)) x

def adjointForm : X → LC I ℝ :=
  divergenceForm a (fun y => -dualize (b y)) (adjPotential b c)

def green (x : X) : Current ℝ :=
  mark (momentum a u x) (v x) - mark (momentum a v x) (u x) +
    mark (transfer (dualize (b x)) (v x)) (u x)

variable {a b c u v} {x : X}

lemma flux_momentum (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 2 u x) :
    flux (momentum a u) x =
      boxJet (a x) (hess u x) + advect (divPrincipal I (grad a x)) (grad u x) := by
  have d := (hu.grad (k := 1) (by decide)).differentiableAt (by decide)
  rw [hess_grad hu, add_comm]
  unfold momentum
  simp only [flux_eq, pd_bilinear raise ha d, Pi.add_apply,
    Finset.sum_add_distrib, raise_apply]
  refine congrArg₂ (·+·) ?_ rfl
  change _ = ∑ j, ((∑ i, pd i a x i j) • (1 : Square I)) *ᵥ grad u x j
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]

lemma diff_bil (L : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => L (f y) (g y)) x :=
  (L.differentiableAt.comp _ hf).clm_apply hg

omit [DecidableEq I] in
lemma diff_momentum (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (momentum a u) x :=
  let h := diff_bil (raise (I := I)) ha ((hu.grad (k := 1) (by decide)).differentiableAt (by decide))
  h

lemma divergence_eq (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 2 u x) :
    wc (divergenceForm a b c) u x =
      -(flux (momentum a u) x + advect (b x) (grad u x) + c x *ᵥ u x) := by
  rw [flux_momentum ha hu]
  change -(boxJet (a x) (hess u x) + (advect (divPrincipal I (grad a x) + b x) (grad u x)
    + c x *ᵥ u x)) = _
  rw [map_add, add_apply]
  simp only [add_assoc]

lemma flux_green (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hs : (a x).IsSymm) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    flux (green a b u v) x =
      wc (adjointForm a b c) v x ⬝ᵥ u x - wc (divergenceForm a b c) u x ⬝ᵥ v x := by
  have du := hu.differentiableAt (by decide)
  have dv := hv.differentiableAt (by decide)
  have dt : DifferentiableAt ℝ (fun y => dualize (b y)) x :=
    (dualize (I := I)).differentiableAt.comp _ hb
  have ds := diff_bil transfer dt dv
  have p := diff_momentum ha hu
  have q := diff_momentum ha hv
  have dm := diff_bil mark p dv
  have dn := diff_bil mark q du
  have z : strike (momentum a u x) (grad v x) = strike (momentum a v x) (grad u x) :=
    strike_raise hs _ _
  unfold green adjointForm
  rw [flux_add (dm.fun_sub dn) (diff_bil mark ds du), flux_sub dm dn, flux_mark p dv,
    flux_mark q du, flux_mark ds du, strike_transfer, transfer_flux dt dv, z,
    divergence_eq ha hu, divergence_eq ha hv]
  simp only [adjPotential, map_neg, neg_apply, Matrix.sub_mulVec, neg_dotProduct,
    add_dotProduct, sub_dotProduct, dot_transpose]
  abel

lemma divergence_diff {a' : X → Mat 4 4} (ha : DifferentiableAt ℝ a x)
    (ha' : DifferentiableAt ℝ a' x) (hu : ContDiffAt ℝ 2 u x) :
    wc (divergenceForm a' b c) u x - wc (divergenceForm a b c) u x =
      flux (momentum (fun y => a y - a' y) u) x := by
  have e : momentum (fun y => a y - a' y) u =
      fun y => momentum a u y - momentum a' u y := by
    funext y; simp only [momentum, map_sub, sub_apply]
  rw [e, flux_sub (diff_momentum ha hu) (diff_momentum ha' hu),
    divergence_eq ha hu, divergence_eq ha' hu]
  abel

end

/-! ### Local conditions. `Motor` class of divergence-form operators -/

def extendCurrent (L : E →L[ℝ] F) : Current E →L[ℝ] Current F :=
  ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i)

lemma grad_map (L : E →L[ℝ] F) {u : X → E} {x : X} (hu : DifferentiableAt ℝ u x) :
    grad (fun y => L (u y)) x = extendCurrent L (grad u x) :=
  grad_clm L hu

namespace Yard
open scoped FilterAll

variable {a : Hy (X → Mat 4 4)} {b : Hy (X → Drift I)} {c : Hy (X → Square I)}
variable {x : Hy X}

structure Checkpoint (W : Scale) (a : Hy (X → Mat 4 4)) (b : Hy (X → Drift I))
    (c : Hy (X → Square I)) (x : Hy X) : Prop where
  a_sm : Ev (ContDiffAt ℝ ∞ a x)
  b_sm : Ev (ContDiffAt ℝ ∞ b x)
  c_sm : Ev (ContDiffAt ℝ ∞ c x)
  symm : Ev (a x).IsSymm
  a0 : ‖a x - eta 4‖ ≲ rr W.K x + √W.a
  a1 : ‖grad a x‖ ≲ 1 + √W.a / rr W.K x
  b0 : ‖b x‖ ≲ 1
  b1 : ‖grad b x‖ ≲ (rr W.K x)⁻¹
  c0 : ‖c x‖ ≲ (rr W.K x)⁻¹

def Motor (Y : Yard W) (a : Hy (X → Mat 4 4)) (b : Hy (X → Drift I))
    (c : Hy (X → Square I)) : Prop :=
  ∀ x : Hy X, Y.Here x → Checkpoint W a b c x

omit [DecidableEq I] in
lemma Motor.adjoint (m : Y.Motor a b c) :
    Y.Motor a (fun y => -dualize (b y)) (adjPotential b c) := by
  intro x hx
  have p := m x hx
  have s : Ev (ContDiffAt ℝ ∞ (fun y => dualize (b y)) x) :=
    p.b_sm.mono fun h => (dualize (I := I)).contDiff.comp_contDiffAt _ h
  refine ⟨p.a_sm, s.mono (fun h => h.neg), ?_, p.symm, p.a0, p.a1, ?_, ?_, ?_⟩
  · filter_upwards [p.c_sm, s] with i g t
    exact ((FCalc.tr (i := I) (j := I)).contDiff.comp_contDiffAt _ g).sub
      (cd_flux t (by decide))
  · vgrow [p.b0]
  · have e : Ev (grad (fun y => -dualize (b y)) x =
        extendCurrent (-dualize) (grad b x)) :=
      p.b_sm.mono fun h =>
        let g := grad_map (-(dualize (I := I))) (h.differentiableAt (by decide))
        g
    vgrow [e, p.b1]
  · have e : Ev (grad (fun y => dualize (b y)) x =
        extendCurrent dualize (grad b x)) :=
      p.b_sm.mono fun h =>
        let g := grad_map (dualize (I := I)) (h.differentiableAt (by decide))
        g
    unfold adjPotential flux
    fvgrow [e, p.c0, p.b1]

lemma Checkpoint.sm (p : Checkpoint W a b c x) :
    Ev (ContDiffAt ℝ ∞ (divergenceForm a b c) x) := by
  filter_upwards [p.a_sm, p.b_sm, p.c_sm] with i s t u
  exact s.prodMk ((((divPrincipal I).contDiff.comp_contDiffAt _
    (s.grad (by decide))).add t).prodMk u)

lemma radius_cmp (W : Scale) (x : Hy X) :
    (rr W.K x ≐ Radar.r W.K x) ∧ Ev (0 < rr W.K x ∧ 0 < Radar.r W.K x) := by
  unfold Radar.r
  ugrow [W.K_pos, rr_size W x, size_radius x]

omit [DecidableEq I] in
lemma Checkpoint.a_size (p : Checkpoint W a b c x) (hx : Y.Here x) :
    ‖a x‖ ≲ 1 := by
  vgrow! [p.a0, hx.rr_le, Y.small, W.a_sub]

lemma Checkpoint.size (p : Checkpoint W a b c x) (hx : Y.Here x) :
    rr W.K x * ‖divergenceForm a b c x‖ ≲ 1 := by
  unfold divergenceForm
  vgrow [p.a_size hx, p.a1, p.b0, p.c0, hx.rr_le, Y.small, W.a_sub]

variable {θ : Hy (X → ℝ)}

lemma Checkpoint.radar (p : Checkpoint W a b c x)
    (clk : Ev (ContDiffAt ℝ 1 θ x) ∧ Near (𝓝 (tx 1 0)) (grad θ x)) :
    Radar.Bounds W √W.a (divergenceForm a b c) θ x where
  symm := p.symm
  a := by change ‖a x - _‖ ≲ _; ugrow [p.a0, radius_cmp W x]
  da := by change ‖grad a x‖ ≲ _; ugrow [p.a1, radius_cmp W x]
  b := by
    change ‖divPrincipal I (grad a x) + b x‖ ≲ _
    vgrow [p.a1, p.b0, radius_cmp W x]
  c := by change ‖c x‖ ≲ _; ugrow [p.c0, radius_cmp W x]
  dθ := clk.1
  grad := by simpa only [tx_one, dist_eq_norm] using near_nhds_iff.mp clk.2

variable {u v f : Hy (X → I → ℝ)}
variable {τ : Hy ℝ}

lemma sj_size {B : Budget} {g : Hy (X → E)} {M : Hy ℝ}
    (h : SmoothJetAt B M g x) :
    (‖g x‖ ≲[B] M) ∧ (‖grad g x‖ ≲[B] M) ∧
      (‖hess g x‖ ≲[B] M) ∧ ‖j2 g x‖ ≲[B] M := by
  have p := Magnify.of_sj h (.refl _) (.refl _)
  have n : Ev ((1:ℝ) ≠ 0) := .of_forall one_ne_zero
  unfold j2 j1
  vgrow [p.value, (p.grad n n (.refl _)).value, (p.hess n n (.refl _)).value]

abbrev Both (W : Scale) (x : Hy X) (M : Hy ℝ) (u : Hy (X → E)) :=
  (‖u x‖ ≲[W.sub] M) ∧ rr W.K x * ‖grad u x‖ ≲[W.sub] M

omit [DecidableEq I] in
lemma Both.smul {M : Hy ℝ} {g : Hy (X → ℝ)}
    (h : Both W x M u)
    (rr_le : rr W.K x ≲ 1)
    (hu : Ev (DifferentiableAt ℝ u x)) (hg : SmoothJetAt W.sub 1 g x) :
    Both W x M (fun y => g y • u y) := by
  have e : Ev (grad (fun y => g y • u y) x =
      g x • grad u x + FCalc.outer (grad g x) (u x)) :=
    filter_all _ => grad_smul ((¡hg.sm).differentiableAt (by decide)) ¡hu
  unfold Both at *
  vgrow [e, h, sj_size hg, rr_le]

/-! ### Energy solve with support -/

lemma slab_time (hx : Ev (x ∈ Radar.slab τ)) : x 0 ≲ τ := by
  have h : Ev (-τ ≤ x 0 ∧ x 0 ≤ τ) := hx
  ugrow [h]

lemma Motor.region (m : Y.Motor a b c) (hτ : Ev (0 < τ)) (le : τ ≲ Y.δ)
    (clk : ∀ x : Hy X, Y.Here x → Ev (ContDiffAt ℝ 1 θ x) ∧
      Near (𝓝 (tx 1 0)) (grad θ x)) :
    Radar.Region W τ (divergenceForm a b c) θ where
  pos := hτ
  short := by ugrow [Y.small, le]
  smooth x t s := by
    have h : Y.Here x := here (by ugrow [slab_time t, le]) (by ugrow [s, le])
    exact (m x h).sm
  bound := by
    refine ⟨√W.a, by ugrow [W.a_pos], by ugrow [W.a_sub], ?_⟩
    intro x t s
    have h : Y.Here x := here (by ugrow [slab_time t, le]) (by ugrow [s, le])
    exact (m x h).radar (clk x h)

variable {d : ℝ}

omit [DecidableEq I] in
private lemma source (hf : Y.Local f) (past : Ev (∀ x, d * θ x ≤ 0 → f x = 0)) :
    ∃ τ : Hy ℝ, Ev (400 * Y.δ < τ) ∧ τ ≲ Y.δ ∧
      Radar.Source W d τ θ f (dn W f) := by
  obtain ⟨L, pos, k⟩ := hf.confined
  let τ : Hy ℝ := (400+L) * Y.δ
  have le : τ ≐ Y.δ := by unfold τ; ugrow [pos]
  refine ⟨τ, ?_, le.1, hf.sm, hf.cp, ?_, ?_, ?_, ?_⟩
  · exact Y.pos.mono fun p => mul_lt_mul_of_pos_right (lt_add_of_pos_right _ pos) p
  · filter_upwards [Y.pos, k] with i p g x hx
    have h : |x 0| ≤ L * Y.δ := le_trans (norm_le_pi_norm x 0) (g x hx)
    exact abs_lt.mp (h.trans_lt
      (mul_lt_mul_of_pos_right (lt_add_of_pos_left _ (by norm_num)) p))
  · exact fun _ hx => (hf.loc (active hx)).sp.trans le.2
  · exact past.mono fun h x _ => h x
  · apply GBound.lrestrict
    apply gbound_major_two.mpr
    majorize [hf.d_major W] with x M h
    unfold Radar.D
    vgrow [h, radius_cmp W x]

variable {L : Hy (X → LC I ℝ)} {N : Hy ℝ}

omit [DecidableEq I] in
private lemma estimates (sol : Radar.Solution W d τ L θ f N v) :
    RingMajor W fun x A => Ev (x ∈ Radar.slab τ) → Both W x (A * N) v := by
  have m : Ev (MeasurableSet (Radar.slab τ)) :=
    .of_forall (isClosed_slab4 isClosed_Icc).measurableSet
  majorize [(Major.restrict_iff m).mp sol.bound.major] with x A p hx
  have k := p hx
  unfold Radar.Z at k
  unfold Both
  vgrow [k, radius_cmp W x, W.log_slim, W.slim_le]

omit [DecidableEq I] in
private lemma truncate (sol : Radar.Solution W d τ L θ f N v)
    (lo : Ev (400 * Y.δ < τ)) (hi : τ ≲ Y.δ) :
    ∃ u : Hy (X → I → ℝ), Y.Local u ∧
      Ev (∀ x, d * θ x ≤ 0 → u x = 0) ∧ Energy W u N ∧
      Ev (∀ x, |x 0| ≤ 100 * Y.δ → wc L u x = f x) := by
  let r : Hy ℝ := 200 * Y.δ
  have rp : Ev (0 < r) := by unfold r; ugrow [Y.pos]
  have rs : 1 ≲[W.sub] r := by unfold r; ugrow [Y.large]
  have sub : Ev (tsupport (mid r) ⊆ Radar.slab τ) := by
    filter_upwards [rp, lo] with i p g x hx
    exact abs_le.mp ((mid_tsupport p hx).trans
      (by dsimp only [r]; linarith only [g]))
  let u : Hy (X → I → ℝ) := fun y => mid r y • v y
  have su : Ev (tsupport u ⊆ Radar.slab τ) :=
    sub.mono fun g => (tsupport_smul_subset_left _ _).trans g
  have hu : Y.Local u := by
    refine Y.make (fun x _ => sol.smooth.mono fun s => ((mid_cd _).smul s).contDiffAt) ?_
    intro x hx
    have t : Ev (x ∈ Radar.slab τ) := filter_all _ => (¡su) ¡(active hx)
    have n : Ev (v x ≠ 0) :=
      hx.mono fun k e => k (by dsimp only [u]; rw [e, smul_zero])
    exact here ((slab_time t).trans hi) ((sol.space x t n).trans hi)
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · filter_upwards [sol.causal, sub] with i k g x hx
    dsimp only [u]
    by_cases e : mid r x = 0
    · rw [e, zero_smul]
    rw [k x (g (subset_tsupport _ e)) hx, smul_zero]
  · ring_maj [estimates sol] with x A h
    by_cases hx : Active u x
    · have t : Ev (x ∈ Radar.slab τ) := filter_all _ => (¡su) ¡hx
      have z : rr W.K x ≲ 1 := by ugrow [(hu.loc hx).rr_le, Y.small]
      exact Both.smul (h t) z (sol.smooth.mono fun s => s.differentiable (by decide) x)
        (mid_sj rp rs x)
    · vgrow [hush hx, quiet_grad hx]
  · filter_upwards [Y.pos, rp, lo, sol.eqn] with i p g k e x hx
    have j := mid_germ g (hx.trans_lt (by dsimp only [r]; linarith only [p]))
    have t := abs_le.mp (hx.trans (show 100 * Y.δ ≤ τ by linarith only [p, k]))
    exact (wc_congr rfl (j.mono fun _ h => by dsimp only [u]; rw [h, one_smul])).trans
      (e x t)

private lemma Motor.run [RadarAPI] (m : Y.Motor a b c) (dir : d = 1 ∨ d = -1)
    (clk : ∀ x : Hy X, Y.Here x → Ev (ContDiffAt ℝ 1 θ x) ∧
      Near (𝓝 (tx 1 0)) (grad θ x))
    (hf : Y.Local f) (past : Ev (∀ x, d * θ x ≤ 0 → f x = 0)) :
    ∃ u : Hy (X → I → ℝ), Y.Local u ∧
      Ev (∀ x, d * θ x ≤ 0 → u x = 0) ∧ Energy W u (dn W f) ∧
      Ev (∀ x, |x 0| ≤ 100 * Y.δ → wc (divergenceForm a b c) u x = f x) := by
  obtain ⟨τ, lo, hi, s⟩ := source hf past
  obtain ⟨_, sol⟩ := RadarAPI.solve dir (m.region (by ugrow [Y.pos, lo]) hi clk) s
  exact truncate sol lo hi

abbrev Early (Y : Yard W) (L : Hy (X → LC I ℝ)) (u f : Hy (X → I → ℝ)) :=
  Ev (∀ x, x 0 ≤ 100 * Y.δ → wc L u x = f x)

structure Run (Y : Yard W) (L : Hy (X → LC I ℝ)) (f u : Hy (X → I → ℝ)) : Prop where
  loc : Y.Forward u
  eqn : Y.Early L u f
  bound : Energy W u (dn W f)

theorem Motor.launch [RadarAPI] (m : Y.Motor a b c) (cen : Y.Center)
    (hf : Y.Forward f) :
    ∃ u : Hy (X → I → ℝ), Y.Run (divergenceForm a b c) f u := by
  obtain ⟨u, hul, p, en, e⟩ := m.run (.inl rfl) Y.clock hf.home
    (by simpa only [one_mul] using hf.causal)
  simp only [one_mul] at p
  have hu : Y.Forward u :=
    hul.future fun x hx =>
      filter_all _ => le_of_not_gt fun k => (¡hx) ((¡p) x k.le)
  refine ⟨u, hu, ?_, en⟩
  have k := hu.wc fun x hx => (m x (hul.loc hx)).sm
  filter_upwards [e, Y.pos, k.starts cen, hf.starts cen] with i he pos su sf x hx
  by_cases t : -Y.δ < x 0
  · exact he x (abs_le.mpr ⟨by linarith only [pos, t], hx⟩)
  have u0 : wc (divergenceForm a b c) u x = 0 :=
    by_contradiction fun n => t (su x (subset_tsupport _ n))
  have f0 : f x = 0 := by_contradiction fun n => t (sf x (subset_tsupport _ n))
  exact u0.trans f0.symm

def endTime (Y : Yard W) : Hy (X → ℝ) := fun x => x 0 - 50 * Y.δ

lemma end_clock (Y : Yard W) (x : Hy X) :
    Ev (ContDiffAt ℝ 1 Y.endTime x) ∧ Near (𝓝 (tx 1 0)) (grad Y.endTime x) := by
  constructor
  · exact .of_forall ((contDiff_apply ℝ ℝ 0).sub contDiff_const).contDiffAt
  · rw [tx_one]
    refine (Near.const _).congr (.of_forall ?_)
    intro _
    funext i
    change _ = pd i (fun y => y 0 - _) x
    rw [pd_sub_const, pd_proj, Pi.single_apply]
    simp only [eq_comm]

private lemma Motor.backward [RadarAPI] (m : Y.Motor a b c) (hf : Y.Local f)
    (past : Ev (∀ x, 50 * Y.δ ≤ x 0 → f x = 0)) :
    ∃ v : Hy (X → I → ℝ), Y.Local v ∧
      Ev (∀ x, 50 * Y.δ ≤ x 0 → v x = 0) ∧ Energy W v (dn W f) ∧
      Ev (∀ x, -Y.δ ≤ x 0 → wc (adjointForm a b c) v x = f x) := by
  have s : Ev (∀ x, -1 * Y.endTime x ≤ 0 → f x = 0) := by
    simpa only [endTime, neg_one_mul, neg_nonpos, sub_nonneg] using past
  obtain ⟨v, hv, p, en, e⟩ := m.adjoint.run (.inr rfl)
    (fun x _ => Y.end_clock x) hf s
  simp only [endTime, neg_one_mul, neg_nonpos, sub_nonneg] at p
  refine ⟨v, hv, p, en, ?_⟩
  filter_upwards [Y.pos, e, p, past] with i pos eqn pv pf x hx
  rcases le_or_gt (x 0) (50 * Y.δ) with h|h
  · exact eqn x (abs_le.mpr ⟨by linarith only [pos, hx], by linarith only [pos, h]⟩)
  have z : v =ᶠ[𝓝 x] 0 :=
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds h)).mono fun _ k => pv _ k.le
  rw [pf _ h.le]
  exact (wc_congr rfl z).trans (wc_zero _)

/-! ### Testing -/

def shield (Y : Yard W) : Hy (X → ℝ) := mid (12 * Y.δ)

def slice (Y : Yard W) : Hy ((X → E) → X → E) :=
  fun u x => Y.shield x • u x

def probe (Y : Yard W) : Hy ((X → E) → X → E) :=
  fun u x => xw W x • xw W x • Y.shield x • Y.slice u x

lemma shield_cd (Y : Yard W) : Ev (ContDiff ℝ ∞ Y.shield) :=
  .of_forall (mid_cd _)

lemma shield_sj (Y : Yard W) (x : Hy X) : SmoothJetAt W.sub 1 Y.shield x :=
  mid_sj (by ugrow [Y.pos]) (by ugrow [Y.large]) x

lemma shield_zero (Y : Yard W) : Ev (∀ x, 50 * Y.δ ≤ x 0 → Y.shield x = 0) := by
  filter_upwards [Y.pos] with i p x t
  exact mid_zero (by positivity) ((show 2 * (12 * Y.δ) ≤ x 0 by linarith only [p, t]).trans
    (le_abs_self _))

section
variable {f : Hy (X → E)}

lemma slice_loc (Y : Yard W) (hf : Loc P ∞ f) : Loc P ∞ (Y.slice f) :=
  hf.smul (fun _ _ => Y.shield_cd.mono fun h => h.contDiffAt)

lemma probe_loc (Y : Yard W) (hf : Loc P ∞ f) : Loc P ∞ (Y.probe f) :=
  ((Y.slice_loc (Y.slice_loc hf)).smul
      (fun _ _ => (xw_cd W).mono fun h => h.contDiffAt)).smul
    (fun _ _ => (xw_cd W).mono fun h => h.contDiffAt)

lemma probe_zero (Y : Yard W) (f : Hy (X → E)) :
    Ev (∀ x, 50 * Y.δ ≤ x 0 → Y.probe f x = 0) :=
  Y.shield_zero.mono fun h x t => by simp only [probe, h x t, zero_smul, smul_zero]

lemma dn_probe (Y : Yard W) (hf : Loc P ∞ f) :
    dn W (Y.probe f) ≲[W.sub] xn W (Y.slice f) := by
  apply dn_of
  ring_maj [(Y.slice_loc hf).x_major W] with x M k
  unfold probe xw
  vgrow [k, (sj_size (Y.shield_sj x)).1, (rr_size W x).2]

end

omit [DecidableEq I] in
lemma norm_sq_dot (x : I → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have h : ‖x‖ ≤ √(x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)))

omit [DecidableEq I] in
lemma probe_test (Y : Yard W) (hu : Loc P ∞ u) :
    Ev (xn W (Y.slice u) ^ 2 ≤ ∫ x, Y.probe u x ⬝ᵥ u x) := by
  have s := Y.slice_loc hu
  have int := (hu.both (Y.probe_loc hu) FCalc.dot).int
  filter_upwards [s.cont, s.cp, xw_cont W, int] with i co cp cw g
  unfold xn
  rw [wn_sq cw co cp]
  refine integral_mono (wn_int cw co cp) g (fun x => ?_)
  dsimp only
  have e : ‖xw W x • Y.slice u x‖^2 ≤
      (xw W x • Y.slice u x) ⬝ᵥ (xw W x • Y.slice u x) :=
    norm_sq_dot _
  apply e.trans_eq
  simp only [slice, probe, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

omit [DecidableEq I] in
lemma Motor.momentum_loc (m : Y.Motor a b c) (hu : Y.Local u) :
    Y.Local (momentum a u) :=
  hu.grad.bil raise fun x hx => (m x (hu.grad.loc hx)).a_sm

omit [DecidableEq I] in
lemma Motor.green_loc (m : Y.Motor a b c) (hu : Y.Local u) (hv : Y.Local v) :
    Y.Local (green a b u v) := by
  have j : Y.Local (fun y => transfer (dualize (b y)) (v y)) :=
    hv.bil transfer fun x hx => (m x (hv.loc hx)).b_sm.mono fun t =>
      (dualize (I := I)).contDiff.comp_contDiffAt _ t
  exact ((hv.both (m.momentum_loc hu) mark).sub
    (hu.both (m.momentum_loc hv) mark)).add (hu.both j mark)

private lemma Motor.duality [RadarAPI] (m : Y.Motor a b c) (cen : Y.Center)
    (hu : Y.Forward u) (eqn : Y.Early (divergenceForm a b c) u f)
    {g : Hy (X → I → ℝ)} (hg : Y.Local g) (t : Ev (∀ x, 50 * Y.δ ≤ x 0 → g x = 0)) :
    ∃ v : Hy (X → I → ℝ), ∃ J : Hy (X → Current ℝ),
      Y.Local v ∧ Y.Local J ∧ Energy W v (dn W g) ∧
      Ev (∀ x, g x ⬝ᵥ u x - flux J x = f x ⬝ᵥ v x) := by
  obtain ⟨v, hv, tv, en, ev⟩ := m.backward hg t
  have hj := m.green_loc hu.home hv
  refine ⟨v, _, hv, hj, en, ev_forall.mpr fun x => ?_⟩
  by_cases hx : Y.Here x
  · have p := m x hx
    filter_upwards [p.a_sm, p.b_sm, p.symm, hu.cd2 x, hv.cd2 x, eqn, ev, tv, hu.starts cen,
      Y.pos] with i s t e du dv eu ev tv tu pos
    have p : wc (divergenceForm a b c) u x ⬝ᵥ v x = f x ⬝ᵥ v x := by
      rcases le_or_gt (x 0) (100 * Y.δ) with h|h
      · rw [eu x h]
      · rw [tv x (by linarith only [h, pos]), dotProduct_zero, dotProduct_zero]
    have q : wc (adjointForm a b c) v x ⬝ᵥ u x = g x ⬝ᵥ u x := by
      by_cases h : u x = 0
      · rw [h, dotProduct_zero, dotProduct_zero]
      rw [ev x (tu x (subset_tsupport u h)).le]
    rw [flux_green (c := c) (s.differentiableAt (by decide)) (t.differentiableAt (by decide))
      e du dv, p, q, sub_sub_cancel]
  · filter_upwards [hu.home.off hx, hv.off hx,
      (hj.flux_lower (m := ∞) (by decide)).off hx] with i s t z
    rw [s, t, z, dotProduct_zero, dotProduct_zero, sub_zero]

omit [DecidableEq I] in
private lemma pairing {B : Hy ℝ} {g : Hy (X → ℝ)} {J : Hy (X → Current ℝ)}
    (small : Short W f N) (hg : Loc Global ∞ g) (hv : Loc Global ∞ v)
    (en : Energy W v B) (hj : Loc Global ∞ J)
    (e : Ev (∀ x, g x - flux J x = f x ⬝ᵥ v x)) :
    (∫ x, g x) ≺₀[W.sub] N * B := by
  obtain ⟨F, hF, s⟩ := small
  let T : Hy (X → Current ℝ) := fun y => J y + mark (F y) (v y)
  have p := hv.one.both hF mark
  have eqn : Ev ((∫ x, g x) = ∫ x, g x - flux T x) :=
    hg.subtract_flux (hj.one.add p)
  suffices k : (∫ x, g x - flux T x) ≺₀[W.sub] N * B by ugrow [eqn, k]
  apply RingMajor.integral_little (W := W)
  ring_maj [s, en] with x M a b
  have q : Ev (g x - flux T x =
      (f x - flux F x) ⬝ᵥ v x - strike (F x) (grad v x)) := by
    filter_upwards [e, hj.diff x, p.diff x, hF.diff x, hv.diff x] with i k u t c d
    dsimp only [T]
    rw [flux_add u t, flux_mark c d, ← sub_sub, k, sub_dotProduct, sub_sub]
  fvgrow [q, a, b]

theorem Motor.test [RadarAPI] (m : Y.Motor a b c) (cen : Y.Center)
    (hu : Y.Forward u) (eqn : Y.Early (divergenceForm a b c) u f) (small : Short W f N) :
    xn W (Y.slice u) ≺₀[W.sub] N := by
  have p := Y.probe_loc hu.home
  obtain ⟨_, _, hv, hj, en, e⟩ := m.duality cen hu eqn p (Y.probe_zero u)
  have k : (∫ x, Y.probe u x ⬝ᵥ u x) ≺₀[W.sub] N * xn W (Y.slice u) :=
    pairing small (hu.both p FCalc.dot).loose hv.loose
      (en.mono (Y.dn_probe hu)) hj.loose e
  ugrow [k, Y.probe_test hu]

/-- Resolvent comparison, using a negative norm rather than
paying any cost for high frequencies of the forcing. -/
theorem Motor.compare [RadarAPI] {a' : Hy (X → Mat 4 4)} {A : Hy ℝ}
    (m : Y.Motor a b c) (cen : Y.Center) (m' : Y.Motor a' b c)
    (hu : Y.Run (divergenceForm a b c) f u) (hv : Y.Run (divergenceForm a' b c) f v)
    (gap : ∀ x : Hy X, Y.Here x → rr W.K x * ‖a x - a' x‖ ≲[W.sub] A)
    (small : A * dn W f ≺₀[W.sub] N) :
    xn W (fun x => Y.slice u x - Y.slice v x) ≺₀[W.sub] N := by
  have hw := hu.loc.sub hv.loc
  let F : Hy (X → Current U) := momentum (fun y => a y - a' y) v
  have g := hv.loc.home.grad
  have loc : Y.Local F := by
    refine g.bil raise ?_
    intro x k
    filter_upwards [(m x (g.loc k)).a_sm, (m' x (g.loc k)).a_sm] with i t r
    exact t.sub r
  have s : Short W (flux F) N := by
    refine Short.of_flux loc.one ?_
    ring_maj [hv.bound] with x M p
    by_cases k : Y.Here x
    · unfold F momentum
      vgrow [gap x k, small, p.2]
    · vgrow [loc.off k]
  suffices e : Y.Early (divergenceForm a b c) (fun y => u y - v y) (flux F) by
    simp only [slice, ← smul_sub]
    exact m.test cen hw e s
  apply ev_forall.mpr
  intro x
  by_cases k : Y.Here x
  · filter_upwards [hu.eqn, hv.eqn, hu.loc.cd2 x, hv.loc.cd2 x, (m x k).a_sm, (m' x k).a_sm]
      with i p q du dv α β t
    refine (wc_sub _ du dv).trans ?_
    rw [p x t, ← q x t]
    exact divergence_diff (α.differentiableAt (by decide)) (β.differentiableAt (by decide)) dv
  · filter_upwards [quiet_wc (hw.home.away k) (divergenceForm a b c),
      (loc.flux_lower (m := ∞) (by decide)).off k] with i p q _
    exact p.trans q.symm

/-! ### Field returned after slicing -/

lemma jcomm_eq (k : Jet2 ℝ) (l : Jet1 E) :
    jcomm k l = crossJet k.cov l := by
  unfold jcomm crossJet Jet2.cov
  exact Prod.ext rfl (funext fun _ => funext fun _ => by dsimp only; abel)

lemma jcomm_size [FiniteDimensional ℝ E] (k : Hy (Jet2 ℝ)) (l : Hy (Jet1 E)) :
    ‖jcomm k l‖ ≲ ‖k‖ * ‖l‖ := by
  simp only [jcomm_eq, ← crossJetL_apply, Jet2.cov]
  vgrow []

lemma Both.j1_size {u : Hy (X → E)} (h : Both W x N u) (le : rr W.K x ≲ 1) :
    rr W.K x * ‖j1 u x‖ ≲[W.sub] N := by
  unfold j1; unfold Both at h
  vgrow [h, le]

omit [DecidableEq I] in
lemma mul_wave_size {m : Hy (X → ℝ)} (hm : SmoothJetAt W.sub 1 m x)
    (hu : Ev (ContDiffAt ℝ 2 u x))
    (le : rr W.K x ≲ 1)
    (h : Both W x N u)
    (hl : rr W.K x * ‖L x‖ ≲[W.sub] 1)
    (k : rr W.K x ^ 2 * ‖wc L u x‖ ≲[W.sub] N) :
    rr W.K x ^ 2 * ‖wc L (fun y => m y • u y) x‖ ≲[W.sub] N := by
  have e : Ev (wc L (fun y => m y • u y) x =
      (L x).resid (jcomm (j2 m x) (j1 u x)) + m x • wc L u x) :=
    filter_all _ => wc_smul _ ((¡hm.sm).of_le (by decide)) ¡hu
  fvgrow [e, hl, k, h.j1_size le, jcomm_size (j2 m x) (j1 u x),
    (sj_size hm).1, (sj_size hm).2.2.2]

omit [DecidableEq I] in
lemma strip_size (le : rr W.K x ≲ 1) (h : Both W x N u)
    (hl : rr W.K x * ‖L x‖ ≲[W.sub] 1)
    (k : rr W.K x ^ 2 * ‖wc L u x‖ ≲[W.sub] N) :
    rr W.K x ^ 2 * ‖boxJet (L x).a (hess u x)‖ ≲[W.sub] N := by
  have e : Ev (boxJet (L x).a (hess u x) = (L x).resid (j1 u x, 0) - wc L u x) := by
    refine .of_forall (fun [_] => ?_)
    simp only [wc, j2, LC.resid, ← boxJetL_apply, map_zero]; abel
  simp only [FCalc.r_res] at e
  vgrow [e, hl, k, h.j1_size le]

structure Returns (Y : Yard W) (L : Hy (X → LC I ℝ)) (f u : Hy (X → I → ℝ)) : Prop where
  loc : Y.Forward u
  eqn : Ev (∀ x, x 0 ≤ 10 * Y.δ → wc L u x = f x)
  bound : Energy W u (dn W f)
  box : RingMajor W fun x M =>
    rr W.K x ^ 2 * ‖boxJet (L x).a (hess u x)‖ ≲[W.sub] M * dn W f
  test {N : Hy ℝ} : Short W f N → xn W u ≺₀[W.sub] N

omit [DecidableEq I] in
lemma slice_early (cen : Y.Center) (hu : Y.Forward u) :
    Ev (∀ x, x 0 ≤ 10 * Y.δ → Y.slice u =ᶠ[𝓝 x] u) := by
  filter_upwards [hu.starts cen, Y.pos] with i k pos x t
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (gt_mem_nhds (show x 0 < 12 * Y.δ by linarith only [t, pos]))] with y hy
  unfold slice shield
  by_cases e : u y = 0
  · rw [e, smul_zero]
  have b := k y (subset_tsupport _ e)
  rw [mid_one (by positivity) (abs_le.mpr ⟨by linarith only [pos,b], hy.le⟩), one_smul]

omit [DecidableEq I] in
lemma slice_window (h : Active (Y.slice u) x) :
    Ev (x 0 ≤ 100 * Y.δ) := by
  filter_upwards [h, Y.pos] with i k pos
  have m : x ∈ tsupport (mid (12 * Y.δ)) := tsupport_smul_subset_left _ _ k
  have t := (abs_le.mp (mid_tsupport (by positivity) m)).2
  linarith only [t, pos]

lemma quiet_hess {v : Hy (X → E)} (hx : ¬Active v x) :
    Ev (hess v x = 0) :=
  (quiet_j2 hx).mono fun h => congrArg Prod.snd h

lemma Motor.returns [RadarAPI] (m : Y.Motor a b c) (cen : Y.Center) (hf : Y.Forward f)
    (r : Y.Run (divergenceForm a b c) f u) :
    Y.Returns (divergenceForm a b c) f (Y.slice u) := by
  have v := Y.slice_loc r.loc
  have en : Energy W (Y.slice u) (dn W f) := by
    ring_maj [r.bound] with x M h
    by_cases k : Active (Y.slice u) x
    · exact Both.smul h (by ugrow [(v.home.loc k).rr_le, Y.small])
        (r.loc.diff x) (Y.shield_sj x)
    · vgrow [hush k, quiet_grad k]
  refine ⟨v, ?_, en, ?_, m.test cen r.loc r.eqn⟩
  · filter_upwards [r.eqn, slice_early cen r.loc, Y.pos] with i e k p x t
    exact (wc_congr rfl (k x t)).trans (e x (by linarith only [p,t]))
  · ring_maj [en, r.bound, hf.d_major W] with x M p h d
    by_cases k : Active (Y.slice u) x
    · have hx := v.home.loc k
      have le : rr W.K x ≲ 1 := by ugrow [hx.rr_le, Y.small]
      have z := W.sub.of_bound ((m x hx).size hx)
      apply strip_size le p z
      refine mul_wave_size (Y.shield_sj x) (r.loc.cd2 x) le h z ?_
      have e : Ev (wc (divergenceForm a b c) u x = f x) :=
        filter_all _ => (¡r.eqn) x ¡(slice_window k)
      vgrow [d, e]
    · fvgrow [quiet_hess k]

end Yard

/-! ### Application to Q and Q₀ -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {C : Context P I} {D : Rig W C} {α : Hy ℝ}

structure Venue (Y : Yard W) (D : Rig W C) (α : Hy ℝ) : Prop where
  center : Y.Center
  point {x : Hy X} : Y.Here x → D.Point α x

omit [DecidableEq I] in
lemma venue (Y : Yard W) (cen : Y.Center) (D : Rig W C) :
    ∃ α : Hy ℝ, Venue Y D α := by
  obtain ⟨α, p⟩ := D.point_on (fun x => ‖x‖ ≤ √Y.δ) (by
    intro x h; exact near_nhds_iff.mpr (by vgrow [h, Y.small]))
  refine ⟨α, cen, ?_⟩
  intro x hx
  exact p x (by ugrow [hx.size, Y.pos, Y.small])

namespace Venue

variable (v : Venue Y D α)
include v

lemma quick_motor : Y.Motor D.principal (D.drift α) D.potential := by
  intro x hx
  have p := v.point hx
  refine ⟨p.principal_sm, p.drift_est.smAt, p.potential_est.smAt,
    D.principal_symm hx.halo, p.principal_bounds.1, p.principal_bounds.2,
    Budget.bound_base.mp p.drift_est.size, ?_, ?_⟩
  · ugrow [(p.drift_est.grad_est hx.halo).size]
  · ugrow [p.potential_est.size, p.stock]

lemma slow_motor : Y.Motor D.metric (D.drift α) D.potential := by
  intro x hx
  have p := v.point hx
  exact { v.quick_motor x hx with
    a_sm := p.metric_clear.smAt
    symm := D.metric_symm hx.halo
    a0 := by ugrow [p.metric_est.size, p.stock]
    a1 := by ugrow [p.metric_grad.size, p.stock] }

variable {f : Hy (X → I → ℝ)} [RadarAPI]

lemma quick (hf : Y.Forward f) :
    ∃ u : Hy (X → I → ℝ), Y.Returns (D.quick α) f u := by
  obtain ⟨_, r⟩ := v.quick_motor.launch v.center hf
  exact ⟨_, v.quick_motor.returns v.center hf r⟩

lemma pair (hf : Y.Forward f) (small : dn W f ≺₀[W.sub] (W.a ^ 2)⁻¹) :
    ∃ u w : Hy (X → I → ℝ), Y.Returns (D.quick α) f u ∧ Y.Returns (D.slow α) f w ∧
      xn W (fun x => u x - w x) ≺₀[W.sub] W.a ^ 3 := by
  obtain ⟨_, r⟩ := v.quick_motor.launch v.center hf
  obtain ⟨_, s⟩ := v.slow_motor.launch v.center hf
  refine ⟨_, _, v.quick_motor.returns v.center hf r, v.slow_motor.returns v.center hf s, ?_⟩
  apply v.quick_motor.compare (A := W.a / W.K) v.center v.slow_motor r s
  · intro x hx
    ugrow [(v.point hx).principal_diff]
  · ugrow [small, W.a_pow]

end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
