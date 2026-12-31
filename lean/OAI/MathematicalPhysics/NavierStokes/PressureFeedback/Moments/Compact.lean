module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.LocalNewtonPotentials
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.Stock
public import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Algebra.BigOperators.SumPair


open OAI.Algebra.BigOperators OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]

open Filter
open scoped Topology

/-- A convenience wrapper for computing divergence at a point. -/
structure HasDiv (F : AsymptoticVector3 → AsymptoticVector3)
    (y : AsymptoticVector3) (b : 𝓡) : Prop where
  reg : RegularAt F y
  eqn : cdiv univ F y = b

namespace HasDiv

variable {f g : AsymptoticVector3 → AsymptoticVector3} {y : AsymptoticVector3} {b c : 𝓡}

theorem add (hf : HasDiv f y b) (hg : HasDiv g y c) :
    HasDiv (fun x => f x + g x) y (b + c) where
  reg := hf.reg.add hg.reg
  eqn := by rw [hf.reg.cdiv_add hg.reg, hf.eqn, hg.eqn]

theorem sub (hf : HasDiv f y b) (hg : HasDiv g y c) :
    HasDiv (fun x => f x - g x) y (b - c) where
  reg := hf.reg.sub hg.reg
  eqn := by rw [hf.reg.cdiv_sub hg.reg, hf.eqn, hg.eqn]

theorem of_eq (hf : HasDiv f y b) (e : b = c) : HasDiv f y c := e ▸ hf

theorem mul (hf : HasDiv f y b) (a : 𝓡) : HasDiv (fun x => a • f x) y (a * b) where
  reg := .smul (.const _) hf.reg
  eqn := by rw [cdiv_smul_post, hf.eqn, smul_eq_mul]

theorem dir {h : AsymptoticVector3 → 𝓡} (v : AsymptoticVector3) (hh : RegularAt h y) :
    HasDiv (fun x => h x • v) y (dirDerivWithin univ v h y) where
  reg := .smul hh (.const _)
  eqn := by simpa using hh.cdiv_smul (.const v)

theorem translate {z} (hf : HasDiv f (y - z) b) : HasDiv (fun x => f (x - z)) y b where
  reg := hf.reg.comp (f := (· - z)) (.sub .id (.const _))
  eqn := by
    rw [← hf.eqn]
    simpa only [one_smul, sub_eq_add_neg, add_comm (-z)] using cdiv_on_affine f (-z) 1 y

theorem sum {ι : Type*} [Fintype ι] {F : ι → AsymptoticVector3 → AsymptoticVector3} {b : ι → 𝓡}
    (h : ∀ k, HasDiv (F k) y (b k)) :
    HasDiv (fun z => ∑ k, F k z) y (∑ k, b k) := by
  simp_rw [← Finset.sum_apply]
  exact sum_induction₂ (fun f => HasDiv f y) ⟨.const _, cdiv_const ..⟩ HasDiv.add fun i _ => h i

end HasDiv

namespace Packet

/-- Dipole on vector `u`, in coordinates relative to the packet center. -/
def dip (k : Fin 3) (u : AsymptoticVector3) (g : AsymptoticVector3) : AsymptoticVector3 :=
  (g ⬝ᵥ u) • asymptoticUnitVec k - g k • u

def mass (a : 𝓡) (i k : Fin 3) (u : AsymptoticVector3) (b : 𝓡) (g : AsymptoticVector3) :=
  asymptoticUnitVec k i * b + a * dip k u g i

/-- Row `i` for charge directed along axis `k`; `v` path velocity,
`b` and `g` the bump and gradient, `u` displacement from the source.
Row divergence cancels path derivative of packet mass. -/
def flux (a : 𝓡) (i k : Fin 3) (u v : AsymptoticVector3)
    (b : 𝓡) (g : AsymptoticVector3) : AsymptoticVector3 :=
  ((1 - a) * asymptoticUnitVec k i) • (b • v)
    + (a * v i) • (b • asymptoticUnitVec k)
    + a • (dip k u g i • v + v i • dip k u g)

theorem flux_symm (i j k) (u v : AsymptoticVector3) (b g) :
    flux (1 / 2) i k u v b g j = flux (1 / 2) j k u v b g i := by
  simp only [flux, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem flux_zero (a) (i k) (u v : AsymptoticVector3) : flux a i k u v 0 0 = 0 := by simp [flux, dip]

section calculus
variable {β : AsymptoticVector3 → 𝓡} (a : 𝓡) (i k : Fin 3)
  (u v : AsymptoticVector3) {y : AsymptoticVector3}

/-- The dipole itself has zero divergence. -/
theorem dip_div (h : RegularAt β y) :
    HasDiv (fun x => dip k u (cgrad univ β x)) y 0 := by
  unfold dip
  simp_rw [cgrad_dotProduct]
  refine ((HasDiv.dir (asymptoticUnitVec k) (h.cd u)).sub
    (HasDiv.dir u (h.cd (asymptoticUnitVec k)))).of_eq ?_
  exact sub_eq_zero.mpr (h.dirDerivWithin_comm ..)

/-- Divergence formula in terms of `g = ∇β`, `d = ∂v g`. -/
def production (a : 𝓡) (i k : Fin 3) (u v g d : AsymptoticVector3) :=
  (1 - a) * asymptoticUnitVec k i * (g ⬝ᵥ v) + a * v i * g k + a * dip k u d i

theorem flux_div (h : RegularAt β y) :
    HasDiv (fun x => flux a i k u v (β x) (cgrad univ β x)) y
      (production a i k u v (cgrad univ β y) (dirDerivWithin univ v (cgrad univ β) y)) := by
  have hg := h.cgrad.cdat v
  have hd : HasRegularDerivAlongAt y v (fun x => dip k u (cgrad univ β x))
      (dip k u (dirDerivWithin univ v (cgrad univ β) y)) := by
    unfold dip
    refine (((hg.dot (.const _)).smul (.const _)).sub ((hg.apply k).smul (.const _))).of_eq ?_
    simp

  unfold flux
  refine ((((HasDiv.dir v h).mul _).add ((HasDiv.dir _ h).mul _)).add
    (((HasDiv.dir v (hd.apply i).reg).add ((dip_div k u h).mul _)).mul _)).of_eq ?_
  rw [production, (hd.apply i).eqn, mul_zero, add_zero, cgrad_dotProduct]
  rfl

/-- Derivative in the path parameter. -/
theorem mass_dirDerivWithin {z : 𝓡 → AsymptoticVector3} {s}
    (hz : HasRegularDerivAlongAt s 1 z v) (x : AsymptoticVector3)
    (h : RegularAt β (y - z s)) :
    HasRegularDerivAlongAt s 1 (fun t => mass a i k (z t - x) (β (y - z t)) (cgrad univ β (y - z t)))
      (-production a i k (z s - x) v (cgrad univ β (y - z s))
        (dirDerivWithin univ v (cgrad univ β) (y - z s))) := by
  have hd : HasRegularDerivAlongAt s 1 (fun t => y - z t) (-v) :=
    ((HasRegularDerivAlongAt.const y).sub hz).of_eq (by simp)
  have hu : HasRegularDerivAlongAt s 1 (fun t => z t - x) v :=
    (hz.sub (.const _)).of_eq (by simp)
  have hg := (h.cgrad.cdat (-v)).comp (f := fun t => y - z t) hd
  have hb := (h.cdat (-v)).comp (f := fun t => y - z t) hd
  have hc := ((hg.dot hu).smul (.const (asymptoticUnitVec k))).sub ((hg.apply k).smul hu)
  unfold mass dip
  refine (((HasRegularDerivAlongAt.const _).mul hb).add
    ((HasRegularDerivAlongAt.const a).mul (hc.apply i))).of_eq ?_
  simp only [production, dip, dirDerivWithin_neg_dir, neg_dotProduct, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul, cgrad_dotProduct]
  ring

end calculus

section price
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {X₀ : ℕ → Type} [Model X X₀] {F : Fan X} {u v g : X → AsymptoticVector3} {b : X → 𝓡}

theorem reg_mass {S : Set X} (a) (i k) (hu : RegularOn u S)
    (hb : RegularOn b S) (hg : RegularOn g S) :
    RegularOn (fun x => mass a i k (u x) (b x) (g x)) S := by
  unfold mass dip; fun_prop

theorem reg_flux {S : Set X} (a) (i k)
    (hu : RegularOn u S) (hv : RegularOn v S) (hb : RegularOn b S) (hg : RegularOn g S) :
    RegularOn (fun x => flux a i k (u x) (v x) (b x) (g x)) S := by
  have hd : RegularOn (fun x => dip k (u x) (g x)) S := by unfold dip; fun_prop
  unfold flux
  exact ((((RegularOn.const _).smul (hb.smul hv)).add
    (((RegularOn.const _).mul (hv.apply i)).smul (hb.smul (.const _)))).add
    ((RegularOn.const _).smul (((hd.apply i).smul hv).add ((hv.apply i).smul hd))))

theorem pay_flux {a} (i k) {x L K} (ha : ‖a‖ ≤ 1) (hl : 1 ≤ L)
    (hu : Pay F u x L) (hv : Pay F v x L)
    (hb : Pay F b x K) (hg : Pay F g x K) :
    Pay F (fun y => flux a i k (u y) (v y) (b y) (g y)) x (L ^ 2 * K) := by
  have hk := hb.nonneg
  have he : Pay F (fun _ => asymptoticUnitVec k) x 1 :=
    (Charge.const _).mono (norm_asymptoticUnitVec _).le
  have hm : Pay F (fun _ => a) x 1 := (Charge.const _).mono ha
  have hd : Pay F (fun y => dip k (u y) (g y)) x (K * L) :=
    (((hg.dotProduct hu).smul he).sub ((hg.apply k).smul hu)).mono (by simp)
  have hn : Pay F (fun _ => 1 - a) x 1 := (Charge.const _).mono (by trop [ha])
  unfold flux
  refine ((((hn.mul (he.apply i)).smul (hb.smul hv)).add
    ((hm.mul (hv.apply i)).smul (hb.smul he))).add
      (hm.smul (((hd.apply i).smul hv).add ((hv.apply i).smul hd)))).mono ?_
  trop [hk, hl]

end price

section torque
def first (f : AsymptoticVector3 → 𝓡) : AsymptoticVector3 := spaceIntegral fun x => f x • x

theorem root_integral {f} (hf : Source f) (hz : spaceIntegral f = 0)
    (a) (i k) (z b g) :
    spaceIntegral (fun x => f x • mass a i k (z - x) b g) =
      -(a * dip k (first f) g i) := by
  let T : AsymptoticVector3 →ₗ[𝓡] 𝓡 :=
    { toFun := fun x => a * dip k x g i
      map_add' := by intros; simp [dip, dotProduct_add]; ring
      map_smul' := by intros; simp [dip, dotProduct_smul]; ring }
  let L := T.toContinuousLinearMap
  let m := asymptoticUnitVec k i * b + L z
  have he (x) : f x • mass a i k (z - x) b g = m • f x - L (f x • x) := by
    change _ • (_ + L (z - x)) = _
    rw [map_smul, map_sub]
    simp only [smul_eq_mul, m]
    ring
  have h := hf.weight (.id (X := AsymptoticVector3))
  have hs := h.map (L := L) (NearlyInternalOn.id.clm L)
  simp_rw [he]
  rw [spaceIntegral_sub (hf.space.smul_left (.const m)) hs, spaceIntegral_smul hf.space,
    hz, smul_zero, spaceIntegral_clm h, zero_sub]
  rfl

theorem cancel {f : AsymptoticVector3 → AsymptoticVector3} (hf : ∀ k, Source (fun x => f x k))
    (ht : ZeroTorque f) (i g) :
    ∑ k : Fin 3, dip k (first (fun x => f x k)) g i = 0 := by
  let p k := first (fun x => f x k)
  have h (j k) : spaceIntegral (fun x => x j * f x k) = p k j := by
    simp_rw [mul_comm _ (f _ _)]
    exact spaceIntegral_clm ((hf k).weight .id) (ContinuousLinearMap.proj j)
  have hs (j k) : Spaceable (fun x => x j * f x k) :=
    (hf k).space.smul_left (NearlyInternalOn.id.apply j)
  have he (k) : p k i = p i k := by
    have he := ht i k
    rwa [spaceIntegral_sub (hs ..) (hs ..), h, h, sub_eq_zero] at he
  change ∑ k, dip k (p k) g i = 0
  simp [dip, asymptoticUnitVec, Pi.single_apply, Finset.sum_sub_distrib, he, dotProduct]

end torque

section mirror

/-- Row of the symmetric Newton part for data in component k. -/
def mirror (i k : Fin 3) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  let m : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 :=
    { toFun := fun v => asymptoticUnitVec k i • v +
      v i • asymptoticUnitVec k - v k • asymptoticUnitVec i
      map_add' := by intros; simp [smul_add, add_smul]; abel
      map_smul' := by intros; ext; simp; ring }
  m.toContinuousLinearMap

theorem mirror_apply (i k v) :
    mirror i k v = asymptoticUnitVec k i • v +
      v i • asymptoticUnitVec k - v k • asymptoticUnitVec i := rfl

theorem mirror_diag (k v) : mirror k k v = v := by simp [mirror_apply, asymptoticUnitVec]

theorem mirror_swap (i j k v) : mirror i k v j = mirror j k v i := by
  have he : asymptoticUnitVec i j =
    asymptoticUnitVec j i := by simp [asymptoticUnitVec, Pi.single_apply, eq_comm]
  simp only [mirror_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem reflect_row (W : AsymptoticMatrix3) (i) : reflect W i = ∑ k, mirror i k (W k) := by
  simp only [mirror_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul]
  funext j
  simp [reflect, asymptoticUnitVec, Pi.single_apply, Matrix.one_apply, Matrix.trace, eq_comm]

theorem mirror_div {f y b} (hf : HasDiv f y b) (hs : (jacobianWithin univ f y).IsSymm) (i k) :
    HasDiv (fun x => mirror i k (f x)) y (asymptoticUnitVec k i * b) := by
  simp only [mirror_apply]
  refine (((hf.mul _).add (HasDiv.dir _ (hf.reg.apply i))).sub
    (HasDiv.dir _ (hf.reg.apply k))).of_eq ?_
  rw [hf.reg.cdr.dirDerivWithin_apply, hf.reg.cdr.dirDerivWithin_apply]
  have he : dirDerivWithin univ (asymptoticUnitVec k) f y i =
    dirDerivWithin univ (asymptoticUnitVec i) f y k := hs.apply k i
  rw [he, add_sub_cancel_right]

theorem norm_mirror (i k) : ‖mirror i k‖ ≤ 1 := by
  refine (mirror i k).opNorm_le_bound zero_le_one fun v => ?_
  rw [mirror_apply]
  trop [norm_asymptoticUnitVec i, norm_asymptoticUnitVec k, norm_le_pi_norm v i, norm_le_pi_norm v k,
    norm_le_pi_norm (asymptoticUnitVec k) i]

end mirror

end Packet

open Packet

/-!
## Average paths giving the compact solvers

Single leg: from root to chart point, modified by an affine displacement
to end at the given source `x`. Time-smooth choice of averaging measure,
as opposed to a network of boxes. In particular this method needs no
Eulerian derivatives of an inverse chart.
-/

/-- Arguments `(t,y,x)` of a smoothing kernel. -/
abbrev Site := 𝓡 × AsymptoticVector3 × AsymptoticVector3

structure Loom (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (Γ : Profile) where
  χ : AsymptoticVector3 → 𝓡
  ρ : TX → 𝓡
  h : Ticket B I w Γ χ ρ
  W : AsymptoticVector3 → 𝓡
  tail : Tail B⁻¹ W

namespace Loom
variable {B : ℝ} {I : Set 𝓡} {w : 𝓡 → ℝ} {Γ : Profile} (L : Loom B I w Γ)

def weight (t) (x a : AsymptoticVector3) := L.ρ (t, x) * tag Γ L.χ (t, x) a

abbrev germ : GermPair := Tail.pair L.W
abbrev β := L.germ.bump
abbrev grad := cgrad univ L.β

section geometry

def σ (s : 𝓡) := (1 / 2) * (1 + s)
abbrev J := uIcc (-1 : 𝓡) 1

/-- The path at fixed source. -/
def z (Γ : Profile) (t : 𝓡) (x a : AsymptoticVector3) (s : 𝓡) :=
  Γ (t, σ s • a) + σ s • (x - Γ (t, a))

def tangent (Γ : Profile) (t : 𝓡) (b a : AsymptoticVector3) :=
  ∑ i, a i • dirDerivWithin univ (0, asymptoticUnitVec i) Γ (t, b)

def v (Γ : Profile) (t : 𝓡) (x a : AsymptoticVector3) (s : 𝓡) :=
  (1 / 2 : 𝓡) • (tangent Γ t (σ s • a) a + (x - Γ (t, a)))

theorem σ_lo : σ (-1) = 0 := by simp [σ]
theorem σ_hi : σ 1 = 1 := by unfold σ; ring

theorem z_left (t x a) : z Γ t x a (-1) = Γ (t, 0) := by simp [z, σ_lo]

theorem z_right (t x a) : z Γ t x a 1 = x := by
  simp [z, σ_hi]

theorem σ_range {s} (hs : s ∈ J) : σ s ∈ Icc 0 1 := by
  have h : Monotone σ := fun _ _ hh => mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  simpa [σ_lo, σ_hi, uIcc_of_le zero_le_one] using h.mapsTo_uIcc hs

theorem σ_norm {s} (hs : s ∈ J) : ‖σ s‖ ≤ 1 :=
  col_unit_le (σ_range hs)

theorem σ_mem {s a} (hs : s ∈ J) (ha : a ∈ box) : σ s • a ∈ box := by
  simpa using convex_box.add_smul_sub_mem zero_box ha (σ_range hs)

include L

theorem z_cd {s t a} (hs : s ∈ J) (ht : t ∈ I) (ha : a ∈ box) (x : AsymptoticVector3) :
    HasRegularDerivAlongAt s 1 (z Γ t x a) (v Γ t x a s) := by
  have hd : HasRegularDerivAlongAt s 1 σ (1 / 2) :=
    ((HasRegularDerivAlongAt.const _).mul ((HasRegularDerivAlongAt.const _).add .id)).of_eq (by simp)
  obtain ⟨_, ho, hu, hr⟩ := L.h.atlas.reg
  have hr := hr.regAt (x := (t, σ s • a)) (ho.mem_nhds (hu ⟨ht, σ_mem hs ha⟩))
  have hp : HasRegularDerivAlongAt s 1 (fun r => (t, σ r • a)) ((1 / 2 : 𝓡) • ((0 : 𝓡), a)) :=
    ((HasRegularDerivAlongAt.const _).prod (hd.smul (.const _))).of_eq (by ext <;> simp)
  have hc := (hr.cdat _).comp (f := fun r => (t, σ r • a)) hp
  refine (hc.add (hd.smul (.const _))).of_eq ?_
  rw [dirDerivWithin_smul_dir, dirDerivWithin_eq_sum_asymptoticUnitVec_right,
    v, tangent, smul_add, smul_zero, add_zero]

theorem weight_ne {t x a} (hne : L.weight t x a ≠ 0) :
    ‖x - Γ (t, a)‖ ≤ B⁻¹ := by
  refine le_trans (b := (B ^ 10)⁻¹) (le_of_not_gt fun hv => hne ?_) (by trop [L.h.gt])
  rw [weight, tag, L.h.cut.vanishes hv, mul_zero]

end geometry

variable (m : 𝓡) (i k : Fin 3)

/-- Integrand on one extra dimension for the path parameter. -/
def row (p : Site) (c : AsymptoticVector 4) : AsymptoticVector3 :=
  let t := p.1
  let y := p.2.1
  let x := p.2.2
  let s := c 0
  let a := Fin.tail c
  let r := z Γ t x a s
  L.weight t x a • flux m i k (r - x) (v Γ t x a s) (L.β (y - r)) (L.grad (y - r))

/-- Integrate the weighted flux row in path parameter and chart parameter together. -/
def patch (p : Site) := cubeIntegral 1 (L.row m i k p)

theorem box4 {c} (hc : c ∈ ccube 4 1) : c 0 ∈ J ∧ Fin.tail c ∈ box := by
  refine ⟨hc 0, ?_⟩
  rw [← cube]
  exact fun i => hc _

theorem joint : RegularOn (fun p => L.row m i k p.1 p.2) ((I ×ˢ univ) ×ˢ ccube 4 1) := by
  obtain ⟨U, ho, hu, hr⟩ := L.h.atlas.reg
  let t (p : Site × AsymptoticVector 4) := p.1.1
  let y (p : Site × AsymptoticVector 4) := p.1.2.1
  let x (p : Site × AsymptoticVector 4) := p.1.2.2
  let s (p : Site × AsymptoticVector 4) := σ (p.2 0)
  let a (p : Site × AsymptoticVector 4) := Fin.tail p.2
  let mid p := (t p, s p • a p)
  let D : Set (Site × AsymptoticVector 4) := (I ×ˢ univ) ×ˢ ccube 4 1
  have ht : RegularOn t D := by unfold t; fun_prop
  have ha : RegularOn a D := by unfold a Fin.tail; fun_prop
  have hs : RegularOn s D := by unfold s σ; fun_prop
  have hmid : RegularOn mid D := ht.prod (hs.smul ha)
  have hm : MapsTo mid D U := fun _ hp =>
    hu ⟨hp.1.1, σ_mem (box4 hp.2).1 (box4 hp.2).2⟩
  have hx : RegularOn x D := by unfold x; fun_prop
  have hy : RegularOn y D := by unfold y; fun_prop
  have herr := hx.sub (hr.comp (ht.prod ha) fun _ h => hu ⟨h.1.1, (box4 h.2).2⟩)
  have hz := (hr.comp hmid hm).add (hs.smul herr)
  have htangent : RegularOn (fun p => tangent Γ (t p) (s p • a p) (a p)) D :=
    RegularOn.sum fun j _ => (ha.apply j).smul
      ((hr.cds_univ ho [(0, asymptoticUnitVec j)]).comp hmid hm)
  have hv := (RegularOn.const (1 / 2 : 𝓡)).smul (htangent.add herr)
  have hw := (L.h.reg.comp (ht.prod hx) (fun _ h => ⟨h.1.1, trivial⟩)).mul
    (L.h.cut.reg.after herr)
  exact hw.smul (reg_flux m i k (hz.sub hx) hv (L.tail.regular_bump.after (hy.sub hz))
    ((L.tail.regular_bump.cgrad uniqueDiffOn_univ).after (hy.sub hz)))

section price

theorem reg_patch : RegularOn (L.patch m i k) (I ×ˢ univ) :=
  ((isNIFunctional_cubeIntegral 1).regularOn_joint_open
    (L.h.open_time.prod isOpen_univ) (L.joint m i k)).1

theorem pay_weight {t a} (ht : t ∈ I) (ha : a ∈ box) (y x) :
    Pay (sweep B w False t) (fun p : Site => L.weight p.1 p.2.2 a)
      (t, y, x) (B ^ 400 * B ^ 22) := by
  let M : Site →L[𝓡] TX := (ContinuousLinearMap.fst ..).prod
    ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..))
  refine Charge.pull M (G := sweep B w False t)
    (g := fun p => L.weight p.1 p.2 a) ?_ ?_ rfl ?_
  · exact (L.h.pay _ ht x).mul (L.h.pay_tag ht ha x)
  · exact fun p h => ⟨h.1, (norm_snd_le p.2).trans h.2⟩
  · rintro p (⟨h, h'⟩ | ⟨h, _⟩)
    · exact .inl ⟨h, (norm_snd_le p.2).trans h'⟩
    · exact h.elim

include L in
theorem pay_tangent {t a b} (ht : t ∈ I) (ha : a ∈ box) (hb : b ∈ box) :
    Pay (tick False (w t)) (fun u => tangent Γ u b a) t B := by
  have hp := (one_pos.trans L.h.gt).le
  refine Charge.sum hp fun j _ => ?_
  exact ((Charge.const _).smul ((L.h.atlas.speed _ ht _ hb j).clock rfl)).mono
    (mul_le_of_le_one_left hp ((norm_le_pi_norm a j).trans (box_norm ha)))

theorem pay_row (hm : ‖m‖ ≤ 1) {t c} (ht : t ∈ I) (y x) (hc : c ∈ ccube 4 1) :
    Pay (sweep B w False t) (fun p => L.row m i k p c) (t, y, x) (B ^ 440) := by
  let s := c 0
  let a := Fin.tail c
  obtain ⟨hs : s ∈ J, ha : a ∈ box⟩ := box4 hc
  have hb := L.h.gt
  rcases lt_or_ge B ‖x‖ with ho | hh
  · refine Charge.zero ?_ (by positivity)
    have he : ∀ᶠ p : Site in 𝓝 (t, y, x), B < ‖p.2.2‖ :=
      continuous_snd.snd.norm.continuousAt.eventually (lt_mem_nhds ho)
    filter_upwards [he, continuous_fst.continuousAt.eventually
      (L.h.open_time.eventually_mem ht)] with p hp ht
    have hz : L.weight p.1 p.2.2 a = 0 := by
      by_contra hn
      exact hp.not_ge (L.h.atlas.size ht ⟨a, ha, L.weight_ne hn⟩ (by trop [hb]))
    dsimp only [row]
    rw [show Fin.tail c = a from rfl, hz, zero_smul]
  let Q (f : Site → AsymptoticVector3) := Pay (sweep B w False t) f (t, y, x) B
  have hu := (L.h.unit (d := False) ht).centered (x := (t, y, x))
  have hx : Q (fun p => p.2.2) := Charge.unshift hu.snd.snd hb.le hh

  have hg {b} (hb' : b ∈ box) : Q (fun p => Γ (p.1, b)) :=
    (L.h.atlas.clock ht hb').extend
  have herr := (hx.sub (hg ha)).mono (max_self _).le
  let r (p : Site) := z Γ p.1 p.2.2 a s
  have hz : Q r :=
    ((hg (σ_mem hs ha)).add ((Charge.const _).smul herr)).mono (by trop [hb, σ_norm hs])
  have hv : Q (fun p => v Γ p.1 p.2.2 a s) := by
    refine ((Charge.const _).smul
      ((L.pay_tangent ht ha (σ_mem hs ha)).extend.add herr)).mono ?_
    have : ‖(1 / 2 : 𝓡)‖ ≤ 1 := by trop []
    trop [hb, this]
  let ξ (p : Site) := p.2.1 - r p
  have hi : Q (fun p => ξ p - y) := by
    simp only [ξ, sub_right_comm _ _ y]
    exact (hu.snd.fst.sub hz).mono (max_le hb.le le_rfl)
  have hj := L.tail.jet_bump (ξ (t, y, x))
  have hg' : JetBound (steps B⁻¹) L.grad (ξ (t, y, x)) (B ^ 4) :=
    JetBound.pi (by trop [hb]) fun _ => (jet_partial L.tail.pos hj _).mono (by trop [hb])
  refine ((L.pay_weight ht ha y x).smul
    (pay_flux i k (K := B ^ 8) hm hb.le ((hz.sub hx).mono (max_self _).le) hv
      ((hi.after_shift (f := ξ) (L.h.tiny ht) hj L.tail.pos ?_ ?_).mono ?_)
      ((hi.after_shift (f := ξ) (L.h.tiny ht) hg' L.tail.pos ?_ ?_).mono ?_))).mono ?_
  all_goals trop [hb]

theorem pay_patch (hm : ‖m‖ ≤ 1) {t} (ht : t ∈ I) (y x) :
    Pay (sweep B w False t) (L.patch m i k) (t, y, x) (B ^ 440) :=
  pay_cube (L.joint m i k) (L.h.open_time.prod isOpen_univ) ⟨ht, trivial⟩ fun _ =>
    L.pay_row m i k hm ht y x

end price

theorem patch_support [NearlyInternal.ColKernelTheory] {t y} (hy : y ∉ tube B⁻¹ Γ t) (x) :
    L.patch m i k (t, y, x) = 0 := by
  have hfar {a s} (ha : a ∈ box) (hs : s ∈ J) (hw : L.weight t x a ≠ 0) :
      B⁻¹ < ‖y - z Γ t x a s‖ := by
    refine lt_of_not_ge fun h => hy ⟨_, σ_mem hs ha, ?_⟩
    refine um_trans h ?_
    rw [z, add_sub_cancel_left]
    exact um_smul_left (σ_norm hs) (L.weight_ne hw)
  have hz : EqOn (L.row m i k (t, y, x)) (fun _ => 0) (ccube 4 1) := by
    intro c hc
    obtain ⟨hs, ha⟩ := box4 hc
    dsimp only [row]
    by_cases hw : L.weight t x (Fin.tail c) = 0
    · rw [hw, zero_smul]
    have he : L.β =ᶠ[𝓝 (y - z Γ t x (Fin.tail c) (c 0))] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (hfar ha hs hw))]
        with _ h using L.tail.far_bump _ h

    rw [grad, cgrad_congr he, cgrad_const, he.self_of_nhds, flux_zero, smul_zero]
  rw [patch, cubeIntegral_congr hz, cubeIntegral_zero]

section divergence

private theorem project {n} {f : AsymptoticVector n → AsymptoticVector3}
    (hf : NearlyInternalOn f (ccube n 1)) (j) :
    cubeIntegral 1 (fun a => f a j) = cubeIntegral 1 f j :=
  cubeIntegral_map hf (NearlyInternalOn.id.clm (ContinuousLinearMap.proj j))

theorem patch_symm {t} (ht : t ∈ I) (i j k y x) :
    L.patch (1 / 2) i k (t, y, x) j = L.patch (1 / 2) j k (t, y, x) i := by
  have hn (i) : NearlyInternalOn (L.row (1 / 2) i k (t, y, x)) (ccube 4 1) :=
    (L.joint (1 / 2) i k).ni.holdLeft ⟨ht, trivial⟩
  rw [patch, patch, ← project (hn i), ← project (hn j)]
  congr 1; funext c
  simp only [row, Pi.smul_apply, flux_symm i j]

def rowDiv (t : 𝓡) (y x) (c) := cdiv univ (fun y => L.row m i k (t, y, x) c) y

private theorem div_joint {F : AsymptoticVector3 → AsymptoticVector 4 → AsymptoticVector3}
    (h : RegularOn (fun p => F p.1 p.2) (univ ×ˢ ccube 4 1)) (y) :
    NearlyInternalOn (fun c => cdiv univ (fun y => F y c) y) (ccube 4 1) ∧
    cdiv univ (fun y => cubeIntegral 1 (F y)) y =
      cubeIntegral 1 (fun c => cdiv univ (fun y => F y c) y) := by
  have hn j : NearlyInternalOn (fun c => dirDerivWithin univ
    (asymptoticUnitVec j) (fun y => F y c) y) (ccube 4 1) :=
    (h.sliceCds_left_prod isOpen_univ [asymptoticUnitVec j]).ni.holdLeft (mem_univ y)
  let d j c := dirDerivWithin univ (asymptoticUnitVec j) (fun y => F y c) y j
  rw [show (fun c => cdiv univ (fun y => F y c) y) = ∑ j, d j from
    funext fun c => (Finset.sum_apply c Finset.univ d).symm]
  unfold cdiv
  refine sum_induction₂ (fun f b => NearlyInternalOn f _ ∧ b = cubeIntegral 1 f)
    ⟨.const _, (cubeIntegral_zero ..).symm⟩
    (fun a b => ⟨a.1.add b.1, (congrArg₂ _ a.2 b.2).trans (cubeIntegral_add a.1 b.1).symm⟩)
    fun j _ => ⟨(hn j).apply j, ?_⟩
  unfold d
  rw [project (hn j)]
  have hd := ((isNIFunctional_cubeIntegral 1).regularOn_joint_open isOpen_univ h).2
  exact congrFun (hd y trivial [asymptoticUnitVec j]) j

private theorem div_cube {t} (ht : t ∈ I) (y x) :
    NearlyInternalOn (L.rowDiv m i k t y x) (ccube 4 1) ∧
    cdiv univ (fun y => L.patch m i k (t, y, x)) y =
      cubeIntegral 1 (L.rowDiv m i k t y x) := by
  refine div_joint (F := fun y => L.row m i k (t, y, x)) ?_ y
  exact (L.joint m i k).comp (f := fun p : AsymptoticVector3 ×
    AsymptoticVector 4 => ((t, p.1, x), p.2)) (by fun_prop)
    (fun _ hp => ⟨⟨ht, trivial⟩, hp.2⟩)

/-- Root packet minus source packet. -/
def residue (t y x) :=
  mass m i k (Γ (t, 0) - x) (L.β (y - Γ (t, 0))) (L.grad (y - Γ (t, 0))) -
    asymptoticUnitVec k i * L.β (y - x)

private theorem episode {β : AsymptoticVector3 → 𝓡}
    {r v : 𝓡 → AsymptoticVector3} (hβ : Regular β) (hz : RegularOn r J)
    (hv : ∀ s ∈ J, HasRegularDerivAlongAt s 1 r (v s))
      (x R : AsymptoticVector3) (hl : r (-1) = R) (hr : r 1 = x)
    (W : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (C : 𝓡) (y : AsymptoticVector3)
    (hn : NearlyInternalOn (fun s => cdiv univ (W s) y) J)
    (he : ∀ s u, W s u =
      C • flux m i k (r s - x) (v s) (β (u - r s)) (cgrad univ β (u - r s))) :
    intervalIntegral (-1) 1 (fun s => cdiv univ (W s) y) = C *
      (mass m i k (R - x) (β (y - R)) (cgrad univ β (y - R)) -
        asymptoticUnitVec k i * β (y - x)) := by
  let F s := C *
    -mass m i k (r s - x) (β (y - r s)) (cgrad univ β (y - r s))
  have hF : RegularOn F J := by
    have hb := hβ.after ((RegularOn.const y).sub hz)
    have hg := (hβ.cgrad uniqueDiffOn_univ).after ((RegularOn.const y).sub hz)
    exact (RegularOn.const _).mul (reg_mass m i k (hz.sub (.const x)) hb hg).neg
  rw [hn.intervalIntegral_eq_sub hF.ni]
  · unfold F
    rw [hr, hl]
    rw [sub_self, show ∀ b g, mass m i k 0 b g = asymptoticUnitVec k i * b by simp [mass, dip]]
    ring
  intro s hs'
  have hs : s ∈ J := uIoo_subset_uIcc_self hs'
  have hb : RegularAt β (y - r s) := hβ.regAt univ_mem
  have hd : HasRegularDerivAlongAt s 1 F (cdiv univ (W s) y) := by
    refine ((HasRegularDerivAlongAt.const _).mul
      (mass_dirDerivWithin m i k _ (hv s hs) x hb).neg).of_eq ?_
    rw [funext (he s), neg_neg, zero_mul, zero_add]
    exact (((flux_div m i k _ _ hb).translate).mul _).eqn.symm
  exact hd.hasDerivAt

private theorem row_cons (t x s a) (y) :
    L.row m i k (t, y, x) (Fin.cons s a) =
    L.weight t x a • flux m i k (z Γ t x a s - x) (v Γ t x a s)
      (L.β (y - z Γ t x a s)) (L.grad (y - z Γ t x a s)) := by
  simp only [row, Fin.cons_zero, Fin.tail_cons]

private theorem ni_line {f : AsymptoticVector 4 → 𝓡}
    (hf : NearlyInternalOn f (ccube 4 1)) {a} (ha : a ∈ box) :
    NearlyInternalOn (fun s => f (Fin.cons s a)) J :=
  hf.comp (f := fun s => Fin.cons s a) (by fun_prop)
    fun _ hs => cons_mem_ccube.mpr ⟨hs, cube.symm ▸ ha⟩

theorem leg {t a} (ht : t ∈ I) (ha : a ∈ box) (y x) :
    intervalIntegral (-1) 1 (fun s => L.rowDiv m i k t y x (Fin.cons s a)) =
      L.weight t x a * L.residue m i k t y x := by
  let r := z Γ t x a
  obtain ⟨_, _, hu, hr⟩ := L.h.atlas.reg
  have hz : RegularOn r J :=
    (hr.comp (f := fun s => (t, σ s • a)) (by unfold σ; fun_prop) (fun _ hs =>
      hu ⟨ht, σ_mem hs ha⟩)).add (by unfold σ; fun_prop)
  have hn : NearlyInternalOn (fun s => L.rowDiv m i k t y x (Fin.cons s a)) J :=
    ni_line (L.div_cube m i k ht y x).1 ha
  exact episode m i k L.tail.regular_bump hz (fun s hs => L.z_cd hs ht ha x)
    x _ (z_left ..) (z_right ..) (fun s y => L.row m i k (t, y, x) (Fin.cons s a))
    (L.weight t x a) y hn (fun s => L.row_cons m i k t x s a)

private theorem reduce_cube {f : AsymptoticVector 4 → 𝓡} (hf : NearlyInternalOn f (ccube 4 1)) :
    cubeIntegral 1 f =
      cubeIntegral 1 (fun a : AsymptoticVector3 => intervalIntegral
        (-1) 1 (fun s => f (Fin.cons s a))) := by
  rw [cubeIntegral]
  exact (cubeIntegral_intervalIntegral (f := fun (a : AsymptoticVector3) s => f (Fin.cons s a))
    (hf.comp (f := fun p : AsymptoticVector3 × 𝓡 => Fin.cons p.2 p.1) (by fun_prop)
      fun _ hp => cons_mem_ccube.mpr ⟨hp.2, hp.1⟩)).symm

private theorem cube_mul {f : AsymptoticVector3 → 𝓡} (hf : NearlyInternalOn f (ccube 3 1)) (r u : 𝓡) :
    cubeIntegral 1 (fun a => r * f a * u) = r * cubeIntegral 1 f * u := by
  have he := cubeIntegral_map hf (NearlyInternalOn.id.clm ((r * u) • ContinuousLinearMap.id 𝓡 𝓡))
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_right_comm r u] using he

theorem patch_div {t} (ht : t ∈ I) (y) {x} (hx : x ∈ tube (B ^ 100)⁻¹ Γ t) :
    cdiv univ (fun y => L.patch m i k (t, y, x)) y = L.residue m i k t y x := by
  obtain ⟨hn, he⟩ := L.div_cube m i k ht y x
  have h := cube_mul (L.h.ni_tag ht x) (L.ρ (t, x)) (L.residue m i k t y x)
  change cubeIntegral 1 (fun a => L.weight t x a * _) =
    L.ρ (t, x) * stock Γ L.χ (t, x) * _ at h
  rw [L.h.cancels t ht x hx, one_mul] at h
  rw [he, reduce_cube hn]
  exact Eq.trans (cubeIntegral_congr fun _ ha => L.leg m i k ht (cube ▸ ha) y x) h

end divergence

end Loom

/-!
## Compact solvers

Apply the local inverse plus path correction. `column` is the
common row kernel; `emit` is its application together with Newton.
-/

/-! Pushing divergence under a smooth kernel -/
section
variable {f : AsymptoticVector3 → 𝓡} (hf : Source f)
  {K : AsymptoticVector3 → AsymptoticVector3 → AsymptoticVector3}
  (hk : Regular (fun p : AsymptoticVector3 × AsymptoticVector3 => K p.1 p.2))
include hf hk

theorem Source.div_kernel (y) :
    HasDiv (fun z => spaceIntegral (fun x => f x • K z x)) y
      (spaceIntegral fun x => f x • cdiv univ (fun z => K z x) y) := by
  obtain ⟨hr, hd⟩ := hf.apply_kernel hk
  have hi (j) : NearlyInternal
    (fun x => dirDerivWithin univ (asymptoticUnitVec j) (fun z => K z x) y) :=
    ((hk.mono (subset_univ _)).sliceCds_left_prod isOpen_univ
      [asymptoticUnitVec j]).ni.holdLeft (mem_univ y)
  refine ⟨hr.regAt univ_mem, ?_⟩
  simp only [cdiv, Finset.smul_sum]
  rw [spaceIntegral_sum fun j _ => hf.space.smul_right ((hi j).apply j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd]
  exact (spaceIntegral_clm (hf.space.smul_right (hi j)) (ContinuousLinearMap.proj j)).symm

end

namespace Loom
variable {B : ℝ} {I : Set 𝓡} {w : 𝓡 → ℝ} {Γ : Profile} (L : Loom B I w Γ)

variable (m : 𝓡) (i k : Fin 3)

def column (p : Site) :=
  mirror i k (L.germ.smooth (p.2.1 - p.2.2)) + L.patch m i k p

theorem reg_column : RegularOn (L.column m i k) (I ×ˢ univ) := by
  have h : Regular L.germ.smooth := L.tail.reg.cgrad uniqueDiffOn_univ
  exact ((h.after (by fun_prop)).clm (mirror i k)).add (L.reg_patch m i k)

theorem pay_column (hm : ‖m‖ ≤ 1) {t} (ht : t ∈ I) (y x) :
    Pay (sweep B w False t) (L.column m i k) (t, y, x) (bill B) := by
  have hu := (L.h.unit (d := False) ht).centered (x := (t, y, x))
  have hi : Pay (sweep B w False t) (fun p : Site => p.2.1 - p.2.2 - (y - x)) (t, y, x) 1 := by
    simp_rw [sub_sub_sub_comm _ _ y x]
    exact (hu.snd.fst.sub hu.snd.snd).mono (max_self _).le
  have hb := L.h.gt
  refine (((hi.after_shift (g := L.germ.smooth)
      (f := fun p : Site => p.2.1 - p.2.2) (L.h.tiny ht)
    (L.tail.jet_smooth _) L.tail.pos ?_ ?_).clm (mirror i k)).add
    (L.pay_patch m i k hm ht y x)).mono ?_
  all_goals trop [hb, norm_mirror i k]

def emit (t : 𝓡) (f : AsymptoticVector3 → 𝓡) (y : AsymptoticVector3) :=
  mirror i k (L.germ.solve f y) +
    spaceIntegral fun x => f x • L.patch m i k (t, y, x)

section
variable {t : 𝓡} (ht : t ∈ I) {f : AsymptoticVector3 → 𝓡} (hf : Source f)
  (hs : Function.support f ⊆ tube (B ^ 100)⁻¹ Γ t) (hz : spaceIntegral f = 0)
include ht hf

theorem emit_eq (y) :
    L.emit m i k t f y = mirror i k (newtonGrad f y) +
      spaceIntegral (fun x => f x • L.column m i k (t, y, x)) := by
  have ha : Regular (fun x => L.germ.smooth (y - x)) :=
    (L.tail.reg.cgrad uniqueDiffOn_univ).after (by fun_prop)
  have hp := ((L.reg_patch m i k).holdLeft ht).after (S := univ) (.prod (.const y) .id)
  simp only [emit, column, GermPair.solve, smul_add]
  rw [spaceIntegral_add (hf.weight (ha.clm (mirror i k))) (hf.weight hp), map_add, add_assoc,
    ← spaceIntegral_clm (hf.weight ha)]
  simp only [map_smul]

variable [NearlyInternal.ColKernelTheory]

theorem regular_emit : Regular (L.emit m i k t f) :=
  ((L.tail.action hf le_rfl).reg.clm _).add
    (hf.apply_kernel (K := fun y x => L.patch m i k (t, y, x)) ((L.reg_patch m i k).holdLeft ht)).1

include hs
omit ht in
theorem emit_support : Function.support (L.emit m i k t f) ⊆ tube B⁻¹ Γ t := by
  intro y hne
  by_contra hy
  have hg : L.germ.solve f y = 0 := by
    apply (L.tail.action hf le_rfl).vanishes
    intro x hx
    by_contra h
    obtain ⟨a, ha, hx'⟩ := tube_mono (show (B ^ 100)⁻¹ ≤ B⁻¹ by trop [L.h.gt]) (hs h)
    apply hy
    refine ⟨a, ha, ?_⟩
    exact um_trans hx hx'
  apply hne
  simp only [emit, hg, map_zero, L.patch_support m i k hy, smul_zero, spaceIntegral_zero, zero_add]

include hz

theorem emit_div (y) : HasDiv (L.emit m i k t f) y
    (-(asymptoticUnitVec k i * f y + m * dip k (first f) (L.grad (y - Γ (t, 0))) i)) := by
  let z := Γ (t, 0)
  let M x := mass m i k (z - x) (L.β (y - z)) (L.grad (y - z))
  have hg := L.tail.action hf le_rfl
  have hd : HasDiv (L.germ.solve f) y (-f y + Tail.trim L.β f y) := by
    refine ⟨hg.reg.regAt univ_mem, ?_⟩
    rw [← neg_neg (cdiv _ _ _), hg.neg_div, neg_sub, sub_eq_neg_add]
    rfl
  let K y x := L.patch m i k (t, y, x)
  refine ((mirror_div hd (hg.jac y) i k).add
    (hf.div_kernel (K := K) ((L.reg_patch m i k).holdLeft ht) y)).of_eq ?_
  have he (x) : f x • cdiv univ (fun y => K y x) y =
      f x • M x - asymptoticUnitVec k i • (f x • L.β (y - x)) := by
    by_cases hn : f x = 0
    · simp [hn]
    unfold K
    rw [L.patch_div m i k ht y (hs hn)]
    change f x • (M x - _) = _
    simp only [smul_eq_mul]
    ring

  have hM : Regular M := reg_mass m i k (.sub (.const z) .id) (.const _) (.const _)
  have hh : Spaceable (fun x => f x • L.β (y - x)) := hf.weight
    (L.tail.regular_bump.after (by fun_prop))
  have hI : spaceIntegral (fun x => f x • M x) =
      -(m * dip k (first f) (L.grad (y - z)) i) := root_integral hf hz m i k z _ _
  rw [funext he, spaceIntegral_sub (hf.weight hM) (hh.smul_left (.const _)), hI,
    spaceIntegral_smul hh]
  change _ + (_ - asymptoticUnitVec k i * Tail.trim L.β f y) = _
  dsimp only [z]
  ring

end

/-! Scalar -/

variable [NearlyInternal.ColKernelTheory]

def plain : ScalarKernel := ⟨L.column 0 0 0⟩

include L in
omit [NearlyInternal.ColKernelTheory] in
theorem bounded {t} (ht : t ∈ I) {Y : Type} [Zero Y] {f : AsymptoticVector3 → Y}
    (hs : Function.support f ⊆ tube (B ^ 100)⁻¹ Γ t) : BoundedSupport f :=
  ⟨B, fun x hx => by_contra fun h => hx.not_ge (L.h.atlas.size ht (hs h) (by trop [L.h.gt]))⟩

theorem plain_good : L.plain.Good B I w Γ := by
  refine ⟨⟨L.reg_column 0 0 0, ?_⟩, ?_⟩
  · rintro _ ht ⟨y, x⟩
    exact dial_paid (L.pay_column 0 0 0 (by simp) ht y x)
  intro t ht f hr hs hz
  have hf : Source f := ⟨hr, L.bounded ht hs⟩
  have he : L.plain.solve t f = L.emit 0 0 0 t f := by
    funext y
    rw [L.emit_eq 0 0 0 ht hf, mirror_diag]
    rfl
  constructor
  · rw [he]; exact L.regular_emit 0 0 0 ht hf
  · rw [he]; exact L.emit_support 0 0 0 hf hs
  · intro y
    rw [he, (L.emit_div 0 0 0 ht hf hs hz y).eqn]
    simp [asymptoticUnitVec]

/-! Symmetric tensor -/

def both : SymKernel :=
  ⟨fun k p => Matrix.of fun i => L.column (1 / 2) i k p⟩

section

omit [NearlyInternal.ColKernelTheory]

theorem both_priced (k) : Priced B I w False (L.both.smooth k) (bill B) := by
  refine ⟨(RegularOn.pi fun i => L.reg_column (1 / 2) i k).matrix_of, ?_⟩
  rintro t ht ⟨y, x⟩
  have h : Pay (sweep B w False t) (L.both.smooth k) (t, y, x) (bill B) :=
    Charge.pi (by trop [L.h.gt]) fun i => L.pay_column (1 / 2) i k (by trop []) ht y x
  exact dial_paid h

theorem emit_symm {t} (ht : t ∈ I) {f} (hf : Source f) (j y) :
    L.emit (1 / 2) i k t f y j = L.emit (1 / 2) j k t f y i := by
  have he (i j) :
      spaceIntegral (fun x => f x • L.patch (1 / 2) i k (t, y, x) j) =
        spaceIntegral (fun x => f x • L.patch (1 / 2) i k (t, y, x)) j :=
    spaceIntegral_clm (hf.weight (((L.reg_patch _ _ _).holdLeft ht).after (.prod (.const y) .id)))
      (ContinuousLinearMap.proj j)
  rw [emit, emit, Pi.add_apply, Pi.add_apply, mirror_swap i j, ← he, ← he]
  simp_rw [L.patch_symm ht i j k]

theorem both_row {t} (ht : t ∈ I) {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ k, Source (fun x => f x k)) (y) :
    L.both.solve t f y i = ∑ k, L.emit (1 / 2) i k t (fun x => f x k) y := by
  have hs (k) : Regular (fun x => L.both.smooth k (t, y, x)) :=
    (L.both_priced k).reg.comp (.prod (.const t) (.prod (.const y) .id)) fun _ _ => ⟨ht, trivial⟩
  have he (k) :
      spaceIntegral (fun x => f x k • L.column (1 / 2) i k (t, y, x)) =
        spaceIntegral (fun x => f x k • L.both.smooth k (t, y, x)) i :=
    spaceIntegral_clm ((hf k).weight (hs k)) (ContinuousLinearMap.proj i)
  unfold SymKernel.solve
  simp_rw [L.emit_eq _ _ _ ht (hf _), he]
  rw [Finset.sum_add_distrib]
  funext j
  rw [Matrix.add_apply, Matrix.sum_apply, reflect_row, Pi.add_apply]
  simp only [Finset.sum_apply]
  rfl

end

theorem both_good : L.both.Good B I w Γ := by
  refine ⟨L.both_priced, ?_⟩
  intro t ht f hr hs hz htor
  have hb := L.bounded ht hs
  have hf (k) : Source (fun x => f x k) := ⟨hr.apply k, hb.apply k⟩
  have hm (k) : spaceIntegral (fun x => f x k) = 0 := by
    have eq := spaceIntegral_clm (show Spaceable f from ⟨hr.ni, hb⟩) (ContinuousLinearMap.proj k)
    rw [hz, map_zero] at eq
    exact eq
  have hs' (k) : Function.support (fun x => f x k) ⊆ tube (B ^ 100)⁻¹ Γ t :=
    fun x hx => hs (fun h => hx (congrFun h k))
  have he (i) := L.both_row i ht hf
  have hr' : Regular (L.both.solve t f) := by
    refine ((RegularOn.pi fun i => RegularOn.sum (s := Finset.univ) fun k _ =>
      L.regular_emit (1 / 2) i k ht (hf k)).matrix_of).congr ?_
    intro y _
    ext i j
    exact congrFun (he i y) j
  refine ⟨hr', ?_, ?_, ?_⟩
  · intro y hy
    by_contra hn
    apply hy
    ext i j
    rw [he, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ => congrFun (by_contra fun h =>
      hn (L.emit_support (1 / 2) i k (hf k) (hs' k) h)) j
  · intro y
    ext i j
    rw [Matrix.transpose_apply, he, he, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => L.emit_symm _ k ht (hf k) _ y

  · intro y i
    simp_rw [← (hr'.regAt (x := y) univ_mem).cdr.dirDerivWithin_rowApply i]
    change -cdiv univ (fun z => L.both.solve t f z i) y = _
    rw [funext (he i), (HasDiv.sum (fun k =>
      L.emit_div (1 / 2) i k ht (hf k) (hs' k) (hm k) y)).eqn,
      Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib,
      ← Finset.mul_sum, cancel hf htor]
    simp [asymptoticUnitVec, Pi.single_apply]

theorem exists_loom (hp : Prices B I w) (ha : Atlas B I w False Γ) :
    Nonempty (Loom B I w Γ) := by
  obtain ⟨χ, ρ, h⟩ := ticket hp ha
  obtain ⟨W, hw⟩ := tail_exists (show 0 < B⁻¹ by trop [hp.gt])
  exact ⟨χ, ρ, h, W, hw⟩

end Loom

omit [Scale] in
theorem compactAPI [NearlyInternal.ColKernelTheory] : CompactAPI where
  local_solver {_} {B} hb := by
    obtain ⟨_, h⟩ := tail_exists (show 0 < B⁻¹ by trop [hb])
    exact ⟨_, h.good hb⟩
  scalar_solver hp ha := by
    obtain ⟨L⟩ := Loom.exists_loom hp ha
    exact ⟨_, L.plain_good⟩
  sym_solver hp ha := by
    obtain ⟨L⟩ := Loom.exists_loom hp ha
    exact ⟨_, L.both_good⟩

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
