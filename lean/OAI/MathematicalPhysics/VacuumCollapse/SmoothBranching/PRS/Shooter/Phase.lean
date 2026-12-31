module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Flow

/-!
# Analytic phase space and endpoint map for a horizon

PRS I.B, SB Ra; also the analytic continuation problem of I.C.

ODE in the post-turn region or on the bridge. Coordinates:
* `q`: potential;
* `b = 1−2ql`;
* `n`, `m`: energy measures (disk-algebra dual) for the transverse and
  tail packets, respectively.

Two particularly useful functions are `q` and the residual `E` of an
algebraic constraint. They evolve multiplicatively at the *same*
rate. Horizon: a manifold of equilibria, with normal attraction.
The basin is open and gives analytic data: endpoint, packet
multipliers, and in fact a system of analytic coordinates near the
manifold of equilibria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Spec.Tempo

open scoped ComplexConjugate

abbrev Phase := (ℂ × Mass) × ℂ × Mass

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup Phase := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ Phase := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ Phase := by infer_instance

namespace Phase

def q (z : Phase) := z.1.1
def m (z : Phase) := z.1.2
def b (z : Phase) := z.2.1
def n (z : Phase) := z.2.2

theorem ext {z w : Phase} (hq : z.q = w.q) (hb : z.b = w.b)
    (hn : z.n = w.n) (hm : z.m = w.m) : z = w :=
  Prod.ext (Prod.ext hq hm) (Prod.ext hb hn)

open Kernel (d di cc)

def N (z : Phase) := z.n 1 - z.m 1
def H (z : Phase) := z.n + z.m
def k (z : Phase) := z.N - z.b

/-- Stretch at energy √3, setting the auxiliary clock t on the bridge. -/
def δ (z : Phase) := atom center (d z.q)

def Hd (z : Phase) := z.H (d z.q)
def Hi (z : Phase) := z.H (di z.q)

def E (z : Phase) := (1 - z.b^2)/2 - z.b * z.N + z.Hd - z.q

/-- Logarithmic rates for q and the two measures. -/
def α (z : Phase) := z.δ * z.k
def σ (z : Phase) := z.δ • (di z.q - z.b • 1)
def τ (z : Phase) := -z.δ • (di z.q + z.b • 1)

def db (z : Phase) := z.δ * ((1 - z.b^2)/2 + z.b * z.N - (z.Hd + z.Hi)/2)

def v (z : Phase) : Phase :=
  ((z.α * z.q, weight z.τ z.m), z.db, weight z.σ z.n)

def D (z : Phase) := Kernel.Good z.q

theorem op : IsOpen {z : Phase | z.D} := Kernel.isOpen.preimage continuous_fst.fst

theorem diff_q (z : Phase) : DifferentiableAt ℂ q z :=
  differentiableAt_fst.fst

theorem diff_m (z : Phase) : DifferentiableAt ℂ m z :=
  differentiableAt_fst.snd

theorem diff_b (z : Phase) : DifferentiableAt ℂ b z :=
  differentiableAt_snd.fst

theorem diff_n (z : Phase) : DifferentiableAt ℂ n z :=
  differentiableAt_snd.snd

theorem diff_N (z : Phase) : DifferentiableAt ℂ N z :=
  ((diff_n z).clm_apply (differentiableAt_const _)).sub
    ((diff_m z).clm_apply (differentiableAt_const _))

theorem diff_H (z : Phase) : DifferentiableAt ℂ H z :=
  (diff_n z).add (diff_m z)

theorem diff_k (z : Phase) : DifferentiableAt ℂ k z :=
  (diff_N z).sub (diff_b z)

variable {z : Phase}

namespace D

variable (h : z.D)
include h

theorem dd : DifferentiableAt ℂ (d ∘ q) z := (Kernel.diff_d h).comp z (diff_q z)
theorem ddi : DifferentiableAt ℂ (di ∘ q) z := (Kernel.diff_di h).comp z (diff_q z)

theorem diffδ : DifferentiableAt ℂ δ z :=
  (atom center).differentiableAt.comp (f := d ∘ q) z h.dd

theorem diffHd : DifferentiableAt ℂ Hd z := (diff_H z).clm_apply h.dd
theorem diffHi : DifferentiableAt ℂ Hi z := (diff_H z).clm_apply h.ddi

theorem diffE : DifferentiableAt ℂ E z :=
  ((((((differentiableAt_const _).sub ((diff_b z).pow 2)).mul (differentiableAt_const _)).sub
    ((diff_b z).mul (diff_N z))).add h.diffHd).sub (diff_q z))

theorem diffα : DifferentiableAt ℂ α z := h.diffδ.mul (diff_k z)

theorem diffσ : DifferentiableAt ℂ σ z :=
  h.diffδ.smul (h.ddi.sub ((diff_b z).smul (differentiableAt_const _)))

theorem diffτ : DifferentiableAt ℂ τ z :=
  h.diffδ.neg.smul (h.ddi.add ((diff_b z).smul (differentiableAt_const _)))

theorem diffdb : DifferentiableAt ℂ db z :=
  h.diffδ.mul
    (((((differentiableAt_const _).sub ((diff_b z).pow 2)).mul (differentiableAt_const _)).add
      ((diff_b z).mul (diff_N z))).sub ((h.diffHd.add h.diffHi).mul (differentiableAt_const _)))

theorem diffv : DifferentiableAt ℂ v z :=
  ((h.diffα.mul (diff_q z)).prodMk
    ((weight.differentiableAt.comp z h.diffτ).clm_apply (diff_m z))).prodMk
    (h.diffdb.prodMk ((weight.differentiableAt.comp z h.diffσ).clm_apply (diff_n z)))

end D

def dyn : Dyn Phase where
  D := {z | z.D}
  v := v
  isOpen := op
  smooth _ h := ((Holo.smooth op (f := v)
    (fun _ h => (D.diffv h).differentiableWithinAt)).contDiffAt (op.mem_nhds h)).restrict_scalars ℝ

theorem hol : dyn.Hol := fun _ h => D.diffv h

variable {t : ℝ}

theorem D_of_has (ht : dyn.Has z t) : (dyn.flow z t).D := ht.finish

theorem deriv_go (ht : dyn.Has z t) : HasDerivAt (dyn.flow z) (v (dyn.flow z t)) t := ht.deriv

end Phase

section

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t : ℝ} {y : ℝ → U × V} {y' : U × V}

theorem d₁ (h : HasDerivAt y y' t) : HasDerivAt (fun s => (y s).1) y'.1 t :=
  (ContinuousLinearMap.fst ℝ U V).hasFDerivAt.comp_hasDerivAt t h

theorem d₂ (h : HasDerivAt y y' t) : HasDerivAt (fun s => (y s).2) y'.2 t :=
  (ContinuousLinearMap.snd ℝ U V).hasFDerivAt.comp_hasDerivAt t h

variable [NormedSpace ℂ U] [NormedSpace ℂ V] {f : ℝ → U} {f' : U}

-- Shortcut for mixed-space instance synthesis.

local instance (priority := 1200) : IsScalarTower ℝ ℂ V := Real.isScalarTower
local instance (priority := 1200) : SMulCommClass ℂ ℝ V := by infer_instance
local instance (priority := 1200) : SMulCommClass ℝ ℂ V := by infer_instance

theorem dclm (A : U →L[ℂ] V) (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => A (f s)) (A f') t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem dapply {A : ℝ → U →L[ℂ] V} {A' : U →L[ℂ] V}
    (hA : HasDerivAt A A' t) (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => A s (f s)) (A' (f t) + A t f') t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ U V ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hA).clm_apply h

end

namespace Phase

open Kernel (d di cc)

variable {z : Phase} {t : ℝ}

theorem deriv_q (ht : dyn.Has z t) :
    HasDerivAt (q ∘ dyn.flow z) ((dyn.flow z t).α * (dyn.flow z t).q) t := d₁ (d₁ (deriv_go ht))

theorem deriv_b (ht : dyn.Has z t) :
    HasDerivAt (b ∘ dyn.flow z) (dyn.flow z t).db t := d₁ (d₂ (deriv_go ht))

theorem deriv_n (ht : dyn.Has z t) :
    HasDerivAt (n ∘ dyn.flow z) (weight (dyn.flow z t).σ (dyn.flow z t).n) t := by
  have h := d₂ (d₂ (deriv_go ht))
  exact h

theorem deriv_m (ht : dyn.Has z t) :
    HasDerivAt (m ∘ dyn.flow z) (weight (dyn.flow z t).τ (dyn.flow z t).m) t := by
  have h := d₂ (d₁ (deriv_go ht))
  exact h

theorem deriv_N (ht : dyn.Has z t) : HasDerivAt (N ∘ dyn.flow z)
    (let s := dyn.flow z t; s.δ * (s.Hi - s.b * s.N)) t := by
  convert! ((dclm (ContinuousLinearMap.apply ℂ ℂ (1:Disk)) (deriv_n ht)).sub
    (dclm (ContinuousLinearMap.apply ℂ ℂ (1:Disk)) (deriv_m ht))) using 1
  dsimp only
  rw [ContinuousLinearMap.apply_apply,ContinuousLinearMap.apply_apply,
    weight_apply,weight_apply,mul_one,mul_one,σ,τ]
  simp only [map_smul,map_sub,map_add,smul_eq_mul,N,Hi,H,add_apply]
  ring

theorem deriv_Hd (ht : dyn.Has z t) : HasDerivAt (Hd ∘ dyn.flow z)
    (let s := dyn.flow z t; s.δ * (s.N - s.b * s.Hd + s.k * (s.Hd - s.Hi)/2)) t := by
  convert! (dapply ((deriv_n ht).add (deriv_m ht))
    ((Kernel.deriv_d (D_of_has ht)).scomp (h := q ∘ dyn.flow z) t (deriv_q ht))) using 1
  let s := dyn.flow z t
  change _ = (weight s.σ s.n + weight s.τ s.m) (d s.q) + s.H ((s.α * s.q) • cc s.q)
  have h : s.Hd - s.Hi = 2*s.q * s.H (cc s.q) := by
    rw [Hd, Hi, ← map_sub, Kernel.d_sub_di (D_of_has ht),map_smul,smul_eq_mul]
  change s.δ * _ = _
  rw [h,add_apply,weight_apply,weight_apply,σ,τ,smul_mul_assoc,sub_mul,smul_mul_assoc,
    smul_mul_assoc,add_mul,smul_mul_assoc,one_mul,mul_comm (di _) (d _),
    Kernel.d_mul_di (D_of_has ht)]
  simp only [map_smul,map_sub,map_add,smul_eq_mul,N,Hd,H,add_apply,α]
  ring

/-- Propagation of the algebraic constraint. -/
theorem deriv_E (ht : dyn.Has z t) :
    HasDerivAt (E ∘ dyn.flow z) ((dyn.flow z t).α * (dyn.flow z t).E) t := by
  convert! ((((((deriv_b ht).pow 2).const_sub 1).div_const 2).sub
    ((deriv_b ht).mul (deriv_N ht))).add (deriv_Hd ht)).sub (deriv_q ht) using 1
  dsimp only [Function.comp_apply,E,α,k,db]
  ring

theorem const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    (ht : dyn.Has z t) (hd : ∀ u, dyn.Has z u → HasDerivAt f 0 u) : f t = f 0 :=
  (dyn.isOpen_life z).is_const_of_deriv_eq_zero (dyn.pre_life z)
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (hd _ hu).deriv) ht (Dyn.zero ht.start)

theorem factor {a A f : ℝ → ℂ}
    (hd : ∀ u, dyn.Has z u → HasDerivAt A (a u) u)
    (hf : ∀ u, dyn.Has z u → HasDerivAt f (a u * f u) u)
    (ht : dyn.Has z t) :
    f t = Complex.exp (A t - A 0) * f 0 := by
  have h := const (f := fun u => Complex.exp (A t - A u) * f u) ht (fun u hu => by
    convert! (((hd u hu).const_sub (A t)).cexp.mul (hf u hu)) using 1
    ring)
  simpa using h

theorem factorMass {a A : ℝ → Disk} {f : ℝ → Mass}
    (hd : ∀ u, dyn.Has z u → HasDerivAt A (a u) u)
    (hf : ∀ u, dyn.Has z u → HasDerivAt f (weight (a u) (f u)) u)
    (ht : dyn.Has z t) :
    f t = weight (A t - A 0).exp (f 0) := by
  have h := const (f := fun u => weight (A t - A u).exp (f u)) ht (fun u hu => by
    convert! (dapply (dclm weight (Disk.deriv_exp ((hd u hu).const_sub (A t)))) (hf u hu)) using 1
    rw [weight_weight,mul_neg,mul_comm _ (a u),map_neg,neg_apply,neg_add_cancel])
  simpa [Disk.exp_zero,weight_one] using h

def scale (z : Phase) (t : ℝ) := dyn.accum α z t

theorem scale_deriv (ht : dyn.Has z t) : HasDerivAt (scale z) (α (dyn.flow z t)) t :=
  Dyn.accum_deriv (fun _ h => (D_of_has h).diffα.continuousAt) ht

theorem scale_zero (z : Phase) : scale z 0 = 0 := Dyn.accum_zero ..

theorem q_factor (ht : dyn.Has z t) : q (dyn.flow z t) = Complex.exp (scale z t) * z.q := by
  have h := factor (fun _ => scale_deriv) (f := q ∘ dyn.flow z) (fun _ => deriv_q) ht
  rwa [scale_zero,sub_zero,Function.comp_apply (x := 0),Dyn.flow_zero] at h

theorem E_factor (ht : dyn.Has z t) : E (dyn.flow z t) = Complex.exp (scale z t) * z.E := by
  have h := factor (fun _ => scale_deriv) (f := E ∘ dyn.flow z) (fun _ => deriv_E) ht
  rwa [scale_zero,sub_zero,Function.comp_apply (x := 0),Dyn.flow_zero] at h

theorem m_factor (ht : dyn.Has z t) :
    m (dyn.flow z t) = weight (dyn.accum τ z t).exp z.m := by
  have h := factorMass
    (fun _ => Dyn.accum_deriv (fun _ h => (D_of_has h).diffτ.continuousAt))
    (f := m ∘ dyn.flow z) (fun _ => deriv_m) ht
  rwa [Dyn.accum_zero,sub_zero,Function.comp_apply (x := 0),Dyn.flow_zero] at h

/-! ### The equilibrium manifold -/

def X (n : Mass) : Phase := ((0,0),1,n)

theorem diffX (n : Mass) : DifferentiableAt ℂ X n :=
  (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)

variable (u : Mass)

theorem qX : (X u).q = 0 := rfl
theorem bX : (X u).b = 1 := rfl
theorem nX : (X u).n = u := rfl
theorem mX : (X u).m = 0 := rfl

theorem DX : (X u).D := Kernel.zero

theorem NX : (X u).N = u 1 := by rw [N,nX,mX,zero_apply,sub_zero]
theorem HX : (X u).H = u := by rw [H,nX,mX,add_zero]
theorem kX : (X u).k = u 1 - 1 := by rw [k,NX,bX]
theorem δX : (X u).δ = 1 := by rw [δ,qX,Kernel.d_zero,atom_one]
theorem HdX : (X u).Hd = u 1 := by rw [Hd,HX,qX,Kernel.d_zero]
theorem HiX : (X u).Hi = u 1 := by rw [Hi,HX,qX,Kernel.di_zero]
theorem EX : (X u).E = 0 := by rw [E,bX,NX,HdX,qX]; ring
theorem αX : (X u).α = u 1 - 1 := by rw [α,δX,kX,one_mul]
theorem σX : (X u).σ = 0 := by rw [σ,δX,bX,qX,Kernel.di_zero,one_smul,one_smul,sub_self]

theorem τX : (X u).τ = (-2 : ℂ) • (1 : Disk) := by
  rw [τ,δX,bX,qX,Kernel.di_zero,one_smul,neg_smul,one_smul,neg_smul,two_smul ℂ]

theorem vX : (X u).v = 0 := by
  have h : (X u).db = 0 := by rw [db,bX,NX,HdX,HiX]; ring
  rw [v,qX,mX,mul_zero,map_zero,h,σX,map_zero,zero_apply]
  rfl

theorem fixed (t : ℝ) : dyn.Has (X u) t ∧ dyn.flow (X u) t = X u :=
  Dyn.fixed (DX u) (vX u) t

def Fair := (u 1).re ∈ Ioo (-1) 1

theorem fairOpen : IsOpen {u | Fair u} :=
  isOpen_Ioo.preimage (Complex.continuous_re.comp
    (ContinuousLinearMap.apply ℂ ℂ (1:Disk)).continuous)

variable {u}

theorem Fair.left_ne (h : Fair u) : -1 - u 1 ≠ 0 := by
  refine sub_ne_zero.mpr fun e => h.1.ne ?_
  rw [← e]
  simp

theorem Fair.right_ne (h : Fair u) : 1 - u 1 ≠ 0 := by
  refine sub_ne_zero.mpr fun e => h.2.ne ?_
  rw [← e]
  rfl

end Phase

section

open Function

variable {K U V : Type*} [RCLike K]
  [NormedAddCommGroup U] [NormedSpace K U] [NormedAddCommGroup V] [NormedSpace K V]

theorem inverse [CompleteSpace U] [CompleteSpace V] {F : U → V} {x : U} {n : WithTop ℕ∞}
    (hc : ContDiffAt K n F x) (hn : n ≠ 0) (hb : Bijective (fderiv K F x)) :
    ∃ G : V → U, ContDiffAt K n G (F x) ∧
      (∀ᶠ u in 𝓝 x, G (F u) = u) ∧
      (∀ᶠ v in 𝓝 (F x), F (G v) = v) := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv K F x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have h : HasFDerivAt F (e : U →L[K] V) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hc.differentiableAt hn).hasFDerivAt
  have s := hc.hasStrictFDerivAt' h hn
  exact ⟨_, hc.to_localInverse h hn, s.eventually_left_inverse, s.eventually_right_inverse⟩

theorem triangular {F : U × V → U × V} {x : U} {y : V}
    (hc : DifferentiableAt K F (x,y)) {L : U →L[K] U}
    (h : HasFDerivAt (fun z => (F z).1) (L.comp (.fst K U V)) (x,y))
    (hl : Bijective L) (ht : Bijective (fderiv K (fun w => (F (x,w)).2) y)) :
    Bijective (fderiv K F (x,y)) := by
  let R := fderiv K F (x,y)
  have left (z : U × V) : (R z).1 = L z.1 :=
    DFunLike.congr_fun (hc.hasFDerivAt.fst.unique h) z
  have right : Bijective (fun w : V => (R (0,w)).2) := by
    have e := (hc.hasFDerivAt.snd.comp (f := (x,·)) y (hasFDerivAt_prodMk_right x y)).fderiv
    dsimp only [Function.comp_def] at e
    rw [e] at ht
    exact ht
  constructor
  · apply (injective_iff_map_eq_zero R).mpr
    rintro ⟨u,v⟩ huv
    have hu : u = 0 := hl.1 (by simpa [huv] using (left (u,v)).symm)
    subst u
    have hv : v = 0 := right.1 (by change (R (0,v)).2 = (R 0).2; rw [huv,map_zero])
    subst v; rfl
  · rintro ⟨u,v⟩
    obtain ⟨s,rfl⟩ := hl.2 u
    obtain ⟨t,et⟩ := right.2 (v-(R (s,0)).2)
    refine ⟨(s,t), Prod.ext (left _) ?_⟩
    have e : (s,t) = ((0,t) : U × V) + (s,0) := by simp
    rw [e, map_add, Prod.snd_add]
    exact eq_sub_iff_add_eq.mp et

end

namespace Phase

open Function
open ContinuousLinearMap (fst)

variable {u : Mass}

/-! Two uses of a chart. The first is to see that the normal variables
`q`, `m` and `E` indeed control the distance to the equilibrium manifold.
Then there is also a nonlinear, analytic chart adapted to the evolution. -/

private theorem slice_E :
    HasFDerivAt (fun y : ℂ × Mass => E (0,y))
      ((-1 - u 1) • fst ℂ ℂ Mass) (1,u) := by
  let a (y : ℂ × Mass) := -(1+y.1)/2 - y.2 1
  have ha : DifferentiableAt ℂ a (1,u) :=
    ((((differentiableAt_const _).add differentiableAt_fst).neg).mul (differentiableAt_const _)).sub
      (differentiableAt_snd.clm_apply (differentiableAt_const _))
  have e : (fun y : ℂ × Mass => E (0,y)) = a * (fun y => y.1 - 1) := by
    funext y
    simp only [E,b,q,N,n,m,Hd,H,Prod.fst_zero,Prod.snd_zero,
      Kernel.d_zero,a,Pi.mul_apply,add_apply,zero_apply]
    ring
  have h := ha.hasFDerivAt.mul (hasFDerivAt_fst.sub_const (1:ℂ))
  rw [show (1:ℂ) - 1 = 0 by ring, zero_smul, add_zero,
    show a (1,u) = -1 - u 1 from by dsimp [a]; ring] at h
  rwa [e]

private theorem chart_bij (hu : Fair u) (p : Phase → ℂ × Mass) (g : Phase → Mass)
    (hc : DifferentiableAt ℂ (fun z => (p z, E z, g z)) (X u))
    (hp : HasFDerivAt p (fst ℂ (ℂ × Mass) (ℂ × Mass)) (X u))
    (hg : ∀ᶠ w in 𝓝 u, g (X w) = w) :
    Bijective (fderiv ℂ (fun z => (p z, E z, g z)) (X u)) := by
  refine triangular (x := (0,0)) (y := (1,u)) hc (L := .id ℂ _) hp bijective_id ?_
  let a := -1 - u 1
  let L := a • ContinuousLinearMap.id ℂ ℂ
  refine triangular (L := L) ?_ slice_E ?_ ?_
  · exact (hc.comp (f := ((0,0),·)) (1,u)
      ((differentiableAt_const _).prodMk differentiableAt_id)).snd
  · change Bijective (a * ·)
    exact ⟨fun _ _ => mul_left_cancel₀ hu.left_ne,
      fun y => ⟨_, mul_inv_cancel_left₀ hu.left_ne y⟩⟩
  · change Bijective (fderiv ℂ (fun w => g (X w)) u)
    rw [(show (fun w => g (X w)) =ᶠ[𝓝 u] id from hg).fderiv_eq, fderiv_id]
    exact bijective_id

def gap (z : Phase) := max (max ‖z.q‖ ‖z.m‖) ‖z.E‖

theorem gapX (u : Mass) : (X u).gap = 0 := by simp [gap,qX,EX,mX]

private theorem gap_bound (hu : Fair u) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (X u), dist z (X z.n) ≤ C * z.gap := by
  let F : Phase → Phase := fun z => (z.1, E z, n z)
  have c : ContDiffAt ℂ 1 F (X u) :=
    (((Holo.smooth op (f := F) (fun z h =>
      (differentiableAt_fst.prodMk
        ((D.diffE h).prodMk (diff_n z))).differentiableWithinAt)).contDiffAt
          (op.mem_nhds (DX _))).of_le (by simp))
  obtain ⟨G,hc,left,-⟩ := inverse c (by simp)
    (chart_bij hu Prod.fst n c.differentiableAt_one hasFDerivAt_fst (.of_forall (fun _ => rfl)))
  obtain ⟨C,V,hV,hC⟩ := hc.exists_lipschitzOnWith
  have hX : Tendsto (X ∘ n) (𝓝 (X u)) (𝓝 (X u)) :=
    (diffX u).continuousAt.tendsto.comp (diff_n _).continuousAt
  refine ⟨C, ?_⟩
  filter_upwards [left,hX.eventually left,c.continuousAt hV,
    hX.eventually (show ∀ᶠ z in 𝓝 (X u), F z ∈ V from c.continuousAt hV)]
    with z ez eX hz hX
  have h := hC.dist_le_mul _ hz _ hX
  rw [ez,eX] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  change dist ((z.q,z.m), z.E,z.n) ((0,0),(X z.n).E,z.n) ≤ _
  rw [EX,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
  simp [gap]

private theorem exp_lt : ‖Disk.exp ((-2:ℂ) • (1:Disk))‖ < 1 := by
  refine lt_of_le_of_lt (atom_bound _ (C := Real.exp (-2)) (fun e _ => ?_))
    (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [atom_exp,map_smul,atom_one,smul_eq_mul,mul_one,Complex.norm_exp]
  simp

private theorem step (hu : Fair u) :
    ∃ r ∈ Ico (0:ℝ) 1, ∀ᶠ z in 𝓝 (X u), (dyn.flow z 1).gap ≤ r * z.gap := by
  let a z := Complex.exp (scale z 1)
  let b z := (dyn.accum τ z 1).exp
  have lt : max ‖a (X u)‖ ‖b (X u)‖ < 1 := by
    dsimp only [a,b,scale,Dyn.accum]
    simp_rw [fun t => (fixed u t).2]
    rw [intervalIntegral.integral_const,intervalIntegral.integral_const,sub_zero,
      one_smul,one_smul,αX,τX]
    rw [Complex.norm_exp,Complex.sub_re,Complex.one_re]
    exact max_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr hu.2)) exp_lt
  have h := (fixed u 1).1
  have inv : ∀ z, D z → ∀ t, dyn.Has z t → D (dyn.flow z t) :=
    fun _ _ _ => D_of_has
  have ca : ContinuousAt a (X u) :=
    (hol.diff_accum op (DX _) inv (fun _ => D.diffα) h).cexp.continuousAt
  have cb : ContinuousAt b (X u) :=
    ((Disk.diff_exp _).comp _ (hol.diff_accum op (DX _) inv (fun _ => D.diffτ) h)).continuousAt
  obtain ⟨r,lo,hi⟩ := exists_between lt
  have r0 : 0 ≤ r := (norm_nonneg _).trans ((le_max_left ..).trans lo.le)
  refine ⟨r, ⟨r0,hi⟩, ?_⟩
  filter_upwards [h.nearby, (ca.norm.max cb.norm).eventually (ge_mem_nhds lo)]
    with z hz zm
  obtain ⟨za,zb⟩ := max_le_iff.mp zm
  rw [gap,gap,q_factor hz,m_factor hz,E_factor hz,norm_mul,norm_mul]
  exact max_le (max_le
    (mul_le_mul za ((le_max_left ..).trans (le_max_left ..)) (norm_nonneg _) r0)
    ((norm_weight_le ..).trans
      (mul_le_mul zb ((le_max_right ..).trans (le_max_left ..)) (norm_nonneg _) r0)))
    (mul_le_mul za (le_max_right ..) (norm_nonneg _) r0)

def sink : Sink dyn where
  rest := X '' {u | Fair u}
  z := gap
  proj := X ∘ n
  nonneg z := by unfold gap; positivity
  eqm _ h := by
    rcases h with ⟨u,_,rfl⟩
    exact ⟨DX _,vX _,gapX _,rfl⟩
  reg := by
    rintro _ ⟨u,hu,rfl⟩
    filter_upwards [op.mem_nhds (DX u),
      (diff_n _).continuousAt (fairOpen.mem_nhds (show Fair (n (X u)) from hu))]
      with z hz fair
    exact ⟨((diff_q z).continuousAt.norm.max (diff_m z).continuousAt.norm).max
      (D.diffE hz).continuousAt.norm, _, fair,rfl⟩
  cont _ _ := (diffX _).continuousAt.comp (diff_n _).continuousAt
  bound := by rintro _ ⟨u,hu,rfl⟩; exact gap_bound hu
  contracts := by rintro _ ⟨u,hu,rfl⟩; exact step hu

theorem restX (hu : Fair u) : X u ∈ sink.rest := ⟨u,hu,rfl⟩

/-! ## Basin data -/

abbrev Stable := sink.Stable

/-- Endpoint measure. -/
def ν (z : Phase) := n (dyn.last z)

/-- Reciprocal rate. -/
def p (z : Phase) := (1 - z.ν 1)⁻¹

def M (z : Phase) := dyn.total σ z

/-- Tail integrand: remove the `2p` power of `q`. -/
def tail (z : Phase) := z.τ - (2 * z.p * z.α) • 1

def L (z : Phase) := dyn.total tail z

/-- Integrals of `dy/dt`, `d(log R)/dt` to the endpoint. -/
def dy (z : Phase) := -z.δ * z.q
def dr (z : Phase) := -z.δ * (z.b - 1)/2
def Y (z : Phase) := dyn.total dy z
def R (z : Phase) := dyn.total dr z

theorem stableX (hu : Fair u) : Stable (X u) := (Sink.rest_stable (restX hu)).1

theorem νX (hu : Fair u) : (X u).ν = u := by
  rw [ν,(Sink.rest_stable (restX hu)).2,nX]

theorem tailX (hu : Fair u) : (X u).tail = 0 := by
  rw [tail,p,νX hu,αX,τX,show u 1 - 1 = -(1-u 1) by ring,
    mul_neg,mul_assoc,inv_mul_cancel₀ hu.right_ne,mul_one, sub_self]

variable {z : Phase} {t : ℝ}

namespace Stable

variable (h : z.Stable)
include h

theorem ok : z.D := (h.1 0 le_rfl).start

theorem fair : Fair z.ν := by
  obtain ⟨u,hu,e⟩ := h.last.1
  rwa [ν,← e,nX]

theorem last_eq : dyn.last z = X z.ν := by
  obtain ⟨u,_,e⟩ := h.last.1
  rw [ν,← e,nX]

theorem tends : Tendsto (dyn.flow z) atTop (𝓝 (X z.ν)) := h.last_eq ▸ h.last.2

theorem ν_flow (ht : dyn.Has z t) : (dyn.flow z t).ν = z.ν :=
  congrArg n (h.shift ht).2

theorem p_flow (ht : dyn.Has z t) : (dyn.flow z t).p = z.p := by rw [p,h.ν_flow ht,p]

theorem stable (ht : dyn.Has z t) : (dyn.flow z t).Stable := (h.shift ht).1

theorem diffν : DifferentiableAt ℂ ν z :=
  (diff_n _).comp z (h.diff_last hol)

theorem diffp : DifferentiableAt ℂ p z :=
  ((differentiableAt_const _).sub (h.diffν.clm_apply (differentiableAt_const _))).inv
    h.fair.right_ne

end Stable

theorem intσ : sink.Integrand σ :=
  ⟨hol, fun _ h => (Stable.ok h).diffσ, by rintro _ ⟨u,_,rfl⟩; exact σX u⟩

theorem inttail : sink.Integrand tail where
  hol := hol
  diff _ h :=
    let g := Stable.ok h
    g.diffτ.sub ((((differentiableAt_const _).mul (Stable.diffp h)).mul
      g.diffα).smul (differentiableAt_const _))
  vanish := by rintro _ ⟨u,hu,rfl⟩; exact tailX hu

theorem intdy : sink.Integrand dy where
  hol := hol
  diff z h := (Stable.ok h).diffδ.neg.mul (diff_q z)
  vanish := by rintro _ ⟨u,_,rfl⟩; rw [dy,qX,mul_zero]

theorem intdr : sink.Integrand dr where
  hol := hol
  diff z h :=
    ((Stable.ok h).diffδ.neg.mul ((diff_b z).sub (differentiableAt_const _))).mul
      (differentiableAt_const _)
  vanish := by rintro _ ⟨u,_,rfl⟩; rw [dr,bX,sub_self,mul_zero,zero_div]

theorem MX (hu : Fair u) : (X u).M = 0 := intσ.rest_total (restX hu)

theorem Stable.diffM (h : z.Stable) : DifferentiableAt ℂ M z :=
  intσ.diff_total h

theorem Stable.derivM (h : z.Stable) (ht : dyn.Has z t) :
    HasDerivAt (M ∘ dyn.flow z) (-σ (dyn.flow z t)) t := intσ.deriv h ht

theorem LX (hu : Fair u) : (X u).L = 0 := inttail.rest_total (restX hu)

theorem Stable.diffL (h : z.Stable) : DifferentiableAt ℂ L z :=
  inttail.diff_total h

theorem Stable.derivL (h : z.Stable) (ht : dyn.Has z t) :
    HasDerivAt (L ∘ dyn.flow z) (-tail (dyn.flow z t)) t := inttail.deriv h ht

theorem YX (hu : Fair u) : (X u).Y = 0 := intdy.rest_total (restX hu)

theorem Stable.diffY (h : z.Stable) : DifferentiableAt ℂ Y z :=
  intdy.diff_total h

theorem Stable.derivY (h : z.Stable) (ht : dyn.Has z t) :
    HasDerivAt (Y ∘ dyn.flow z) (-dy (dyn.flow z t)) t := intdy.deriv h ht

theorem RX (hu : Fair u) : (X u).R = 0 := intdr.rest_total (restX hu)

theorem Stable.diffR (h : z.Stable) : DifferentiableAt ℂ R z :=
  intdr.diff_total h

theorem Stable.derivR (h : z.Stable) (ht : dyn.Has z t) :
    HasDerivAt (R ∘ dyn.flow z) (-dr (dyn.flow z t)) t := intdr.deriv h ht

theorem Stable.ν_eq (h : z.Stable) : z.ν = weight z.M.exp z.n := by
  have t : Tendsto (fun k : ℕ => n (dyn.flow z k)) atTop (𝓝 z.ν) :=
    (diff_n _).continuousAt.tendsto.comp (h.last.2.comp tendsto_natCast_atTop_atTop)
  refine tendsto_nhds_unique t ?_
  have a := ((Disk.diff_exp _).continuousAt.tendsto.comp (intσ.tends h))
  refine ((weight.flip z.n).continuous.continuousAt.tendsto.comp a).congr
    fun k => ?_
  have e := factorMass (a := σ ∘ dyn.flow z)
    (fun _ => Dyn.accum_deriv (fun _ h => (D_of_has h).diffσ.continuousAt))
    (fun _ => deriv_n) (h.1 k (Nat.cast_nonneg _))
  simp only [Dyn.accum_zero,sub_zero,Function.comp_apply,Dyn.flow_zero] at e
  exact e.symm

theorem weight_inverse (f : Disk) (n : Mass) :
    weight (-f).exp (weight f.exp n) = n := by
  rw [weight_weight,← Disk.exp_add,add_neg_cancel,Disk.exp_zero,weight_one]

theorem Stable.n_eq (h : z.Stable) : z.n = weight (-z.M).exp z.ν :=
  by rw [h.ν_eq,weight_inverse]

/-- Renormalized tail measure, evolving as the 2p-th power of q. -/
def tailMass (z : Phase) := weight z.L.exp z.m

theorem m_eq (z : Phase) : z.m = weight (-z.L).exp z.tailMass := by rw [tailMass,weight_inverse]

theorem Stable.difftailMass (h : z.Stable) : DifferentiableAt ℂ tailMass z :=
  (weight.differentiableAt.comp z ((Disk.diff_exp _).comp z h.diffL)).clm_apply (diff_m z)

private theorem deriv_weight_scalar (f : Disk) (n : Mass) (g : Disk) (b : ℂ) :
    weight (f * -(g - b • 1)) n + weight f (weight g n) = b • weight f n := by
  rw [weight_weight,neg_sub,mul_sub,mul_smul_comm,mul_one,mul_comm f g,
    map_sub,map_smul,sub_apply,sub_add_cancel]
  rfl

theorem Stable.derivtailMass (h : z.Stable) (ht : dyn.Has z t) :
    HasDerivAt (tailMass ∘ dyn.flow z)
      ((2*z.p*(dyn.flow z t).α) • (dyn.flow z t).tailMass) t := by
  convert! dapply (dclm weight (Disk.deriv_exp (h.derivL ht))) (deriv_m ht) using 1
  rw [← h.p_flow ht]
  exact (deriv_weight_scalar ..).symm

theorem Stable.tail_factor (h : z.Stable) (ht : dyn.Has z t) :
    (dyn.flow z t).tailMass = Complex.exp (2*z.p*z.scale t) • z.tailMass := by
  refine ContinuousLinearMap.ext fun e => ?_
  let f u := (dyn.flow z u).tailMass e
  have e := factor (fun u hu => (scale_deriv hu).const_mul (2*z.p))
    (f := f) (fun u hu =>
      dclm (ContinuousLinearMap.apply ℂ ℂ e) (h.derivtailMass hu)) ht
  simp only [scale_zero,mul_zero,sub_zero,f,Dyn.flow_zero] at e
  exact e

theorem diff_tailMass_X (hu : Fair u) :
    HasFDerivAt tailMass
      ((ContinuousLinearMap.snd ℂ ℂ Mass).comp (fst ℂ _ (ℂ × Mass))) (X u) := by
  have df : DifferentiableAt ℂ (fun z => weight z.L.exp) (X u) :=
    weight.differentiableAt.comp _ ((Disk.diff_exp _).comp _ (stableX hu).diffL)
  have dm : HasFDerivAt m
      ((ContinuousLinearMap.snd ℂ ℂ Mass).comp (fst ℂ _ (ℂ × Mass))) (X u) :=
    hasFDerivAt_fst.snd
  have h := df.hasFDerivAt.clm_apply dm
  have w : weight 1 = .id ℂ Mass := ContinuousLinearMap.ext weight_one
  rw [mX,map_zero,add_zero,LX hu, Disk.exp_zero,w,ContinuousLinearMap.id_comp] at h
  exact h

def chart (z : Phase) : Phase := ((z.q,z.tailMass),z.E,z.ν)

theorem Stable.diff_chart (h : z.Stable) : DifferentiableAt ℂ chart z :=
  ((diff_q z).prodMk h.difftailMass).prodMk (h.ok.diffE.prodMk h.diffν)

theorem chartX (hu : Fair u) : chart (X u) = (0,0,u) := by
  rw [chart,qX,tailMass,mX,map_zero,EX,νX hu]; rfl

theorem chart_bij_X (hu : Fair u) : Bijective (fderiv ℂ chart (X u)) := by
  refine chart_bij hu _ _ (stableX hu).diff_chart ?_
    (eventually_of_mem (fairOpen.mem_nhds hu) fun _ => νX)
  exact hasFDerivAt_fst.fst.prodMk (diff_tailMass_X hu)

theorem inverse_chart (hu : Fair u) :
    ∃ F : Phase → Phase, (∀ᶠ z in 𝓝 (X u), F z.chart = z) ∧
      ∀ᶠ a in 𝓝 ((0,0,u) : Phase), DifferentiableAt ℂ F a ∧ (F a).Stable ∧ (F a).chart = a := by
  have s := stableX hu
  have c : ContDiffAt ℂ 1 chart (X u) :=
    ((Holo.smooth sink.isOpen (f := chart) (fun _ h =>
      (Stable.diff_chart h).differentiableWithinAt)).contDiffAt s.near).of_le (by simp)
  obtain ⟨F,hc,l,r⟩ := inverse c (by simp) (chart_bij_X hu)
  refine ⟨F,l,?_⟩
  have h : Stable (F (X u).chart) := l.self_of_nhds.symm ▸ s
  rw [← chartX hu]
  filter_upwards [hc.eventually (by simp),hc.continuousAt.eventually h.near,r]
    with _ h d r using ⟨h.differentiableAt_one,d,r⟩

/-! ## Symmetries -/

def bar : Phase →L[ℝ] Phase :=
  let t := Complex.conjCLE.toContinuousLinearMap.prodMap starMass
  t.prodMap t

theorem q_bar (z : Phase) : (bar z).q = conj z.q := rfl
theorem b_bar (z : Phase) : (bar z).b = conj z.b := rfl
theorem n_bar (z : Phase) : (bar z).n = starMass z.n := rfl
theorem m_bar (z : Phase) : (bar z).m = starMass z.m := rfl

theorem bar_bar (z : Phase) : bar (bar z) = z := by
  apply ext
  · simp only [q_bar, starRingEnd_self_apply]
  · simp only [b_bar, starRingEnd_self_apply]
  · rw [n_bar,n_bar,starMass_starMass]
  · rw [m_bar,m_bar,starMass_starMass]

theorem D.bar_D (h : z.D) : (bar z).D := h

theorem N_bar (z : Phase) : (bar z).N = conj z.N := by
  rw [N,n_bar,m_bar,starMass_apply,starMass_apply,mirror_one,N,map_sub]

theorem H_bar (z : Phase) : (bar z).H = starMass z.H := by rw [H,n_bar,m_bar,H,map_add]

theorem k_bar (z : Phase) : (bar z).k = conj z.k := by rw [k,N_bar,b_bar,k,map_sub]

namespace D

variable (h : z.D)
include h

theorem δ_bar : (bar z).δ = conj z.δ := by
  rw [δ,q_bar,← Kernel.mirror_d h,atom_mirror center_mem,conj_center,δ]

theorem α_bar : (bar z).α = conj z.α := by rw [α,h.δ_bar,k_bar,α,map_mul]

theorem σ_bar : (bar z).σ = mirror z.σ := by
  rw [σ,b_bar,q_bar,h.δ_bar,σ,mirror_smul,map_sub,mirror_smul,mirror_one,Kernel.mirror_di h]

theorem τ_bar : (bar z).τ = mirror z.τ := by
  rw [τ,b_bar,q_bar,h.δ_bar,τ,mirror_smul,map_add,mirror_smul,mirror_one,Kernel.mirror_di h,map_neg]

theorem Hd_bar : (bar z).Hd = conj z.Hd := by
  rw [Hd,H_bar,q_bar,starMass_apply,← Kernel.mirror_d h,mirror_mirror,Hd]

theorem Hi_bar : (bar z).Hi = conj z.Hi := by
  rw [Hi,H_bar,q_bar,starMass_apply,← Kernel.mirror_di h,mirror_mirror,Hi]

theorem E_bar : (bar z).E = conj z.E := by
  simp only [map_sub,map_add,map_div₀,map_mul,map_pow,map_one,map_ofNat,E,q_bar,b_bar,N_bar,h.Hd_bar]

theorem db_bar : (bar z).db = conj z.db := by
  simp only [map_sub,map_add,map_div₀,map_mul,map_pow,map_one,map_ofNat,db,b_bar,h.δ_bar,N_bar,h.Hd_bar,h.Hi_bar]

theorem v_bar : (bar z).v = bar z.v := by
  rw [v,h.α_bar,h.db_bar,h.σ_bar,h.τ_bar,q_bar,m_bar,n_bar,← map_mul,
    ← starMass_weight,← starMass_weight]
  rfl

end D

theorem bar_flow (ht : dyn.Has z t) :
    dyn.Has (bar z) t ∧ dyn.flow (bar z) t = bar (dyn.flow z t) :=
  Dyn.shot (γ := fun u => bar (dyn.flow z u)) isPreconnected_uIcc left_mem_uIcc
    (by rw [Dyn.flow_zero]) (fun _ hu => by
      have d := D_of_has (ht.seg hu)
      refine ⟨d.bar_D, ?_⟩
      rw [show dyn.v _ = _ from d.v_bar]
      exact (bar.hasFDerivAt.comp_hasDerivAt _ (deriv_go (ht.seg hu))).hasDerivWithinAt)
    right_mem_uIcc

theorem Fair.star (hu : Fair u) : Fair (starMass u) := by
  rw [Fair,starMass_apply,mirror_one]
  exact hu

theorem barX (u : Mass) : bar (X u) = X (starMass u) := by
  apply ext <;> simp [q_bar,b_bar,n_bar,m_bar,qX,bX,nX,mX]

private theorem Stable.bar_tends (h : z.Stable) :
    Tendsto (dyn.flow (bar z)) atTop (𝓝 (X (starMass z.ν))) := by
  rw [← barX]
  refine (bar.continuous.continuousAt.tendsto.comp h.tends).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with u hu using (bar_flow (h.1 u hu)).2.symm

theorem Stable.bar_stable (h : z.Stable) : (bar z).Stable :=
  ⟨fun t ht => (bar_flow (h.1 t ht)).1, _, restX h.fair.star,h.bar_tends⟩

theorem Stable.ν_bar (h : z.Stable) : (bar z).ν = starMass z.ν :=
  congrArg n (tendsto_nhds_unique h.bar_stable.tends h.bar_tends)

theorem Stable.p_bar (h : z.Stable) : (bar z).p = conj z.p := by
  rw [p,h.ν_bar,starMass_apply,mirror_one,p,map_inv₀,map_sub,map_one (starRingEnd ℂ)]

private theorem bar_accum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : F →L[ℝ] F) {f : Phase → F} (ht : dyn.Has z t)
    (h : ∀ u, dyn.Has z u →
      let x := dyn.flow z u
      f (bar x) = T (f x) ∧ ContinuousAt f x) :
    dyn.accum f (bar z) t = T (dyn.accum f z t) := by
  have c : ContinuousOn (fun u => f (dyn.flow z u)) (uIcc 0 t) :=
    fun u hu => ((h u (ht.seg hu)).2.comp (ht.seg hu).deriv.continuousAt).continuousWithinAt
  rw [Dyn.accum,Dyn.accum,← T.intervalIntegral_comp_comm c.intervalIntegrable]
  exact intervalIntegral.integral_congr fun u hu => by
    rw [(bar_flow (ht.seg hu)).2, (h u (ht.seg hu)).1]

theorem scale_bar (ht : dyn.Has z t) : (bar z).scale t = conj (z.scale t) :=
  bar_accum Complex.conjCLE.toContinuousLinearMap ht fun _ hu =>
    let d := D_of_has hu
    ⟨d.α_bar,d.diffα.continuousAt⟩

private theorem bar_total {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [CompleteSpace F]
    (T : F →L[ℝ] F) {f : Phase → F} (hf : sink.Integrand f)
    (h : z.Stable) (sym : ∀ y : Phase, y.Stable → f (bar y) = T (f y)) :
    dyn.total f (bar z) = T (dyn.total f z) :=
  tendsto_nhds_unique (hf.tends h.bar_stable)
    ((T.continuous.continuousAt.tendsto.comp (hf.tends h)).congr fun k =>
      (bar_accum T (h.1 _ (Nat.cast_nonneg k)) (fun _ hu =>
        ⟨sym _ (h.stable hu),(hf.diff _ (h.stable hu)).continuousAt⟩)).symm)

theorem Stable.M_bar (h : z.Stable) : (bar z).M = mirror z.M :=
  bar_total _ intσ h fun _ k => k.ok.σ_bar

theorem Stable.L_bar (h : z.Stable) : (bar z).L = mirror z.L :=
  bar_total _ inttail h fun _ k => by
    rw [tail,k.ok.τ_bar,k.p_bar,k.ok.α_bar,tail,map_sub,mirror_smul,map_mul,map_mul,
      map_ofNat,mirror_one]

theorem Stable.Y_bar (h : z.Stable) : (bar z).Y = conj z.Y :=
  bar_total Complex.conjCLE.toContinuousLinearMap intdy h fun y k => by
    change _ = conj y.dy
    rw [dy,k.ok.δ_bar,q_bar,dy,map_mul,map_neg]

theorem Stable.R_bar (h : z.Stable) : (bar z).R = conj z.R :=
  bar_total Complex.conjCLE.toContinuousLinearMap intdr h fun y k => by
    change _ = conj y.dr
    simp [dr,k.ok.δ_bar,b_bar,map_ofNat]

/-- Bridge reversal. -/
def rev (z : Phase) : Phase := ((z.q,z.n),-z.b,z.m)

theorem diff_rev (z : Phase) : DifferentiableAt ℂ rev z :=
  ((diff_q z).prodMk (diff_n z)).prodMk ((diff_b z).neg.prodMk (diff_m z))

theorem q_rev (z : Phase) : z.rev.q = z.q := rfl
theorem b_rev (z : Phase) : z.rev.b = -z.b := rfl
theorem n_rev (z : Phase) : z.rev.n = z.m := rfl
theorem m_rev (z : Phase) : z.rev.m = z.n := rfl

theorem rev_rev (z : Phase) : z.rev.rev = z :=
  ext rfl (neg_neg _) rfl rfl

theorem N_rev (z : Phase) : z.rev.N = -z.N := by rw [N,n_rev,m_rev,N,neg_sub]

theorem H_rev (z : Phase) : z.rev.H = z.H := by rw [H,n_rev,m_rev,H,add_comm]

theorem k_rev (z : Phase) : z.rev.k = -z.k := by rw [k,N_rev,b_rev,k]; ring

theorem Hd_rev (z : Phase) : z.rev.Hd = z.Hd := by rw [Hd,H_rev,q_rev,Hd]

theorem Hi_rev (z : Phase) : z.rev.Hi = z.Hi := by rw [Hi,H_rev,q_rev,Hi]

theorem δ_rev (z : Phase) : z.rev.δ = z.δ := rfl

theorem E_rev (z : Phase) : z.rev.E = z.E := by rw [E,b_rev,N_rev,Hd_rev,q_rev,E]; ring

theorem α_rev (z : Phase) : z.rev.α = -z.α := by rw [α,k_rev,δ_rev,α,mul_neg]

theorem σ_rev (z : Phase) : z.rev.σ = -z.τ := by
  rw [σ,b_rev,q_rev,δ_rev,τ,neg_smul,neg_smul,neg_neg,sub_neg_eq_add]
theorem τ_rev (z : Phase) : z.rev.τ = -z.σ :=
  neg_eq_iff_eq_neg.mp ((σ_rev z.rev).symm.trans (by rw [rev_rev]))

theorem db_rev (z : Phase) : z.rev.db = z.db := by
  rw [db,b_rev,N_rev,δ_rev,Hd_rev,Hi_rev,db]; ring

theorem v_rev (z : Phase) : z.rev.v = -z.v.rev := by
  rw [v,α_rev,q_rev,τ_rev,m_rev,db_rev,σ_rev,n_rev,map_neg,map_neg,
    neg_apply,neg_apply,neg_mul]
  simp [rev,v,q,n,m,b]

theorem bar_rev (z : Phase) : bar z.rev = (bar z).rev := ext rfl (map_neg (starRingEnd ℂ) _) rfl rfl

theorem rev_flow (ht : dyn.Has z t) :
    dyn.Has z.rev (-t) ∧ dyn.flow z.rev (-t) = (dyn.flow z t).rev := by
  let γ u := (dyn.flow z (-u)).rev
  have d (u : ℝ) (hu : u ∈ uIcc 0 (-t)) :
      γ u ∈ dyn.D ∧ HasDerivAt γ (γ u).v u := by
    have k := ht.seg (t := -u) (by
      rcases mem_uIcc.mp hu with h|h
      · exact mem_uIcc.mpr (.inr ⟨le_neg.mpr h.2, neg_nonpos.mpr h.1⟩)
      · exact mem_uIcc.mpr (.inl ⟨neg_nonneg.mpr h.2, neg_le.mpr h.1⟩))
    refine ⟨D_of_has k,?_⟩
    have g := deriv_go k
    have p : HasDerivAt (fun s => (dyn.flow z s).rev) (dyn.flow z (-u)).v.rev (-u) :=
      ((d₁ (d₁ g)).prodMk (d₂ (d₂ g))).prodMk ((d₁ (d₂ g)).neg.prodMk (d₂ (d₁ g)))
    rw [show γ u = (dyn.flow z (-u)).rev from rfl, v_rev]
    have p := p.scomp (h := fun v => -v) u (hasDerivAt_id' u).neg
    rw [neg_smul,one_smul] at p
    exact p
  simpa only [γ,neg_neg] using Dyn.shot (A := dyn) (γ := γ) isPreconnected_uIcc
    left_mem_uIcc (show γ 0 = z.rev by simp [γ,Dyn.flow_zero])
    (fun u hu => ⟨(d u hu).1,(d u hu).2.hasDerivWithinAt⟩) right_mem_uIcc

end Phase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
