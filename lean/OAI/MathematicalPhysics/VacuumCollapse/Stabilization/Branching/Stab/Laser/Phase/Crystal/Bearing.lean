module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal.Latitude
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal

/-!
# Tracking the direction of propagation

Compare the ray for the parametrix to the one for the given profile.
First derivative accuracy suffices.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Glazier
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Engine

variable {s : Scale} {x y : Hy Vt}

/-! ## Comparing first-order data -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Difference bounds. -/
structure Pair (r : Hy ℝ) (x : Hy Vt) (f : Hy (Vt → E)) (y : Hy Vt) (g : Hy (Vt → E)) : Prop where
  df : Ev (DifferentiableAt ℝ f x)
  dg : Ev (DifferentiableAt ℝ g y)
  val : ‖f x - g y‖ ≲ r
  deriv : ‖fderiv ℝ f x - fderiv ℝ g y‖ ≲ r

namespace Pair

variable {r b : Hy ℝ} {f g : Hy (Vt → E)} (p : Pair r x f y g)
include p

lemma mono (l : r ≲ b) : Pair b x f y g :=
  ⟨p.df,p.dg,p.val.trans l,p.deriv.trans l⟩

lemma trans {z : Hy Vt} {w : Hy (Vt → E)} (q : Pair r y g z w) : Pair r x f z w :=
  ⟨p.df,q.dg,
    by apply transfer_norm _ (.of_forall (sub_add_sub_cancel _ (g y) _).symm); vgrow [p.val,q.val],
    by
      apply transfer_norm _ (.of_forall (sub_add_sub_cancel _ (fderiv ℝ g y) _).symm)
      vgrow [p.deriv,q.deriv]⟩

lemma congr {F G : Hy (Vt → E)} (a : Ev (F =ᶠ[𝓝 x] f)) (b : Ev (G =ᶠ[𝓝 y] g)) :
    Pair r x F y G :=
  ⟨filter_all _ => (¡p.df).congr_of_eventuallyEq (¡a),
    filter_all _ => (¡p.dg).congr_of_eventuallyEq (¡b),
    transfer_norm p.val (filter_all _ => by rw [(¡a).self_of_nhds,(¡b).self_of_nhds]),
    transfer_norm p.deriv (filter_all _ => by rw [(¡a).fderiv_eq,(¡b).fderiv_eq])⟩

lemma scale (c : Hy ℝ) :
    Pair (r*c) x (fun v => c • f v) y (fun v => c • g v) := by
  refine ⟨p.df.mono fun d => d.const_smul c,p.dg.mono fun d => d.const_smul c,?_,?_⟩
  · apply transfer_norm _ (.of_forall (smul_sub c (f x) (g y)).symm)
    vgrow [p.val]
  · have b : ‖c • (fderiv ℝ f x - fderiv ℝ g y)‖ ≲ r*c := by vgrow [p.deriv]
    exact transfer_norm b (filter_all _ => by
      rw [fderiv_fun_const_smul (¡p.df),fderiv_fun_const_smul (¡p.dg),smul_sub])

lemma prod {u v : Hy (Vt → F)} (q : Pair r x u y v) :
    Pair r x (fun z => (f z,u z)) y (fun z => (g z,v z)) := by
  refine ⟨filter_all _ => (¡p.df).prodMk (¡q.df),
    filter_all _ => (¡p.dg).prodMk (¡q.dg),?_,?_⟩
  · change ‖(f x - g y,u x - v y)‖ ≲ r
    vgrow [p.val,q.val]
  · apply Compass.op_cost
    intro w
    have b : ‖((fderiv ℝ f x - fderiv ℝ g y) w,(fderiv ℝ u x - fderiv ℝ v y) w)‖ ≲
        r * ‖w‖ := by vgrow [p.deriv,q.deriv]
    exact transfer_norm b (filter_all _ => by
      rw [((¡p.df).hasFDerivAt.prodMk (¡q.df).hasFDerivAt).fderiv,
        ((¡p.dg).hasFDerivAt.prodMk (¡q.dg).hasFDerivAt).fderiv]
      rfl)

omit p in
lemma from_error (f1 : Ev (DifferentiableAt ℝ f x)) (j : JetAt .base 1 r (g-f) x) :
    Pair r x f x g := by
  have g1 : Ev (DifferentiableAt ℝ g x) := filter_all _ => by
    simpa only [sub_add_cancel] using ((¡j.cd).differentiableAt (by decide)).add (¡f1)
  refine ⟨f1,g1,transfer_bound (Budget.bound_base.mp j.val) (.of_forall (norm_sub_rev ..)),
    transfer_bound (Budget.bound_base.mp (j.fderiv (k := 0)).val) ?_⟩
  exact filter_all _ => by rw [fderiv_sub (¡g1) (¡f1),norm_sub_rev]

lemma post (t : r ≺ 1) (h : 1 ≲ b) (j : JetAt .base 1 b f x)
    {k : E → F} {z : E} (d : ContDiffAt ℝ 2 k z) (n : Near (𝓝 z) (f x)) :
    Pair (r*b) x (k ∘ f) y (k ∘ g) := by
  have u := p.val.trans_strict t
  have m := near_replace n u
  have a := (JetAt.of_near (b := .base) (k := 2) d n).cd.mono
    fun c => c.differentiableAt (by decide)
  have l := (JetAt.of_near (b := .base) (k := 2) d m).cd.mono
    fun c => c.differentiableAt (by decide)
  refine ⟨filter_all _ => (¡a).comp x (¡p.df),filter_all _ => (¡l).comp y (¡p.dg),
    (near_lip (d.of_le (by decide)) n u).trans (by ugrow [p.val,h]), ?_⟩
  have d1 : ContDiffAt ℝ 1 (fderiv ℝ k) z := d.fderiv_right (by decide)
  have diff := (near_lip d1 n u).trans p.val
  have cost := (JetAt.of_near (b := .base) (k := 1) d1 m).val
  apply Compass.op_cost
  intro v
  have e : ‖(fderiv ℝ k (f x) - fderiv ℝ k (g y)) (fderiv ℝ f x v) +
      fderiv ℝ k (g y) ((fderiv ℝ f x - fderiv ℝ g y) v)‖ ≲ r*b * ‖v‖ := by
    vgrow [diff,cost,(j.fderiv (k := 0)).val,p.deriv,h]
  exact transfer_norm e (filter_all _ => by
    rw [fderiv_comp x (¡a) (¡p.df),fderiv_comp y (¡l) (¡p.dg),
      sub_apply,sub_apply,sub_apply,map_sub,sub_add_sub_cancel]; rfl)

end Pair
end

/-! ## Bearing as a smooth function -/

local notation "A" => Reduced.psym

def pilot (z : Ten ℝ × Vt) := fly (tune (A z.1) z.2) z.2

def bearing (u : Vt → Ten ℝ) (p : Vt → Vt) (x : Vt) := pilot (u x,p x)

section
open SmoothBranching.Extensions

variable {g : Ten ℝ} {v : Vt}

lemma pilot_scale (g : Ten ℝ) (v : Vt) {r : ℝ} (h : r ≠ 0) :
    pilot (g,r • v) = pilot (g,v) := by
  dsimp only [pilot]
  rw [tune_scale _ _ h,fly_scale _ _ h]

variable (good : Reduced.Good g) (null : v ⬝ᵥ (A g *ᵥ v) = 0)

include good null

lemma tuned : tune (A g) v = A g := by
  rw [tune,avg_fixed _ good.goodA.1.isSymm,stain,null,zero_mul,zero_smul,sub_zero]

lemma pulse (n : v ≠ 0) : clock (A g) v ≠ 0 := by
  rw [clock_eq]
  exact good.goodA.1.bil_ne (dt_neg good.goodA) null.le n

lemma pilot_cd (n : v ≠ 0) : ContDiffAt ℝ 2 pilot (g,v) := by
  have d := Reduced.psym_cd (n := 2) (x := (g,v)) contDiffAt_fst good
  have b : ContDiffAt ℝ 2 (fun z => tune (A z.1) z.2) (g,v) := by
    have : v ⬝ᵥ v ≠ 0 := dotProduct_self_eq_zero.not.mpr n
    unfold tune avg stain
    exact ((contDiffAt_const (c := (2:ℝ)⁻¹)).smul (d.add (flip.contDiff.contDiffAt.comp _ d))).sub
      (((contDiffAt_snd.dotProduct (d.matrix_mulVec contDiffAt_snd)).mul
        ((contDiffAt_snd.dotProduct contDiffAt_snd).inv this)).smul contDiffAt_const)
  have c : clock (tune (A g) v) v ≠ 0 := by rw [tuned good null]; exact pulse good null n
  have m := b.matrix_mulVec contDiffAt_snd
  exact ((contDiffAt_pi.mp m 0).inv c).smul m

end

/-- Reference optics of a lane. -/
structure Guide (s : Scale) (u : Hy (Vt → Ten ℝ)) (p : Hy (Vt → Vt)) (x : Hy Vt) : Prop where
  base : JetAt .base 1 1 u x
  warm : Warm (u x)
  null : Ev (p x ⬝ᵥ (A (u x) *ᵥ p x) = 0)
  lower : 1 ≲ H s * clock (A (u x)) (p x)
  phase : JetAt .base 1 (H s) p x

namespace Guide

variable {u w : Hy (Vt → Ten ℝ)} {p q : Hy (Vt → Vt)} (h : Guide s u p x)
include h

lemma low : 1 ≲ H s * ‖p x‖ := by
  obtain ⟨g,d,n⟩ := h.warm
  have a := JetAt.of_near (b := .base) (k := 1) (Reduced.psym_cd contDiffAt_id d) n
  have l : ‖A (u x)‖ ≲ 1 := Budget.bound_base.mp a.val
  have r := h.lower
  unfold clock at r
  mgrow [r,l]

lemma tracking (diff : Pair (small s) x u y w) (shift : Pair (small s) x p y q) :
    (1 ≲ H s * ‖sp (q y)‖) ∧
    Pair (small s * H s ^ 3) x (bearing u p) y (bearing w q) ∧
    JetAt .base 1 (H s ^ 2) (bearing u p) x := by
  obtain ⟨g,d,n⟩ := h.warm
  let c : Hy ℝ := ‖p x‖⁻¹
  have nz : Ev (c ≠ 0) := by unfold c; ugrow [h.low]
  have cost : c ≲ H s := by unfold c; ugrow [h.low]
  have unit : ‖c • p x‖ ≐ 1 := by unfold c; vgrow [h.low]
  obtain ⟨v,o⟩ := has_limit unit.1
  have ne := norm_ne_zero_iff.mp ((near_check o.norm).mpr unit.2)
  have lim : Near (𝓝 (A g)) (A (u x)) :=
    n.map (Reduced.psym_cd (n := 1) contDiffAt_id d).continuousAt
  have null : v ⬝ᵥ (A g *ᵥ v) = 0 := (ndot o (nmv lim o)).eq_of_const
    (h.null.mono fun e => by rw [smul_dotProduct,Matrix.mulVec_smul,dotProduct_smul,e,
      smul_zero,smul_zero])
  have t := pilot_cd d null ne
  have a : Pair (small s * H s) x (fun z => c • p z) y (fun z => c • q z) :=
    (shift.scale c).mono (by ugrow [cost])
  have tiny : small s * H s ≺ 1 := by ugrow [budget s]
  have close := near_replace o (a.val.trans_strict tiny)
  have jet : JetAt .base 1 (H s ^ 2) (fun z => (u z,c • p z)) x :=
    (h.base.mono (by ugrow [budget s])).prodMk
      ((h.phase.const_smul (Budget.bound_base.mpr cost)).mono (by ugrow []))
  have high : 1 ≲ H s^2 := by ugrow [budget s]
  have eq : Ev (bearing u p =ᶠ[𝓝 x] pilot ∘ fun z => (u z,c • p z)) :=
    nz.mono fun e => .of_forall fun _ => (pilot_scale _ _ e).symm
  refine ⟨?_,?_,?_⟩
  · have b : 1 ≲ ‖sp (c • q y)‖ :=
      near_nonzero (close.map continuous_sp.continuousAt) (null_sp_ne null (pulse d null ne))
    simp only [sp_smul] at b
    vgrow [b,cost]
  · have pair := ((diff.mono (by ugrow [budget s])).prod a).post tiny high jet t (n.prodMk o)
    exact (pair.congr eq
      (nz.mono fun e => .of_forall fun _ => (pilot_scale _ _ e).symm)).mono (by ugrow [])
  · exact ((compose_cost high jet (.of_near (t.of_le (by decide)) (n.prodMk o))).congr eq).mono
      (by ugrow [])

end Guide

/-! ## Lease stability under pullback -/

lemma jac_eq (L : Vt → Vt) (x : Vt) :
    jacmat L x = (matCL 4 4).symm (fderiv ℝ L x) := by
  rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]

lemma no_slip {L X : Vt → Vt} {x w : Vt} (l : ContDiffAt ℝ 2 L x)
    (d : DifferentiableAt ℝ X x)
    (lock : ∀ᶠ z in 𝓝 x, fderiv ℝ L z (X z) = w) : slip (jacmat L) X x = 0 := by
  have a := (l.fderiv_right (show (1 : ℕ∞ω)+1 ≤ 2 from by decide)).differentiableAt (by decide)
  have e : (fun z => fderiv ℝ L z (X z)) =ᶠ[𝓝 x] fun _ => w := lock
  have h := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply a d,fderiv_fun_const,Pi.zero_apply] at h
  have j := ((matCL 4 4).symm.hasFDerivAt.comp x a.hasFDerivAt)
  apply (matCL 4 4).injective
  have f : jacmat L = (matCL 4 4).symm ∘ fderiv ℝ L := funext (jac_eq L)
  rw [slip,f,j.fderiv,← f,map_add,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,map_zero,
    add_comm, ← h]
  ext1 v
  rw [add_apply,add_apply,ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    l.isSymmSndFDerivAt (by simp) (X x) v]
  congr 1
  change (jacmat L x * jacmat X x) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec,jacmat_mulVec,jacmat_mulVec]

variable {T : Hy (Vt →L[ℝ] Vt)}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (Vt → E)} {r : Hy ℝ}

lemma pull_jet {n : ℕ} (b : ‖T‖ ≲ 1) (j : JetAt .base n r f (T x)) :
    JetAt .base n r (f ∘ T) x := by
  have h : JetAt .base n 1 (fun y => -x+y) x :=
    JetAt.comp_add_left _ (JetAt.id (by simp; exact .zero))
  refine j.comp_centered ?_ (.const _)
  exact ((h.clm_comp (Budget.bound_base.mpr b)).mono (by ugrow [])).congr
    (filter_all _ => .of_forall fun y => by beta_reduce; rw [← map_sub,sub_eq_add_neg,add_comm y])

lemma chain {T : Vt →L[ℝ] Vt} {x : Vt} {f : Vt → E} (d : DifferentiableAt ℝ f (T x)) (v : Vt) :
    fderiv ℝ (f ∘ T) x v = fderiv ℝ f (T x) (T v) := by
  rw [fderiv_comp x d T.differentiableAt,T.fderiv,ContinuousLinearMap.comp_apply]

lemma pull_pair (j : JetAt .base 1 r f (T x)) :
    Pair (r * ‖1 - T‖) (T x) f x (f ∘ T) := by
  have d := j.cd.mono fun c => c.differentiableAt (by decide)
  refine ⟨d,d.mono fun c => c.comp x T.differentiableAt,?_,?_⟩
  · simp only [Function.comp_apply,sub_self,norm_zero]
    ugrow []
  · apply Compass.op_cost
    intro v
    have b : ‖fderiv ℝ f (T x) ((1-T) v)‖ ≲ r * ‖1-T‖ * ‖v‖ := by
      vgrow [(j.fderiv (k := 0)).val]
    exact transfer_norm b (d.mono fun c => by rw [sub_apply,chain c,sub_apply,map_sub]; rfl)

end

lemma lease {J : Hy (Vt → M)} {B : Hy (Vt → ℝ)} {δ ε : ℝ}
    {X Y : Hy (Vt → Vt)}
    (p : Compass s δ B J (T x))
    (t : ‖T‖ ≲ 1) (e : ‖1 - T‖ ≲ dust s)
    (j : JetAt .base 1 (H s ^ 2) X (T x))
    (pair : Pair (small s * H s ^ 3) (T x) X x Y)
    (lock : Ev (slip J X (T x) = 0))
    (flight : Ev (fderiv ℝ B (T x) (X (T x)) = 1)) (w : ε < δ / 8) :
    Lease s (temper (H s) δ (B ∘ T) (J ∘ T)) Y ε x := by
  have c : Compass s δ (B ∘ T) (J ∘ T) x :=
    ⟨p.positive,pull_jet t p.age,p.span,pull_jet t p.jac,p.unit,p.vol⟩
  have r : ‖T (Y x) - X (T x)‖ ≲ small s * H s ^ 3 := by
    have eq : Ev (T (Y x) - X (T x) =
        -T (X (T x) - Y x) - (1-T) (X (T x))) :=
      .of_forall (by intro; rw [map_sub,sub_apply,one_apply_eq_self]; abel)
    vgrow [eq,j.val,pair.val,t,e,budget s]
  apply c.lease w
  · have eq : Ev (fderiv ℝ (B ∘ T) x (Y x) - 1 =
        fderiv ℝ B (T x) (T (Y x) - X (T x))) := filter_all _ => by
      rw [chain ((¡p.age.cd).differentiableAt (by decide)),map_sub,(¡flight)]
    vgrow [eq,(p.age.fderiv (k := 1)).val,r,budget s]
  · have eq : Ev (slip (J ∘ T) Y x = fderiv ℝ J (T x) (T (Y x) - X (T x)) -
        J (T x) * (matCL 4 4).symm.toContinuousLinearMap
          (fderiv ℝ X (T x) - fderiv ℝ Y x)) := by
      filter_upwards [p.diff,lock] with i a b
      unfold slip at b ⊢
      rw [chain a,ContinuousLinearEquiv.coe_coe,map_sub,map_sub,← jac_eq,← jac_eq,
        mul_sub,Function.comp_apply,eq_neg_of_add_eq_zero_left b]
      abel
    mgrow [eq,(p.jac.fderiv (k := 1)).val,p.jac.val,pair.deriv,r,budget s]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal
