module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelBasic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton

/-!
# Hamiltonian calculations in peeling coordinates

Recall that a point includes parameters and `p`, and the Hamiltonian field
uses only the remaining (`Ext`) directions. We give formulas in terms of the
**total** derivative at the point.

* `Ω_field`, `field_eq`: characterize by pairing.
* Components: `field_L`, `field_h`, `field_z`. Singular part: `field_pole`.
* Angular integrals: `Jfield`, `Jdir`, `map_Jdir`.
* `fiberD` (extended differential), `susp` (suspended field),
  `Push` (intertwining suspended fields), `push_of_pull`.
* Symmetries.

Here `df` is an abbreviation for the real derivative (as CLM) on normed spaces.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/- Abbreviations for real normed spaces (also saving instance search). -/
abbrev DiffAt (f : E → F) := DifferentiableAt ℝ f
abbrev df (f : E → F) := fderiv ℝ f

theorem DiffAt.dx {f : E → F} {x} (hd : DiffAt f x) (v : E) : Dx x v f (df f x v) :=
  Dx.fderiv hd v

end

/-- Vector in the phase and clock directions. -/
def drift {Z : Type} [Zero Z] (a b : ℝ) : Ext Z :=
  (((a, 0), 0), b, 0)

/-- Vector in the `Z` directions. -/
def angular {Z : Type} (z : Z) : Ext Z := ((0, z), 0)

variable {M Z : Type}

namespace Point

variable (x : Point M Z)

/-- Apply a deck translation (and arbitrary clock shift). -/
def deck (n : ℤ) (b : ℝ) : Point M Z := x.add (2*π*n) b

theorem deck_deck (n m : ℤ) (a b : ℝ) :
    (x.deck n a).deck m b = x.deck (n+m) (a+b) := by
  rw [deck, deck, x.add_add, deck, Int.cast_add, mul_add]

variable [AddCommGroup M] [AddCommGroup Z]

theorem add_eq (a b : ℝ) : x.add a b = x + Point.add 0 a b := by
  have h (u v : ℝ) : u+v = u+(0+v) := by rw [zero_add]
  exact ext (_root_.add_zero _).symm (_root_.add_zero _).symm (h _ _) (_root_.add_zero _).symm
    (_root_.add_zero _).symm (h _ _) (_root_.add_zero _).symm

theorem deck_eq (n : ℤ) (b : ℝ) : x.deck n b = x + Point.deck 0 n b :=
  x.add_eq _ _

end Point

variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem DiffAt.vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point M Z → E} {x} (hd : DiffAt f x) (v : Ext Z) :
    Dx x.2 v (fun u => f (x.1, u)) (df f x (0, v)) :=
  (hd.dx _).comp ((Dx.const _ _ _).prodMk (Dx.id _ _))

theorem Point.dx_add (x : Point M Z) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {a b : E → ℝ} {a' b'} (ha : Dx u v a a') (hb : Dx u v b b') :
    Dx u v (fun y => x.add (a y) (b y)) (0, drift a' b') :=
  (Dx.const _ _ x.1).prodMk <|
    (((ha.const_add x.θ).prodMk (Dx.const _ _ x.L)).prodMk (Dx.const _ _ x.z)).prodMk <|
      (hb.const_add x.t).prodMk (Dx.const _ _ x.h)

theorem DiffAt.hasDerivAt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point M Z → E} {x} (hd : DiffAt f x)
    {a b : ℝ → ℝ} {a' b'} (ha : Dx 0 1 a a') (hb : Dx 0 1 b b')
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    HasDerivAt (fun s => f (x.add (a s) (b s))) (df f x (0, drift a' b')) 0 := by
  have h : Dx (x.add (a 0) (b 0)) (0, drift a' b') f (df f x (0, drift a' b')) := by
    rw [ha0, hb0, x.add_zero]
    exact hd.dx _
  exact (h.comp (f := fun s => x.add (a s) (b s)) (x.dx_add ha hb)).hasDerivAt

theorem stateForm_apply (β : Bil Z) (u v : State Z) :
    stateForm β u v = (u.1.1 * v.1.2 - v.1.1 * u.1.2) + β u.2 v.2 := by
  rw [stateForm, prodForm_apply, canon_real_apply]

theorem extForm_apply (β : Bil Z) (u v : Ext Z) :
    extForm β u v = stateForm β u.1 v.1 + (u.2.1 * v.2.2 - v.2.1 * u.2.2) := by
  rw [extForm, prodForm_apply, canon_real_apply]

theorem isSymp_stateForm {β : Bil Z} (hs : IsSymp β) : IsSymp (stateForm β) :=
  (isSymp_canon ℝ).prodForm hs

theorem isSymp_extForm {β : Bil Z} (hs : IsSymp β) : IsSymp (extForm β) :=
  (isSymp_stateForm hs).prodForm (isSymp_canon ℝ)

namespace Problem
variable (P : Problem M Z)

theorem isSymp : IsSymp P.Ω := isSymp_extForm P.symplectic

theorem Ω_apply (u v : Ext Z) :
    P.Ω u v = (u.1.1.1 * v.1.1.2 - v.1.1.1 * u.1.1.2)
      + P.ωz u.1.2 v.1.2 + (u.2.1 * v.2.2 - v.2.1 * u.2.2) := by
  rw [Ω, extForm_apply, stateForm_apply]

/-- Linear operator recovering the field from the total derivative of the Hamiltonian. -/
def clmField : Lin (Lin (Point M Z) ℝ) (Ext Z) :=
  P.Ω.inverse.comp ((ContinuousLinearMap.inr ℝ _ _).precomp ℝ)

variable {H K : Point M Z → ℝ} {x : Point M Z}

theorem field_eq_clm (hd : DiffAt H x) :
    P.field H x = P.clmField (df H x) :=
  congrArg P.Ω.inverse (fderiv_slice_right hd)

private theorem diff_vertical (hd : DiffAt H x) :
    DiffAt (fun u => H (x.1,u)) x.2 :=
  (DiffAt.vertical hd 0).diff

theorem field_add (hd : DiffAt H x) (hd' : DiffAt K x) :
    P.field (H + K) x = P.field H x + P.field K x :=
  ham_add _ (diff_vertical hd) (diff_vertical hd')

theorem field_sub (hd : DiffAt H x) (hd' : DiffAt K x) :
    P.field (H - K) x = P.field H x - P.field K x :=
  ham_sub _ (diff_vertical hd) (diff_vertical hd')

theorem field_congr (h : H =ᶠ[𝓝 x] K) : P.field H x = P.field K x :=
  ham_congr _ ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h)

theorem contDiffAt_field {n m : WithTop ℕ∞}
    (h : ContDiffAt ℝ n H x) (hn : m + 1 ≤ n) : ContDiffAt ℝ m (P.field H) x := by
  refine (P.clmField.contDiff.contDiffAt.comp x (h.fderiv_right hn)).congr_of_eventuallyEq ?_
  have h₁ := h.of_le ((show 1 ≤ m+1 from le_add_self).trans hn)
  exact (h₁.eventually (by decide)).mono fun _ hy => P.field_eq_clm (hy.differentiableAt one_ne_zero)

theorem Ω_drift (a b : ℝ) (v : Ext Z) :
    P.Ω (drift a b) v = a*v.1.1.2 + b*v.2.2 := by
  simp only [Ω_apply, drift, mul_zero, sub_zero, map_zero, zero_apply, add_zero]

theorem Ω_angular (z : Z) (v : Ext Z) :
    P.Ω (angular z) v = P.ωz z v.1.2 := by
  rw [Ω_apply]
  change 0 * _ - _ * 0 + _ + (0 * _ - _ * 0) = _
  rw [zero_mul, mul_zero, zero_mul, mul_zero, sub_zero, zero_add, add_zero]
  rfl

variable [FiniteDimensional ℝ Z]

theorem Ω_field (hd : DiffAt H x) (v : Ext Z) :
    P.Ω (P.field H x) v = df H x (0, v) :=
  DFunLike.congr_fun
    ((P.isSymp.apply_ham_const _ _).trans (fderiv_slice_right hd)) v

theorem field_eq (hd : DiffAt H x) {u : Ext Z}
    (he : ∀ v, df H x (0, v) = P.Ω u v) : P.field H x = u :=
  P.isSymp.ext_right fun v => (P.Ω_field hd v).trans (he v)

theorem drift_field (hd : DiffAt H x) (a b : ℝ) :
    a*(P.field H x).1.1.2 + b*(P.field H x).2.2 = -df H x (0, drift a b) := by
  rw [← P.Ω_drift, P.isSymp.skew, Ω_field P hd]

theorem field_L (hd : DiffAt H x) :
    (P.field H x).1.1.2 = -df H x (0, drift 1 0) := by
  rw [← P.drift_field hd, one_mul, zero_mul, add_zero]

theorem field_h (hd : DiffAt H x) :
    (P.field H x).2.2 = -df H x (0, drift 0 1) := by
  rw [← P.drift_field hd, one_mul, zero_mul, zero_add]

theorem field_z (hd : DiffAt H x) (v : Z) :
    P.ωz (P.field H x).1.2 v = df H x (0, angular v) := by
  rw [P.symplectic.skew, ← P.Ω_angular, P.isSymp.skew, neg_neg, P.Ω_field hd]

theorem field_L_zero (hd : DiffAt H x) (h : ∀ a, H (x.add a 0) = H x) :
    (P.field H x).1.1.2 = 0 := by
  have ht := hd.hasDerivAt_add (Dx.id _ _) (Dx.const _ _ 0) rfl rfl
  rw [funext h] at ht
  rw [P.field_L hd, ht.unique (hasDerivAt_const ..), neg_zero]

theorem field_h_zero (hd : DiffAt H x) (h : ∀ b, H (x.add 0 b) = H x) :
    (P.field H x).2.2 = 0 := by
  have ht := hd.hasDerivAt_add (Dx.const _ _ 0) (Dx.id _ _) rfl rfl
  rw [funext h] at ht
  rw [P.field_h hd, ht.unique (hasDerivAt_const ..), neg_zero]

theorem field_eq_of_dx {u : Ext Z}
    (h : ∀ v, Dx x.2 v (fun y => H (x.1,y)) (P.Ω u v)) :
    P.field H x = u :=
  ham_eq P.isSymp (Dx.hasFDerivAt h)

/-! ### The pole -/

omit [FiniteDimensional ℝ Z] in
theorem dx_gap (hl : x.L ≠ 0) (v : Ext Z) :
    Dx x.2 v (fun y => P.gap (x.1,y)) (P.freq x.m x.L * v.1.1.2 + v.2.2) := by
  have h := Dx.id x.2 v
  have he : Dx x.L v.1.1.2 (P.e x.m) (P.freq x.m x.L * v.1.1.2) :=
    (Dx.of_hasDerivAt (P.hasDerivAt_e hl) _).congr (mul_comm _ _)
  exact (he.comp (f := fun y : Ext Z => y.1.1.2) h.fst.fst.snd).add h.snd.snd

omit [FiniteDimensional ℝ Z] in
theorem dx_D (hl : x.L ≠ 0) (v : Ext Z) :
    Dx x.2 v (fun y => P.D (x.1,y)) (P.freq x.m x.L * v.1.1.2 + v.2.2) :=
  (P.dx_gap hl v).const_add (x.p^2/2)

theorem field_pole (hl : x.L ≠ 0) (hd : P.D x ≠ 0) :
    P.field P.pole x =
      drift (-P.κ x.m * P.freq x.m x.L / P.D x ^ 2) (-P.κ x.m / P.D x ^ 2) := by
  refine P.field_eq_of_dx fun v => ?_
  refine ((Dx.const _ _ (P.κ x.m)).div (P.dx_D hl v) hd).congr ?_
  rw [Ω_drift]
  ring

/-! ### Angular integrals -/

variable (J : Z → ℝ)

/-- The Hamiltonian field of an angular integral, on angular space. -/
def Jfield : Z → Z :=
  ham (fun _ => P.ωz) J

theorem Jfield_eq {z w : Z} (h : HasFDerivAt J (P.ωz w) z) : P.Jfield J z = w :=
  ham_eq P.symplectic h

theorem ωz_Jfield (z v : Z) :
    P.ωz (P.Jfield J z) v = df J z v :=
  DFunLike.congr_fun (P.symplectic.apply_ham_const J z) v

theorem Ω_Jfield (z : Z) (v : Ext Z) :
    P.Ω (angular (P.Jfield J z)) v = df J z v.1.2 := by
  rw [Ω_angular, ωz_Jfield]

/-- The direction corresponding to the integral, on the whole point space. -/
def Jdir (x : Point M Z) : Point M Z :=
  (0, angular (P.Jfield J x.z))

theorem Jderiv_field (hd : DiffAt H x) :
    df J x.z (P.field H x).1.2 = -df H x (P.Jdir J x) := by
  rw [← P.Ω_Jfield, P.isSymp.skew, Ω_field P hd]
  rfl

end Problem

/-! ### Derivative along fibres and preserved angular integrals -/

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem dx_post {x v : E} {f : E → F} {w : F} {g : F → G}
    (hf : Dx x v f w) (hg : DiffAt g (f x)) :
    Dx x v (fun y => g (f y)) (df g (f x) w) :=
  (hg.dx _).comp hf

theorem dx_eq {x v : E} {f g : E → F} {w u : F}
    (hf : Dx x v f w) (hg : Dx x v g u) (he : f =ᶠ[𝓝 x] g) : w = u :=
  hf.eq.symm.trans (hg.congr_of_eventuallyEq he).eq

end

variable {f : Point M Z → Point M Z} {x : Point M Z}

/-- Differential in extended states, at fixed parameters. -/
def fiberD (f : Point M Z → Point M Z) (x : Point M Z) : Lin (Ext Z) (Ext Z) :=
  df (fun u => (f (x.1, u)).2) x.2

theorem DiffAt.fiber (hf : DiffAt f x) (v : Ext Z) :
    (df f x (0,v)).2 = fiberD f x v :=
  (hf.vertical v).snd.eq.symm

theorem DiffAt.fst_df (hf : DiffAt f x) (hp : ∀ y, (f y).1 = y.1) (v : Point M Z) :
    (df f x v).1 = v.1 :=
  dx_eq (hf.dx v).fst (Dx.id ..).fst (Eventually.of_forall hp)

theorem DiffAt.vertical_eq (hf : DiffAt f x) (hp : ∀ y, (f y).1 = y.1) (v : Ext Z) :
    df f x (0,v) = (0, fiberD f x v) :=
  Prod.ext (hf.fst_df hp _) (hf.fiber v)

namespace Problem
variable (P : Problem M Z) (J : Z → ℝ)

/-- A canonical transformation preserving an angular momentum intertwines
its Hamiltonian direction. Thus the equivariance for its flow needn't be
listed separately in `Problem.sym`. -/
theorem map_Jdir [FiniteDimensional ℝ Z]
    (hf : DiffAt f x) (hp : ∀ y, (f y).1 = y.1)
    (hs : Preserves P.Ω P.Ω (fiberD f x))
    (hj : DiffAt J x.z) (hj' : DiffAt J (f x).z)
    (he : ∀ᶠ u in 𝓝 x.2, J (f (x.1,u)).z = J u.1.2) :
    df f x (P.Jdir J x) = P.Jdir J (f x) := by
  unfold Jdir
  rw [hf.vertical_eq hp]
  refine Prod.ext rfl (P.isSymp.ext_right fun w => ?_)
  obtain ⟨v, rfl⟩ := (hs.isInvertible P.isSymp).surjective w
  dsimp only
  rw [hs, Ω_Jfield, Ω_Jfield, ← hf.fiber]
  exact dx_eq (dx_post (Dx.id x.2 v).fst.snd hj : _)
    (dx_post (hf.vertical v).snd.fst.snd hj' : _) (he.mono fun _ h => h.symm)

end Problem

/-- Restricting an extended canonical transformation to a fixed energy. -/
theorem preserves_state {β : Bil Z} {F : Ext Z → Ext Z} {u : Ext Z}
    (hf : DiffAt F u)
    (hs : Preserves (extForm β) (extForm β) (df F u))
    (he : ∀ᶠ y in 𝓝 u, (F y).2.2 = y.2.2) :
    Preserves (stateForm β) (stateForm β) (df (fun a => (F (a, u.2)).1) u.1) := by
  have hz (v : State Z) : (df F u (v, 0)).2.2 = 0 :=
    dx_eq (hf.dx (v,0)).snd.snd (Dx.id ..).snd.snd he
  have h (v : State Z) : df (fun a => (F (a, u.2)).1) u.1 v = (df F u (v, 0)).1 :=
    (dx_post ((Dx.id _ v).prodMk (Dx.const _ _ u.2)) hf).fst.eq
  intro v w
  rw [h, h]
  simpa only [extForm_apply, hz, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, add_zero]
    using hs (v,0) (w,0)

/-! ### Linear symmetries -/

theorem Point.dx_mapZ (x v : Point M Z) (g : Z ≃ₗᵢ[ℝ] Z) :
    Dx x v (fun y => y.mapZ g) (v.mapZ g) :=
  let h := Dx.id x v
  h.fst.prodMk <| (h.snd.fst.fst.prodMk
    (h.snd.fst.snd.clm_comp g.toLinearIsometry.toContinuousLinearMap)).prodMk h.snd.snd

theorem Point.dx_shift (x v : Point M Z) (a b : ℝ) :
    Dx x v (fun y => y.add a b) v :=
  ((Dx.id x v).add_const (Point.add 0 a b)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => y.add_eq a b)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Act on angular coordinates. -/
def Ext.mapZ (u : Ext Z) (g : Z → Z) : Ext Z :=
  ((u.1.1, g u.1.2), u.2)

theorem Ext.mapZ_symm (u : Ext Z) (g : Z ≃ₗᵢ[ℝ] Z) :
    (u.mapZ g.symm).mapZ g = u :=
  Prod.ext (Prod.ext rfl (g.apply_symm_apply _)) rfl

namespace Problem
variable (P : Problem M Z) {H : Point M Z → ℝ}

/-- Reversal on extended states only. -/
def revExt (u : Ext Z) : Ext Z :=
  (((-u.1.1.1, u.1.1.2), P.revZ u.1.2), -u.2.1, u.2.2)

theorem revExt_revExt (u : Ext Z) : P.revExt (P.revExt u) = u :=
  congrArg Prod.snd (P.rev_rev ((P.m₀,0),u))

theorem dx_rev (x v : Point M Z) : Dx x v P.rev (P.rev v) :=
  let h := Dx.id x v
  let k := h.snd.fst.fst
  (h.fst.fst.prodMk h.fst.snd.neg).prodMk <|
    ((k.fst.neg.prodMk k.snd).prodMk
      (h.snd.fst.snd.clm_comp P.revZ.toLinearIsometry.toContinuousLinearMap)).prodMk
      (h.snd.snd.fst.neg.prodMk h.snd.snd.snd)

theorem rev_vertical (u : Ext Z) : P.rev (0, u) = (0, P.revExt u) :=
  Prod.ext (Prod.ext rfl (neg_zero)) rfl

theorem Ω_revExt (u v : Ext Z) : P.Ω (P.revExt u) (P.revExt v) = -P.Ω u v := by
  rw [Ω_apply, Ω_apply]
  dsimp [revExt]
  rw [P.revZ_omega]
  simp only [neg_add, neg_mul, neg_sub_neg, neg_sub]

theorem Ω_mapZ {g : Z ≃ₗᵢ[ℝ] Z} (hg : g ∈ P.sym) (u v : Ext Z) :
    P.Ω (u.mapZ g) (v.mapZ g) = P.Ω u v := by
  rw [Ω_apply, Ω_apply]
  dsimp [Ext.mapZ]
  rw [P.sym_omega _ hg]

variable [FiniteDimensional ℝ Z]

theorem field_mapZ {g : Z ≃ₗᵢ[ℝ] Z} (hg : g ∈ P.sym)
    (hd : DiffAt H x) (hd' : DiffAt H (x.mapZ g))
    (he : ∀ᶠ y in 𝓝 x, H (y.mapZ g) = H y) :
    P.field H (x.mapZ g) = (P.field H x).mapZ g := by
  apply P.field_eq hd'
  intro v
  rw [← v.mapZ_symm g, Ω_mapZ P hg, Ω_field P hd]
  let w := v.mapZ g.symm
  exact dx_eq (dx_post (x.dx_mapZ (0,w) g) hd' : _) (hd.dx _) he

theorem field_rev_of_odd
    (hd : DiffAt H x) (hd' : DiffAt H (P.rev x))
    (he : ∀ᶠ y in 𝓝 x, H (P.rev y) = -H y) :
    P.field H (P.rev x) = P.revExt (P.field H x) := by
  apply P.field_eq hd'
  intro v
  rw [← P.revExt_revExt v, Ω_revExt, Ω_field P hd, ← rev_vertical]
  exact dx_eq (dx_post (P.dx_rev x _) hd') (hd.dx _).neg he

theorem field_shift (a b : ℝ)
    (hd : DiffAt H x) (hd' : DiffAt H (x.add a b))
    (he : ∀ᶠ y in 𝓝 x, H (y.add a b) = H y) :
    P.field H (x.add a b) = P.field H x :=
  P.field_eq hd' fun v =>
    (dx_eq (dx_post (x.dx_shift _ a b) hd') (hd.dx _) he).trans (P.Ω_field hd v).symm

end Problem

/-! ### Change of coordinates depending on p -/

/-- Unit vector along the momentum parameter. -/
def pDir : Point M Z := ((0, 1), 0)

theorem Point.dx_atP (x : Point M Z) (s : ℝ) :
    Dx s 1 x.atP pDir :=
  ((Dx.const _ _ x.m).prodMk (Dx.id s 1)).prodMk (Dx.const _ _ x.2)

theorem fiberD_comp {g : Point M Z → Point M Z}
    (hf : DiffAt f x) (hp : ∀ y, (f y).1 = y.1) (hg : DiffAt g (f x)) (v : Ext Z) :
    fiberD (g ∘ f) x v = fiberD g (f x) (fiberD f x v) := by
  have h := dx_post (hf.vertical v) hg
  rw [hf.vertical_eq hp] at h
  exact h.snd.eq.trans (hg.fiber _)

namespace Problem
variable (P : Problem M Z)

/-- Suspended Hamiltonian vector. -/
def susp (H : Point M Z → ℝ) (x : Point M Z) : Point M Z :=
  ((0, 1), P.field H x)

/-- Maps the suspended field to another. -/
def Push (H K : Point M Z → ℝ) (f : Point M Z → Point M Z) (x : Point M Z) : Prop :=
  Dx x (P.susp H x) f (P.susp K (f x))

variable {P} {H K : Point M Z → ℝ}

theorem Push.trans {G : Point M Z → ℝ} {g : Point M Z → Point M Z}
    (hf : P.Push H K f x) (hg : P.Push K G g (f x)) :
    P.Push H G (g ∘ f) x :=
  Dx.comp (f := f) (g := g) hg hf

theorem Push.J (hf : P.Push H K f x) (J : Z → ℝ)
    (hj : DiffAt J x.z) (hj' : DiffAt J (f x).z)
    (he : ∀ᶠ y in 𝓝 x, J (f y).z = J y.z) :
    df J x.z (P.field H x).1.2 = df J (f x).z (P.field K (f x)).1.2 :=
  dx_eq (dx_post (Dx.id x (P.susp H x)).snd.fst.snd hj : _)
    (dx_post hf.snd.fst.snd hj' : _) (he.mono fun _ h => h.symm)

variable (P) [FiniteDimensional ℝ Z]

private theorem push_of_dual
    (hf : DiffAt f x) (hp : ∀ y, (f y).1 = y.1)
    (hs : Preserves P.Ω P.Ω (fiberD f x))
    (hH : DiffAt H x) (hK : DiffAt K (f x))
    (he : ∀ v, P.Ω (df f x pDir).2 (fiberD f x v) + df H x (0, v)
      = df K (f x) (0, fiberD f x v)) :
    P.Push H K f x := by
  refine (hf.dx _).congr (Prod.ext (hf.fst_df hp _) (P.isSymp.ext_right fun w => ?_))
  obtain ⟨v, rfl⟩ := (hs.isInvertible P.isSymp).surjective w
  have h : P.susp H x = pDir + (0, P.field H x) := by
    simp only [susp, pDir, Prod.mk_add_mk, zero_add, add_zero]
  rw [h, map_add, Prod.snd_add, hf.fiber]
  change _ = P.Ω (P.field K (f x)) _
  rw [map_add, add_apply, hs, P.Ω_field hH, P.Ω_field hK]
  exact he v

/-- Standard time-dependent change-of-coordinates formula: the pullback Hamiltonian
is adjusted by a correction for the p-dependence. -/
theorem push_of_pull
    (hf : DiffAt f x) (hp : ∀ y, (f y).1 = y.1)
    (hs : Preserves P.Ω P.Ω (fiberD f x))
    (hH : DiffAt H x) (hK : DiffAt K (f x))
    (c : Point M Z → ℝ) (he : ∀ᶠ y in 𝓝 x, H y = K (f y) - c y)
    (hc : ∀ v, df c x (0, v) = P.Ω (df f x pDir).2 (fiberD f x v)) :
    P.Push H K f x := by
  refine P.push_of_dual hf hp hs hH hK fun v => ?_
  have h := (dx_post (hf.dx (0,v)) hK).sub (hH.dx (0,v))
  rw [hf.vertical_eq hp] at h
  rw [← hc]
  have h' : c =ᶠ[𝓝 x] (fun y => K (f y) - H y) :=
    he.mono fun y hy => by simp only [hy, sub_sub_cancel]
  exact eq_sub_iff_add_eq.mp (h.congr_of_eventuallyEq h').eq

/-- Special case: the canonical transformation follows one summand's flow,
so only the other summand remains, pulled back. -/
theorem push_of_split {U : Point M Z → ℝ}
    (hp : ∀ y, (f y).1 = y.1) (hs : Preserves P.Ω P.Ω (fiberD f x))
    (hf : Dx x pDir f (P.susp U (f x)))
    (hH : DiffAt H x) (hU : DiffAt U (f x)) (hK : DiffAt K (f x))
    (he : ∀ᶠ y in 𝓝 x, H y = K (f y)) :
    P.Push H (U + K) f x := by
  have hd : DiffAt f x := hf.diff
  have hsum : DiffAt (U + K) (f x) :=
    ((hU.dx 0).add (hK.dx 0)).diff
  refine P.push_of_pull hd hp hs hH hsum (U ∘ f) ?_ (fun v => ?_)
  · exact he.mono fun _ hy => hy.trans (add_sub_cancel_left ..).symm
  · have h := dx_post (hd.dx (0,v)) hU
    rw [hd.vertical_eq hp] at h
    rw [show df f x pDir = _ from hf.eq]
    exact h.eq.trans (P.Ω_field hU _).symm

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
