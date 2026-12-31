module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Probe
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build

open scoped Names

open_stabilization_methods

/-!
# Correcting the external coefficient

Work at fixed time. To an external slice coefficient, add an order-N
Taylor polynomial at the tip to achieve exact jet matching as internal
variables vary. This allows honest FD interpolation in a full neighborhood,
after which one may specialize to parameters where there was already
matching, even infinitesimal matching.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}
open scoped SmoothBranching.Weyl.Fast

-- Optional instance shortcuts in these finite-dimensional arguments.

namespace Quick

@[reducible] scoped instance (priority := 1001) (E : Type) [NormedAddCommGroup E] : TopologicalSpace E := inferInstance

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Aux) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Aux) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (LC SymIx ℝ) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (LC SymIx ℝ) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Jet2 (Ten ℝ)) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Jet2 (Ten ℝ)) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Reduced.Param) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Reduced.Param) := inferInstance
@[reducible] scoped instance (priority := 1002) : AddCommGroup Slice := inferInstance
@[reducible] scoped instance (priority := 1002) : Module ℝ Slice := inferInstance
end Quick
open scoped Quick

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma jet_j2_eq {f g : V 4 → E} {x n}
    (h : EqJet (n + 2) f g x) : EqJet n (j2 f) (j2 g) x := by
  refine EqJet.prodMk (.prodMk (h.of_le (by omega)) ?_) ?_
  · exact .pi fun j => (h.pd j).of_le (by omega)
  · exact .pi fun i => .pi fun j => (h.pd j).pd i

lemma j2_shift_arg (f : V 4 → E) (a x) : j2 (fun z => f (a + z)) x = j2 f (a + x) := by
  have h (g : V 4 → E) (j) : pd j (fun z => g (a + z)) = fun z => pd j g (a + z) :=
    funext fun z => by rw [pd, pd, fderiv_comp_add_left]
  unfold j2 j1 grad hess
  simp only [h]

end

abbrev State := Reduced.Param × Jet2 (Ten ℝ)
abbrev LocG := V 4 → Aux

def value₂ (f : LocG) (z : V 4) : State :=
  (((j2 (fun z => (f z).1) z).1, (Pi.single 0 (-2), 0), 0, 0), j2 (fun z => (f z).2) z)

def Euler (f : LocG) (z) := Reduced.form.lin (value₂ f z)

lemma lin_state {f : LocG} {z} (hg : Reduced.Good (f z).2) :
    ContDiffAt ℝ ∞ Reduced.form.lin (value₂ f z) :=
  Form.smoothAt.lin (Reduced.form_smoothAt hg)

lemma Euler_slide (f : LocG) (a x) : Euler (fun z => f (a + z)) x = Euler f (a + x) := by
  unfold Euler value₂
  rw [j2_shift_arg (fun z => (f z).1), j2_shift_arg (fun z => (f z).2)]

lemma jet_Euler {f g : LocG} {z n} (h : EqJet (n + 2) f g z)
    (hg : Reduced.Good (f z).2) : EqJet n (Euler f) (Euler g) z := by
  have : EqJet n (value₂ f) (value₂ g) z :=
    ((jet_j2_eq h.fst).fst.prodMk (.const _)).prodMk (jet_j2_eq h.snd)
  exact this.post ((lin_state hg).of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma cd_state {k : ℕ∞ω} {f : X → LocG} {z : X × V 4}
    (hf : ContDiffAt ℝ (k + 2) (Function.uncurry f) z) :
    ContDiffAt ℝ k (fun z => value₂ (f z.1) z.2) z := by
  exact ((cd_j2_param (f := fun x z => (f x z).1) hf.fst).fst.prodMk contDiffAt_const).prodMk
    (cd_j2_param (f := fun x z => (f x z).2) hf.snd)

lemma cd_Euler {k : ℕ∞ω} (hk : k ≤ ∞) {f : X → LocG} {z : X × V 4}
    (hf : ContDiffAt ℝ (k + 2) (Function.uncurry f) z) (hg : Reduced.Good (f z.1 z.2).2) :
    ContDiffAt ℝ k (fun z => Euler (f z.1) z.2) z :=
  ((lin_state hg).of_le hk).comp z (cd_state hf)

def var₂ (f : LocG) (z : V 4) : State :=
  (((j2 (fun z => (f z).1) z).1, 0), j2 (fun z => (f z).2) z)

lemma hdr_state {f g : LocG} {z}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    HasDerivAt (fun c : ℝ => value₂ (f + c • g) z) (var₂ g z) 0 := by
  have h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E}
      (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
      HasDerivAt (fun c : ℝ => j2 (f + c • g) z) (j2 g z) 0 := by
    have : ∀ c : ℝ, j2 (f + c • g) z = j2 f z + c • j2 g z :=
      fun _ => (jadd hf (contDiffAt_const.smul hg)).trans (congrArg (_ + ·) (jscale _ _ _))
    simp only [this]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (j2 g z)).const_add (j2 f z)
  have a := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt _ (h hf.fst hg.fst)
  apply HasDerivAt.prodMk _ (h hf.snd hg.snd)
  exact a.prodMk (hasDerivAt_const _ _)

/-! ## The true jet, read from the eye -/

abbrev site (a : Eye θ) : V 3 := a.frame.X 0

lemma cd_site {k : ℕ∞ω} : ContDiff ℝ k (site (θ := θ)) :=
  contDiff_iff_contDiffAt.mpr fun _ => Slot.cd_X contDiffAt_id.snd.fst.fst contDiffAt_const

abbrev poly (a : Eye θ) (t : ℝ) : LocG := (a.model t).g

lemma poly_roll (a : Eye θ) (t) : poly a 0 = fun z => poly a t (tx t 0 + z) := by
  funext z
  unfold poly
  rw [Lens.g_model, Lens.g_model, Jar.model, Jar.model]
  have : a.frame.pt t = tx t 0 + a.frame.pt 0 := by unfold Slot.pt; rw [← tx_add]; simp
  rw [this, add_sub_add_left_eq_sub]

abbrev Lead := LC SymIx ℝ

def glimpse (a : Eye θ) : Slice := fun x => Euler (poly a 0) (tx 0 x)

lemma glimpse_eq (a : Eye θ) (t) : glimpse a = fun x => Euler (poly a t) (tx t x) := by
  funext x
  rw [glimpse, poly_roll a t, Euler_slide, ← tx_add]; simp

def oracle (a : Eye θ) : Jar (Fin 3) (N θ) Lead := jar (N θ) (glimpse a) (site a)

variable {a : Eye θ}

lemma oracle_cd (ha : a.Fine) : ContDiffAt ℝ ∞ oracle a := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun a => poly a 0)) (a, tx 0 (site a)) := by
    unfold Function.uncurry
    simp only [poly, Lens.g_model]
    exact Jar.cd_model contDiffAt_fst.snd.snd (Slot.cd_pt contDiffAt_fst.snd.fst.fst contDiffAt_const) contDiffAt_snd
  have hg : (poly a 0 (tx 0 (site a))).2 = a.view.u := by
    have e := congrArg View.u (Lens.view_model a 0)
    exact e
  have n : Reduced.Good (poly a 0 (tx 0 (site a))).2 := by rw [hg]; exact ha.good
  have he := cd_Euler le_rfl h n
  have hc : ContDiffAt ℝ ∞ (fun z : Eye θ × V 3 => (z.1, tx 0 z.2)) (a, site a) :=
    contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd)
  have ga := cdReach hc he rfl
  have g : ContDiffAt ℝ ∞ (Function.uncurry glimpse) (a, site a) := by
    unfold Function.uncurry glimpse
    exact ga
  have sc : ContDiffAt ℝ ∞ (fun a : Eye θ => (a, site a)) a := contDiffAt_id.prodMk cd_site.contDiffAt
  have h := cdReach sc (Jar.cd_param (k := ∞) (n := N θ) (g.of_le (by exact_mod_cast (le_top : (⊤ + (N θ) : ℕ∞) ≤ ⊤)))) rfl
  exact h

variable (hθ : θ.Valid) {T : Set ℝ} {t : ℝ} {i v : Input θ}

def slice (t : ℝ) (l : V 4 → Lead) : Slice := fun x => l (tx t x)

include hθ in
lemma enough : 1 ≤ N θ ∧ N θ + 3 ≤ focus θ ∧ 2 * N θ + 1 ≤ depth θ := by
  have := cover hθ
  unfold depth focus at *
  omega

include hθ in
lemma reads (hi : ContDiffAt ℝ (focus θ) i.g (i.tip t))
    (hg : Reduced.Good (i.g (i.tip t)).2) :
    EqJet (N θ) (slice t i.lc) (glimpse (study i t)) (site (study i t)) := by
  have := enough hθ
  have e : EqJet (N θ + 2) i.g (poly (study i t) t) (i.tip t) := (Lens.eqJet_model t hi).symm.of_le (by omega)
  have eq := jet_Euler e hg
  rw [glimpse_eq _ t]
  exact eq.comp_of_eq (EqJet.refl (contDiffAt_const.tx contDiffAt_id)) rfl

/-! ## Varying the actual slice -/

lemma hdr_lc {z}
    (hi : ContDiffAt ℝ 2 i.g z) (hg : Reduced.Good (i.g z).2)
    (hv : ContDiffAt ℝ 2 v.g z) :
    HasDerivAt (fun c : ℝ => (i + c • v).lc z) (i.dlc v z) 0 := by
  have h := dReach (hdr_state hi hv) ((lin_state hg).differentiableAt (by decide)) (by simp)
  exact h

def roll (i v : Input θ) (t : ℝ) (c : ℝ) : Slice := slice t (i + c • v).lc

lemma cd_roll {k : ℕ∞ω} (hk : k ≤ ∞)
    (hi : ContDiffAt ℝ (k + 2) i.g (i.tip t)) (hg : Reduced.Good (i.g (i.tip t)).2)
    (hv : ContDiffAt ℝ (k + 2) v.g (i.tip t)) :
    ContDiffAt ℝ k (Function.uncurry (roll i v t)) (0, site (study i t)) := by
  let f (c : ℝ) : LocG := (i + c • v).g
  let z : ℝ × V 4 := (0, i.tip t)
  have hf : ContDiffAt ℝ (k + 2) (Function.uncurry f) z :=
    (hi.comp z contDiffAt_snd).add (contDiffAt_fst.smul (hv.comp z contDiffAt_snd))
  have hg' : Reduced.Good (f z.1 z.2).2 := by simpa [z, f]
  have h := cd_Euler hk hf hg'
  have hc : ContDiffAt ℝ k (fun z : ℝ × V 3 => (z.1, tx t z.2)) (0, site (study i t)) :=
    contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd)
  have he := cdReach hc h rfl
  unfold Function.uncurry roll slice
  exact he

lemma dots_roll
    (hi : ContDiffAt ℝ 2 i.g (i.tip t)) (hg : Reduced.Good (i.g (i.tip t)).2)
    (hv : ContDiffAt ℝ 2 v.g (i.tip t)) :
    ∀ᶠ x in 𝓝 (site (study i t)),
      HasDerivAt (fun c => roll i v t c x) (slice t (i.dlc v) x) 0 := by
  have hx : Tendsto (tx t) (𝓝 (site (study i t))) (𝓝 (i.tip t)) :=
    (continuous_const.tx continuous_id).continuousAt
  have he : ∀ᶠ z in 𝓝 (i.tip t), Reduced.Good (i.g z).2 :=
    hi.snd.continuousAt.eventually (Reduced.isOpen_good.mem_nhds hg)
  filter_upwards [hx.eventually he, hx.eventually (hi.eventually (by decide)), hx.eventually (hv.eventually (by decide))]
    with x hg hi hv
  exact hdr_lc hi hg hv

lemma roll_zero (i v : Input θ) (t) : roll i v t 0 = slice t i.lc := by simp [roll]

lemma cd_slice_d {k : ℕ}
    (hi : ContDiffAt ℝ (k + 3 : ℕ) i.g (i.tip t)) (hg : Reduced.Good (i.g (i.tip t)).2)
    (hv : ContDiffAt ℝ (k + 3 : ℕ) v.g (i.tip t)) :
    ContDiffAt ℝ k (slice t i.lc) (site (study i t)) ∧
    ContDiffAt ℝ k (slice t (i.dlc v)) (site (study i t)) := by
  let x := site (study i t)
  let f := roll i v t
  have hk : (k + 1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (↑k + 1 : ℕ∞) ≤ ⊤)
  have hf : ContDiffAt ℝ (k + 1 : ℕ∞ω) (Function.uncurry f) (0, x) :=
    cd_roll hk (hi.of_le (by push_cast; exact le_rfl)) hg (hv.of_le (by push_cast; exact le_rfl))
  have ct : ContDiffAt ℝ k (fun y : V 3 => ((0 : ℝ), y)) x := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨?_, ?_⟩
  · rw [← roll_zero i v]
    exact (hf.of_le le_self_add).comp x ct
  have he := dots_roll (hi.of_le (by push_cast; exact (by decide : (2 : ℕ∞ω) ≤ 3).trans le_add_self))
    hg (hv.of_le (by push_cast; exact (by decide : (2 : ℕ∞ω) ≤ 3).trans le_add_self))
  apply (((hf.fderiv_right le_rfl).comp x ct).clm_apply (contDiffAt_const (c := ((1 : ℝ), (0 : V 3))))).congr_of_eventuallyEq
  filter_upwards [he, ct.continuousAt.eventually (hf.eventually (by simp))] with y ey hy
  exact ey.unique (td (hy.differentiableAt (by simp)))

/-! ### When a mismatch vanishes as a germ, its moving-tip derivative simplifies. -/

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma moving
    {f : ℝ → E → G} {x}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (0, x))
    (h0 : f 0 =ᶠ[𝓝 x] 0)
    {u} (he : HasDerivAt (fun c => f c x) u 0)
    {p : ℝ → E} (hp : DifferentiableAt ℝ p 0) (ep : p 0 = x) :
    HasDerivAt (fun c => f c (p c)) u 0 := by
  subst x
  have pair := (hasDerivAt_id' (0 : ℝ)).prodMk hp.hasDerivAt
  have h := hf.hasFDerivAt.comp_hasDerivAt 0 pair
  rw [show ((1 : ℝ), deriv p 0) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), deriv p 0) from by simp,
    map_add, ← xd hf, h0.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply, add_zero, (td hf).unique he] at h
  exact h

lemma moving_jar {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {f : ℝ → (ι → ℝ) → E} {x}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry f) (0, x))
    {l m : (ι → ℝ) → E} (hl : l =ᶠ[𝓝 x] f 0) (hm : m =ᶠ[𝓝 x] dots 0 f)
    {p : ℝ → (ι → ℝ)} (hp : DifferentiableAt ℝ p 0) (ep : p 0 = x) :
    HasDerivAt (fun c => jar n (f c) (p c) - jar n l (p c)) (jar n m x) 0 := by
  have hz : ContDiffAt ℝ (n + 1 : ℕ) l x := (hf.comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq hl
  have hj := Jar.cd_param (k := 1) (n := n) (hf.of_le (by push_cast; rw [add_comm]))
  refine moving (f := fun c y => jar n (f c) y - jar n l y) ?_ ?_ ?_ hp ep
  · exact (hj.differentiableAt one_ne_zero).sub ((Jar.diff hz).comp (f := Prod.snd) ((0 : ℝ), x) differentiableAt_snd)
  · filter_upwards [hl.eventually_nhds] with y hy
    rw [Jar.jar_congr hy, sub_self]; rfl
  · rw [Jar.jar_congr hm]
    exact (swap_jar hf).sub_const _

open SmoothBranching.Taylor
lemma lin_model {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (x y) :
    IsLinearMap ℝ (fun a : Jar ι n E => a.model x y) where
  map_add _ _ := by simp [Jar.model, unpack_add]
  map_smul _ _ := by simp [Jar.model, unpack_smul]

-- moving center derivative; FD Jar -> CLM needs FD target E ensured.

lemma moving_model [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {u : ℝ → Jar ι n E} {v} (hu : HasDerivAt u v 0) (h0 : u 0 = 0)
    {p : ℝ → (ι → ℝ)} (hp : DifferentiableAt ℝ p 0) {x} (ep : p 0 = x) (y) :
    HasDerivAt (fun c => (u c).model (p c) y) (v.model x y) 0 := by
  have h : ContDiff ℝ 1 (fun z : Jar ι n E × (ι → ℝ) => z.1.model z.2 y) :=
    contDiff_iff_contDiffAt.mpr fun _ => Jar.cd_model contDiffAt_fst contDiffAt_snd contDiffAt_const
  refine moving (f := fun c t => (u c).model t y) ?_ ?_ ?_ hp ep
  · have hd : DifferentiableAt ℝ (fun z : ℝ × (ι → ℝ) => (u z.1, z.2)) (0, x) :=
      (hu.differentiableAt.comp ((0 : ℝ), x) differentiableAt_fst).prodMk differentiableAt_snd
    have k := (h.differentiable one_ne_zero _).comp _ hd
    unfold Function.uncurry
    exact k
  · rw [h0]
    exact .of_forall fun t => (lin_model t y).map_zero
  · exact lin_hasDerivAt (lin_model x y) hu
end

/-! ## Correction for external coefficients

We homogenize the correction, so the corrected coefficient is linear
in the external data (a slice and a scalar). A pure external variation
will have scalar zero.

For ease of speaking of linearity, use an arbitrary linear projection
to smooth-enough slices. In all actual applications it's the identity;
the projection itself needn't satisfy any estimates.
-/

abbrev Book := ℝ × Slice

def papers (θ : Turf) : Submodule ℝ Slice where
  carrier := {f | ContDiff ℝ (depth θ) f}
  zero_mem' := by simp only [Set.mem_ofPred_eq]; exact contDiff_const
  add_mem' hf hg := by simp only [Set.mem_ofPred_eq] at *; exact ContDiff.add hf hg
  smul_mem' _ _ hf := by simp only [Set.mem_ofPred_eq] at *; exact contDiff_const.smul hf

def paper (θ : Turf) : Slice →ₗ[ℝ] Slice :=
  (papers θ).projection _ (papers θ).exists_isCompl.choose_spec

lemma paper_cd (l) : ContDiff ℝ (depth θ) (paper θ l) :=
  (papers θ).projection_apply_mem _ _

lemma paper_id {l} (hl : ContDiff ℝ (depth θ) l) : paper θ l = l :=
  Submodule.projection_apply_left _ (⟨l, hl⟩ : papers θ)

def ink (e : Book) (a : Eye θ) : Jar (Fin 3) (N θ) Lead :=
  e.1 • oracle a - jar (N θ) (paper θ e.2) (site a)

def vet (e : Book) (w : Scan θ) : Lead :=
  paper θ e.2 w.1 + (ink e w.2).model (site w.2) w.1

include hθ

lemma page_cd (l) : ContDiff ℝ (N θ) (paper θ l) := by
  have := enough hθ
  exact (paper_cd l).of_le (by exact_mod_cast (show N θ ≤ depth θ by omega))

lemma ink_lin (a : Eye θ) : IsLinearMap ℝ (fun e => ink e a) where
  map_add e f := by
    unfold ink
    rw [Prod.snd_add, map_add, Prod.fst_add, add_smul, ← add_sub_add_comm]
    exact congrArg (_ - ·) (Jar.jar_add (page_cd hθ e.2).contDiffAt (page_cd hθ f.2).contDiffAt)
  map_smul c e := by
    unfold ink
    rw [Prod.smul_snd, map_smul, smul_sub, Prod.smul_fst, smul_eq_mul, mul_smul]
    exact congrArg (_ - ·) (Jar.jar_smul c)

lemma vet_lin (w : Scan θ) : IsLinearMap ℝ (fun e => vet e w) where
  map_add e f := by
    unfold vet
    rw [Prod.snd_add, map_add, Pi.add_apply, (ink_lin hθ _).map_add, (lin_model _ _).map_add, add_add_add_comm]
  map_smul c e := by
    unfold vet
    rw [Prod.smul_snd, map_smul, Pi.smul_apply, (ink_lin hθ _).map_smul, (lin_model _ _).map_smul, smul_add]

omit hθ

lemma vet_cd (e : Book) {w : Scan θ} (ha : w.2.Fine)
    {k : ℕ} (hk : k + N θ ≤ depth θ) :
    ContDiffAt ℝ k (vet e) w := by
  have dle : k ≤ depth θ := by omega
  have s := cd_site.comp_contDiffAt w (n := k) contDiffAt_snd
  have hp := paper_cd (θ := θ) e.2
  have j := Jar.cd (n := N θ) (m := k) (x := site w.2) (hp.of_le (by exact_mod_cast hk)).contDiffAt
  have o : ContDiffAt ℝ k (fun z : Scan θ => oracle z.2) w :=
    ((oracle_cd ha).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp w contDiffAt_snd
  have c : ContDiffAt ℝ k (fun z : Scan θ => ink e z.2) w :=
    ((contDiffAt_const (c := e.1)).smul o).sub (cdReach s j rfl)
  exact ((hp.of_le (by exact_mod_cast dle)).comp_contDiffAt w contDiffAt_fst).add
    (Jar.cd_model c s contDiffAt_fst)

include hθ

lemma vet_diff (e : Book) {w : Scan θ} (ha : w.2.Fine) : DifferentiableAt ℝ (vet e) w := by
  have := enough hθ
  exact (vet_cd e ha (k := 1) (by omega)).differentiableAt (by simp)

section
variable [Engine] (hi : i.Motion T) (ht : t ∈ T)
include hi ht

lemma glimpse_jet :
    EqJet (N θ) (slice t i.lc) (glimpse (study i t)) (site (study i t)) := by
  have := cover hθ
  exact reads hθ (at_tip (by omega) hi.reg i ht) (hi.good _ ht)

/-- The corrected coefficients have the true jet, up to scalar. -/
lemma vet_jet (e : Book) :
    EqJet (N θ) (fun x => vet e (x, study i t)) (fun x => e.1 • slice t i.lc x) (site (study i t)) := by
  let a := study i t
  have jet := glimpse_jet hθ hi ht
  have hx : ContDiffAt ℝ (N θ) (paper θ e.2) (site a) := (page_cd hθ _).contDiffAt
  have hy : ContDiffAt ℝ (N θ) ((ink e a).model (site a)) (site a) :=
    Jar.cd_model contDiffAt_const contDiffAt_const contDiffAt_id
  have hz : ContDiffAt ℝ (N θ) (fun x => e.1 • slice t i.lc x) (site a) := (contDiffAt_const (c := e.1)).smul jet.left
  refine (Jar.eqJet_iff (hx.add hy) hz).mpr ?_
  rw [Jar.jar_smul, Jar.jar_add hx hy, Jar.jar_model, ink, oracle]
  rw [add_sub_cancel, jet.jar_eq]

variable {l m : Slice}
 (cl : ContDiff ℝ (depth θ) l)
 (hl : l =ᶠ[𝓝 (site (study i t))] slice t i.lc)
include cl hl

lemma ink_exact : ink (1, l) (study i t) = 0 := by
  rw [ink, oracle]
  dsimp only
  rw [one_smul, paper_id cl, Jar.jar_congr hl, (glimpse_jet hθ hi ht).jar_eq, sub_self]

lemma vet_exact (x) : vet (1, l) (x, study i t) = l x := by
  unfold vet; dsimp only
  rw [ink_exact hθ hi ht cl hl, paper_id cl, (lin_model _ _).map_zero, add_zero]

lemma vet_fd (hv : i.DMotion v T)
    (cm : ContDiff ℝ (depth θ) m)
    (hm : m =ᶠ[𝓝 (site (study i t))] slice t (i.dlc v)) (x) :
    fderiv ℝ (vet (1, l)) (x, study i t) (0, dstudy i v t) + vet (0, m) (x, study i t) = m x := by
  let a := study i t
  let y := site a
  let u (c : ℝ) := study (i + c • v) t
  have := enough hθ
  have := cover hθ
  have ha : a.Fine := hi.lens ht
  have eu : u 0 = a := by simp [u, a]
  have du : HasDerivAt u (dstudy i v t) 0 :=
    Input.lens_var (at_tip (by omega) hi.reg i ht) (at_tip (by omega) hv.reg i ht)
  let p c := site (u c)
  have ep : p 0 = y := congrArg site eu
  have dp : DifferentiableAt ℝ p 0 := (cd_site.differentiable one_ne_zero _).comp _ du.differentiableAt
  have cut : ContDiffAt ℝ (N θ + 1 : ℕ) (Function.uncurry (roll i v t)) (0, y) := by
    refine cd_roll (by exact_mod_cast (le_top : ((N θ : ℕ∞) + 1) ≤ ⊤)) ?_ (hi.good _ ht) ?_
    · simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using at_tip (k := (N θ + 1) + 2) (by omega) hi.reg i ht
    · simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using at_tip (k := (N θ + 1) + 2) (by omega) hv.reg i ht
  have hm' : m =ᶠ[𝓝 y] dots 0 (roll i v t) := by
    have e := dots_roll (at_tip (k := 2) (by omega) hi.reg i ht) (hi.good _ ht)
       (at_tip (k := 2) (by omega) hv.reg i ht)
    exact (hm.and e).mono fun z h => h.1.trans h.2.deriv.symm
  have ink0 : ink (1, l) (u 0) = 0 := by rw [eu]; exact ink_exact hθ hi ht cl hl
  have di : HasDerivAt (fun c => ink (1, l) (u c)) (jar (N θ) m y) 0 := by
    refine (moving_jar cut (l := l) (by rw [roll_zero]; exact hl) hm' dp ep).congr_of_eventuallyEq ?_
    have near : ∀ᶠ c in 𝓝 0, (u c).Fine :=
      du.continuousAt.eventually (by rw [eu]; exact local_eye ha)
    filter_upwards [near] with c hc
    unfold Lens.Fine u study at hc
    rw [Input.view_lens] at hc
    have r := reads hθ (at_tip (by omega) (hi.reg.add (hv.reg.smul c)) (i + c • v) ht) hc.good
    rw [ink, oracle]
    dsimp only
    rw [one_smul, paper_id cl]
    exact congrArg (· - _) r.jar_eq.symm
  have dx := (hasDerivAt_const (0 : ℝ) x).prodMk du
  have h := moving_model di ink0 dp ep x
  have he : HasDerivAt (fun c => vet (1, l) (x, u c)) ((jar (N θ) m y).model y x) 0 := h.const_add (paper θ l x)
  have dv := viaD (vet_diff hθ (1, l) (w := (x, a)) ha) dx (by simp [eu]) he
  change fderiv ℝ _ _ _ = _ at dv
  rw [dv, vet, ink]
  dsimp only
  rw [paper_id cm, zero_smul, zero_sub, (lin_model _ _).map_neg]
  exact add_add_neg_cancel'_right ..

end

/-! ## Corrected residual -/

omit hθ

lemma fdProd {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : E →L[ℝ] G →L[ℝ] H) {f : X → E} {g : X → G} {x} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v) :
    fderiv ℝ (fun y => b (f y) (g y)) x v =
    b (f x) (fderiv ℝ g x v) + b (fderiv ℝ f x v) (g x) :=
  congrArg (· v) ((b.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv

variable [Engine]

def fault (t cut o : ℝ) (p : Page) (e : Book) (w : Scan θ) : Ten ℝ :=
  LC.residL SymIx ℝ (vet e w) (loadJet hθ t cut o p w)

include hθ

lemma fault_ext (t cut o p w) :
    IsLinearMap ℝ (fun e => fault hθ t cut o p e w) where
  map_add e f := by unfold fault; rw [(vet_lin hθ w).map_add, map_add]; rfl
  map_smul c e := by unfold fault; rw [(vet_lin hθ w).map_smul, map_smul]; rfl

variable [LocatorAPI] [FlashAPI]

lemma fault_page (t cut o e) {w : Scan θ} (ha : w.2.Fine) :
    IsLinearMap ℝ (fun p => fault hθ t cut o p e w) := by
  obtain ⟨x, a⟩ := w
  exact (((LC.residL _ _ (vet e (x, a))).toLinearMap).comp ((load_linear hθ ha t cut o x).mk' _)).isLinear

lemma fault_diff (t cut o p e) {w : Scan θ} (ha : w.2.Fine) :
    DifferentiableAt ℝ (fault hθ t cut o p e) w :=
  ((LC.residL _ _).differentiableAt.comp w (vet_diff hθ e ha)).clm_apply
    ((cd_loadJet hθ ha t cut o p w.1).differentiableAt (by decide))

lemma fault_fd_ext (t cut o p) {w : Scan θ} (ha : w.2.Fine) :
    IsLinearMap ℝ (fun e => fderiv ℝ (fault hθ t cut o p e) w) :=
  lin_deriv _ _ (.of_forall (fault_ext hθ t cut o p)) (fun _ => fault_diff hθ _ _ _ _ _ ha)

lemma fault_fd_page (t cut o e) {w : Scan θ} (ha : w.2.Fine) :
    IsLinearMap ℝ (fun p => fderiv ℝ (fault hθ t cut o p e) w) :=
  lin_deriv _ _ ((continuousAt_snd.eventually (local_eye ha)).mono fun _ => fault_page hθ t cut o e)
   (fun _ => fault_diff hθ _ _ _ _ _ ha)

variable (hi : i.Motion T) (ht : t ∈ T) {l m : Slice}
 (cl : ContDiff ℝ (depth θ) l) (hl : l =ᶠ[𝓝 (site (study i t))] slice t i.lc)
include hi ht cl hl

omit [LocatorAPI] [FlashAPI] in
lemma fault_eq (cut o p x) : fault hθ t cut o p (1, l) (x, study i t) =
    (l x).resid (loadJet hθ t cut o p (x, study i t)) := by
  rw [fault, vet_exact hθ hi ht cl hl]; rfl

lemma dfault_eq (hv : i.DMotion v T)
    (cm : ContDiff ℝ (depth θ) m) (hm : m =ᶠ[𝓝 (site (study i t))] slice t (i.dlc v))
    (cut o p x) :
    let w : Scan θ := (x, study i t)
    let d : Scan θ := (0, dstudy i v t)
    fderiv ℝ (fault hθ t cut o p (1, l)) w d + fault hθ t cut o p (0, m) w =
    (l x).resid (fderiv ℝ (loadJet hθ t cut o p) w d) + (m x).resid (loadJet hθ t cut o p w) := by
  have ha : (study i t).Fine := hi.lens ht
  dsimp only
  unfold fault
  rw [fdProd _ (vet_diff hθ _ (w := (x, study i t)) ha) ((cd_loadJet hθ ha t cut o p x).differentiableAt (by decide)),
    vet_exact hθ hi ht cl hl, add_assoc, ← _root_.add_apply, ← map_add,
    vet_fd hθ hi ht cl hl hv cm hm]
  rfl

end

/-! ## FD interpolation

Arbitrary derivatives admit crude bounds by the weighted emitter estimates.
Combine with pointwise residual bounds by interpolation; here we reduce to
those pointwise bounds.
-/

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.UPar

open scoped SmoothBranching.Weyl.Fast Quick

variable {θ : Turf}

open SmoothBranching.Ultra.Budget (base)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
 {b : Budget} {k n : ℕ} {A : Hy ℝ}

lemma flowThrough {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E} {y : Hy F}
    (hf : JetAt b k 1 f x) (hg : JetAt b k A g y) (he : Ev (f x = y)) :
    JetAt b k A (fun z => g (f z)) x :=
  hf.comp_left (hg.congr_point (he.mono (fun h => h.symm))) (.const _)

lemma ns_partial {f : Hy (E → F → G)} {z : Hy (E × F)}
    (hf : JetAt b (k + 1) A (Function.uncurry f) z) (v : F) :
    JetAt b k A (fun z => fderiv ℝ (f z.1) z.2 v) z := by
  refine (((hf.fderiv.clm_apply_const (c := ((0 : E), v)) (.const _)).mono (.mul_left .rfl .rfl))).congr ?_
  filter_upwards [hf.cd] with _ h
  filter_upwards [h.eventually (by simp)] with x hx
  have hy := ((hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id _))
  have e := ((hx.differentiableAt (by simp)).hasFDerivAt.comp x.2 hy).fderiv
  exact congrArg (· v) e

lemma ns_unit {f : Hy (E → V 4 → F)} {z : Hy (E × V 4)}
    (hf : JetAt b (k + 1) A (Function.uncurry f) z) (i) :
    JetAt b k A (Function.uncurry (fun x => pd i (f x))) z :=
  ns_partial hf (Pi.single i 1)

lemma ns_j2 {f : Hy (E → V 4 → F)} {z : Hy (E × V 4)}
    (hf : JetAt b (k + 2) A (Function.uncurry f) z) :
    JetAt b k A (fun z => j2 (f z.1) z.2) z :=
  (.prodMk
   (.prodMk
    (hf.of_le (.of_forall (by omega)))
    (.pi fun i => (ns_unit (k := k + 1) hf i).of_le (.of_forall (by omega))))
   (.pi fun i => .pi fun j => ns_unit (ns_unit hf j) i))

variable (hθ : θ.Valid)

lemma zero_time [Engine] (t cut o p) :
    loadJet hθ t cut o p = loadJet hθ 0 cut (o - t) p := by
  funext w
  unfold loadJet probe
  rw [show tx t w.1 = tx t 0 + tx 0 w.1 by rw [← tx_add]; simp, ← j2_shift_arg]
  congr 2
  funext z
  simp [flash, sp_add, pathProbe, ← sub_sub]

lemma ns_probe [Engine] [LocatorAPI] {f : Hy (Sample θ → E)} {w : Hy (Scan θ)} {w0}
    (hw : Near (𝓝 w0) w) (ha : w0.2.Fine)
    (hf : JetAt b (k + 2) A f (tx 0 w.1, w.2.view)) :
    JetAt b k A (probe hθ 0 f) w := by
  let m (w : Scan θ) := (w.2, tx 0 w.1)
  have c : ContDiffAt ℝ ∞ m w0 := contDiffAt_snd.prodMk (contDiffAt_const.tx contDiffAt_fst)
  have p := flowThrough (.of_near ((cd_pathProbe hθ ha 0 w0.1).of_le (le_smooth _)) (hw.map_nhds c.continuousAt)) hf (.of_forall (pathProbe_here ..))
  have j := ns_j2 (f := fun a z => f (pathProbe hθ 0 a z)) p
  have h := flowThrough (.of_near (c.of_le (le_smooth _)) hw) j (.of_forall rfl)
  exact h

def SumView (w : Hy (Scan θ)) : Prop := ∃ w0, w0.2.Fine ∧ Near (𝓝 w0) w

variable {w : Hy (Scan θ)}
lemma SumView.good (h : SumView w) : Ev (w.2.Fine) := by
  obtain ⟨x, hx, hn⟩ := h
  exact hn.snd.ev (local_eye hx)

variable {cut R : ℝ} {o t : Hy ℝ} {p : Hy Page}

lemma jet_load [Engine] [LocatorAPI] [TransportAPI]
    (hw : SumView w) (hc : 0 < cut) (hR : 0 < R) (hp : Ev (Page.In R p))
    (hk : k + 2 + 2 * width θ + θ.L ≤ n) :
    JetAt base k
    (Real.exp ((↑(k + 2 : ℕ) + 0.01 - w.2.r.m) * ((o - t) * w.2.r.κ)) * size n p)
    (loadJet hθ t cut o p) w := by
  refine JetAt.congr (f := loadJet hθ 0 cut (o - t) p) ?_ (.of_forall (by intro; rw [zero_time hθ t]))
  obtain ⟨x, hx, hn⟩ := hw
  have he := hn.snd.ev (local_eye hx)
  refine ns_probe hθ hn hx ⟨?_, ?_⟩
  · exact he.mono (fun h => (cd_flash hθ _ _ _ h).of_le (le_smooth _))
  change x.2.view.Fine at hx
  have hv : Near (𝓝 x.2.view) w.2.view :=
   hn.snd.map_nhds Lens.viewL.continuous.continuousAt
  obtain ⟨s, ⟨hn, hs⟩, hx⟩ := (compact_basis_nhds _).mem_iff.mp hx.eventually
  obtain ⟨C, -, h⟩ := weighted_flash hθ hc hR hs (fun _ h => hx h) (q := 0) hk
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero] at h
  apply Budget.Bound.trans _ (.mul_left (.const C) .rfl)
  apply Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
  filter_upwards [hp, hv.ev (show ∀ᶠ x in _, x ∈ s from hn)] with _ hp hv
  simpa only [Sample.delay, tx_zero, sub_zero] using! h (tx 0 w.1, w.2.view) hv (o - t) _ hp _ le_rfl

lemma linearCost {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ F]
    {l : E → F → G} (hl : ∀ a, IsLinearMap ℝ (l a))
    {a} (hc : ContDiffAt ℝ ∞ (Function.uncurry l) (a, 0))
    {f : Hy (X → E)} {g : Hy (X → F)} {x : Hy X}
    (hv : Near (𝓝 a) (f x))
    (hf : JetAt b k 1 f x) (hg : JetAt b k A g x) :
    JetAt b k A (fun z => l (f z) (g z)) x := by
  let u (a : E) := ((hl a).mk' _).toContinuousLinearMap
  have h : ContDiffAt ℝ ∞ u a := by
   refine (hc.fderiv (g := fun _ => 0) contDiffAt_const le_rfl).congr_of_eventuallyEq ?_
   exact .of_forall fun z => (u z).hasFDerivAt.fderiv.symm
  have m := hf.comp_left (.of_near (h.of_le (le_smooth _)) hv) (.const _)
  exact (m.clm_apply hg (.const _)).mono (.mul_left .rfl .rfl)

lemma ns_jar {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : Hy ((ι → ℝ) → E)} {x : Hy (ι → ℝ)}
    (hf : JetAt b (k + n) A f x) :
    JetAt b k A (jar n f) x :=
  .pi fun s => .pds s.val.toList (hf.of_le (.of_forall (by
   rw [Multiset.length_toList]
   exact Nat.add_le_add_left (Taylor.mem_through.mp s.property) _)))

structure Thin (θ : Turf) (b : Budget) (e : Hy Book) (A : Hy ℝ) : Prop where
  cash : e.1 ≲[b] A
  text : ∀ x : Hy (V 3), JetAt b (depth θ) A (paper θ e.2) x

variable {e : Hy Book}

lemma jet_vet (hw : SumView w) (he : Thin θ b e A)
    (hk : k + N θ ≤ depth θ) :
    JetAt b k A (vet e) w := by
  obtain ⟨x, hx, hn⟩ := hw
  have j := JetAt.id (b := b) (k := k) (b.of_bound (near_bound hn.norm))
  have r := j.snd.comp_left (.of_near ((oracle_cd hx).of_le (le_smooth k)) hn.snd) (.const _)
  have s := j.snd.comp_left (.of_near cd_site.contDiffAt hn.snd) (.const _)
  have q := s.comp_left (ns_jar (n := N θ) ((he.text _).of_le (.of_forall hk))) (.const _)
  have i : JetAt b k A (fun w => ink e w.2) w := ((r.const_smul he.cash).mono (.mul_right .rfl .rfl)).sub q
  have n := (hn.snd.map_nhds (cd_site (k := ∞)).continuous.continuousAt).prodMk hn.fst
  have m := linearCost (l := fun (p : V 3 × V 3) (i : Jar (Fin 3) (N θ) Lead) => i.model p.1 p.2) (x := w) (f := fun (z : Scan θ) => (site z.2, z.1))
   (fun p => lin_model p.1 p.2)
   (by unfold Function.uncurry; exact Jar.cd_model contDiffAt_snd contDiffAt_fst.fst contDiffAt_fst.snd)
   n (s.prodMk j.fst) i
  exact (j.fst.comp_left ((he.text _).of_le (.of_forall (by omega))) (.const _)).add m

def fee (θ : Turf) (T q : ℝ) := Real.exp (-q * (T / θ.S))

lemma fee_pos (θ : Turf) (T q) : 0 < fee θ T q := Real.exp_pos _
lemma fee_add (θ : Turf) (T p q) : fee θ T (p + q) = fee θ T p * fee θ T q := by
  unfold fee
  rw [← Real.exp_add]
  ring_nf

include hθ
lemma goodS : 1000 ≤ (θ.S : ℝ) := by upar at hθ.tower

lemma d_fee (r : Rates) (o t p : ℝ) :
    r.d o t ^ p = fee θ (o - t) (p * (θ.S * r.κ)) := by
  have := goodS hθ
  rw [Rates.d_eq, fee]
  have : 0 < (θ.S : ℝ) := by linarith
  rw [← Real.exp_mul]
  congr 1
  field_simp
  ring

lemma nearFee {r : Rates} (hr : Bright θ r) {p : ℝ} (hp : |p| ≤ 5 * θ.S) :
    |p * (θ.S * r.κ) - p| ≤ 10 := by
  have := goodS hθ
  have a : (θ.S : ℝ) - 1 ≤ r.κ⁻¹ := by linarith [hr.κ_bounds_inv.1]
  have b := (le_div_iff₀ hr.valid.κ_pos).mp (a.trans_eq (one_div _).symm)
  have c : r.κ ≤ 1 := le_trans (le_mul_of_one_le_left hr.valid.κ_pos.le (by linarith)) b
  rw [← mul_sub_one, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.κ_lower)]
  calc
    _ ≤ 5 * θ.S * r.κ := mul_le_mul hp (by linarith) (sub_nonneg.mpr hr.κ_lower) (by positivity)
    _ ≤ 10 := by linarith

variable {T : Hy ℝ}
lemma Late.fee_order (ht : Late T) {p q : Hy ℝ} {x y : ℝ}
    (hx : Near (𝓝 x) p) (hy : Near (𝓝 y) q) (he : Ev (q ≤ p)) :
    fee θ T p ≲[b] fee θ T q := by
  have := goodS hθ
  have h : Late (T / (θ.S : ℝ)) := ht.mul (Near.const _) (inv_pos.mpr (by linarith))
  exact b.of_bound (h.compare hx.neg hy.neg (he.mono (fun h => neg_le_neg h)))

lemma Late.fee_fixed (ht : Late T) {p q : ℝ} (he : q ≤ p) :
    fee θ T p ≲[b] fee θ T q :=
  ht.fee_order hθ (Near.const _) (Near.const _) (.of_forall he)

lemma Late.access (ht : Late (o - t)) {r : Hy Rates} {p : Hy ℝ} {q : ℝ} (hr : Ev (Bright θ r))
    (hp : Ev (|p| ≤ 5 * θ.S)) :
    (Ev (q + 10 ≤ p) → r.d o t ^ p ≲[b] fee θ (o - t) q) ∧
    (Ev (p + 10 ≤ q) → fee θ (o - t) q ≲[b] r.d o t ^ p) := by
  let u : Hy ℝ := p * (θ.S * r.κ)
  have h : Ev (|u - p| ≤ 10) := (hr.and hp).mono (fun h => nearFee hθ h.1 h.2)
  obtain ⟨x, hx⟩ := exists_near_of_norm_le (show Ev (‖u‖ ≤ 5 * θ.S + 10) by
    filter_upwards [h, hp] with _ h hp; rw [Real.norm_eq_abs, abs_le]; rw [abs_le] at h hp; constructor <;> linarith)
  constructor
  · intro he
    have h1 : Ev (q ≤ u) := by filter_upwards [h, he] with _ h he; linarith [(abs_le.mp h).1]
    exact .trans (.of_ev_eq (.of_forall (d_fee hθ ..))) (ht.fee_order hθ hx (Near.const _) h1)
  · intro he
    have h1 : Ev (u ≤ q) := by filter_upwards [h, he] with _ h he; linarith [(abs_le.mp h).2]
    exact .trans (ht.fee_order hθ (Near.const _) hx h1) (.of_ev_eq (.of_forall (d_fee hθ ..).symm))

omit hθ in
lemma SumView.cone (h : SumView w) : InterpCone b SumView w 1 := by
  obtain ⟨x, hx, hn⟩ := h
  obtain ⟨r, hr, hw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (continuousAt_snd.eventually (local_eye hx) : ∀ᶠ y in 𝓝 x, y.2.Fine)
  have hz : Ev (w ∈ Metric.closedBall x r) := hn.ev (Metric.closedBall_mem_nhds x hr)
  refine ((InterpCone.of_closedBall hz).scale (b.of_bound (near_unit (Near.const r) hr.ne'))).mono ?_
  intro y hy
  obtain ⟨z, hz, hn⟩ := (isCompact_closedBall x r).exists_near hy
  exact ⟨z, hw hz, hn⟩

variable [Engine] [LocatorAPI] [TransportAPI]

lemma coarse_load (hw : SumView w) (hc : 0 < cut) (hR : 0 < R) (hp : Ev (Page.In R p)) (ht : Late (o - t))
    (hk : k ≤ 4 * θ.S) :
    JetAt b k (fee θ (o - t) ((θ.S : ℝ) - k - 20) * size (θ.S ^ 4) p) (loadJet hθ t cut o p) w := by
  have hk' : k + 2 + 2 * width θ + θ.L ≤ θ.S ^ 4 := by unfold width N; upar at hθ.tower [hk]
  let r : Hy Rates := w.2.r
  have hr : Ev (Bright θ r) := hw.good.mono (fun h => h.bright)
  let u : Hy ℝ := r.m - k - 2.01
  have hr' : Ev (|u| ≤ 5 * θ.S ∧ (θ.S : ℝ) - k - 20 + 10 ≤ u) := by
    have h : (k : ℝ) ≤ 4 * θ.S := by exact_mod_cast hk
    filter_upwards [hr] with _ hr
    rw [abs_le]
    unfold u
    have := hr.m_bounds
    have := goodS hθ
    constructor
    · constructor <;> linarith
    · linarith
  refine ((jet_load hθ hw hc hR hp hk').mono_budget b.base_le).mono (.mul ?_ .rfl)
  refine .trans (.of_ev_eq ?_) ((ht.access hθ hr hr'.left).1 hr'.right)
  apply Ev.of_forall
  intro
  rw [Rates.d_eq, ← Real.exp_mul]
  congr 1
  unfold u r
  push_cast
  ring

def seek (θ : Turf) := 2 * θ.B + 10
def extra (θ : Turf) : ℝ := 0.3 * burst θ

/-- The FD interpolation step for the corrected residual. -/
lemma fault_interp
    (hc : 0 < cut) (hR : 0 < R) (hp : Ev (Page.In R p)) (ht : Late (o - t)) (he : Thin θ b e A)
    (value : ∀ w : Hy (Scan θ), SumView w → ‖fault hθ t cut o p e w‖ ≲[b]
      A * (fee θ (o - t) (θ.S + 0.8 * burst θ) * size (θ.S ^ 4) p))
    (hw : SumView w) :
    JetAt b (seek θ) (A * (fee θ (o - t) (θ.S + extra θ) * size (θ.S ^ 4) p)) (fault hθ t cut o p e) w := by
  let T : Hy ℝ := o - t
  let k := 2 * seek θ
  let g : ℝ := θ.S - k - 20
  let a : Hy ℝ := A * (fee θ T g * size (θ.S ^ 4) p)
  have j : ∀ w : Hy (Scan θ), SumView w → JetAt b k a (fault hθ t cut o p e) w := by
    intro w hw
    have h1 := jet_vet hw he (k := k) (by unfold k seek depth N; upar at hθ.tower)
    have h2 := coarse_load (b := b) hθ hw hc hR hp ht (k := k) (by unfold k seek; upar at hθ.tower)
    have h := JetAt.bilinear (LC.residL _ _) h1 h2 (.const _)
    exact h
  let d := 0.8 * burst θ
  let f : Hy ℝ := fee θ T d
  have seq (u : ℝ) : Ev (a * fee θ T u = A * (fee θ T (g + u) * size (θ.S ^ 4) p)) := by
    apply Ev.of_forall; intro; unfold a; rw [fee_add, mul_assoc, mul_right_comm (fee θ T g)]
  have v : ∀ w : Hy (Scan θ), SumView w → ‖fault hθ t cut o p e w‖ ≲[b] a * f := by
    intro w hw
    refine (value w hw).trans (.trans ?_ (.of_ev_eq ((seq d).mono (fun h => h.symm))))
    exact .mul .rfl (.mul (ht.fee_fixed hθ (by unfold g d; linarith [show (0 : ℝ) ≤ k by positivity])) .rfl)
  have r : JetAt b (seek θ) (a * f ^ (0.5 : ℝ)) (fault hθ t cut o p e) w :=
    hw.cone.jet_gain (.const _) v j (.of_forall (fee_pos ..).le) (.of_forall (by norm_num)) (.of_forall (by norm_num))
     (.of_forall (by unfold k; push_cast; exact le_of_eq (by ring)))
  have h : θ.S + extra θ ≤ g + d * 0.5 := by unfold extra g d k seek burst N; upar at hθ.tower
  refine r.mono (.trans (.of_ev_eq ?_) (.trans (.of_ev_eq (seq (d * 0.5))) (.mul .rfl (.mul (ht.fee_fixed hθ h) .rfl))))
  apply Ev.of_forall
  intro
  unfold f fee
  rw [← Real.exp_mul, mul_right_comm (-d), neg_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build
