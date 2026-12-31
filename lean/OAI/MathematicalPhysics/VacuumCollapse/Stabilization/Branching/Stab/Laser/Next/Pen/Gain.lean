module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.PatrolSlice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNextJoints

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Pen

open scoped Names

open_stabilization_methods

/-!
# High energy estimate by prolongation

In nonlinear continuation, compare two fields whose local residuals
are close. Upgrade low-order control of their difference (first
derivatives in slice L²) to uniform control up to high orders.
See `Propagate.concludes` for the result. We rely here on favorable
geometry only through a particular linear estimate `Endpoint` for
*differentiated* systems (including the damping terms, see `Slots`).
There is no loss at each prolongation, allowing us to obtain
uniform **scaled** jet differences with a loss like the fifth power
of frequency independent of the order.

Main ingredients:

* Carefully matched pair estimates on jets: `Wig`, `Pair`.
* Filter on (point, cost) for propagating the estimates with L²
  allowance: `test`.
* Linear prolongation: `Armor`, `Face`, `Vertex`, `gain`.
* Nonlinear: `Propagate`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.WJ SmoothBranching.WJ Branching.Ultra SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow

/-! ## Paired jets

Estimate fields in scaled jets and, critically, *differences* in
scaled jets when only **one** of the fields is uniformly controlled
through the high order. For products the number of low orders
uniformly controlled must be sufficient so each Leibniz term admits
a good choice of expansion of its difference.

All pointwise: in applying the estimate the majorant for the difference
may be known to be small in L² but not uniformly small. The same majorant,
up to standard factors, propagates through all the pointwise calculus.

* `Wig` is an alternative API for `SharpAt`, tuned to this application.
* `Pair` is for differences. See in particular `Pair.product`,
  `Pair.smooth`.
-/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P a b : Hy ℝ} {m n : ℕ} {x : Hy Sp}
  {f g : Hy (Sp → E)}

def Wig (P : Hy ℝ) (x : Hy Sp) (n : ℕ) (a : Hy ℝ) (f : Hy (Sp → E)) :=
  SharpAt P n a f x

namespace Wig

lemma lower (h : Wig P x n a f) (le : m ≤ n) : Wig P x m a f :=
  SharpAt.lower h le

lemma mono (h : Wig P x n a f) (le : a ≲ b) : Wig P x n b f :=
  SharpAt.enlarge h le

lemma val (h : Wig P x n a f) : ‖f x‖ ≲ a := SharpAt.value h

lemma germ (h : Wig P x n a f) (he : Ev (f =ᶠ[𝓝 x] g)) : Wig P x n a g :=
  SharpAt.germ h he

lemma congr (h : Wig P x n a f) (he : Ev (f = g)) : Wig P x n a g :=
  h.germ (he.mono fun hh => hh ▸ .rfl)

lemma cd (h : Wig P x n a f) (hP : Ev (1 ≤ P)) : Ev (ContDiffAt ℝ n f x) :=
  (SharpAt.to_jet h hP).cd

lemma add (h : Wig P x n a f) (k : Wig P x n a g) : Wig P x n a (f + g) :=
  JetAt.add h k

lemma sub (h : Wig P x n a f) (k : Wig P x n a g) : Wig P x n a (f - g) :=
  JetAt.sub h k

lemma zero : Wig P x n a (0 : Hy (Sp → E)) := JetAt.zero

lemma const {c : Hy E} (h : ‖c‖ ≲ a) : Wig P x n a (fun _ => c) :=
  JetAt.const (Budget.bound_base.mpr h)

lemma scale (h : Wig P x n a f) (r : Hy ℝ) : Wig P x n (r * a) (r • f) :=
  JetAt.const_smul h .rfl

lemma bilinear {g : Hy (Sp → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Wig P x n a f) (hg : Wig P x n b g) :
    Wig P x n (a * b) (fun z => L (f z) (g z)) :=
  JetAt.bilinear L hf hg (.const n)

lemma map (L : E →L[ℝ] F) (h : Wig P x n a f) : Wig P x n a (L ∘ f) :=
  JetAt.map L h

lemma smooth [ProperSpace E] {H : E → F} (h : Wig P x n 1 f) (s : ContDiff ℝ ∞ H) :
    Wig P x n 1 (H ∘ f) :=
  JetAt.standard_comp_base h (s.of_le (WithTop.coe_le_coe.mpr le_top))

lemma fst {f : Hy (Sp → E × F)} (h : Wig P x n a f) :
    Wig P x n a (fun z => (f z).1) :=
  JetAt.fst h

lemma snd {f : Hy (Sp → E × F)} (h : Wig P x n a f) :
    Wig P x n a (fun z => (f z).2) :=
  JetAt.snd h

lemma prod {g : Hy (Sp → F)} (h : Wig P x n a f) (k : Wig P x n a g) :
    Wig P x n a (fun z => (f z, g z)) :=
  JetAt.prodMk h k

lemma pi {ι : Type} [Fintype ι] {g : Hy (Sp → ι → E)}
    (h : ∀ i, Wig P x n a (fun z => g z i)) : Wig P x n a g :=
  JetAt.pi h

lemma app {ι : Type} [Fintype ι] {g : Hy (Sp → ι → E)}
    (h : Wig P x n a g) (i : ι) : Wig P x n a (fun z => g z i) :=
  JetAt.apply h i

lemma d (h : Wig P x (n+1) a f) (i : Fin 4) :
    Wig P x n a (P⁻¹ • pd i f) :=
  JetAt.map (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : Sp))
    (SharpAt.deriv_small h)

lemma dg (h : Wig P x (n+1) a f) : Wig P x n a (P⁻¹ • grad f) :=
  pi h.d

lemma diff (h : Wig P x (n+1) a f) (hP : Ev (1 ≤ P)) :
    Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) := by
  filter_upwards [h.cd hP] with _ h
  exact (h.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)

lemma init (hc : Ev (ContDiffAt ℝ 0 f x)) (hv : ‖f x‖ ≲ a) :
    Wig P x 0 a f := by
  refine JetAt.of_order_zero ?_ (Budget.bound_base.mpr (by simpa using hv))
  filter_upwards [hc] with _ h
  exact ContDiffAt.comp 0 (by simpa using h) (contDiffAt_const.add
    ((contDiffAt_const (c := P⁻¹)).smul contDiffAt_id))

lemma step (hc : Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)) (hv : ‖f x‖ ≲ a)
    (hd : ∀ i, Wig P x n a (P⁻¹ • pd i f)) : Wig P x (n+1) a f := by
  let L (i : Fin 4) : E →L[ℝ] Sp →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.proj i)
  have h (i) : AtCost n a (fun y => L i (P⁻¹ • pd i f (x + P⁻¹ • y))) 0 :=
    (hd i).map (L i)
  refine JetAt.of_hasFDerivAt (JetAt.sum (s := Finset.univ) fun i _ => h i)
    (Budget.bound_base.mpr (by simpa using hv)) ?_
  filter_upwards [hc] with _ h
  have H (z : Sp) : DifferentiableAt ℝ (fun y => x + P⁻¹ • y) z :=
    differentiableAt_const _ |>.add (differentiableAt_const P⁻¹ |>.smul differentiableAt_id)
  filter_upwards [(show Tendsto (fun y : Sp => x + P⁻¹ • y) (𝓝 0) (𝓝 x) by
    simpa using (H 0).continuousAt.tendsto).eventually h] with z hz
  convert! (hz.comp z (H z)).hasFDerivAt using 1
  ext v
  rw [Function.comp_def, fderiv_comp_smul (f := fun y => f (x + y)), fderiv_comp_add_left,
    smul_apply, fderiv_apply_eq_sum_pd,
    sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm (v i) _ _

lemma pd_full (h : Wig P x (n+1) a f) (hP : Ev (1 ≤ P)) (i) :
    Wig P x n (P * a) (pd i f) :=
  JetAt.map (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : Sp))
    (SharpAt.deriv h hP)

variable {Q : Hy ℝ}

lemma widen (h : Wig P x n a f) (hP : Ev (1 ≤ P)) (hQ : P ≲ Q) : Wig Q x n a f := by
  induction n generalizing a f with
  | zero =>
      exact init (by simpa only [Nat.cast_zero] using h.cd hP) h.val
  | succ n ih =>
      exact step (h.diff hP) h.val fun i =>
        ((ih (h.pd_full hP i)).scale _).mono (by ugrow [hQ])

lemma stretch (h : Wig P x n a f) (hP : Ev (1 ≤ P)) (hQ : P ≲ Q)
    (hv : ‖f x‖ ≲ b) (hcost : Q⁻¹ * (P * a) ≲ b) : Wig Q x n b f := by
  cases n with
  | zero => exact init (by simpa only [Nat.cast_zero] using h.cd hP) hv
  | succ n =>
      exact step (h.diff hP) hv fun i =>
        (((h.pd_full hP i).widen hP hQ).scale _).mono hcost

lemma gap_step
    (hc : Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z))
    (hv : Wig P x 0 a (g - f))
    (hd : ∀ i, Wig P x n a (P⁻¹ • pd i g - P⁻¹ • pd i f)) :
    Wig P x (n+1) a (g - f) := by
  refine step (hc.mono fun h => h.mono fun _ k => k.2.sub k.1) hv.val fun i => (hd i).germ ?_
  filter_upwards [hc] with _ h
  filter_upwards [h] with z hz
  simp only [Pi.sub_apply, Pi.smul_apply, pd_sub hz.2 hz.1, smul_sub]

end Wig

/-- Through `n`, unit cost on the left and cost `a` on the difference.
Also unit cost on the right through `r` (possibly negative, meaning
no additional assumption). -/
structure Pair (P : Hy ℝ) (x : Hy Sp) (n : ℕ) (r : ℤ) (a : Hy ℝ)
    (f g : Hy (Sp → E)) : Prop where
  left : Wig P x n 1 f
  right : ∀ m : ℕ, (m : ℤ) ≤ r → Wig P x m 1 g
  gap : Wig P x n a (g - f)

namespace Pair

variable {r s : ℤ}

lemma mono (h : Pair P x n r a f g) (le : a ≲ b) :
    Pair P x n r b f g :=
  ⟨h.left, h.right, h.gap.mono le⟩

lemma lower (h : Pair P x n r a f g) (le : m ≤ n) :
    Pair P x m r a f g :=
  ⟨h.left.lower le, h.right, h.gap.lower le⟩

lemma drop (h : Pair P x n r a f g) (le : s ≤ r) :
    Pair P x n s a f g :=
  ⟨h.left, fun m hm => h.right m (hm.trans le), h.gap⟩

lemma germ {f' g' : Hy (Sp → E)} (h : Pair P x n r a f g)
    (he : Ev (f =ᶠ[𝓝 x] f')) (he' : Ev (g =ᶠ[𝓝 x] g')) : Pair P x n r a f' g' :=
  ⟨h.left.germ he, fun m hm => (h.right m hm).germ he',
    h.gap.germ ((he'.and he).mono fun v => v.1.sub v.2)⟩

lemma map (L : E →L[ℝ] F) (h : Pair P x n r a f g) :
    Pair P x n r a (L ∘ f) (L ∘ g) :=
  ⟨h.left.map L, fun m hm => (h.right m hm).map L,
    (h.gap.map L).congr (.of_forall (funext fun _ => map_sub ..))⟩

lemma prod {u v : Hy (Sp → F)} (h : Pair P x n r a f g) (k : Pair P x n r a u v) :
    Pair P x n r a (fun z => (f z, u z)) (fun z => (g z, v z)) :=
  ⟨h.left.prod k.left, fun m hm => (h.right m hm).prod (k.right m hm), h.gap.prod k.gap⟩

lemma diff (h : Pair P x (n+1) r a f g) (hP : Ev (1 ≤ P)) :
    Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z) := by
  filter_upwards [h.left.diff hP, h.gap.diff hP] with _ hf hd
  filter_upwards [hf, hd] with z h k
  exact ⟨h, by simpa using k.add h⟩

lemma d (h : Pair P x (n+1) r a f g) (hP : Ev (1 ≤ P)) (i) :
    Pair P x n (r-1) a (P⁻¹ • pd i f) (P⁻¹ • pd i g) := by
  refine ⟨h.left.d i, fun m hm => (h.right (m+1) (by omega)).d i,
    (h.gap.d i).germ ?_⟩
  filter_upwards [h.diff hP] with _ k
  filter_upwards [k] with z hz
  simp only [Pi.smul_apply, pd_sub hz.2 hz.1, smul_sub, Pi.sub_apply]

lemma fst {f g : Hy (Sp → E × F)} (h : Pair P x n r a f g) :
    Pair P x n r a (fun y => (f y).1) (fun y => (g y).1) :=
  h.map (ContinuousLinearMap.fst ℝ E F)

lemma snd {f g : Hy (Sp → E × F)} (h : Pair P x n r a f g) :
    Pair P x n r a (fun y => (f y).2) (fun y => (g y).2) :=
  h.map (ContinuousLinearMap.snd ℝ E F)

lemma pi {ι : Type} [Fintype ι] {f g : Hy (Sp → ι → E)}
    (h : ∀ i, Pair P x n r a (fun z => f z i) (fun z => g z i)) :
    Pair P x n r a f g :=
  ⟨.pi fun i => (h i).left, fun m hm => .pi fun i => (h i).right m hm,
    .pi fun i => (h i).gap⟩

lemma dg (h : Pair P x (n+1) r a f g) (hP : Ev (1 ≤ P)) :
    Pair P x n (r-1) a (P⁻¹ • grad f) (P⁻¹ • grad g) :=
  .pi (h.d hP)

section Product

variable {u v : Hy (Sp → F)} (L : E →L[ℝ] F →L[ℝ] G)

private lemma product_zero (h : Pair P x 0 r a f g) (k : Pair P x 0 s a u v)
    (hadd : -1 ≤ r + s) :
    Wig P x 0 a ((fun z => L (g z) (v z)) - (fun z => L (f z) (u z))) := by
  rcases show 0 ≤ r ∨ 0 ≤ s by omega with hr | hs
  · have t := Wig.bilinear L (h.right 0 hr) k.gap
    have b := Wig.bilinear L h.gap k.left
    simp only [one_mul, mul_one] at t b
    exact (t.add b).congr (.of_forall (funext fun _ => by simp))
  · have t := Wig.bilinear L h.gap (k.right 0 hs)
    have b := Wig.bilinear L h.left k.gap
    simp only [one_mul, mul_one] at t b
    exact (t.add b).congr (.of_forall (funext fun _ => by simp))

/-- Product difference: e.g. for cutoff total order `n`, if the
right states are each bounded through the halfway mark. Also works
when one has very few bounded derivatives and the other has many. -/
lemma product (h : Pair P x n r a f g) (k : Pair P x n s a u v)
    (hP : Ev (1 ≤ P)) (hadd : (n:ℤ) - 1 ≤ r + s) :
    Wig P x n a ((fun z => L (g z) (v z)) - (fun z => L (f z) (u z))) := by
  induction n generalizing r s f g u v with
  | zero => exact product_zero L h k hadd
  | succ n ih =>
    have hd := (h.diff hP).and (k.diff hP)
    refine Wig.gap_step ?_ (product_zero L (h.lower (Nat.zero_le _))
      (k.lower (Nat.zero_le _)) (by omega)) ?_
    · filter_upwards [hd] with _ t
      filter_upwards [t.1, t.2] with z a b
      exact ⟨(L.differentiableAt.comp _ a.1).clm_apply b.1,
        (L.differentiableAt.comp _ a.2).clm_apply b.2⟩
    intro i
    refine ((ih (h.d hP i) (k.lower n.le_succ) (by omega)).add
      (ih (h.lower n.le_succ) (k.d hP i) (by omega))).germ ?_
    filter_upwards [hd] with _ t
    filter_upwards [t.1, t.2] with z a b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, map_smul, smul_apply,
      pd_bilinear L a.1 b.1, pd_bilinear L a.2 b.2, smul_add]
    abel

end Product

section Smooth

variable [ProperSpace E] [CompleteSpace F] {H : E → F}

private lemma smooth_zero (h : Pair P x 0 r a f g) (hr : 0 ≤ r) (s : ContDiff ℝ ∞ H) :
    Wig P x 0 a (H ∘ g - H ∘ f) :=
  JetAt.lip_base (h.right 0 hr) h.left h.gap (s.of_le (WithTop.coe_le_coe.mpr le_top))

private lemma smooth_gap (h : Pair P x n r a f g)
    (hP : Ev (1 ≤ P)) (hr : (n:ℤ) - 1 ≤ 2 * r) (s : ContDiff ℝ ∞ H) :
    Wig P x n a (H ∘ g - H ∘ f) := by
  induction n generalizing F with
  | zero => exact smooth_zero h (by omega) s
  | succ n ih =>
    have d := s.differentiable (by simp)
    have dh := h.diff hP
    refine Wig.gap_step
      (dh.mono fun k => k.mono fun _ t => ⟨(d _).comp _ t.1, (d _).comp _ t.2⟩)
      (smooth_zero (h.lower (Nat.zero_le _)) (by omega) s) ?_
    have l := h.lower n.le_succ
    have s' : ContDiff ℝ ∞ (fderiv ℝ H) := s.fderiv_right (by simp)
    have p : Pair P x n r a (fderiv ℝ H ∘ f) (fderiv ℝ H ∘ g) :=
      ⟨l.left.smooth s', fun m hm => (l.right m hm).smooth s', ih l (by omega) s'⟩
    intro i
    refine (product (.id ℝ _) p (h.d hP i) hP (by omega)).germ ?_
    filter_upwards [dh] with _ k
    filter_upwards [k] with z hz
    simp only [Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.id_apply,
      pd_comp (d _) hz.1, pd_comp (d _) hz.2, Function.comp_apply, map_smul]

lemma smooth (h : Pair P x n r a f g)
    (hP : Ev (1 ≤ P)) (hr : (n:ℤ) - 1 ≤ 2 * r) (s : ContDiff ℝ ∞ H) :
    Pair P x n r a (H ∘ f) (H ∘ g) :=
  ⟨h.left.smooth s, fun m hm => (h.right m hm).smooth s, h.smooth_gap hP hr s⟩

end Smooth
end Pair

end

/-! ## Slice L² as a filter of pointwise tests

To propagate a difference at a given tolerance `a` in slice L², we work
along a filter on test pairs (point, pointwise allowance). This keeps
calculations local function-of-jets estimates, rather than dealing
with function-space estimates for all the compositions and products.

Test points need only be in the active layer. A bound along this filter
plus vanishing in the shade implies the L² bound.
-/

open MeasureTheory SmoothBranching.Gauge Branching.Ground SmoothBranching.Ground

section

def Energy (d : Deck) {E : Type} [NormedAddCommGroup E] (a : Hy ℝ) (f : Hy (Sp → E)) :=
  Ground.curry f ≲g[d.sl] a

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {d : Deck} {a b : Hy ℝ} {f : Hy (Sp → E)}

namespace Energy

lemma raw {u : Hy (Ground E)} : Energy d a u.uncurry ↔ u ≲g[d.sl] a := by
  simp only [Energy, curry_uncurry]

lemma mono (h : Energy d a f) (le : a ≲ b) : Energy d b f :=
  GBound.trans_base h le

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma slices :
    Energy d a f ↔ ∀ t : Hy ℝ, (fun y => f (tx t y)) ≲g[L2 (volume.restrict d.center)] a :=
  gbound_pi_iff (.of_forall fun _ => L_valid)

lemma norm (h : Energy d a f) : Energy d a (fun y => ‖f y‖) :=
  slices.mpr fun t => (slices.mp h t).lnorm

lemma cost : Energy d a (fun _ => a) := by
  rw [slices]
  intro t
  exact (GBound.lbound (.of_forall d.flux_finite)
    (fun _ => Budget.bound_base.mpr (abs_same a).1)).trans_base (by ugrow [])

lemma dom {g : Hy (Sp → F)} (h : Energy d a f)
    (k : ∀ x : Hy Sp, Ev (x ∈ d.field) → ‖g x‖ ≲ ‖f x‖) : Energy d a g :=
  slices.mpr fun t => (slices.mp h t).ldomOn (fun x => x ∈ d.center)
    (.of_forall (ae_restrict_mem (isOpen_lt continuous_rad continuous_const).measurableSet))
    (fun x hx => Budget.bound_base.mpr (k _ (by simpa [Deck.field])))

lemma valid : (d.sl (E := E)).Valid :=
  pi_valid fun _ => L_valid

lemma add {g : Hy (Sp → E)} (h : Energy d a f) (k : Energy d a g) : Energy d a (f + g) :=
  valid.evValid.add h k

lemma scale (h : Energy d a f) (r : Hy ℝ) : Energy d (r * a) (r • f) :=
  valid.evValid.smul .rfl h

end Energy

structure Spot where
  x : Hy Sp
  pay : Hy ℝ

def test (d : Deck) (a : Hy ℝ) : Filter Spot where
  sets := {s | ∃ w : Hy (Sp → ℝ), Energy d a w ∧
    ∀ z : Spot, Ev (z.x ∈ d.active) → w z.x ≲ z.pay → z ∈ s}
  univ_sets := ⟨_, Energy.cost, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨w,h,h'⟩ le
    exact ⟨w,h,fun z hz b => le (h' z hz b)⟩
  inter_sets := by
    rintro _ _ ⟨w,h,h'⟩ ⟨v,k,k'⟩
    refine ⟨_,h.norm.add k.norm, fun z hz b =>
      ⟨h' z hz (Bound.trans ?_ b), k' z hz (Bound.trans ?_ b)⟩⟩
    · exact (abs_same _).2.trans (.of_le (.of_forall (abs_nonneg _))
        (.of_forall (le_add_of_nonneg_right (abs_nonneg _))))
    · exact (abs_same _).2.trans (.of_le (.of_forall (abs_nonneg _))
        (.of_forall (le_add_of_nonneg_left (abs_nonneg _))))

lemma test_spec (d : Deck) (a : Hy ℝ) :
    ∀ᶠ z in test d a, Ev (z.x ∈ d.active) ∧ a ≲ z.pay :=
  ⟨_, Energy.cost, fun _ => And.intro⟩

lemma Energy.tested [NormedSpace ℝ E] (h : Energy d a f) : ∀ᶠ z in test d a, ‖f z.x‖ ≲ z.pay :=
  ⟨_, h.norm, fun _ _ le => le⟩

/-- Shade means a zero germ through the rest of the chamber. -/
def Shade (d : Deck) {E : Type} [Zero E] (f : Sp → E) :=
  ∀ x, x ∈ d.field \ d.active ∨ d.h x < 0 → f =ᶠ[𝓝 x] 0

variable [NormedSpace ℝ E]

lemma Energy.of_tests (h : ∀ᶠ z in test d a, ‖f z.x‖ ≲ b * z.pay)
    (zero : Ev (∀ x ∈ d.field, x ∉ d.active → f x = 0)) : Energy d (b * a) f := by
  obtain ⟨w,hw,h'⟩ := h
  refine (hw.scale b).dom fun x hx => ?_
  by_cases hy : Ev (x ∈ d.active)
  · exact (show ‖f x‖ ≲ b * w x from h' ⟨x, w x⟩ hy .rfl).trans (abs_same _).2
  · refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [ev_not.mpr hy, zero, hx] with _ y z m
    rw [z _ m y, norm_zero]
    exact norm_nonneg _

lemma Energy.solve (h : ∀ᶠ z in test d a, ‖f z.x‖ ≲ b * z.pay)
    (zero : Ev (Shade d f)) : Energy d (b * a) f :=
  of_tests h (zero.mono fun k x m y => (k x (.inl ⟨m, y⟩)).self_of_nhds)

lemma Shade.step {g : Sp → E} (h : Shade d g) (i) (r : ℝ) : Shade d (r • pd i g) := by
  intro x m
  filter_upwards [(h x m).pd i] with z k
  simp [k, pd_zero]

variable {q n k : ℕ} {P : Hy ℝ} {x : Hy Sp} [FiniteDimensional ℝ E]

lemma sob_value (firm : d.Firm q k) (hP : Ev (1 ≤ P))
    (h : ∀ᶠ z in test d a, Wig P z.x 4 z.pay f)
    (zero : Ev (Shade d f)) (hc : Ev (ContDiff ℝ 4 f)) (hx : Ev (x ∈ d.field)) :
    ‖f x‖ ≲ P ^ 4 * a := by
  have e : Energy d (P ^ 4 * a) (jnorm 4 f) := by
    refine Energy.of_tests ?_ ?_
    · filter_upwards [h] with z hz
      exact (abs_same _).1.trans (Budget.bound_base.mp (SharpAt.to_jet hz hP).bound)
    · filter_upwards [zero] with _ t
      exact fun y m n => (jnorm_congr (t y (.inl ⟨m, n⟩))).trans jnorm_zero_fun
  obtain ⟨C, -, sob⟩ := Deck.sob_center (E := E) firm
  obtain ⟨B, hB, le⟩ := Energy.slices.mp e (x 0)
  have v : ‖f x‖ ≲ C * B := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hx, hc, hB] with _ m c t
    simpa only [tx_sp] using sob f (x 0) B c t (sp x) m
  exact v.trans ((show C * B ≲ B by ugrow []).trans (Budget.bound_base.mp le))

/-- Sobolev: from a scaled jet estimate on the test filter to
a uniform one with four-derivative loss. -/
lemma sob_wig (firm : d.Firm q k) (hP : Ev (1 ≤ P))
    (h : ∀ᶠ z in test d a, Wig P z.x (n+4) z.pay f)
    (zero : Ev (Shade d f)) (hc : Ev (ContDiff ℝ (n+4 : ℕ) f)) (hx : Ev (x ∈ d.field)) :
    Wig P x n (P ^ 4 * a) f := by
  induction n generalizing f with
  | zero =>
      exact Wig.init (hc.mono fun c => (c.of_le bot_le).contDiffAt)
        (sob_value firm hP h zero hc hx)
  | succ n ih =>
      refine Wig.step (hc.mono fun c => .of_forall (c.differentiable (by simp)))
        (sob_value firm hP (h.mono fun _ v => v.lower (Nat.le_add_left ..)) zero
          (hc.mono fun c => c.of_le (by exact_mod_cast Nat.le_add_left 4 n.succ)) hx)
        (fun i => ih (h.mono fun _ v => v.d i)
          (zero.mono fun z => Shade.step z i _) ?_)
      filter_upwards [hc] with _ c
      exact contDiff_const.smul (c.pd i (by rw [← Nat.cast_add_one]))

end

/-! ## Regularity in the linear recursion -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def High (n : ℕ) (f : Sp → E) := Global n (Ground.curry f)

namespace High

variable {f g : Sp → E} {m n : ℕ}

lemma lower (h : High n f) (le : m ≤ n) : High m f :=
  ⟨h.1, h.2.imp fun _ hh => Iso_of_le hh le⟩

lemma map (L : E →L[ℝ] F) (h : High n f) : High n (L ∘ f) :=
  let ⟨_,h'⟩ := h.2
  ⟨fun t ht => (h.1 t ht).map L, _, Iso_clm h' L⟩

lemma sub (h : High n f) (k : High n g) : High n (f - g) :=
  ⟨fun t ht => (h.1 t ht).map₂ (k.1 t ht) (· - ·), Iso_valid.sub_mem h.2 k.2⟩

lemma scale (h : High n f) (r : ℝ) : High n (r • f) :=
  h.map (r • ContinuousLinearMap.id ℝ E)

lemma add (h : High n f) (k : High n g) : High n (f + g) :=
  ⟨fun t ht => (h.1 t ht).map₂ (k.1 t ht) (· + ·), Iso_valid.add_mem h.2 k.2⟩

lemma prod {g : Sp → F} (h : High n f) (k : High n g) : High n (fun y => (f y, g y)) := by
  convert! (h.map (ContinuousLinearMap.inl ℝ E F)).add (k.map (ContinuousLinearMap.inr ℝ E F))
    <;> simp

variable [CompleteSpace E]

lemma reg (h : High n f) (lt : m < n) : (Ground.curry f).Class m univ :=
  let ⟨_,h'⟩ := h.2
  Iso_class (Iso_of_le h' lt) isOpen_univ

lemma cd (h : High n f) (lt : m < n) : ContDiff ℝ m f := by
  rw [← uncurry_curry f]
  exact contDiff_iff_contDiffAt.mpr fun _ => (h.reg lt).at trivial

lemma jet (h : High (n+1) f) (hn : 0 < n) : High n (WJ.j1 f) := by
  have hc := h.reg (show 1 < n+1 by omega)
  obtain ⟨_,i⟩ := h.2
  rw [High, ← uncurry_curry f, ← uncurry_j1, curry_uncurry]
  exact ⟨h.1.j1 hc .univ, _, Iso_j1 i hc .univ⟩

lemma gradient (h : High (n+1) f) (hn : 0 < n) : High n (grad f) :=
  (h.jet hn).map (ContinuousLinearMap.snd ℝ E (Fin 4 → E))

end High
end

/-! ## Endpoint and linear prolongation -/

section

open SmoothBranching.Stab.Laser.Next.Slot

abbrev Sys (I : Type) := Sp → LC I ℝ
abbrev FieldOf (I : Type) := Sp → I → ℝ

/-- Slice estimate needed at the very last prolongation. -/
def Endpoint (d : Deck) {I : Type} [Fintype I] (l : Hy (Sys I)) :=
  ∀ (v : Hy (FieldOf I)) (a : Hy ℝ), Ev (High W v) → Ev (Shade d v) →
    Energy d a v → Energy d a (wave l v) → Energy d a (grad v)

/-- `n`-fold prolongation can be equipped with damping constants
such that the resulting system has the slice estimate. -/
def Armor (d : Deck) : ℕ → {I : Type} → [Fintype I] → [DecidableEq I] →
    Hy (Sys I) → Prop
  | 0, _, _, _, l => Endpoint d l
  | n+1, _, _, _, l => ∃ c : ℝ, Armor d n (extend c l)

variable {I : Type} [Fintype I]

def Regular (l : Sys I) := Differentiable ℝ l ∧ Differentiable ℝ (slope l)

/-- Compared linear operators. Besides the pair of coefficients,
we need the pair of principal derivatives; this set of assumptions
is stable under prolongation. -/
structure Face (d : Deck) (P a : Hy ℝ) (n : ℕ) (m : ℤ) (l t : Hy (Sys I)) : Prop where
  left : Ev (Regular l)
  right : Ev (Regular t)
  bounds : ∀ᶠ z in test d a,
    Pair P z.x n m z.pay l t ∧ Pair P z.x n m z.pay (slope l) (slope t) ∧
    ‖(t z.x).a - (l z.x).a‖ ≲ P⁻¹ * z.pay

/-- Compared fields through `n` scaled derivatives.
For the left field assume *two more*. -/
structure Vertex (d : Deck) (P a : Hy ℝ) (n : ℕ) (r : ℤ)
    (l t : Hy (Sys I)) (v w : Hy (FieldOf I)) : Prop where
  left : Ev (High (W+n) v)
  right : Ev (High (W+n) w)
  shade : Ev (Shade d (w - v))
  bounds : ∀ᶠ z in test d a, Wig P z.x (n+2) 1 v ∧ Pair P z.x n r z.pay v w ∧
    Wig P z.x n (P * z.pay) (wave t w - wave l v)

variable {d : Deck} {P a : Hy ℝ} {n : ℕ} {m r : ℤ} {l t : Hy (Sys I)}
  {v w : Hy (FieldOf I)}

lemma Face.extend [DecidableEq I] (h : Face d P a n m l t) (c : ℝ) :
    Face d P a n m (extend c l) (extend c t) where
  left := h.left.mono fun e =>
    ⟨(raised (I := I) c).differentiable.comp (e.1.prodMk e.2), e.2⟩
  right := h.right.mono fun e =>
    ⟨(raised (I := I) c).differentiable.comp (e.1.prodMk e.2), e.2⟩
  bounds := h.bounds.mono fun _ e => ⟨(e.1.prod e.2.1).map (raised (I := I) c), e.2⟩

lemma Face.lower {j} (h : Face d P a n m l t) (le : j ≤ n) :
    Face d P a j m l t :=
  ⟨h.left, h.right, h.bounds.mono fun _ e => ⟨e.1.lower le, e.2.1.lower le, e.2.2⟩⟩

section

variable {g h : FieldOf I}

lemma wave_eq (s : Sys I) (g : FieldOf I) (y : Sp) :
    wave s g y = -((boxJetL _) (s y).a (WJ.j2 g y).2 + firstL (s y) (WJ.j2 g y).1.2) :=
  rfl

lemma wave_scale (s : Sys I) (q : ℝ) (g : FieldOf I) : wave s (q • g) = q • wave s g := by
  funext y
  simp only [Pi.smul_apply, wave_eq, j2_const_smul, Prod.smul_fst, Prod.smul_snd, map_smul,
    smul_neg, smul_add]

lemma Shade.wave (s : Sys I) (e : Shade d g) : Shade d (wave s g) := by
  intro x hx
  filter_upwards [(e x hx).eventually_nhds] with y hy
  simp [wave_eq, j2_congr hy, j2_zero]

lemma wave_gap (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (s u : Sys I) (y : Sp) :
    wave u (h - g) y = wave u h y - wave s g y +
      ((boxJetL _) ((u y).a - (s y).a) (hess g y) + firstL (u y - s y) (grad g y)) := by
  rw [show hess g y = (WJ.j2 g y).2 from rfl,
    show grad g y = (WJ.j2 g y).1.2 from rfl]
  simp only [wave_eq, j2_sub hh.contDiffAt hg.contDiffAt, Prod.snd_sub, Prod.fst_sub, map_sub,
    sub_apply]
  abel

end

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {e : Hy E} {u : Hy F} {b : Hy ℝ}

lemma bil_bound (L : E →L[ℝ] F →L[ℝ] G) (h : ‖e‖ ≲ a) (k : ‖u‖ ≲ b) :
    ‖L e u‖ ≲ a * b :=
  (Wig.bilinear L (Wig.const (P := 1) (x := 0) (n := 0) h) (Wig.const k)).val

variable {f : Hy (Sp → E)} {x : Hy Sp}

lemma Wig.gradient (h : Wig P x (n+1) a f) (hP : Ev (1 ≤ P)) :
    Wig P x n (P * a) (grad f) :=
  .pi (h.pd_full hP)

lemma Wig.hessian (h : Wig P x (n+2) a f) (hP : Ev (1 ≤ P)) :
    Wig P x n (P * (P * a)) (hess f) :=
  .pi fun i => .pi fun j => (h.pd_full hP j).pd_full hP i

end

lemma add_bound {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (h : ‖x‖ ≲ a) (k : ‖y‖ ≲ a) : ‖x + y‖ ≲ a :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans (h.add k)

lemma source (h : Face d P a 0 m l t) (k : Vertex d P a 0 r l t v w)
    (hP : Ev (1 ≤ P)) : Energy d (P * a) (wave t (w - v)) := by
  refine Energy.solve ?_ (k.shade.mono fun e => Shade.wave _ e)
  filter_upwards [h.bounds, k.bounds] with z e g
  have g₂ := (g.1.hessian (n := 0) hP).val
  have g₁ := (g.1.gradient (n := 1) hP).val
  refine (add_bound g.2.2.val (add_bound
    ((bil_bound (boxJetL _) e.2.2 g₂).trans (by ugrow []))
    ((bil_bound firstL e.1.gap.val g₁).trans (by ugrow [])))).congr ?_ (.of_forall rfl)
  filter_upwards [k.left, k.right] with _ hl hr
  exact congrArg _ (wave_gap (hl.cd (m := 2) (by decide)) (hr.cd (m := 2) (by decide))
    _ _ _).symm

lemma base (h : Face d P a 0 m l t) (k : Vertex d P a 0 r l t v w)
    (hP : Ev (1 ≤ P)) (endpt : Endpoint d t) :
    ∀ᶠ z in test d a, Wig P z.x 1 z.pay (w - v) := by
  have low : Energy d (P * a) (w - v) :=
    Energy.solve (k.bounds.mono fun _ e => e.2.1.gap.val.trans (by ugrow [hP])) k.shade
  have high := (k.right.and k.left).mono fun e => High.sub e.1 e.2
  have ed : Energy d a (P⁻¹ • grad (w - v)) :=
    ((endpt _ _ high k.shade low (source h k hP)).scale P⁻¹).mono (by ugrow [])
  filter_upwards [k.bounds, ed.tested] with z e hz
  have cd := high.mono fun t => t.cd (m := 2) (by decide)
  have wd : Wig P z.x 0 z.pay (P⁻¹ • grad (w - v)) := by
    refine Wig.init (high.mono fun t => ?_) hz
    exact (High.cd ((t.lower (show 1+1 ≤ W by decide)).gradient Nat.zero_lt_one |>.scale _)
      (Nat.zero_lt_one)).contDiffAt
  exact Wig.step (cd.mono fun c => .of_forall (c.differentiable (by simp)))
    e.2.1.gap.val wd.app

section

lemma Shade.jet_pair {f g : FieldOf I} (h : Shade d (f - g)) (r : ℝ) :
    Shade d (r • jet f - r • jet g) := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := (h x hx).mono fun _ hz => sub_eq_zero.mp hz
  filter_upwards [he.eventually_nhds] with y hy
  have e : grad f y = grad g y := congrArg Prod.snd (j1_congr hy)
  simp [jet, e]

lemma Wig.row {f : Hy (FieldOf (Up I))} {x : Hy Sp}
    (h : ∀ i, Wig P x n a (Slot.row i ∘ f)) : Wig P x n a f :=
  .pi fun p => (h p.1).app p.2

variable {s : Sys I} {g : FieldOf I} {y : Sp}

lemma wave_diff (hs : Regular s) (hg : ContDiff ℝ 3 g) : DifferentiableAt ℝ (wave s g) y :=
  ((second_diff hg (hs.1 y).fst).add ((firstL.differentiableAt.comp y (hs.1 y)).clm_apply
    ((Slot.grad_cd hg).differentiable (by decide) y))).neg

lemma slot_step [DecidableEq I] (hs : Regular s) (hg : ContDiff ℝ 3 g)
    (c B : ℝ) (i) :
    row i (wave (extend c s) (B⁻¹ • jet g) y) =
      B⁻¹ • pd i (wave s g) y +
      B • firstL (B⁻¹ • pd i s y) (B⁻¹ • grad g y) := by
  rw [wave_scale, Pi.smul_apply, map_smul, Slot.commute c i hg (hs.1 y), map_smul, map_smul,
    smul_apply, smul_add, smul_comm B, smul_smul B, smul_smul, ← mul_assoc,
    show B⁻¹ * B * B⁻¹ = B⁻¹ by simpa only [inv_inv] using mul_inv_mul_cancel B⁻¹]
  rfl

end

variable [DecidableEq I]

lemma lift_vertex (h : Face d P a (n+1) m l t) (k : Vertex d P a (n+1) r l t v w)
    (hP : Ev (1 ≤ P)) (hr : (n:ℤ) + 1 ≤ m + r) (c : ℝ) :
    Vertex d P a n (r-1) (extend c l) (extend c t) (P⁻¹ • jet v) (P⁻¹ • jet w) where
  left := k.left.mono fun f =>
    ((High.gradient (n := W+n) f (by unfold W; omega)).map (Slot.bind (I := I))).scale _
  right := k.right.mono fun f =>
    ((High.gradient (n := W+n) f (by unfold W; omega)).map (Slot.bind (I := I))).scale _
  shade := k.shade.mono fun f => Shade.jet_pair f _
  bounds := by
    filter_upwards [h.bounds, k.bounds] with z e g
    refine ⟨(g.1.dg (n := n+2)).map (Slot.bind (I := I)), (g.2.1.dg hP).map (Slot.bind (I := I)),
      Wig.row fun i => ?_⟩
    refine ((g.2.2.d i).add ((Pair.product firstL (e.1.d hP i)
      (g.2.1.dg hP) hP (by omega)).scale P)).congr ?_
    filter_upwards [h.left, h.right, k.left, k.right] with _ hl ht v w
    have hv := High.cd v (m := 3) (by unfold W; omega)
    have hw := High.cd w (m := 3) (by unfold W; omega)
    funext y
    rw [Function.comp_apply, Pi.sub_apply, map_sub, slot_step ht hw, slot_step hl hv]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      pd_sub (wave_diff ht hw) (wave_diff hl hv), smul_sub]
    abel

/-- Gain one scaled derivative with no loss in difference cost, from
appropriately many prolongations and a single endpoint estimate.
See `lift_vertex` for why each commutation here is harmless. -/
theorem gain (h : Face d P a n m l t) (k : Vertex d P a n r l t v w)
    (hP : Ev (1 ≤ P)) (hr : (n:ℤ) ≤ m + r) (armor : Armor d n t) :
    ∀ᶠ z in test d a, Wig P z.x (n+1) z.pay (w - v) := by
  induction n generalizing I r with
  | zero =>
      rw [Armor] at armor
      exact base h k hP armor
  | succ n ih =>
      rw [Armor] at armor
      obtain ⟨c, armor⟩ := armor
      have step := ih ((h.lower n.le_succ).extend c) (lift_vertex h k hP (by omega) c)
        (by omega) armor
      filter_upwards [k.bounds, step] with z g hg
      exact Wig.gap_step (g.2.1.diff hP) (g.2.1.gap.lower (Nat.zero_le _))
        (fun i => hg.map (Slot.row (I := I) i))

/-! ## Nonlinear propagation

Compare two fields whose local nonlinear residuals are close,
and assume an initial low-energy bound on their difference.
We let `env` denote external parameters in the equation (also
controlled). In application they come from readings with smoothing
properties. All the internal changes of the equation, including
its fast coefficients, are dealt with here.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure FrameOK (F : Form E I) : Prop where
  a : ContDiff ℝ ∞ F.a
  rhs : ContDiff ℝ ∞ F.rhs

section

omit [DecidableEq I]
variable (F : Form E I)

abbrev Load (E I : Type) := Jet1 E × Jet1 (I → ℝ)

def bare (z : E × Jet1 (I → ℝ)) : LC I ℝ :=
  (F.a (z.1, z.2.1), F.linB z, 0)

/-- Derivative of the principal coefficient. -/
def hinge (z : Load E I) : Slopes :=
  fun i => fderiv ℝ F.a (z.1.1, z.2.1) (z.1.2 i, z.2.2 i)

/-- Low-order remainder in first prolongation. -/
def remainder (i : Fin 4) (z : Load E I) : I → ℝ :=
  fderiv ℝ F.rhs (z.1.1, z.2) (z.1.2 i, z.2.2 i, 0)

variable {F}

lemma FrameOK.smooth (h : FrameOK F) (z) : F.smoothAt z :=
  ⟨h.a.contDiffAt, fun _ => h.rhs.contDiffAt⟩

lemma FrameOK.bare (h : FrameOK F) : ContDiff ℝ ∞ (bare F) :=
  (h.a.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
    ((contDiff_iff_contDiffAt.mpr fun _ => (h.smooth _).linB).prodMk contDiff_const)

lemma FrameOK.hinge (h : FrameOK F) : ContDiff ℝ ∞ (hinge F) :=
  contDiff_pi.mpr fun i =>
    ((h.a.fderiv_right (by simp)).comp
      (contDiff_fst.fst.prodMk contDiff_snd.fst)).clm_apply
        (((contDiff_apply ℝ _ i).comp contDiff_fst.snd).prodMk
          ((contDiff_apply ℝ _ i).comp contDiff_snd.snd))

lemma FrameOK.remainder (h : FrameOK F) (i) : ContDiff ℝ ∞ (remainder F i) :=
  ((h.rhs.fderiv_right (by simp)).comp (contDiff_fst.fst.prodMk contDiff_snd)).clm_apply
    (((contDiff_apply ℝ _ i).comp contDiff_fst.snd).prodMk
      (((contDiff_apply ℝ _ i).comp contDiff_snd.snd).prodMk contDiff_const))

end

structure Page (E I : Type) where
  env : Sp → E
  u : FieldOf I

variable {F : Form E I} {p : Page E I}

namespace Page

section
variable (p : Page E I)

structure Smooth : Prop where
  env : ContDiff ℝ 2 p.env
  u : ContDiff ℝ 3 p.u

def load (z : Sp) : Load E I := (WJ.j1 p.env z, WJ.j1 p.u z)

def coeff (F : Form E I) : Sys I :=
  bare F ∘ fun z => (p.env z, WJ.j1 p.u z)

def force (F : Form E I) : FieldOf I :=
  F.resid ∘ fun z => (p.env z, WJ.j2 p.u z)

end

section
omit [DecidableEq I]

lemma Smooth.u_diff (h : p.Smooth) : Differentiable ℝ p.u := h.u.differentiable (by decide)

lemma Smooth.load_diff (h : p.Smooth) : Differentiable ℝ p.load :=
  fun _ => ((j1_cd (m := 1) h.env.contDiffAt le_rfl).prodMk
    (j1_cd h.u.contDiffAt (by decide))).differentiableAt (by decide)

lemma Smooth.slope (h : p.Smooth) (hf : FrameOK F) :
    Slot.slope (p.coeff F) = hinge F ∘ p.load := by
  funext z i
  change pd i (F.a ∘ fun x => (p.env x, p.u x)) z = _
  have a := h.env.differentiable (by decide) z
  rw [pd_comp (hf.a.differentiable (by simp) _) (a.prodMk (h.u_diff z)),
    pd_prodMk a (h.u_diff z)]
  rfl

lemma Smooth.reg (h : p.Smooth) (hf : FrameOK F) : Regular (p.coeff F) := by
  refine ⟨(hf.bare.differentiable (by simp)).comp
    (h.load_diff.fst.fst.prodMk h.load_diff.snd), ?_⟩
  rw [h.slope hf]
  exact (hf.hinge.differentiable (by simp)).comp h.load_diff

lemma Smooth.force_diff (h : p.Smooth) (hf : FrameOK F) : Differentiable ℝ (p.force F) := by
  intro z
  exact ((hf.smooth _).resid.differentiableAt (by simp)).comp z
    ((h.env.differentiable (by decide) z).prodMk
      ((j2_cd (m := 1) h.u.contDiffAt le_rfl).differentiableAt (by decide)))

end

lemma Smooth.prolong (h : p.Smooth) (hf : FrameOK F) (z c i) :
    row i (wave (extend c (p.coeff F)) (jet p.u) z) =
      pd i (p.force F) z - remainder F i (p.load z) :=
  Slot.nonlinear F (fun _ => rfl) rfl (hf.smooth _) (h.env.differentiable (by decide) z)
    h.u c i

end Page

/-- Hypotheses of nonlinear propagation to `n` derivatives on first jets. -/
structure Propagate (d : Deck) (F : Form E I) (P ε : Hy ℝ) (n m : ℕ)
    (p q : Hy (Page E I)) : Prop where
  freq : Ev (1 ≤ P)
  half : n ≤ 2 * m
  frame : FrameOK F
  left : Ev (p.Smooth ∧ High (W+n) p.u)
  right : Ev (q.Smooth ∧ High (W+n) q.u)
  shade : Ev (Shade d (q.u - p.u))
  armor : ∀ j ∈ Icc 1 n, Armor d j (q.coeff F)
  bounds (x : Hy Sp) : Ev (x ∈ d.active) →
    Wig P x (n+1) 1 p.load ∧ Wig P x m 1 q.load ∧
    Wig P x n ε (WJ.j1 q.env - WJ.j1 p.env) ∧
    Wig P x n ε (q.force F - p.force F)
  low : Energy d ε (WJ.j1 q.u - WJ.j1 p.u)

end

open SmoothBranching.Stab.Laser.Next.Slot

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {d : Deck} {F : Form E I} {P ε : Hy ℝ} {n m j : ℕ}
  {p q : Hy (Page E I)}

namespace Propagate

variable (h : Propagate d F P ε n m p q)
include h

lemma pay :
    ∀ᶠ z in test d (P * ε), Ev (z.x ∈ d.active) ∧ ε ≲ P⁻¹ * z.pay := by
  filter_upwards [test_spec d (P * ε)] with z hz
  exact ⟨hz.1, by ugrow [hz.2, h.freq]⟩

lemma seed : ∀ᶠ z in test d (P * ε), Pair P z.x 0 m (P⁻¹ * z.pay) p.load q.load := by
  filter_upwards [h.pay, (h.low.scale P).tested] with z hz low
  obtain ⟨l,r,e,-⟩ := h.bounds _ hz.1
  have l0 := l.lower (Nat.zero_le _)
  have r0 := r.lower (Nat.zero_le _)
  refine ⟨l0, fun i hi => r.lower (by omega),
    ((e.mono hz.2).lower (Nat.zero_le _)).prod
      (.init (f := WJ.j1 q.u - WJ.j1 p.u)
        (by simpa only [Nat.cast_zero] using! (r0.snd.sub l0.snd).cd h.freq) ?_)⟩
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs] at low
  ugrow [h.freq, low]

lemma half_shift (le : j ≤ n) : (j:ℤ) - 1 ≤ 2 * m := by
  have := h.half
  omega

variable [FiniteDimensional ℝ E]

lemma face (le : j ≤ n)
    (k : ∀ᶠ z in test d (P * ε), Pair P z.x j m z.pay p.load q.load) :
    Face d P (P * ε) j m (p.coeff F) (q.coeff F) where
  left := h.left.mono fun e => e.1.reg h.frame
  right := h.right.mono fun e => e.1.reg h.frame
  bounds := by
    filter_upwards [k, h.seed] with z e e₀
    refine ⟨(e.fst.fst.prod e.snd).smooth h.freq (h.half_shift le) h.frame.bare,
      (e.smooth h.freq (h.half_shift le) h.frame.hinge).germ
        (h.left.mono fun t => (t.1.slope h.frame).symm ▸ .rfl)
        (h.right.mono fun t => (t.1.slope h.frame).symm ▸ .rfl),
      ((e₀.fst.fst.prod e₀.snd).smooth h.freq (h.half_shift (Nat.zero_le _))
        h.frame.bare).fst.gap.val⟩

lemma vertex (lt : j < n)
    (k : ∀ᶠ z in test d (P * ε), Pair P z.x j m z.pay p.load q.load)
    (c : ℝ) :
    Vertex d P (P * ε) j m (extend c (p.coeff F)) (extend c (q.coeff F))
      (jet p.u) (jet q.u) where
  left := h.left.mono fun e =>
    ((e.2.lower (show W+j+1 ≤ W+n by omega)).gradient
      (by unfold W; omega)).map (Slot.bind (I := I))
  right := h.right.mono fun e =>
    ((e.2.lower (show W+j+1 ≤ W+n by omega)).gradient
      (by unfold W; omega)).map (Slot.bind (I := I))
  shade := h.shade.mono fun e => by simpa using Shade.jet_pair e 1
  bounds := by
    filter_upwards [k, h.pay] with z e hz
    obtain ⟨l,-,-,f⟩ := h.bounds _ hz.1
    refine ⟨(l.snd.snd.lower (show j+2 ≤ n+1 by omega)).map (Slot.bind (I := I)),
      e.snd.snd.map (Slot.bind (I := I)), Wig.row fun i => ?_⟩
    have r := (e.smooth h.freq (h.half_shift lt.le) (h.frame.remainder i)).gap
    have t := ((f.lower (show j+1 ≤ n from lt)).mono
      (show ε ≲ z.pay by ugrow [hz.2, h.freq])).pd_full h.freq i
    refine (t.sub (r.mono (by ugrow [h.freq]))).congr ?_
    filter_upwards [h.left,h.right] with _ a b
    funext y
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, b.1.prolong h.frame,
      a.1.prolong h.frame,
      pd_sub (b.1.force_diff h.frame y) (a.1.force_diff h.frame y)]
    exact sub_sub_sub_comm ..

lemma run (le : j ≤ n) :
    ∀ᶠ z in test d (P * ε), Pair P z.x j m z.pay p.load q.load := by
  induction j with
  | zero =>
      filter_upwards [h.seed] with z e
      exact e.mono (by ugrow [h.freq])
  | succ j ih =>
      have k := ih (Nat.le_of_succ_le le)
      have arm := h.armor _ ⟨by omega, le⟩
      rw [Armor] at arm
      obtain ⟨c, arm⟩ := arm
      have step := gain ((h.face (by omega) k).extend c) (h.vertex le k c) h.freq
        (by have := h.half; omega) arm
      filter_upwards [k,h.pay,step] with z e hz g
      obtain ⟨l,-,env,-⟩ := h.bounds _ hz.1
      have gr : Wig P z.x (j+1) z.pay (grad q.u - grad p.u) :=
        .pi fun i => g.map (row (I := I) i)
      refine ⟨l.lower (by omega), e.right,
        ((env.lower le).mono (by ugrow [hz.2,h.freq])).prod (Wig.prod ?_ gr)⟩
      refine Wig.gap_step ((h.left.and h.right).mono fun t =>
        .of_forall fun _ => ⟨t.1.1.u_diff _, t.2.1.u_diff _⟩)
        (e.snd.fst.gap.lower (Nat.zero_le _)) fun i =>
          ((((gr.app i).lower j.le_succ).scale P⁻¹).mono
            (by ugrow [h.freq])).congr ?_
      exact .of_forall (funext fun x => smul_sub P⁻¹ (pd i q.u x) (pd i p.u x))

/-- Uniform estimate from low energy and high-order equation residual. -/
theorem concludes {q₀ b k : ℕ} (firm : d.Firm q₀ b) (le : k + 4 ≤ n)
    {x : Hy Sp} (hx : Ev (x ∈ d.field)) :
    Wig P x k (P ^ 5 * ε) (WJ.j1 q.u - WJ.j1 p.u) := by
  refine (sob_wig firm h.freq ((h.run le).mono fun _ e => e.snd.gap) ?_ ?_ hx).mono (by ugrow [])
  · filter_upwards [h.shade] with _ s
    intro y hy
    have eq : q.u =ᶠ[𝓝 y] p.u := (s y hy).mono fun _ g => sub_eq_zero.mp g
    filter_upwards [eq.eventually_nhds] with z e
    exact sub_eq_zero.mpr (j1_congr e)
  · filter_upwards [h.left, h.right] with _ l r
    have room : (k+4+1)+1 ≤ W+n := by unfold W; omega
    exact (((r.2.lower room).jet (by omega)).sub
      ((l.2.lower room).jet (by omega))).cd (by omega)

end Propagate

/-! ## Armor from the thermal hypothesis -/

def mainPart (l : Sys I) (x : Sp) := (l x).a

/-- Regularity and geometry assumed of an operator in the
comparison induction. -/
structure Body (l : Sys I) : Prop where
  high : High W l
  main : High (W+1) (mainPart l)
  good : ∀ z, (l z).good

/-- Thermal reserve for obtaining an endpoint estimate after
`n` prolongations. -/
def Weather (d : Deck) (n : ℕ) (l : Sys I) :=
  d.Lifetime ∨
    ∃ (K : Set (V 3)) (ν v : ℝ), d.shell ⊆ sp ⁻¹' K ∧ sp ⁻¹' K ⊆ closure d.active ∧
      Gear.Zephyr d.P ν (Ha.met d.u) K ∧ Gear.Rated d.P K (Ha.met d.u) (Ground.curry l) v ∧
      0 < ν ∧ v + ν * (n + 1 : ℝ) < 0

structure Compare (d : Deck) (n : ℕ) (l : Sys I) (t : Hy (Sys I)) : Prop where
  ref : Body l
  actual : Ev (Body t ∧ ∀ z, (t z).c = 0)
  same : Ground.curry (mainPart l) = Deck.principal (d.lc d.ξ d.u)
  period : Function.Periodic l (tx d.P 0)
  weather : Weather d n l
  near : Ground.curry (mainPart t) - Ground.curry (mainPart l) ≺₀g[Iso 1 univ] 1
  close : Ground.curry t - Ground.curry l ≺₀g[Iso 0 univ] 1

lemma curry_periodic {E : Type} {f : Sp → E} {r : ℝ}
    (h : Function.Periodic f (tx r 0)) : Function.Periodic (Ground.curry f) r :=
  fun t => funext fun x => by
    change f (tx (t+r) x) = f (tx t x)
    rw [← Bichar.tx_shift, h]

variable {l : Sys I} {t : Hy (Sys I)} {q₀ b : ℕ}

lemma Compare.tower (h : Compare d 0 l t) : d.Tower (Ground.curry l) :=
  ⟨h.same, fun _ _ => h.ref.good _, h.ref.high, curry_periodic h.period,
    by simpa only [Weather, Nat.cast_zero, zero_add, mul_one] using h.weather⟩

lemma Compare.endpoint [BulwarkAPI] (h : Compare d 0 l t) (firm : d.Firm q₀ b) :
    Endpoint d t := by
  intro v a hi shade low source
  have src : Deck.hit (Ground.curry t) (Ground.curry v) ≲g[d.sl] a := by
    refine GBound.congr source ?_
    filter_upwards [h.actual] with _ r
    funext z y
    rw [Deck.hit, ← uncurry_tx (Ground.j2 _), uncurry_j2, uncurry_curry]
    exact Slot.wave_eq (r.2 _)
  have j : Energy d a (WJ.j1 v) := by
    have defends := BulwarkAPI.defend firm h.tower
      (h.actual.mono fun r _ _ => r.1.good _)
      (h.actual.mono fun r => r.1.high)
      h.near h.close hi
      (shade.mono fun s z y hy => (s (tx z y) (.inr hy)).self_of_nhds) low src
    have := Energy.raw.mpr defends
    simpa only [uncurry_j1, uncurry_curry] using this
  exact j.dom fun x _ => .of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_snd_le (WJ.j1 v x)))

omit [DecidableEq I] in
lemma Body.metric (h : Body l) (y : Sp) : Bichar.Regular (LC.met l) y := by
  have cd := h.main.cd (m := 2) (by decide)
  refine ⟨cd.contDiffAt.matrix_inv (h.good y).1.det_ne, .of_forall fun x => ?_⟩
  obtain ⟨s,e⟩ := h.good x
  refine ⟨s.inv, ?_⟩
  rw [LC.met, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr s.det_ne), e]
  exact neg_lt_zero.mpr one_pos

lemma Body.extend (h : Body l) (c) : Body (extend c l) :=
  ⟨(h.high.prod (h.main.gradient (by decide))).map (raised (I := I) c), h.main, h.good⟩

lemma Compare.slope_close (h : Compare d n l t) :
    Ground.curry (Slot.slope t) - Ground.curry (Slot.slope l) ≺₀g[Iso 0 univ] 1 := by
  have hc := h.actual.mono fun r => (r.1.main.sub h.ref.main).reg (m := 1) (by decide)
  refine ((h.near.iso_j1 (k := 0) hc (.of_forall .univ)).iso_clm
    (ContinuousLinearMap.snd ..)).congr ?_
  filter_upwards [h.actual] with _ r
  have d₁ := (r.1.main.cd (m := 2) (by decide)).differentiable (by decide)
  have d₂ := (h.ref.main.cd (m := 2) (by decide)).differentiable (by decide)
  funext z y
  rw [← uncurry_tx (Ground.j1 _), uncurry_j1,
    show (Ground.curry (mainPart t) - Ground.curry (mainPart l)).uncurry = _ from
      uncurry_curry (mainPart t - mainPart l),
    Laser.j1_sub (d₁ _) (d₂ _)]
  rfl

lemma Compare.choose_weather [Gear.ZephyrAPI] (h : Compare d (n+1) l t) :
    ∃ c, Weather d n (extend c l) := by
  rcases h.weather with s | ⟨K,ν,v,inK,sub,z,r,pos,neg⟩
  · exact ⟨0,.inl s⟩
  have hz : Gear.Zephyr d.P ν (LC.met (Ground.curry l).uncurry) K := by
    refine z.conformal (by
      intro x
      rw [uncurry_curry, LC.met, LC.met, h.period]) (by
      rw [uncurry_curry]
      exact fun x _ => h.ref.metric x) ?_
    intro x hx
    rw [LC.met, r.principal x hx]
    exact Gear.symbol_inv (z.reg x hx).sliced
  obtain ⟨c,ht⟩ := Slot.thermal hz pos
    (by rw [uncurry_curry]; exact h.period) z.basin.compact
    (by rw [uncurry_curry]; exact h.ref.high.cd (m := 2) (by decide))
    r.thermal
  rw [prolong, uncurry_curry] at ht
  refine ⟨c, .inr ⟨K,ν,v+ν,inK,sub,z,
    ⟨r.principal,curry_periodic (extend_period c h.period),ht⟩,pos,?_⟩⟩
  rw [Nat.cast_add, Nat.cast_one] at neg
  linear_combination neg

lemma Compare.advance [Gear.ZephyrAPI] (h : Compare d (n+1) l t) :
    ∃ c : ℝ, Compare d n (extend c l) (extend c t) := by
  obtain ⟨c,we⟩ := h.choose_weather
  refine ⟨c,h.ref.extend c, h.actual.mono (fun r => ⟨r.1.extend c, fun _ => rfl⟩),
    h.same, extend_period c h.period, we, h.near,
    ((h.close.iso_prod h.slope_close).iso_clm (raised (I := I) c)).congr ?_⟩
  exact .of_forall (funext fun z => funext fun y => map_sub (raised c)
    (t (tx z y), Slot.slope t (tx z y)) (l (tx z y), Slot.slope l (tx z y)))

lemma Compare.armor [BulwarkAPI] [Gear.ZephyrAPI] (h : Compare d n l t) (firm : d.Firm q₀ b) :
    Armor d n t := by
  induction n generalizing I with
  | zero => rw [Armor]; exact h.endpoint firm
  | succ n ih =>
      obtain ⟨c,we⟩ := h.advance
      rw [Armor]
      exact ⟨c, ih we⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Pen
