module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Shell.SolveCorrection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateDivergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.APSpinRep
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemDTurn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Shell evolution via a Cartesian realization

We deduce `Shell.Solvable` from torus stability. First solve a
Cartesian symmetric-hyperbolic problem (`Cart`), then apply
to the shell as follows.

1. Coordinates: Cartesian location records the time, encodes v
   as a radius, and records the spherical point. Choose sections
   of the spin-frame bundle with smooth nonnegative weights.
2. Realize the intrinsic field as a readout of a Cartesian field
   with values in a larger vector space. We use a trivialization
   after adding complementary components.
3. Realize the equation as a symmetric Cartesian system in each
   section: test the intrinsic equation against test vectors given
   by the same readout map. Add transport in the complement to
   retain positive energy on the enlarged space.
4. Solve a weighted sum of these systems. The readout is then
   an intrinsic solution: by spin compatibility one can test all
   active summands at once with an encoding of the intrinsic
   residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching.PDE Function AP.Localization

/-!
## Cartesian symmetric-hyperbolic problem

On a compact set, with passive parameters. `k + 30` derivatives suffice
for convergence through order `k` jointly in all variables, including the
passive ones. One may additionally ask for smooth persistence in active variables.

Initial datum and limit solution are zero. A size restriction on the spatial domain is
convenient for periodizing the problem.

Also a version combining several inputs by weighted sums (`solve_many`).
-/

namespace Cart

variable {P E Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Coefficients multiplying the four derivatives, and a lower order term,
all covector valued. -/
structure System (P E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : Fin 4 → P × E → Forms.Bil E
  F : P × E → E →L[ℝ] ℝ

def System.resid (S : System P E) (p : P) (u : V 4 → E) (x : V 4) : E →L[ℝ] ℝ :=
  ∑ j, S.B j (p, u x) (pd j u x) + S.F (p, u x)

structure Nice (S : System P E) (z : P × E) : Prop where
  cdB (i) : ContDiffAt ℝ ∞ (S.B i) z
  cdF : ContDiffAt ℝ ∞ S.F z
  sym (i v w) : S.B i z v w = S.B i z w v

/-- Symmetric system, parameters converging through order `k + 30`
and optionally eventually smooth (the `flag`). Kinetic energy positive
at the reference, which has to be an exact solution through a neighborhood. -/
structure Fit (S : System P E) (flag : Prop) (k : ℕ) (l : Filter ι)
    (a : ι → Y → P) (a₀ : Y → P) (x : Y) : Prop where
  conv : StrongAt flag (k + 30) l a a₀ x
  nice : ∀ᶠ z in 𝓝 (a₀ x, (0 : E)), Nice S z
  pos (v) : v ≠ 0 → 0 < S.B 0 (a₀ x, 0) v v
  quiet : ∀ᶠ y in 𝓝 x, S.F (a₀ y, 0) = 0

variable {S : System P E} {flag : Prop} {k : ℕ} {l : Filter ι}

/-!
## Normalize and globalize
-/

def domain (S : System P E) := interior {z | Nice S z ∧ IsEnergy (S.B 0 z)}

lemma Fit.mem [FiniteDimensional ℝ E] {a : ι → Y → P} {a₀ : Y → P} {x}
    (h : Fit S flag k l a a₀ x) :
    (a₀ x, 0) ∈ domain S := by
  have c := (h.nice.self_of_nhds.cdB 0).continuousAt
  exact mem_interior_iff_mem_nhds.mpr
    ((h.nice.and (Propagation.Divergence.eventually_positive c h.pos)).mono
      fun _ g => ⟨g.1, g.1.sym 0, g.2⟩)

lemma invertible [FiniteDimensional ℝ E] {H : Forms.Bil E}
    (e : IsEnergy H) : H.IsInvertible := by
  have dim : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E :=
    LinearMap.toContinuousLinearMap.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have inj : Injective H := (injective_iff_map_eq_zero H).mpr fun x hx => by
    by_contra ne
    exact (e.2 _ ne).ne' (by rw [hx]; rfl)
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq H.toLinearMap inj dim.symm).toContinuousLinearEquiv,
    rfl⟩

variable {T : Torus.Law P E}

/-- The given Cartesian system in evolution form at a point. -/
structure Native (S : System P E) (T : Torus.Law P E) (z : P × E) : Prop where
  inv : (S.B 0 z).IsInvertible
  a (i) : T.A i z = (S.B 0 z).inverse ∘L (-S.B i.succ z)
  f : T.F z = (S.B 0 z).inverse (-S.F z)

/-- A compact family of native problems can all be represented in a
single global law (via `VarSymSystem.globalize`). -/
lemma normalize [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    {K : Set (P × E)} (hk : IsCompact K) (sub : K ⊆ domain S) :
    ∃ T : Torus.Law P E, ∀ z ∈ K, ∀ᶠ y in 𝓝 z, Native S T y := by
  have n {z} (h : z ∈ domain S) : Nice S z := (interior_subset h).1
  have e {z} (h : z ∈ domain S) : IsEnergy (S.B 0 z) := (interior_subset h).2
  have hi {z} (h : z ∈ domain S) := invertible (e h)
  have ci {z} (h : z ∈ domain S) : ContDiffAt ℝ ∞ (fun y => (S.B 0 y).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) z
      (hi h).contDiffAt_map_inverse ((n h).cdB 0)
  let V : VarSymSystem P E := {
    dom := domain S
    open_dom := isOpen_interior
    B := S.B 0
    A := fun i z => (S.B 0 z).inverse ∘L (-S.B i.succ z)
    F := fun z => (S.B 0 z).inverse (-S.F z)
    energy := fun _ h => e h
    smooth_A := fun i _ h => ((ci h).clm_comp ((n h).cdB _).neg).contDiffWithinAt
    smooth_F := fun _ h => ((ci h).clm_apply (n h).cdF.neg).contDiffWithinAt
    smooth_B := fun _ h => ((n h).cdB 0).contDiffWithinAt
    sym := fun i z h v w => by
      dsimp
      rw [(e h).1 v]
      simp only [(hi h).self_apply_inverse, neg_apply, (n h).sym _ v w] }
  obtain ⟨W, all, eqn⟩ := V.globalize hk sub
  have m (z) : z ∈ W.dom := all.symm ▸ mem_univ z
  let T : Torus.Law P E :=
    ⟨W.A, W.F, W.B, fun i => contDiffOn_univ.mp (all ▸ W.smooth_A i),
      contDiffOn_univ.mp (all ▸ W.smooth_F), contDiffOn_univ.mp (all ▸ W.smooth_B),
      fun _ => W.energy _ (m _), fun i _ => W.sym i _ (m _)⟩
  refine ⟨T, fun z hz => ?_⟩
  filter_upwards [eqn z hz, V.open_dom.mem_nhds (sub hz)] with y eq h
  exact ⟨hi h, eq.1, eq.2.1⟩

/-!
## Extend the parameter

Introduce a forcing parameter, to keep zero as the reference solution
even after extending to full spacetime. Then periodize.
-/

/-- Isolate the inhomogeneous term as a new parameter, to be set to
`T.F (p, 0)` to recover the original law. Thus where the problem is
native we can solve the enlarged evolution equation (`Native.solves`);
and the corresponding parameter family converges strongly, with
zero as the limiting force (`Native.pack`). -/
def force (T : Torus.Law P E) : Torus.Law (P × E) E where
  A i z := T.A i (z.1.1, z.2)
  F z := T.F (z.1.1, z.2) - T.F (z.1.1, 0) + z.1.2
  B z := T.B (z.1.1, z.2)
  cdA i := (T.cdA i).comp (contDiff_fst.fst.prodMk contDiff_snd)
  cdF := ((T.cdF.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub
    (T.cdF.comp (contDiff_fst.fst.prodMk contDiff_const))).add contDiff_fst.snd
  cdB := T.cdB.comp (contDiff_fst.fst.prodMk contDiff_snd)
  energy _ := T.energy _
  sym i _ := T.sym i _

lemma Native.solves {p : P} {r u x}
    (n : Native S T (p, u x)) (h : r x = (p, T.F (p, 0))) (e : (force T).Equation r u x) :
    S.resid p u x = 0 := by
  rw [System.resid, Fin.sum_univ_succ, e, h, map_add, map_sum]
  simp only [force, sub_add_cancel, n.a, n.f, ContinuousLinearMap.comp_apply,
    n.inv.self_apply_inverse, neg_apply, Finset.sum_neg_distrib]
  abel

lemma Native.pack {a : ι → Y → P} {a₀ : Y → P} {x}
    (n : ∀ᶠ z in 𝓝 (a₀ x, 0), Native S T z)
    (h : Fit S flag k l a a₀ x) :
    StrongAt flag (k + 30) l (fun i y => (a i y, T.F (a i y, 0))) (fun y => (a₀ y, 0)) x := by
  refine h.conv.prodMk ((h.conv.post
    (T.cdF.comp (contDiff_id.prodMk (contDiff_const (c := 0))))).congr_limit ?_)
  filter_upwards [h.quiet, (h.conv.cd.continuousAt.prodMk continuousAt_const).eventually n] with y e g
  simp only [comp_apply, id_eq, g.f, e, neg_zero, map_zero]

/-- Extend the parameters to all space with the limit forcing still zero. -/
lemma extend_param [FiniteDimensional ℝ Y] {K : Set Y} (hk : IsCompact K)
    {f : ι → Y → P × E} {f₀ : Y → P}
    (h : ∀ y ∈ K, StrongAt flag k l f (fun y => (f₀ y, 0)) y) :
    ∃ g, ∃ g₀ : Y → P, (∀ y, TendsCAt k l g (fun y => (g₀ y, 0)) y) ∧
      (∀ᶠ i in l, ContDiff ℝ (tier flag k) (g i)) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ i, g i y = f i y := by
  have cd : ∀ᶠ z in l ×ˢ 𝓝ˢ K, ContDiffAt ℝ (tier flag k) (f z.1) z.2 :=
    hk.mem_prod_nhdsSet_of_forall fun y hy => high (h y hy)
  obtain ⟨A, hA, U, hU, d⟩ := eventually_prod_iff.mp cd
  obtain ⟨s, c, _, o, sub⟩ := cut hk.isClosed (hU.and
    (eventually_nhdsSet_iff_forall.mpr fun y hy => near (h y hy)))
  refine ⟨fun i y => s y • f i y, fun y => s y • f₀ y, fun y => ?_, ?_, ?_⟩
  · have e := (strong_cut c (x := y) (fun m => (sub m).2)).tends
    simpa only [Prod.smul_mk, smul_zero] using e
  · filter_upwards [hA] with i hi
    exact contDiff_iff_contDiffAt.mpr fun _ =>
      cd_cut (c.of_le tier_le).contDiffAt (fun m => d hi (sub m).1)
  · filter_upwards [o] with y hy i
    rw [hy, one_smul]

lemma wrap {D : Set (V 4)} (size : ∀ x ∈ D, ‖sp x‖ < 1 / 4) :
    ∃ f, ContDiff ℝ ∞ f ∧ PerOn univ f ∧ f =ᶠ[𝓝ˢ D] id := by
  obtain ⟨g, p, c, _, e⟩ := exists_contDiff_periodic_local_id_ball
    0 (r := 1 / 4) (by norm_num) zero_lt_one (by norm_num)
  refine ⟨fun x => tx (x 0) (g (sp x)),
    (contDiff_apply ..).tx (c.comp contDiff_id.sp),
    fun t _ x n => ?_, eventually_nhdsSet_iff_forall.mpr fun x hx => ?_⟩
  · simp [slice, p x n]
  · have near := ((continuous_id'.sp.tendsto x).norm.eventually_lt_const (size x hx))
    filter_upwards [near] with y hy
    rw [e (mem_closedBall_zero_iff.mpr hy.le), id_eq, tx_sp]
    rfl

variable {K : Set Y} {D : Set (V 4)}

section Solve
variable {a : ι → Y × V 4 → P} {a₀ : Y × V 4 → P}
  [FiniteDimensional ℝ Y]

/-- Extend and periodize, retaining the original parameters locally. -/
lemma periodic
    (hk : IsCompact (K ×ˢ D)) (size : ∀ x ∈ D, ‖sp x‖ < 1 / 4)
    (h : ∀ z ∈ K ×ˢ D, Fit S flag k l a a₀ z)
    (n : ∀ z ∈ K ×ˢ D, ∀ᶠ w in 𝓝 (a₀ z, 0), Native S T w) :
    ∃ p p₀, Torus.Input (force T) k l p p₀ ∧
      (∀ᶠ i in l, flag → ∀ y, ContDiff ℝ ∞ (p i y)) ∧
      ∀ z ∈ K ×ˢ D, ∀ᶠ w in 𝓝 z, ∀ i, p i w.1 w.2 = (a i w, T.F (a i w, 0)) := by
  obtain ⟨g, g₀, t, d, e⟩ := extend_param hk (fun z hz => Native.pack (n z hz) (h z hz))
  obtain ⟨f, c, r, idf⟩ := wrap size
  have c' : ContDiff ℝ ((k + 30 : ℕ) : ℕ∞ω) (fun z : Y × V 4 => (z.1, f z.2)) :=
    contDiff_fst.prodMk ((c.of_le fin_le).comp contDiff_snd)
  refine ⟨fun i y x => g i (y, f x), fun y x => (g₀ (y, f x), 0),
    ⟨fun z => c'.contDiffAt.tendsCAt.andThen (t _),
     fun y => r.comp (fun x => (g₀ (y, x), 0)), fun _ _ => by simp [force],
     d.mono fun i cd => ⟨(cd.of_le le_tier).comp c', fun y => r.comp (fun x => g i (y, x))⟩⟩,
    d.mono fun _ cd b _ => (cd.of_le (tier_eq b).ge).comp (contDiff_const.prodMk c),
    fun z hz => ?_⟩
  filter_upwards [e.filter_mono (nhds_le_nhdsSet hz),
    (continuousAt_snd.tendsto.mono_right (nhds_le_nhdsSet hz.2)).eventually idf] with w hw ef i
  rw [ef]
  exact hw i

/-!
## Solve on Cartesian compacta
-/

lemma cover (h : IsCompact D) (t : ℝ) :
    ∃ I : Torus.Window, I.t = t ∧ D ⊆ I.region := by
  obtain ⟨r, sub⟩ := ((h.image (continuous_apply 0)).insert t).isBounded.subset_ball t
  rw [Real.ball_eq_Ioo] at sub
  exact ⟨⟨_, _, t, sub (mem_insert ..)⟩, rfl, fun x hx => sub (.inr ⟨x, hx, rfl⟩)⟩

/-- Perturbation theorem through a compact set. Notice that we need no
hypothesis on the shape, and allow an arbitrary choice of initial time.
This is an existence theorem; we get solutions by extending, and don't
ask uniqueness. -/
theorem solve [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (tor : Torus.Robust k)
    (hk : IsCompact K) (hd : IsCompact D) (size : ∀ x ∈ D, ‖sp x‖ < 1 / 4)
    (h : ∀ z ∈ K ×ˢ D, Fit S flag k l a a₀ z) (t : ℝ) :
    ∃ u : ι → Y → V 4 → E,
      StrongNear k l (fun i => uncurry (u i)) (fun _ => 0) (K ×ˢ D) ∧
      ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ x ∈ D,
        ContDiffAt ℝ (tier flag k) (u y.1 y.2) x ∧
        S.resid (a y.1 (y.2, x)) (u y.1 y.2) x = 0 ∧
        (x 0 = t → u y.1 y.2 x = 0) := by
  obtain ⟨I, rfl, sub⟩ := cover hd t
  have op : IsOpen I.region := isOpen_slab isOpen_Ioo
  let f z := (a₀ z, (0 : E))
  have comp : IsCompact (f '' (K ×ˢ D)) :=
    (hk.prod hd).image_of_continuousOn fun z hz =>
      ((h z hz).conv.cd.continuousAt.prodMk continuousAt_const).continuousWithinAt
  obtain ⟨T, hn⟩ := normalize comp (image_subset_iff.mpr fun z hz => (h z hz).mem)
  have n := forall_mem_image.mp hn
  obtain ⟨p, p₀, m, s, eq⟩ := periodic (hk.prod hd) size h n
  have run := tor m I
  refine ⟨fun i => Torus.run (force T) I (p i), fun z hz => ?_,
    uniform hk hd (fun z hz => ?_)⟩
  · filter_upwards [continuousAt_snd.eventually (op.mem_nhds (sub hz.2))] with w hw
    exact (run w.1).1 _ hw
  have c := (run z.1).1 z.2 (sub hz.2)
  have near := ((h z hz).conv.tends.tendsto.prodMk_nhds c.tendsto).eventually (n hz)
  filter_upwards [near, c.eventually_contDiffAt le_rfl (by simp),
    (tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually (run z.1).2,
    tendsto_fst.eventually s, tendsto_snd.eventually (eq z hz),
    (continuousAt_snd.tendsto.comp tendsto_snd).eventually (op.mem_nhds (sub hz.2))]
    with w mem cd sol sm e hw
  refine ⟨?_, mem.solves (e w.1) (sol.eqn _ hw), sol.trace _⟩
  unfold tier
  split
  · exact (sol.smooth (sm ‹_› _)).contDiffAt (op.mem_nhds hw)
  · exact cd.comp (f := fun x => (w.2.1, x)) w.2.2 (contDiffAt_const.prodMk contDiffAt_id)

end Solve

/-!
## Combining finitely many inputs

Use the same law with finitely many parameter fields; we can
solve a weighted sum of the equations, as this simply corresponds
to a new symmetric system (the weights now also act as parameters).
-/

variable {J : Type} [Fintype J]

variable (J) in
def combine (S : System P E) : System (J → ℝ × P) E where
  B n z := ∑ j, (z.1 j).1 • S.B n ((z.1 j).2, z.2)
  F z := ∑ j, (z.1 j).1 • S.F ((z.1 j).2, z.2)

/-- Shortcut for instance synthesis (e.g. on spaces of bilinear forms). -/
lemma cd_scale {f : P → ℝ} {g : P → E} {x}
    (c : ContDiffAt ℝ ∞ f x) (d : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => f y • g y) x :=
  c.smul d

lemma combine_nice {z} (n : ∀ j, Nice S ((z.1 j).2, z.2)) : Nice (combine J S) z := by
  have h j : ContDiffAt ℝ ∞ (fun z : (J → ℝ × P) × E => z.1 j) z :=
    contDiffAt_pi.mp contDiffAt_fst j
  refine ⟨fun i => ContDiffAt.sum fun j _ =>
    cd_scale (h j).fst (((n j).cdB i).comp z ((h j).snd.prodMk contDiffAt_snd)),
    ContDiffAt.sum fun j _ => cd_scale (h j).fst ((n j).cdF.comp z ((h j).snd.prodMk contDiffAt_snd)),
    fun i v u => ?_⟩
  simp only [combine, sum_apply, smul_apply, (n _).sym _ v u]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma combine_resid (p : J → ℝ × P) (u : V 4 → E) (x : V 4) :
    (combine J S).resid p u x = ∑ j, (p j).1 • S.resid (p j).2 u x := by
  simp only [System.resid, combine, sum_apply, smul_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [← Finset.smul_sum, smul_add]

lemma strong_pi {x : Y} {f : ι → Y → J → P} {g : Y → J → P}
    (h : ∀ j, StrongAt flag k l (fun i y => f i y j) (fun y => g y j) x) :
    StrongAt flag k l f g x := by
  refine ⟨((eventually_all.mpr fun j => (h j).conv).mono fun _ e => TendsCAt.pi e), fun b => ?_⟩
  exact (eventually_all.mpr fun j => (h j).smooth b).mono fun _ e => contDiffAt_pi.mpr e

/-- Nonnegative weights, not all zero. -/
structure Weights (w : J → ℝ) : Prop where
  nonneg (j) : 0 ≤ w j
  active : ∃ j, 0 < w j

lemma Weights.pos {w f : J → ℝ} (h : Weights w)
    (p : ∀ j, w j ≠ 0 → 0 < f j) : 0 < ∑ j, w j * f j := by
  obtain ⟨i, g⟩ := h.active
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos g (p i g.ne')⟩
  rcases (h.nonneg j).eq_or_lt with e | g
  · rw [← e, zero_mul]
  · exact (mul_pos g (p j g.ne')).le

lemma combine_fit {w : J → Y → ℝ} {a : J → ι → Y → P} {a₀ : J → Y → P} {x}
    (cw : ∀ j, ContDiff ℝ ∞ (w j))
    (wt : Weights (fun j => w j x))
    (h : ∀ j, Fit S flag k l (a j) (a₀ j) x) :
    Fit (combine J S) flag k l
      (fun i y j => (w j y, a j i y)) (fun y j => (w j y, a₀ j y)) x where
  conv := strong_pi fun j =>
    StrongAt.prodMk (.fixed (.of_forall fun _ => (cw j).contDiffAt)) (h j).conv
  nice := by
    refine (eventually_all.mpr fun j => ?_).mono fun z => combine_nice
    have c : Continuous (fun z : (J → ℝ × P) × E => ((z.1 j).2, z.2)) :=
      (continuous_pi_iff.mp continuous_fst j).snd.prodMk continuous_snd
    exact (c.tendsto _).eventually (h j).nice
  pos v ne := by
    simp only [combine, sum_apply, smul_apply, smul_eq_mul]
    exact wt.pos fun j _ => (h j).pos v ne
  quiet := by
    filter_upwards [eventually_all.mpr fun j => (h j).quiet] with y e
    simp [combine, e]

/-- One can solve a weighted sum of the equations. -/
theorem solve_many [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {w : J → V 4 → ℝ} {a : J → ι → Y × V 4 → P} {a₀ : J → Y × V 4 → P}
    (tor : Torus.Robust k)
    (hk : IsCompact K) (hd : IsCompact D) (size : ∀ x ∈ D, ‖sp x‖ < 1 / 4)
    (cw : ∀ j, ContDiff ℝ ∞ (w j)) (wt : ∀ x ∈ D, Weights (fun j => w j x))
    (h : ∀ z ∈ K ×ˢ D, ∀ j, Fit S flag k l (a j) (a₀ j) z) (t : ℝ) :
    ∃ u : ι → Y → V 4 → E,
      StrongNear k l (fun i => uncurry (u i)) (fun _ => 0) (K ×ˢ D) ∧
      ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ x ∈ D,
        ContDiffAt ℝ (tier flag k) (u y.1 y.2) x ∧
        (∑ j, w j x • S.resid (a j y.1 (y.2, x)) (u y.1 y.2) x) = 0 ∧
        (x 0 = t → u y.1 y.2 x = 0) := by
  simpa only [combine_resid, comp_apply] using solve tor hk hd size (fun z hz =>
    combine_fit (fun j => (cw j).comp contDiff_snd) (wt z.2 hz.2) (h z hz)) t

end Cart

namespace Shell

namespace Realize

variable (B : Box) (d : ℝ) {p : Pt}

/-!
## The shell as a compact subset in Cartesian coordinates
-/

/-- Use the exponential to encode v as a strictly positive radius,
small enough for our Cartesian theorem. -/
def r (p : Pt) := Real.exp (p.v - B.hi) / 8

/-- The shell projection: invariant under spin-frame changes.
Its time component has no angular dependence. -/
def place (p : Pt) := tx (tau d p) (r B p • n p.u)

local notation "π" => place B d

def region := π '' unit B

lemma time : π p 0 = tau d p := tx_zero ..

lemma place_inv : IsInv π := by
  intro p _ c ne
  rw [place, place, Pt.turn_u, n_smul ne]
  rfl

lemma cd_place (nz : p.u ≠ 0) : ContDiffAt ℝ ∞ π p :=
  (contDiffAt_fst.snd.sub (contDiffAt_const.mul contDiffAt_fst.fst)).tx
    (((contDiffAt_fst.fst.sub contDiffAt_const).exp.div_const 8).smul
      ((contDiffAt_n nz).comp p contDiffAt_snd))

lemma time_leg (nz : p.u ≠ 0) (i) :
    legD π p i 0 = quad (-d) 0 0 1 i := by
  have b := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h : HasFDerivAt (tau d) _ p := b.snd.sub (b.fst.const_smul d)
  have e := DFunLike.congr_fun
    (fderiv_apply ((cd_place B d nz).differentiableAt (by simp)) 0).symm (leg p i)
  refine e.trans ?_
  rw [show (fun p => π p 0) = tau d from funext (fun _ => time ..), h.fderiv]
  change (leg p i).w - d * (leg p i).v = _
  cases i using quadCases <;> simp [leg, dv, dw, Pt.v, Pt.w]

variable {B d}

lemma r_pos : 0 < r B p := div_pos (Real.exp_pos _) (by norm_num)

lemma radius (nz : p.u ≠ 0) : rad (sp (π p)) = r B p := by
  rw [place, sp_tx, rad_smul, rad_n nz, mul_one, abs_of_pos r_pos]

lemma sp_ne (x) (hx : x ∈ region B d) : sp x ≠ 0 := by
  obtain ⟨p, m, rfl⟩ := hx
  exact rad_pos_iff.mp (by rw [radius (unit_sub m).2.2]; exact r_pos)

lemma size (x) (hx : x ∈ region B d) : ‖sp x‖ < 1 / 4 := by
  obtain ⟨p, m, rfl⟩ := hx
  apply (norm_le_rad _).trans_lt
  rw [radius (unit_sub m).2.2, r]
  exact (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (sub_nonpos.mpr m.1.1.2))
    (by norm_num)).trans_lt (by norm_num)

lemma compact (hb : B.Tidy) : IsCompact (region B d) :=
  (unit_compact hb).image_of_continuousOn fun _ m =>
    (cd_place _ _ (unit_sub m).2.2).continuousAt.continuousWithinAt

lemma to_unit (hp : p ∈ B.set) : ∃ r : ℝ, 0 < r ∧ p.turn r ∈ unit B := by
  obtain ⟨r, hr, e⟩ := exists_smul_qsq_real hp.2.2
  exact ⟨r, hr, ⟨hp.1, hp.2.1⟩, e⟩

lemma mem (hp : p ∈ B.set) : π p ∈ region B d := by
  obtain ⟨r, hr, m⟩ := to_unit hp
  exact ⟨_, m, (place_inv B d).radialSpin _ hp.2.2 r hr⟩

/-!
## Sections, with weights adapted to their domains
-/

/-- Local angular section. For convenience, globally defined
and smooth, landing in unit spinors even when inactive. The key
point is that this does not require a global right inverse. -/
structure Patch where
  f : V 3 → Q
  w : V 4 → ℝ
  cf : ContDiff ℝ ∞ f
  cw : ContDiff ℝ ∞ w
  unit (y) : qsq (f y) = 1
  nonneg (x) : 0 ≤ w x
  lifts (x) : w x ≠ 0 → n (f (sp x)) = dir (sp x)

lemma patch {x : V 4} (nz : sp x ≠ 0) : ∃ j : Patch, 0 < j.w x := by
  obtain ⟨f, c, e⟩ := exists_local_spinor nz
  -- Clip the argument so the section extends globally.
  obtain ⟨g, _, cg, m, eq⟩ := exists_contDiff_periodic_local_id
    ((c.eventually (by simp)).and e)
  obtain ⟨w, cw, b, o, sub⟩ := cut (isClosed_singleton (x := sp x))
    (by rw [nhdsSet_singleton]; exact eq)
  rw [nhdsSet_singleton] at o
  refine ⟨⟨f ∘ g, w ∘ sp, contDiff_iff_contDiffAt.mpr fun y =>
    ((m y).1.of_le le_top).comp y cg.contDiffAt, cw.comp contDiff_sp,
    fun y => (m y).2.1, fun _ => (b _).1, fun y h => ?_⟩, ?_⟩
  · exact (m _).2.2.trans (congrArg dir (sub (subset_tsupport _ h)))
  · exact lt_of_lt_of_eq one_pos o.self_of_nhds.symm

lemma patches (hb : B.Tidy) :
    ∃ J : Finset Patch, ∀ x ∈ region B d, Cart.Weights (fun j : J => j.1.w x) := by
  obtain ⟨J, h⟩ := (compact (d := d) hb).elim_finite_subcover (fun j : Patch => {x | 0 < j.w x})
    (fun j => isOpen_lt continuous_const j.cw.continuous)
    (fun x hx => mem_iUnion.mpr (patch (sp_ne x hx)))
  refine ⟨J, fun x hx => ⟨fun j => j.1.nonneg x, ?_⟩⟩
  obtain ⟨j, m, p⟩ := mem_iUnion₂.mp (h hx)
  exact ⟨⟨j, m⟩, p⟩

variable (B d) in
/-- A section, returning the correct fiber on the active set
and still returning unit-shell points on the whole region. This
lets us set up smooth Cartesian equations for every patch everywhere
(even though away from the active set they will play no role). -/
def lift (j : Patch) (x : V 4) : Pt :=
  let v := Real.log (8 * rad (sp x)) + B.hi
  ((v, x 0 + d * v), j.f (sp x))

lemma cd_lift (j : Patch) {x} (nz : sp x ≠ 0) :
    ContDiffAt ℝ ∞ (lift B d j) x := by
  have cv : ContDiffAt ℝ ∞ (fun z => Real.log (8 * rad (sp z)) + B.hi) x :=
    ((contDiffAt_const.mul ((contDiffAt_rad nz).comp x contDiff_sp.contDiffAt)).log
      (mul_ne_zero (by norm_num) (rad_pos_iff.mpr nz).ne')).add contDiffAt_const
  exact (cv.prodMk ((contDiff_apply ..).contDiffAt.add (contDiffAt_const.mul cv))).prodMk
    (j.cf.comp contDiff_sp).contDiffAt

lemma lift_place (j : Patch) (nz : p.u ≠ 0) :
    lift B d j (π p) = (p.1, j.f (sp (π p))) := by
  rw [lift, radius nz, r, mul_div_cancel₀ _ (by norm_num), Real.log_exp, sub_add_cancel,
    time, tau, sub_add_cancel]

lemma lift_unit (j : Patch) {x} (hx : x ∈ region B d) : lift B d j x ∈ unit B := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [lift_place j (unit_sub hp).2.2]
  exact ⟨hp.1, j.unit _⟩

lemma lift_turn (j : Patch) (nz : p.u ≠ 0) (h : j.w (π p) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ lift B d j (π p) = p.turn c := by
  have e : n (j.f (sp (π p))) = n p.u := by
    rw [j.lifts _ h, place, sp_tx, dir_smul r_pos, dir_eq (rad_n nz)]
  rw [lift_place j nz]
  obtain ⟨c, hc, e⟩ := (n_eq_iff nz (ne_zero_of_qsq (j.unit _))).mp e
  exact ⟨c, hc, Prod.ext rfl e⟩

/-!
## Encoding spin-covariant fields
-/

variable {P E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {R : ℂ → E →L[ℝ] E}

/-- Exhibiting the state bundle as a summand of a trivial bundle:
decode with T and encode with J. (The complement need not be
trivial.) We also choose a positive definite form in the ambient
state space. -/
structure Code (R : ℂ → E →L[ℝ] E)
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  H : Forms.Bil X
  energy : IsEnergy H
  T : Pt → X →L[ℝ] E
  J : Pt → E →L[ℝ] X
  cdT (p : Pt) : p.u ≠ 0 → ContDiffAt ℝ ∞ T p
  cdJ (p : Pt) : p.u ≠ 0 → ContDiffAt ℝ ∞ J p
  right (p : Pt) : p.u ≠ 0 → ∀ v, T p (J p v) = v
  decode (p : Pt) : p.u ≠ 0 → ∀ c, c ≠ 0 → ∀ v, T (p.turn c) v = R c (T p v)
  encode (p : Pt) : p.u ≠ 0 → ∀ c, c ≠ 0 → ∀ v, J (p.turn c) (R c v) = J p v

lemma code [FiniteDimensional ℝ E] (spin : SpinAction R) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      FiniteDimensional ℝ X ∧ Nonempty (Code R X) := by
  let g : SpinRep E :=
    ⟨R, by simpa using spin.radial _ one_pos, fun hc hd => spin.mul _ _ hc hd, spin.cd⟩
  obtain ⟨H, h⟩ := exists_isEnergy (E × E)
  refine ⟨E × E, inferInstance, inferInstance, inferInstance, ?_⟩
  exact ⟨⟨H, h, fun p => g.T p.u, fun p => g.S p.u,
    fun p nz => (g.contDiffAt_T nz).comp p contDiffAt_snd,
    fun p nz => (g.contDiffAt_S nz).comp p contDiffAt_snd,
    fun _ nz => g.T_S nz, fun _ nz _ ne => g.T_smul ne nz,
    fun _ nz _ ne => g.S_smul ne nz⟩⟩

namespace Code
variable (C : Code R X)

/-- Complementary projection onto the kernel of the decoding map. -/
def proj (p : Pt) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (C.J p).comp (C.T p)

lemma cd_proj (nz : p.u ≠ 0) : ContDiffAt ℝ ∞ C.proj p :=
  contDiffAt_const.sub ((C.cdJ _ nz).clm_comp (C.cdT _ nz))

lemma kernel (v : X) (hv : C.T p v = 0) : C.proj p v = v := by
  simp [proj, hv]

lemma proj_enc (nz : p.u ≠ 0) (v) : C.proj p (C.J p v) = 0 := by
  simp [proj, C.right p nz]

variable (B d) in
/-- Intrinsic field read off from a Cartesian field `u`. -/
def field (u : V 4 → X) (p : Pt) : E := C.T p (u (π p))

variable (B d) in
lemma cov (u) : Covaries R (C.field B d u) := by
  intro p nz c ne
  unfold field
  rw [C.decode p nz c ne, place_inv B d p nz c ne]

variable {u : V 4 → X}

lemma derivative (nz : p.u ≠ 0) (du : DifferentiableAt ℝ u (π p)) :
    legD (C.field B d u) p = fun l =>
      C.T p (fderiv ℝ u (π p) (legD π p l)) + legD C.T p l (u (π p)) := by
  have h : HasFDerivAt (C.field B d u) _ p :=
    ((C.cdT p nz).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (du.hasFDerivAt.comp p ((cd_place B d nz).differentiableAt (by simp)).hasFDerivAt)
  funext l
  rw [legD, h.fderiv]
  rfl

/-!
## Cartesian system

We use P × Pt as parameters; the Pt parameter is set by the
section. Pull both slots of the symmetric forms back by T, with
the symbol transformed by the Jacobian of `place`. The lower
order term also accounts for derivatives of T. We supplement
this by temporal transport on the complement.
-/

variable {S : Law P E}

variable (B d S) in
def system : Cart.System (P × Pt) X where
  B i := fun ((a, p), u) =>
    (∑ l, legD π p l i •
      S.H.bilinearComp ((S.A l (a, C.T p u)).comp (C.T p)) (C.T p)) +
      (if i = 0 then (1 : ℝ) else 0) • C.H.bilinearComp (C.proj p) (C.proj p)
  F := fun ((a, p), u) =>
    (S.H (S.eval ((a, C.T p u), fun l => legD C.T p l u))).comp (C.T p)

local notation "sys" => C.system B d S

lemma B_eval (i a u v w) :
    (sys).B i ((a, p), u) v w =
      (∑ l, legD π p l i * S.H (S.A l (a, C.T p u) (C.T p v)) (C.T p w)) +
      (if i = 0 then (1 : ℝ) else 0) * C.H (C.proj p v) (C.proj p w) := by
  simp only [system, add_apply, sum_apply, smul_apply]
  rfl

lemma F_eval (a u w) :
    (sys).F ((a, p), u) w =
      S.H (S.eval ((a, C.T p u), fun l => legD C.T p l u)) (C.T p w) := rfl

lemma quiet {a} (h : S.F (a, 0) = 0) : (sys).F ((a, p), 0) = 0 := by
  ext w
  simp only [F_eval, Law.eval, map_zero, Finset.sum_const_zero, h, add_zero]
  rfl

lemma positive {a} (nz : p.u ≠ 0) (tim : S.Timely d (a, 0)) (v : X) (ne : v ≠ 0) :
    0 < (sys).B 0 ((a, p), 0) v v := by
  have h : 0 < S.H (S.graph d (a, 0) (C.T p v)) (C.T p v) + C.H (C.proj p v) (C.proj p v) := by
    by_cases z : C.T p v = 0
    · simpa [z, C.kernel v z] using C.energy.2 v ne
    · exact add_pos_of_pos_of_nonneg (tim.2 _ z) (C.energy.nonneg _)
  simp only [B_eval, time_leg _ _ nz, Fin.sum_univ_four, quad_0, quad_1, quad_2, quad_3,
    map_zero, zero_mul, add_zero, one_mul, ↓reduceIte]
  rwa [Law.graph, sub_apply, smul_apply, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, sub_eq_add_neg, ← neg_mul, add_comm _ (-d * _)] at h

/-- Testing the Cartesian system against an encoded vector recovers
the intrinsic residual paired with that vector. -/
lemma readout (a : Pt → P) (nz : p.u ≠ 0) (du : DifferentiableAt ℝ u (π p)) (v) :
    (sys).resid (a p, p) u (π p) (C.J p v) = S.H (S.resid a (C.field B d u) p) v := by
  rw [Cart.System.resid, add_apply, sum_apply, F_eval, C.right p nz,
    Law.resid_eq, C.derivative nz du, eval_add, map_add, add_apply, map_sum, sum_apply]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [B_eval, C.proj_enc nz, map_zero, mul_zero, add_zero, C.right p nz, field]
  rw [Finset.sum_comm]
  simp only [fderiv_apply_eq_sum_pd, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

variable (B d) in
/-- Parameters in one patch. -/
def param (j : Patch) (a : Pt → P) (x : V 4) : P × Pt :=
  (a (lift B d j x), lift B d j x)

/-- A weighted sum of the patch equations detects the intrinsic
residual: take the test vector to be its encoding. Then in any
active patch we are pairing the corresponding residual with itself. -/
lemma detect {I : Finset Patch} {a : Pt → P}
    (nz : p.u ≠ 0) (du : DifferentiableAt ℝ u (π p)) (en : IsEnergy S.H)
    (covr : ∀ c : ℂ, c ≠ 0 →
      S.resid a (C.field B d u) (p.turn c) = R c (S.resid a (C.field B d u) p))
    (wt : Cart.Weights (fun j : I => j.1.w (π p)))
    (eq : ∑ j : I, j.1.w (π p) • (sys).resid (param B d j.1 a (π p)) u (π p) = 0) :
    S.resid a (C.field B d u) p = 0 := by
  let v := S.resid a (C.field B d u) p
  change v = 0
  by_contra nv
  have ev := DFunLike.congr_fun eq (C.J p v)
  simp only [sum_apply, smul_apply, smul_eq_mul] at ev
  refine (wt.pos (fun j h => ?_)).ne' ev
  obtain ⟨c, ne, e⟩ := lift_turn j.1 nz h
  have x := place_inv B d p nz c ne
  have k := C.encode p nz c ne v
  rw [param, e, ← k, ← x, C.readout a (smul_ne_zero ne nz) (by rwa [x]), covr c ne]
  refine en.2 (R c v) fun z => nv ?_
  rw [← C.right p nz v, ← k, z, map_zero, map_zero]

/-!
## Fitness of the realized system
-/

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma nice (s : S.Sound) {a} (nz : p.u ≠ 0) (dm : (a, 0) ∈ S.dom) :
    ∀ᶠ z in 𝓝 ((a, p), 0), Cart.Nice sys z := by
  have ct {z : (P × Pt) × X} (n : z.1.2.u ≠ 0) :=
    (C.cdT _ n).comp z contDiffAt_fst.snd
  have cp {z : (P × Pt) × X} (n : z.1.2.u ≠ 0) :=
    contDiffAt_fst.fst.prodMk ((ct n).clm_apply contDiffAt_snd)
  filter_upwards [continuousAt_fst.snd.snd.eventually_ne nz,
    (cp (z := ((a, p), 0)) nz).continuousAt.eventually (s.op.eventually_mem (by simpa))]
    with z n m
  refine ⟨fun i => ?_, ?_, fun i v w => ?_⟩
  · have cj := (cd_legD (cd_place B d n) (m := ∞) (by simp)).comp z contDiffAt_fst.snd
    have cq := (C.cd_proj n).comp z contDiffAt_fst.snd
    exact (ContDiffAt.sum fun l _ => Cart.cd_scale
      (contDiffAt_pi.mp (contDiffAt_pi.mp cj l) i)
      (Forms.cdAt_pullback contDiffAt_const (((s.cdA l m).comp z (cp n)).clm_comp (ct n)) (ct n))).add
      (Cart.cd_scale contDiffAt_const (Forms.cdAt_pullback contDiffAt_const cq cq))
  · have cf := (cd_legD (C.cdT _ n) (m := ∞) (by simp)).comp z contDiffAt_fst.snd
    have ce := (cp n).prodMk (contDiffAt_pi.mpr fun l =>
      (contDiffAt_pi.mp cf l).clm_apply contDiffAt_snd)
    exact (S.H.contDiff.contDiffAt.comp z ((s.cd_eval m _).comp z ce)).clm_comp (ct n)
  · rcases z with ⟨⟨a, p⟩, u⟩
    rw [B_eval, B_eval, C.energy.1]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) rfl
    rw [s.sym l (a, C.T p u) m, s.energy.1]

variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set Y} {flag : Prop} {k : ℕ} {l : Filter ι}
  {a : ι → Y → Pt → P} {a₀ : Y → Pt → P}

lemma fit (h : Data S R B K d flag k l a a₀)
    (z) (hz : z ∈ K ×ˢ region B d) (j : Patch) :
    Cart.Fit sys flag k l (fun i w => param B d j (a i w.1) w.2)
      (fun w => param B d j (a₀ w.1) w.2) z := by
  let f (w : Y × V 4) := (w.1, lift B d j w.2)
  have m := lift_unit j hz.2
  have g := h.fit (f z) ⟨hz.1, m⟩
  have n := (unit_sub m).2.2
  have t : StrongAt flag (k + 30) l (fun _ => f) f z := by
    apply StrongAt.fixed
    filter_upwards [continuousAt_snd.sp.eventually_ne (sp_ne _ hz.2)] with w e
    exact contDiffAt_fst.prodMk ((cd_lift j e).comp w contDiffAt_snd)
  refine ⟨(t.andThen g.conv).prodMk (t.post contDiff_snd),
    C.nice h.sound n g.timely.1, C.positive n g.timely, ?_⟩
  filter_upwards [t.cd.continuousAt.eventually g.quiet] with _ e using C.quiet e

/-!
## Solution through the shell
-/

lemma shrinks {u : ι → Y → V 4 → X}
    (t : StrongNear k l (fun i => uncurry (u i)) (fun _ => 0) (K ×ˢ region B d)) :
    Shrinks k l (fun i y => C.field B d (u i y)) K B := by
  intro z hz
  have cd {w : Y × Pt} (nz : w.2.u ≠ 0) : ContDiffAt ℝ k (fun x => (x.1, π x.2)) w :=
    contDiffAt_fst.prodMk (((cd_place B d nz).of_le fin_le).comp w contDiffAt_snd)
  filter_upwards [continuousAt_snd.snd.eventually_ne hz.2.2.2,
    (cd hz.2.2.2).continuousAt.eventually (t _ ⟨hz.1, mem hz.2⟩)] with w nz e
  simpa only [map_zero] using!
    (((C.cdT _ nz).comp w contDiffAt_snd).of_le fin_le).tendsCAt.clm_apply
      ((cd nz).tendsCAt.andThen e)

end Code

variable {Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Law P E} {K : Set Y} {flag : Prop} {k : ℕ} {l : Filter ι}
  {a : ι → Y → Pt → P} {a₀ : Y → Pt → P}

/-- Domain and regularity conditions propagate to any shrinking
candidate, uniformly by compactness and radial invariance. -/
lemma safe [FiniteDimensional ℝ E] (h : Data S R B K d flag k l a a₀)
    {u : ι → Y → Pt → E} (s : Shrinks k l u K B) (cov : ∀ i y, Covaries R (u i y)) :
    ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ p ∈ B.set,
      S.Timely d (a y.1 y.2 p, 0) ∧ ContDiffAt ℝ (tier flag k) (a y.1 y.2) p ∧
      (a y.1 y.2 p, u y.1 y.2 p) ∈ S.dom := by
  have good : ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ p ∈ unit B,
      S.Timely d (a y.1 y.2 p, 0) ∧ ContDiffAt ℝ (tier flag k) (a y.1 y.2) p ∧
      (a y.1 y.2 p, u y.1 y.2 p) ∈ S.dom := by
    refine uniform h.compact (unit_compact h.tidy) fun z hz => ?_
    have f := h.fit z hz
    have t := f.conv.tends.tendsto
    have tu := (s z ⟨hz.1, unit_sub hz.2⟩).self_of_nhds.tendsto
    filter_upwards [(t.prodMk_nhds tendsto_const_nhds).eventually
      ((timely_open h.sound d).eventually_mem f.timely),
      high f.conv, (t.prodMk_nhds tu).eventually (h.sound.op.eventually_mem f.timely.1)]
      with w tim cd dom
    exact ⟨tim, (cd.of_le (tier_mono le_self_add)).comp (f := fun p => (w.2.1, p)) w.2.2
      (contDiffAt_const.prodMk contDiffAt_id), dom⟩
  filter_upwards [good, h.compat] with y g c p hp
  obtain ⟨r, hr, m⟩ := to_unit hp
  obtain ⟨t, cd, d⟩ := g _ m
  rw [c.radial _ hp.2.2 _ hr] at t d
  rw [radial h.spin (cov _ _) _ hp.2.2 _ hr] at d
  refine ⟨t, ?_, d⟩
  rw [← radial_eq c.radial hr]
  exact cd.comp (f := Pt.turnL r) p (Pt.turnL _).contDiff.contDiffAt

end Realize

open Realize in
/-- Shell solvability by realization. Solve in Cartesian space,
read out the field, check domain conditions, and apply `detect`. -/
public theorem solvable (tor : ∀ k, Torus.Robust k) : Solvable := by
  intro P E Y ι _ _ _ _ _ _ _ _ _ S R B K d flag k l a a₀ h t
  obtain ⟨X, _, _, _, ⟨C⟩⟩ := code h.spin
  obtain ⟨J, w⟩ := patches (d := d) h.tidy
  obtain ⟨u, g, sol⟩ := Cart.solve_many (tor k) h.compact (compact h.tidy) size
    (fun j : J => j.1.cw) w (fun z hz j => C.fit h z hz j.1) t
  have s := C.shrinks g
  refine ⟨_, s, ?_⟩
  filter_upwards [sol, h.compat, safe h s (fun _ _ => C.cov B d _)] with y e c r
  let v := C.field B d (u y.1 y.2)
  have cov : Covaries R v := C.cov B d _
  have reg p (hp : p ∈ B.set) : Regular S (tier flag k) (a y.1 y.2) v p :=
    ⟨(r p hp).2.1, ((C.cdT _ hp.2.2).of_le tier_le).clm_apply
      ((e _ (mem hp)).1.comp p ((cd_place _ _ hp.2.2).of_le tier_le)), (r p hp).2.2⟩
  refine ⟨cov, fun p hp => ?_⟩
  obtain ⟨cu, eq, trace⟩ := e _ (mem hp)
  refine ⟨reg p hp, ?_, (r p hp).1, fun b => ?_⟩
  · have one : 1 ≤ tier flag k := one_tier h.order
    exact C.detect hp.2.2 ((cu.of_le one).differentiableAt one_ne_zero) h.sound.energy
      (fun z nz => c.cov v p z cov hp.2.2 nz ((reg p hp).of_le one)
        ((reg (p.turn z) ⟨hp.1, hp.2.1, smul_ne_zero nz hp.2.2⟩).of_le one))
      (w _ (mem hp)) eq
  · rw [Code.field, trace ((time B d).trans b), map_zero]

end Shell

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
