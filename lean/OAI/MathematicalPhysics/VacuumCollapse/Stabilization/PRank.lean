module

public import OAI.MathematicalPhysics.VacuumCollapse.IVMixedTrial
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Regular
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Regular -- unfold Regular, use shiftBack
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Higher-order rank surgery

In place of the manuscript's quantitative matrix gain-derivative argument, we
will get full rank using some of the same four-wave variations that we use to
get room for prescribing the quadratic term.

A probe obtained by replicating quartets has a special property. Across *different*
copies, the quartic interaction is absent to leading order. Thus a test of the
mixed fourth variation gives not just one nonzero entry but, approximately, a
long diagonal tensor. Such tensors have high **partition rank**: they are not
short sums of products of tensors on complementary proper subsets of the legs.
That's exactly the nondegeneracy we can use to cut out a set of high codimension,
even at singular points.

Here we specify this diagonal-test condition, including the relevant leading
responses of the two obstruction coefficients.

See also the regular-design technique for second-order probes,
`Rig.Probe.Regular`.

Suppose at a base input the probe property holds. For regular designs
locally, as soon as the marks and linear obstruction both vanish, we
can move slightly to a point where they still vanish **and**:

* there is an exact local disk for (marks, linear obstruction);
* the quadratic obstruction satisfies `Armed`.

Here one can work with three regularities (normed spaces of inputs):
low `E` where the tests are run, middle `R` for regular-design surgery,
and high `H` to retain very smooth inputs. The probes only need low
regularity.

See `surgery` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PRank

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public section

variable {n d : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Approaching the diagonal tensor with amplitude `a`, on a rectangular
subarray of fourth derivatives in nonlinear probe parameters. We allow
normalization in the last leg. -/
def Diagonal (n : ℕ) (f : E → F) (e : E) (a : F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Trial.Space n → E, p 0 = e ∧ ContDiffAt ℝ 4 p 0 ∧
    ∃ scale : Fin n → ℝ, ∀ s : Fin 4 → Fin n,
      dist (scale (s 3) • Trial.fourth s (f ∘ p))
        (Trial.diag s • a) < ε

abbrev Lin (d : ℕ) := V d →L[ℝ] V d
abbrev Quad (d : ℕ) := V d →L[ℝ] V d →L[ℝ] V d

/-- Two probes corresponding to the two orders of interaction with
the neutral modes. The scalar can be any extra mark reading tested
simultaneously. -/
structure Test (n : ℕ) (m : E → ℝ) (A : E → Lin d) (Q : E → Quad d) (e : E)
    (y : V d →L[ℝ] ℝ) (z : V d) : Prop where
  linear : Diagonal n (fun t => (m t, A t)) e (0, y.smulRight z)
  square : Diagonal n (fun t => ((m t, A t), Q t)) e
    (0, y.smulRight (y.smulRight z))

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- All local hypotheses for the rank surgery step. `m` is the collection
of marks; `A` will measure the neutral linear obstruction; `Q` is the
quadratic-term obstruction. `test` asks for the two probes on a set of
dyads spanning the matrix space. -/
structure Full (n : ℕ) (m : E → M) (A : E → Lin d) (Q : E → Quad d) (e : E) : Prop where
  mark : ContDiffAt ℝ 4 m e
  mark_surj : Function.Surjective (fderiv ℝ m e)
  linear : ContDiffAt ℝ 4 A e
  quad : ContDiffAt ℝ 4 Q e
  test (r : Lin d →L[ℝ] ℝ) : r ≠ 0 →
    ∃ y : V d →L[ℝ] ℝ, ∃ z : V d, r (y.smulRight z) ≠ 0 ∧
      ∀ a : M →L[ℝ] ℝ, Test n (a ∘ m) A Q e y z

/-- Number of copies sufficient in the diagonal tensor probes. -/
def copies (d designDim markDim : ℕ) : ℕ :=
  7 * (designDim + markDim + d * d + d) + 1

end

open SmoothBranching.Rig.Probe (Regular)
open Module Filter

-- More instance shortcuts, also going through the normed group path to the topology.

@[reducible] public local instance (priority := 1002) (A : Type) [NormedAddCommGroup A] :
    TopologicalSpace A := by infer_instance

@[reducible] public local instance (priority := 1002) (A C : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup C] [NormedSpace ℝ C] :
    NormedAddCommGroup (A →L[ℝ] C) := by infer_instance
@[reducible] public local instance (priority := 1002) (A C : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup C] [NormedSpace ℝ C] :
    NormedSpace ℝ (A →L[ℝ] C) := by infer_instance

/-!
## Thick supports

If a bad condition is frequent locally in the regular-design filter, the set
of points with this property must be "thick": any local system of defining
equations (or even smooth maps just vanishing there) has low differential
rank in vertical directions.

We lift this thickness property to a space with extra probe coordinates,
where vertical means the probe directions; the probe itself need not lift
to the regularity used for regular designs.
-/

section Support

variable {X R : Type}

open Set

section Persistence
variable [MetricSpace X] [NormedAddCommGroup R]

-- If P holds locally-regularly at regular designs, then P holds regularly.

lemma collapse {P : X × R → Prop}
    (h : ∀ᶠ z in Regular X R, ∀ᶠ w in Regular X R ⊓ 𝓝 z, P w) :
    ∀ᶠ z in Regular X R, P z := by
  intro k hk b hb q
  rw [mem_closure_iff]
  intro u hu hqu
  -- First shift the graph by t so locally-regularly P holds at every point.
  obtain ⟨t, ht, ht'⟩ := mem_closure_iff.mp (h k hk b hb q) u hu hqu
  have bc := hb.choose_spec.continuousOn
  have kb := hk.image_of_continuousOn (continuousOn_id.prodMk (bc.add_const t))
  -- Compactness: P holds for regular designs near the shifted graph.
  obtain ⟨r, hr, s, hs, hrs⟩ := mem_inf_iff_superset.mp
    (kb.mem_inf_nhdsSet_of_forall (l := Regular X R) (s := {z | P z})
      (by rintro _ ⟨x, hx, rfl⟩; exact interior_subset ht' x hx))
  have hts : t ∈ interior {q | ∀ x ∈ k, (x, b x + q) ∈ s} :=
    Rig.Probe.Regular.shiftBack hk bc (fun x hx => mem_interior_iff_mem_nhds.mpr
      (mem_nhdsSet_iff_forall.mp hs _ ⟨x, hx, rfl⟩))
  obtain ⟨p, hpr, hpu, hps⟩ := (hr k hk b hb).inter_nhds_nonempty
    (inter_mem (hu.mem_nhds ht) (isOpen_interior.mem_nhds hts))
  refine ⟨p, hpu, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp hpr)
    (mem_interior_iff_mem_nhds.mp hps)) (fun _ h x hx => hrs ⟨h.1 x hx, h.2 x hx⟩)

/-- Support of a condition for regular designs. -/
def supp (P : X × R → Prop) : Set (X × R) :=
  {z | ∃ᶠ w in Regular X R ⊓ 𝓝 z, P w}

lemma persist {P : X × R → Prop} {z : X × R} (hz : z ∈ supp P) :
    ∃ᶠ w in Regular X R ⊓ 𝓝 z, w ∈ supp P := by
  intro h
  obtain ⟨r, hr, t, ht, hrt⟩ := mem_inf_iff_superset.mp h
  obtain ⟨s, hs, hc, hst⟩ := exists_mem_nhds_isClosed_subset ht
  have h' : ∀ᶠ w in Regular X R, w ∈ s → ¬P w := by
    apply collapse
    filter_upwards [hr] with w hw
    by_cases hs : w ∈ s
    · have hw' : w ∉ supp P := hrt ⟨hw, hst hs⟩
      exact (not_frequently.mp hw').mono fun _ h _ => h
    · filter_upwards [mem_inf_of_right (hc.isOpen_compl.mem_nhds hs)] with _ h h'
      exact absurd h' h
  exact hz (mem_of_superset (inter_mem_inf h' hs) (fun _ h => h.1 h.2))

end Persistence

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma thin_eqn {i : R →L[ℝ] E} (hi : DenseRange i)
    [FiniteDimensional ℝ F] {P : X × R → Prop} {x : X} {r : R} (hz : (x, r) ∈ supp P)
    {u : X × E → F} {L : X × E →L[ℝ] F} (hu : HasStrictFDerivAt u L (x, i r))
    (h : ∀ᶠ z in 𝓝 (x, r), z ∈ supp P → u (z.1, i z.2) = 0) :
    finrank ℝ (L.comp (.inr ℝ X E)).range ≤ finrank ℝ X := by
  let A := L.comp (.inr ℝ X E)
  let B := (A.comp i).toLinearMap
  have hle : A.range ≤ B.range := by
    rintro _ ⟨y, rfl⟩
    exact hi.induction_on y (B.range.closed_of_finiteDimensional.preimage A.continuous)
      (fun r => ⟨r, rfl⟩)
  apply (Submodule.finrank_mono hle).trans
  by_contra! hn
  have hn' : finrank ℝ (X × ℝ) ≤ finrank ℝ B.range := by simpa
  obtain ⟨w, hw⟩ := finrank_le_iff_exists_linearMap.mp hn'
  obtain ⟨v, hv⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  let J := (ContinuousLinearMap.id ℝ X).prodMap i
  have ha : ∀ᶠ z in Regular X R ⊓ 𝓝 (x, r), u (J z) ≠ 0 := by
    refine Regular.avoidZero_of_probe (hu.comp (x, r) J.hasStrictFDerivAt)
      (fun _ => ⟨(v.comp w).toContinuousLinearMap, fun a b hab => hw ?_⟩)
    rw [← LinearMap.id_apply (R := ℝ) (x := w a), ← LinearMap.id_apply (R := ℝ) (x := w b), ← hv]
    exact Subtype.ext hab
  apply persist hz
  filter_upwards [ha, h.filter_mono inf_le_right] with z ha h hz using ha (h hz)

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Vertical derivative. -/
def vert (u : W × Y → F) (z : W × Y) : Y →L[ℝ] F :=
  fderiv ℝ (fun y => u (z.1, y)) z.2

/-- Thickness: local vanishing equations have low vertical rank. -/
def Thick (k : ℕ) (S : Set (W × Y)) : Prop :=
  ∀ ⦃F : Type⦄ [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  ⦃u : W × Y → F⦄ ⦃z⦄, z ∈ S → ContDiffAt ℝ 1 u z →
    (∀ᶠ w in 𝓝 z, w ∈ S → u w = 0) →
    finrank ℝ (vert u z).range ≤ k

lemma Thick.inter {k : ℕ} {S U : Set (W × Y)} (h : Thick k S) (hU : IsOpen U) :
    Thick k (S ∩ U) := by
  intro _ _ _ _ u z hz hu hh
  exact h hz.1 hu ((hh.and (hU.mem_nhds hz.2)).mono fun _ h hw => h.1 ⟨hw, h.2⟩)

/-- Lifted coordinates. -/
def chart (p : Y → E) (x : X) (e : E) (y : Y) : (X × E) × Y :=
  ((x, e - p y), y)

/-- Lift a support to include the probe parameters. -/
def liftSet (i : R →L[ℝ] E) (P : X × R → Prop) (p : Y → E) :
    Set ((X × E) × Y) :=
  {z | ∃ x r, (x, r) ∈ supp P ∧ ∃ y, ContDiffAt ℝ 4 p y ∧ chart p x (i r) y = z}

theorem thick_liftSet {i : R →L[ℝ] E} (hi : DenseRange i)
    (P : X × R → Prop) (p : Y → E) :
    Thick (finrank ℝ X) (liftSet i P p) := by
  rintro F _ _ _ u _ ⟨x, r, hz, y, hp, rfl⟩ hu h
  have hd := hu.hasStrictFDerivAt one_ne_zero
  -- Fix y. Vanishing on the support implies low rank in E.
  have hfix := ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (x, i r))).prodMk
    (hasStrictFDerivAt_snd.sub_const (p y))).prodMk (hasStrictFDerivAt_const y _)
  have hc : Continuous (fun z : X × R => chart p z.1 (i z.2) y) := by unfold chart; fun_prop
  have hr := thin_eqn hi hz (hd.comp (f := fun z => chart p z.1 z.2 y) _ hfix) <|
    ((hc.tendsto (x, r)).eventually h).mono fun z h hz => h ⟨_, _, hz, _, hp, rfl⟩
  -- Vary y alone in chart coordinates. Derivative is zero.
  have hp' := (hp.differentiableAt (by decide)).hasFDerivAt
  have hv := ((hasFDerivAt_const x y).prodMk (hp'.const_sub (i r))).prodMk (hasFDerivAt_id _)
  have hv0 : HasFDerivAt (u ∘ chart p x (i r)) (0 : Y →L[ℝ] F) y :=
    (hasFDerivAt_const 0 y).congr_of_eventuallyEq <|
      ((hv.continuousAt.eventually h).and (hp.eventually (by decide))).mono
        fun _ h => h.1 ⟨_, _, hz, _, h.2, rfl⟩
  have he := (hd.hasFDerivAt.comp y hv).unique hv0
  refine (Submodule.finrank_mono ?_).trans hr
  rintro _ ⟨v, rfl⟩
  refine ⟨fderiv ℝ p y v, ?_⟩
  let L := fderiv ℝ u (chart p x (i r) y)
  have hvert : vert u (chart p x (i r) y) = L.comp (.inr ℝ _ _) := by
    exact (hd.hasFDerivAt.comp (f := fun t => ((x, i r - p y), t)) y
      ((hasFDerivAt_const _ y).prodMk (hasFDerivAt_id _))).fderiv
  change L ((0, fderiv ℝ p y v), 0) = vert u _ v
  rw [hvert]
  apply Eq.symm
  rw [← sub_eq_zero]
  change L (0, v) - _ = 0
  rw [← map_sub, show ((0 : X × E), v) - ((0, fderiv ℝ p y v), 0) = ((0, - fderiv ℝ p y v), v)
    from Prod.ext (Prod.ext (sub_zero _) (zero_sub _)) (sub_zero _)]
  exact DFunLike.congr_fun he v

end Support

/-!
## Saturating the cube

Given a linear system with at most `b` constraints, in the cube one can choose
a vector in its kernel with at most `b` unsaturated coordinates.
-/

section Saturate
open Finset

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def sat (b : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ #{i | |x i| ≠ 1} ≤ b

def energy (x : Fin n → ℝ) : ℝ := ∑ i, (x i) ^ 2

lemma energy_peak {x v : Fin n → ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, energy (x + t • v) ≤ energy x) :
    v = 0 := by
  have h' : ∀ᶠ t : ℝ in 𝓝 0, energy (x + -t • v) ≤ energy x :=
    (show Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) by simpa using continuous_neg.tendsto (0 : ℝ)).eventually h
  obtain ⟨t, ⟨ht, ht'⟩, hne⟩ := (((h.and h').filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have he : energy (x + t • v) + energy (x + -t • v) = 2 * energy x + 2 * t ^ 2 * energy v := by
    simp only [energy, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  by_contra hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hp : 0 < energy v := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
  change t ≠ 0 at hne
  linarith only [he, ht, ht', show 0 < 2 * t ^ 2 * energy v by positivity]

lemma compact_cube : IsCompact {x : Fin n → ℝ | ∀ i, |x i| ≤ 1} := by
  simpa [Metric.closedBall, pi_norm_le_iff_of_nonneg] using
    isCompact_closedBall (0 : Fin n → ℝ) 1

-- Take a kernel vector of maximal energy in the cube. Saturated coordinate readings
-- give an injection on the kernel (else a small line segment contradicts maximality).

lemma exists_sat [FiniteDimensional ℝ F] {b : ℕ} (L : (Fin n → ℝ) →L[ℝ] F)
    (hb : finrank ℝ F ≤ b) :
    ∃ x, sat b x ∧ L x = 0 := by
  obtain ⟨x, ⟨hx, hx0⟩, hmax⟩ := (compact_cube.inter_right
    (isClosed_eq L.continuous (continuous_const (y := 0)))).exists_isMaxOn
      ⟨0, (fun _ => by simp), map_zero L⟩ (f := energy) (by unfold energy; fun_prop)
  change L x = 0 at hx0
  refine ⟨x, ⟨hx, ?_⟩, hx0⟩
  let S : Finset (Fin n) := {i | |x i| = 1}
  let B := L.toLinearMap.prod (LinearMap.pi fun i : S => LinearMap.proj i.1)
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => energy_peak (x := x) ?_
    have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |x i + t * v i| ≤ 1 := by
      apply eventually_all.mpr
      intro i
      rcases (hx i).lt_or_eq with hl | he
      · have ch : ContinuousAt (fun t => |x i + t * v i|) 0 := by fun_prop
        exact (ch.eventually_lt continuousAt_const (by simpa)).mono fun _ => le_of_lt
      · have : v i = 0 := congrFun (congrArg Prod.snd hv) ⟨i, by simpa [S]⟩
        simp [this, he]
    have hLv : L v = 0 := congrArg Prod.fst hv
    exact hc.mono fun t h => hmax ⟨h, by simp [hx0, hLv]⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hB
  rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_coe] at hd
  refine (add_le_add_iff_left #S).mp ?_
  simp only [S, ne_eq]
  rw [card_filter_add_card_filter_not, card_univ]
  exact hd.trans ((add_le_add hb le_rfl).trans_eq (add_comm ..))

/-- Find a common saturated coordinate. -/
lemma common_sat {k : ℕ} (hk : 7 * k < n) {x y z : Fin n → ℝ}
    (hx : sat (4 * k) x) (hy : sat (2 * k) y) (hz : sat k z) :
    ∃ i, |x i| = 1 ∧ |y i| = 1 ∧ |z i| = 1 := by
  let bad (w : Fin n → ℝ) : Finset (Fin n) := {i | |w i| ≠ 1}
  have h : #(bad x ∪ bad y ∪ bad z) < #(univ : Finset (Fin n)) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le ..).trans
      (add_le_add ((card_union_le ..).trans (add_le_add hx.2 hy.2)) hz.2)) (by omega)
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i, by simpa [bad, and_assoc] using hi⟩

end Saturate

/-!
## Vertical third derivatives on a thick zero set

On the zero set of a smooth vector `f`, assumed thick, the vertical derivative
`A` has rank at most `k`. Work near a point of maximal rank; we have a smooth
low-rank factorization `A = B C` on this set locally. Thus `A - B C` plays
the role of another vanishing `f`: its vertical derivative `A'` again has low
rank. Factor again out on the set as `A' = B' C'`, and write `A''` for the vertical
derivative of that residual.

To make the third derivative vanish on a triple `a, b, c`, we can now impose:
* `C c = 0`
* `C' b = 0`, `(∂b C) c = 0`
* `A'' a = 0`, `(∂a C') b = 0`, `(∂a C) c = 0`, `(∂a ∂b C) c = 0`.

This is possible even using saturated mixtures of probe directions.
-/

section Critical

open scoped ContDiff

variable {W Y E F G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k n : ℕ}

lemma cd_vert {a b : ℕ∞ω} {f : W × Y → F} {z : W × Y}
    (hf : ContDiffAt ℝ a f z) (hab : b + 1 ≤ a) : ContDiffAt ℝ b (vert f) z :=
  ContDiffAt.fderiv (hf.comp (f := fun z : (W × Y) × Y => (z.1.1, z.2))
    (z, z.2) (by fun_prop)) contDiffAt_snd hab

def residual (A : W × Y → E →L[ℝ] F)
    (B : W × Y → G →L[ℝ] F) (C : W × Y → E →L[ℝ] G)
    (z : W × Y) : E →L[ℝ] F :=
  A z - (B z).comp (C z)

/-! ### Smooth low-rank factorization -/

open ContinuousLinearMap

lemma factor_point [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (p : F →L[ℝ] G) (i : G →L[ℝ] E) (A : E →L[ℝ] F)
    (h : ((p.comp A).comp i).IsInvertible) (hr : finrank ℝ A.range ≤ finrank ℝ G) :
    A = ((A.comp i).comp ((p.comp A).comp i).inverse).comp (p.comp A) := by
  let B := p.toLinearMap.comp A.range.subtype
  have hs : Function.Surjective B := fun y =>
    ⟨⟨_, _, rfl⟩, h.self_apply_inverse y⟩
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hr.antisymm (LinearMap.finrank_le_finrank_of_surjective hs))).mpr hs
  ext x
  exact congrArg Subtype.val (hb (a₁ := ⟨_, _, rfl⟩) (a₂ := ⟨_, _, rfl⟩)
    (h.self_apply_inverse (p (A x))).symm)

lemma pivot [FiniteDimensional ℝ F] (A : E →L[ℝ] F) :
    ∃ (p : F →L[ℝ] A.range) (i : A.range →L[ℝ] E), (p.comp A).comp i = .id ℝ _ := by
  obtain ⟨p, hp⟩ := A.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨i, hi⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    A.toLinearMap.range_rangeRestrict
  refine ⟨p.toContinuousLinearMap, i.toContinuousLinearMap, ContinuousLinearMap.ext fun x => ?_⟩
  exact (LinearMap.congr_fun hp _).trans (LinearMap.congr_fun hi x)

-- Having factored via a pivot minor, work on a neighborhood with minor invertible.

lemma factor_near [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (p : F →L[ℝ] G) (i : G →L[ℝ] E)
    {a : ℕ∞ω} (ha : a ≠ ∞)
    {A : W × Y → E →L[ℝ] F} {z : W × Y} (h : ContDiffAt ℝ a A z)
    (hid : (p.comp (A z)).comp i = .id ℝ _) :
    ∃ (B : W × Y → G →L[ℝ] F) (C : W × Y → E →L[ℝ] G), ∀ᶠ t in 𝓝 z,
      ContDiffAt ℝ a B t ∧ ContDiffAt ℝ a C t ∧
      (finrank ℝ (A t).range ≤ finrank ℝ G → residual A B C t = 0) := by
  have := FiniteDimensional.complete ℝ G
  let C t := p.comp (A t)
  let D t := (C t).comp i
  let B t := ((A t).comp i).comp (D t).inverse
  have hc : ContDiffAt ℝ a C z := contDiffAt_const.clm_comp h
  have hd : ContDiffAt ℝ a D z := hc.clm_comp contDiffAt_const
  have hd0 : D z = ContinuousLinearEquiv.refl ℝ G := hid
  have hb : ContDiffAt ℝ a B z := (h.clm_comp contDiffAt_const).clm_comp
    (ContDiffAt.comp (g := ContinuousLinearMap.inverse) _ (hd0.symm ▸ contDiffAt_map_inverse _) hd)
  have hd' : ∀ᶠ t in 𝓝 z, (D t).IsInvertible :=
    hd.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, hd0.symm⟩)
  refine ⟨B, C, ?_⟩
  filter_upwards [hb.eventually ha, hc.eventually ha, hd'] with t hb hc hd
  exact ⟨hb, hc, fun hr => sub_eq_zero.mpr (factor_point p i (A t) hd hr)⟩

def vanishes (a : ℕ∞ω) (S : Set (W × Y)) (f : W × Y → F) :=
  ∀ z ∈ S, ContDiffAt ℝ a f z ∧ f z = 0

-- Pick a max-rank point, pivot there and shrink the set to its neighborhood.

lemma factor [FiniteDimensional ℝ F]
    {S : Set (W × Y)} (hne : S.Nonempty) (h : Thick k S)
    {a : ℕ∞ω} (ha : a ≠ ∞)
    {f : W × Y → F} (hf : vanishes (a + 1) S f) :
    ∃ T ⊆ S, T.Nonempty ∧ Thick k T ∧
      ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G),
        FiniteDimensional ℝ G ∧ finrank ℝ G ≤ k ∧
        ∃ (B : W × Y → G →L[ℝ] F) (C : W × Y → Y →L[ℝ] G),
          (∀ z ∈ T, ContDiffAt ℝ a B z ∧ ContDiffAt ℝ a C z) ∧
          vanishes a T (residual (vert f) B C) := by
  let r z := finrank ℝ (vert f z).range
  have hr : ∀ z ∈ S, r z ≤ k := fun z hz =>
    h hz ((hf z hz).1.of_le le_add_self) (.of_forall fun t ht => (hf t ht).2)
  have hr' : BddAbove (r '' S) := ⟨k, by rintro _ ⟨z, hz, rfl⟩; exact hr z hz⟩
  obtain ⟨z, hz, hz'⟩ := Nat.sSup_mem (hne.image r) hr'
  obtain ⟨p, i, hpi⟩ := pivot (vert f z)
  have hd t ht : ContDiffAt ℝ a (vert f) t := cd_vert (hf t ht).1 le_rfl
  obtain ⟨B, C, hbc⟩ := factor_near p i ha (hd z hz) hpi
  obtain ⟨U, hU, ho, hzU⟩ := mem_nhds_iff.mp hbc
  refine ⟨S ∩ U, Set.inter_subset_left, ⟨z, hz, hzU⟩, h.inter ho,
    (vert f z).range, _, _, inferInstance, hr z hz, B, C,
    fun _ ht => ⟨(hU ht.2).1, (hU ht.2).2.1⟩, ?_⟩
  intro t ht
  obtain ⟨hb, hc, h0⟩ := hU ht.2
  have hrt : r t ≤ r z := hz'.symm ▸ le_csSup hr' ⟨_, ht.1, rfl⟩
  exact ⟨(hd t ht.1).sub (hb.clm_comp hc), h0 hrt⟩

/-! ### Differentiating residuals -/

section
variable {A : W × Y → E →L[ℝ] F} {B : W × Y → G →L[ℝ] F}
  {C : W × Y → E →L[ℝ] G} {z : W × Y}

lemma hd_vert {a : ℕ∞ω} {f : W × Y → F}
    (hf : ContDiffAt ℝ a f z) (ha : a ≠ 0 := by decide) :
    HasFDerivAt (fun y => f (z.1, y)) (vert f z) z.2 :=
  ((hf.differentiableAt ha).comp (f := fun y => (z.1, y)) z.2 (by fun_prop)).hasFDerivAt

lemma hd_vert' {f : W × Y → F} (hf : ContDiffAt ℝ 2 f z) (b : Y) :
    HasFDerivAt (fun y => vert f (z.1, y) b) ((vert (vert f) z).flip b) z.2 := by
  exact ((apply ℝ F b).hasFDerivAt.comp _ (hd_vert (cd_vert (b := 1) hf le_rfl)))

lemma vert_residual
    (ha : ContDiffAt ℝ 1 A z) (hb : ContDiffAt ℝ 1 B z) (hc : ContDiffAt ℝ 1 C z)
    (b : Y) :
    vert (residual A B C) z b = vert A z b -
      ((B z).comp (vert C z b) + (vert B z b).comp (C z)) :=
  DFunLike.congr_fun ((hd_vert ha).sub ((hd_vert hb).clm_comp (hd_vert hc))).fderiv b

lemma vert2_residual
    (ha : ContDiffAt ℝ 2 A z) (hb : ContDiffAt ℝ 2 B z) (hc : ContDiffAt ℝ 2 C z)
    {a b : Y} {c : E}
    (hc0 : C z c = 0)
    (hca : vert C z a c = 0) (hcb : vert C z b c = 0)
    (hcab : vert (vert C) z a b c = 0) :
    vert (vert (residual A B C)) z a b c = vert (vert A) z a b c := by
  have hr : ContDiffAt ℝ 2 (residual A B C) z := ha.sub (hb.clm_comp hc)
  have h : vert (vert (residual A B C)) z a b c = vert (vert A) z a b c -
      ((B z (vert (vert C) z a b c) + vert B z a (vert C z b c)) +
      (vert B z b (vert C z a c) + vert (vert B) z a b (C z c))) := by
    have hd := (hd_vert' ha b).sub (((hd_vert hb).clm_comp (hd_vert' hc b)).add
      ((hd_vert' hb b).clm_comp (hd_vert hc)))
    refine DFunLike.congr_fun (DFunLike.congr_fun
      ((hd_vert' hr b).unique (hd.congr_of_eventuallyEq ?_)) a) c
    have ht : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) := by
      exact tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (ha.eventually (by decide)), ht.eventually (hb.eventually (by decide)),
      ht.eventually (hc.eventually (by decide))] with y ha hb hc
    exact vert_residual (ha.of_le (by decide)) (hb.of_le (by decide)) (hc.of_le (by decide)) b
  simp only [hcab, hcb, hca, hc0, map_zero, add_zero, sub_zero] at h
  exact h

end

/-! ### Choosing saturated directions -/

lemma sat_kernel [FiniteDimensional ℝ G] (L : Y →L[ℝ] G)
    (hk : finrank ℝ G ≤ k) (v : (Fin n → ℝ) →L[ℝ] Y) :
    ∃ x, sat k x ∧ L (v x) = 0 :=
  exists_sat (L.comp v) hk

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
lemma choose_abc
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {z : W × Y} (C : W × Y → Y →L[ℝ] E) (C' : W × Y → Y →L[ℝ] F)
    (D : Y →L[ℝ] G)
    (hk₁ : finrank ℝ E ≤ k) (hk₂ : finrank ℝ F ≤ k) (hk₃ : finrank ℝ D.range ≤ k)
    (u v w : (Fin n → ℝ) →L[ℝ] Y) :
    ∃ a b c, sat (4 * k) a ∧ sat (2 * k) b ∧ sat k c ∧
      C z (w c) = 0 ∧
      C' z (v b) = 0 ∧ vert C z (v b) (w c) = 0 ∧
      D (u a) = 0 ∧ vert C' z (u a) (v b) = 0 ∧ vert C z (u a) (w c) = 0 ∧
      vert (vert C) z (u a) (v b) (w c) = 0 := by
  obtain ⟨c, hc, hc0⟩ := sat_kernel (C z) hk₁ w
  let L := (vert C z).flip (w c)
  obtain ⟨b, hb, hb0⟩ := sat_kernel (k := 2 * k) ((C' z).prod L)
    (by rw [finrank_prod]; omega) v
  let L' := (vert C' z).flip (v b)
  let L'' := ((vert (vert C) z).flip (v b)).flip (w c)
  obtain ⟨a, ha, ha0⟩ := sat_kernel (k := 4 * k)
    (D.rangeRestrict.prod (L'.prod (L.prod L'')))
    (by rw [finrank_prod, finrank_prod, finrank_prod]; omega) u
  rw [Prod.ext_iff] at hb0
  rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at ha0
  exact ⟨a, b, c, ha, hb, hc, hc0, hb0.1, hb0.2, congrArg Subtype.val ha0.1, ha0.2⟩

/-- On a thick zero set, the third vertical derivative annihilates
a triple of saturated mixtures somewhere. -/
lemma kill
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ F]
    {S : Set (W × Y)} (hne : S.Nonempty) (h : Thick k S)
    {f : W × Y → F} (hf : ∀ z ∈ S, ContDiffAt ℝ 3 f z ∧ f z = 0)
    (u v w : (Fin n → ℝ) →L[ℝ] Y) :
    ∃ z ∈ S, ∃ a b c, sat (4 * k) a ∧ sat (2 * k) b ∧ sat k c ∧
      vert (vert (vert f)) z (u a) (v b) (w c) = 0 := by
  obtain ⟨T, hts, hne, h, E, _, _, _, hk, B, C, hbc, hr⟩ :=
    factor (a := 2) hne h (by decide) hf
  obtain ⟨U, hut, ⟨z, hz⟩, h, E', _, _, _, hk', B', C', hbc', hr'⟩ :=
    factor (a := 1) hne h (by decide) hr
  have ht := hut hz
  have hs := hts ht
  have hk'' := h hz (hr' z hz).1 (.of_forall fun x hx => (hr' x hx).2)
  obtain ⟨a, b, c, ha, hb, hc, c0, b0, bc, a0, ab, ac, abc⟩ :=
    choose_abc (z := z) C C' _ hk hk' hk'' u v w
  refine ⟨z, hs, a, b, c, ha, hb, hc, ?_⟩
  rw [← vert2_residual (cd_vert (hf z hs).1 le_rfl) (hbc z ht).1 (hbc z ht).2 c0 ac bc abc]
  rw [vert_residual (cd_vert (hr z ht).1 le_rfl) (hbc' z hz).1 (hbc' z hz).2] at a0
  have := DFunLike.congr_fun a0 (v b)
  rw [sub_apply, add_apply, comp_apply, comp_apply, ab, b0, map_zero, map_zero, add_zero, sub_zero] at this
  exact DFunLike.congr_fun this (w c)

end Critical

/-!
## Scalar critical avoidance

If vertical critical points are unavoidable, they support a thick set.
A near-diagonal fourth derivative, even using nonlinear probes, is
incompatible with the saturated contractions that would then have to vanish.
-/

section Avoid

open Trial Finset

variable {n k : ℕ}

/-! ### No vanishing saturated contractions -/

abbrev Tensor (n : ℕ) :=
  Space n →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ

def near (scale : Fin n → ℝ) (a ε : ℝ) (T : Tensor n) :=
  ∀ s : Fin 4 → Fin n,
    |scale (s 3) * T (dirs s 0) (dirs s 1) (dirs s 2) (dirs s 3) - diag s * a| < ε

lemma isOpen_near (scale : Fin n → ℝ) (a ε : ℝ) :
    IsOpen {T : Tensor n | near scale a ε T} := by
  simp only [near, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

def pulse (l : Fin 4) (i : Fin n) : Space n :=
  Pi.single l (Pi.single i 1)

-- Contracting in one index of a near-diagonal tensor.

lemma contract (L : Space n → ℝ) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    {l : Fin 4} {j : Fin n} {s a ε : ℝ}
    (hL : L (frame (pulse l) x) = ∑ i, x i * L (pulse l i))
    (h : ∀ i, |s * L (pulse l i) - (if i = j then a else 0)| < ε) :
    |s * L (frame (pulse l) x) - x j * a| < n * ε := by
  have he : s * L (frame (pulse l) x) - x j * a =
      ∑ i, x i * (s * L (pulse l i) - (if i = j then a else 0)) := by
    simp only [hL, mul_sum, mul_sub, sum_sub_distrib]
    simp [mul_left_comm s]
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans_lt
  have h₁ i : |x i * (s * L (pulse l i) - (if i = j then a else 0))| < ε := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hx i)) (h i)
  exact (sum_lt_sum_of_nonempty ⟨j, mem_univ _⟩ (fun i _ => h₁ i)).trans_eq (by simp)

lemma no_kill {scale : Fin n → ℝ} {a ε : ℝ} (hε : n ^ 3 * ε ≤ |a|)
    {T : Tensor n} (h : near scale a ε T)
    (hk : 7 * k < n) {x y z : Fin n → ℝ}
    (hx : sat (4 * k) x) (hy : sat (2 * k) y) (hz : sat k z) :
    T (frame (pulse 0) x) (frame (pulse 1) y) (frame (pulse 2) z) ≠ 0 := by
  intro ht
  obtain ⟨j, hxj, hyj, hzj⟩ := common_sat hk hx hy hz
  let X := frame (pulse 0) x
  let Y := frame (pulse 1) y
  let Z := frame (pulse 2) z
  let p := pulse 3 j
  have hall : |scale j * T X Y Z p - z j * (y j * (x j * a))| < n * (n * (n * ε)) := by
    refine contract (l := 2) (fun w => T X Y w p) hz.1 (by simp [frame_apply]) (fun i => ?_)
    rw [← mul_ite_zero]
    refine contract (l := 1) (fun w => T X w (pulse 2 i) p) hy.1
      (by simp [frame_apply]) (fun l => ?_)
    rw [← mul_ite_zero, ← mul_ite_zero]
    refine contract (l := 0) (fun w => T w (pulse 1 l) (pulse 2 i) p) hx.1
      (by simp [frame_apply]) (fun m => ?_)
    have h' := h ![m, l, i, j]
    rw [Trial.diag] at h'
    simp [Fin.forall_fin_succ] at h'
    simpa only [ite_and] using! h'
  rw [ht, zero_apply, mul_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_mul,
    hxj, hyj, hzj, one_mul, one_mul, one_mul] at hall
  exact (hall.trans_le (le_trans (by ring_nf; exact le_rfl) hε)).false

/-! ### Lift the critical condition -/

variable {X R E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : R →L[ℝ] E} {f : X × E → ℝ} {x : X} {r : R}

def bad (f : X × E → ℝ) (i : R →L[ℝ] E) (z : X × R) :=
  vert f (z.1, i z.2) = 0

lemma bad_supp (hf : ContDiffAt ℝ 4 f (x, i r))
    (hz : (x, r) ∈ supp (bad f i)) :
    vert f (x, i r) = 0 := by
  by_contra hn
  have hc : ContinuousAt (fun z : X × R => vert f (z.1, i z.2)) (x, r) :=
    (cd_vert (b := 3) hf le_rfl).continuousAt.comp (x := (x, r)) (f := fun z : X × R => (z.1, i z.2)) (by fun_prop)
  exact hz ((hc.eventually_ne hn).filter_mono inf_le_right)

def args (p : Space n → E) (z : (X × E) × Space n) : X × E :=
  (z.1.1, z.1.2 + p z.2)

variable {p : Space n → E}

lemma critical_lift {z : (X × E) × Space n}
    (hz : z ∈ liftSet i (bad f i) p) (hf : ContDiffAt ℝ 4 f (args p z)) :
    vert (f ∘ args p) z = 0 := by
  obtain ⟨x, r, hz, y, hp, rfl⟩ := hz
  have hd := (hp.differentiableAt (by decide)).hasFDerivAt.const_add (i r - p y)
  simp only [args, chart, sub_add_cancel] at hf
  have hf0 : HasFDerivAt (fun t => f (x, t)) (0 : E →L[ℝ] ℝ) (i r - p y + p y) := by
    rw [sub_add_cancel, ← bad_supp hf hz]
    exact ((hf.differentiableAt (by decide)).comp (f := fun t => (x, t)) _ (by fun_prop)).hasFDerivAt
  exact (hf0.comp (f := fun t => i r - p y + p t) y hd).fderiv

def V4 (g : (X × E) × Space n → ℝ) (z : (X × E) × Space n) : Tensor n :=
  vert (vert (vert (vert g))) z

lemma continuous_V4 {g : (X × E) × Space n → ℝ} {z : (X × E) × Space n}
    (h : ContDiffAt ℝ 4 g z) : ContinuousAt (V4 g) z :=
  (cd_vert (b := 0) (cd_vert (b := 1) (cd_vert (b := 2)
    (cd_vert (b := 3) h le_rfl) le_rfl) le_rfl) le_rfl).continuousAt

lemma fourth_eq {g : (X × E) × Space n → ℝ}
    (h : ContDiffAt ℝ 4 g ((x, 0), 0)) (s : Fin 4 → Fin n) :
    fourth s (fun y => g ((x, 0), y)) =
      V4 g ((x, 0), 0) (dirs s 0) (dirs s 1) (dirs s 2) (dirs s 3) := by
  have hg := h.comp (f := fun y => ((x, 0), y)) 0 (by fun_prop)
  simp only [Function.comp_def] at hg
  rw [fourth, mixD_univ hg, iteratedFDeriv_succ_apply_right]
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_one_apply]
  rfl

/-- Avoid vertical critical points using quartic probes; it suffices
to have the probes in case of criticality. -/
theorem avoid [FiniteDimensional ℝ X] (hi : DenseRange i)
    (hf : ContDiffAt ℝ 4 f (x, i r))
    (hn : 7 * finrank ℝ X < n)
    (diag : vert f (x, i r) = 0 →
      ∃ a : ℝ, a ≠ 0 ∧ Diagonal n (fun t => f (x, t)) (i r) a) :
    ∀ᶠ z in Regular X R ⊓ 𝓝 (x, r), vert f (z.1, i z.2) ≠ 0 := by
  by_contra h
  have hz : (x, r) ∈ supp (bad f i) := h
  obtain ⟨a, ha, hd⟩ := diag (bad_supp hf hz)
  have hn' : 0 < n := by omega
  let ε := |a| / n ^ 3
  obtain ⟨p, hp0, hp, scale, hscale⟩ := hd ε (by unfold ε; positivity)
  let S := liftSet i (bad f i) p
  let g := f ∘ args p
  let z : (X × E) × Space n := ((x, 0), 0)
  have hzS : z ∈ S := ⟨x, r, hz, 0, hp, by simp [z, chart, hp0]⟩
  have hf' : ContDiffAt ℝ 4 f (args p z) := by simpa [z, args, hp0]
  have hc : ContDiffAt ℝ 4 (args p) z := by
    exact (by fun_prop : ContDiffAt ℝ 4 (fun t => t.1.1) z).prodMk
      ((by fun_prop : ContDiffAt ℝ 4 (fun t => t.1.2) z).add (hp.comp z contDiffAt_snd))
  have hg : ContDiffAt ℝ 4 g z := hf'.comp z hc
  have hnear : near scale a ε (V4 g z) := by
    intro s
    rw [← fourth_eq hg]
    simpa only [g, Function.comp_def, args, zero_add, smul_eq_mul, Real.dist_eq] using hscale s
  have hnbr : ∀ᶠ t in 𝓝 z, near scale a ε (V4 g t) :=
    continuous_V4 hg ((isOpen_near scale a ε).mem_nhds hnear)
  obtain ⟨U, hU, ho, hzU⟩ := mem_nhds_iff.mp
    (hnbr.and ((hg.eventually (by decide)).and
      (hc.continuousAt.eventually (hf'.eventually (by decide)))))
  have hvt : ∀ t ∈ S ∩ U, ContDiffAt ℝ 3 (vert g) t ∧ vert g t = 0 :=
    fun _ ht => ⟨cd_vert (hU ht.2).2.1 le_rfl, critical_lift ht.1 (hU ht.2).2.2⟩
  obtain ⟨t, ht, _, _, _, hx, hy, hz, h0⟩ :=
    kill (S := S ∩ U) ⟨z, hzS, hzU⟩ ((thick_liftSet hi (bad f i) p).inter ho)
      hvt (frame (pulse 0)) (frame (pulse 1)) (frame (pulse 2))
  exact no_kill (mul_div_cancel₀ _ (by positivity)).le (hU ht.2).1 hn hx hy hz h0

end Avoid

/-!
## Projecting quadratic atoms

Our tests are indexed by pairs of a covector `y` and vector `z`. By illumination,
the dyads span matrix space.

This implies something about the *square* responses as well: after projection
to a smaller space and restriction of inputs, they span the full space of
symmetric quadratics there. We prove this by greedily arranging a spanning
pattern.
-/

section Atoms

variable {k d : ℕ}

open ContinuousLinearMap

abbrev Slots (k : ℕ) := pairs k → ℝ
abbrev Table (k : ℕ) := pairs k → Slots k

def pairEval (u v : V d) : Quad d →L[ℝ] V d :=
  (apply ℝ _ v).comp (apply ℝ _ u)

def piPost {I E F G : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : F →L[ℝ] G) (A : I → E →L[ℝ] F) : E →L[ℝ] (I → G) :=
  pi fun i => p.comp (A i)

/-- Project and restrict the quadratic. -/
def cut (u : Fin k → V d) (p : V d →L[ℝ] Slots k) : Quad d →L[ℝ] Table k :=
  piPost p fun i => pairEval (u i.1.1) (u i.1.2)

/-- Spanning hypothesis on dyads with a property `P`. -/
def Spans (P : (V d →L[ℝ] ℝ) → V d → Prop) :=
  ∀ r : Lin d →L[ℝ] ℝ, r ≠ 0 → ∃ y z, r (smulRight y z) ≠ 0 ∧ P y z

variable {P : (V d →L[ℝ] ℝ) → V d → Prop}

lemma finrank_clm (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    finrank ℝ (E →L[ℝ] F) = finrank ℝ E * finrank ℝ F := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, finrank_linearMap]

lemma nullspace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type} (S : Finset I) (v : S → E →L[ℝ] ℝ)
    (h : S.card < finrank ℝ E) :
    ∃ x : E, x ≠ 0 ∧ ∀ i, v i x = 0 := by
  obtain ⟨x, hx, hx'⟩ := (Submodule.ne_bot_iff (pi v).ker).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simpa))
  exact ⟨x, hx', fun i => congrFun (LinearMap.mem_ker.mp hx) i⟩

lemma pair (h : Spans P) {x : V d} {b : V d →L[ℝ] ℝ}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    ∃ y z, P y z ∧ y x ≠ 0 ∧ b z ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hne : b.comp (apply ℝ _ x) ≠ 0 := by
    intro hn
    apply hb
    ext z
    have h0 : b (x i • z) = 0 :=
      DFunLike.congr_fun hn ((ContinuousLinearMap.proj i : V d →L[ℝ] ℝ).smulRight z)
    rw [map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hi
  obtain ⟨y, z, hyz, hp⟩ := h _ hne
  change b (y x • z) ≠ 0 at hyz
  rw [map_smul, smul_eq_mul, mul_ne_zero_iff] at hyz
  exact ⟨y, z, hp, hyz⟩

/-- Arrange witnesses to any desired pattern. On adding one more target:
choose x annihilated by all the previous covectors, and b annihilating
all previous vectors. Hit this dyad by a new test pair (c,w), so c x and b w
are nonzero. Adjust u along x to impose c (u j) as desired, and the projection
p along b to impose p w as desired. -/
lemma arrange (h : Spans P)
    {I : Type} (Y : I → Fin k → ℝ) (Z : I → Slots k)
    (S : Finset I) (hd : S.card ≤ d) :
    ∃ (u : Fin k → V d) (p : V d →L[ℝ] Slots k),
      ∀ i ∈ S, ∃ y z, P y z ∧ (∀ j, y (u j) = Y i j) ∧ p z = Z i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hd
    obtain ⟨u, p, hp⟩ := ih (by omega)
    choose y z hyz using fun i : S => hp i i.property
    obtain ⟨x, hx, hyx⟩ := nullspace S y (by simpa [V] using hd)
    obtain ⟨b, hb, hbz⟩ := nullspace S (fun i => apply ℝ ℝ (z i))
      (by rw [finrank_clm]; simpa [V] using hd)
    change ∀ i, b (z i) = 0 at hbz
    obtain ⟨c, w, hcw, hcx, hbw⟩ := pair h hx hb
    refine ⟨fun j => u j + ((Y a j - c (u j)) / c x) • x,
      p + b.smulRight ((b w)⁻¹ • (Z a - p w)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨_, _, hcw, fun j => ?_, ?_⟩
      · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hcx, add_sub_cancel]
      · simp [hbw]
    · let t : S := ⟨i, hi⟩
      refine ⟨_, _, (hyz t).1, fun j => ?_, ?_⟩
      · rw [map_add, map_smul, hyx, smul_zero, add_zero]
        exact (hyz t).2.1 _
      · simpa [hbz] using (hyz t).2.2

/-! ### A spanning pattern -/

-- Each pair is assigned a covector: one on indices in that pair, zero elsewhere.

def pat (a : pairs k) (i : Fin k) : ℝ :=
  if i = a.1.1 ∨ i = a.1.2 then 1 else 0

def pattern (a b : pairs k) : Table k :=
  fun t => pat a t.1.1 • pat a t.1.2 • Pi.single b 1

def sq (i : Fin k) : pairs k := ⟨(i, i), le_rfl⟩

lemma pat_diag (i : Fin k) (b : pairs k) :
    pattern (sq i) b = Pi.single (sq i) (Pi.single b 1) := by
  funext t
  have he : t = sq i ↔ t.1.1 = i ∧ t.1.2 = i := by rw [Subtype.ext_iff, Prod.ext_iff]; rfl
  simp only [pattern, Pi.single_apply, he]
  by_cases h : t.1.1 = i <;> simp [pat, sq, h]

lemma pat_off (a b : pairs k) (ha : a.1.1 ≠ a.1.2) :
    pattern a b = Pi.single a (Pi.single b 1) +
      pattern (sq a.1.1) b + pattern (sq a.1.2) b := by
  rw [pat_diag, pat_diag]
  funext t
  have hat : a.1.1 < a.1.2 := lt_of_le_of_ne a.property ha
  have htt : t.1.1 ≤ t.1.2 := t.property
  simp only [pattern, pat, Pi.add_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, sq]
  by_cases h : t.1.1 = a.1.1
  · by_cases h' : t.1.2 = a.1.1 <;> simp [h, h', ha]
  · by_cases h' : t.1.1 = a.1.2
    · have he : t.1.2 ≠ a.1.1 := by omega
      simp [h', he, ha.symm]
    · simp [h, h']

lemma hits (r : Table k →L[ℝ] ℝ) (hr : r ≠ 0) :
    ∃ a b, r (pattern a b) ≠ 0 := by
  by_contra! hn
  have h0 a b : r (Pi.single a (Pi.single b 1)) = 0 := by
    by_cases ha : a.1.1 = a.1.2
    · have he : a = sq a.1.1 := Subtype.ext (Prod.ext rfl ha.symm)
      rw [he, ← pat_diag, hn]
    · have := hn a b
      rwa [pat_off a b ha, map_add, map_add, hn, hn, add_zero, add_zero] at this
  apply hr
  ext T
  have he : T = ∑ a, ∑ b, T a b • Pi.single a (Pi.single b 1) := by
    ext a b
    simp [Pi.single_apply, apply_ite (fun f : Slots k => f b)]
  rw [he]
  simp [h0]

lemma cuts (h : Spans P) (hd : Fintype.card (pairs k) ^ 2 ≤ d) :
    ∃ (u : Fin k → V d) (p : V d →L[ℝ] Slots k),
      ∀ r : Table k →L[ℝ] ℝ, r ≠ 0 →
        ∃ y z, P y z ∧ r (cut u p (y.smulRight (y.smulRight z))) ≠ 0 := by
  obtain ⟨u, p, hup⟩ := arrange h (fun i : pairs k × pairs k => pat i.1)
    (fun i => Pi.single i.2 1) Finset.univ (by simpa only [pow_two, Finset.card_univ, Fintype.card_prod] using hd)
  refine ⟨u, p, fun r hr => ?_⟩
  obtain ⟨a, b, hab⟩ := hits r hr
  obtain ⟨y, z, hyz, hy, hz⟩ := hup (a, b) (Finset.mem_univ _)
  refine ⟨y, z, hyz, ?_⟩
  have he : cut u p (y.smulRight (y.smulRight z)) = pattern a b := by
    funext t
    change p (y (u t.1.1) • y (u t.1.2) • z) = _
    rw [map_smul, map_smul, hy, hy, hz]
    rfl
  rwa [he]

end Atoms

/-!
## Joint surgery

The quartic critical avoidance assembles into a rank theorem just like
`Rig.Probe.Regular.rank`. We get joint rank even for the quadratic
coefficient (after manageable projection and restriction). Thus to
make its columns independent, all that remains is a small perturbation;
we can keep the other readings fixed, retaining a disk for them.
-/

section Surgery

variable {k d n : ℕ} {X E F M R H : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : X} {r : R} {i : R →L[ℝ] E} {j : H →L[ℝ] R}

open ContinuousLinearMap

/-! ### Quartic probes and rank -/

def Detects (n : ℕ) (f : E → F) (e : E) :=
  ∀ t : F →L[ℝ] ℝ, t ≠ 0 → fderiv ℝ (t ∘ f) e = 0 →
    ∃ a, a ≠ 0 ∧ Diagonal n (t ∘ f) e a

lemma rank [FiniteDimensional ℝ F] (hi : DenseRange i)
    {f : E → F} (hf : ContDiffAt ℝ 4 f (i r))
    (hn : 7 * (finrank ℝ X + finrank ℝ F) < n)
    (h : Detects n f (i r)) :
    ∀ᶠ z in Regular X R ⊓ 𝓝 (x, r), ContDiffAt ℝ 1 f (i z.2) ∧
      Function.Surjective (fderiv ℝ f (i z.2)) := by
  let g (z : (X × (F →L[ℝ] ℝ)) × E) := z.1.2 (f z.2)
  let P (_ : X) (t : F →L[ℝ] ℝ) r := fderiv ℝ (t ∘ f) (i r) ≠ 0
  have ha (t) (ht : t ∈ Metric.sphere 0 1) :
      ∀ᶠ z in Regular _ R ⊓ 𝓝 ((x, t), r), P z.1.1 z.1.2 z.2 :=
    avoid (x := (x, t)) (r := r) (n := n) (f := g) hi
      ((by fun_prop : ContDiffAt ℝ 4 (fun z => z.1.2) ((x, t), i r)).clm_apply
        (hf.comp ((x, t), i r) contDiffAt_snd))
      (by rw [finrank_prod, finrank_clm]; simpa) (h t (by rintro rfl; simp at ht))
  obtain ⟨s, hs, hp⟩ := Regular.compact (P := P) (isCompact_sphere ..) ha
  have hc := ((i.continuous.comp continuous_snd).tendsto (x, r)).eventually (hf.eventually (by decide))
  filter_upwards [hp, hc.filter_mono inf_le_right] with z hp hc
  exact ⟨hc.of_le (by decide), Regular.onto_of_row (hc.differentiableAt (by decide))
    fun t ht => hp t (subset_of_mem_nhdsSet hs ht)⟩

variable {e : E}

lemma diag_post {f : E → F} {a : F} (hf : ContDiffAt ℝ 4 f e)
    (h : Diagonal n f e a) (t : F →L[ℝ] ℝ) (ht : t a ≠ 0)
    {g : E → ℝ} (he : g = t ∘ f) :
    ∃ b, b ≠ 0 ∧ Diagonal n g e b := by
  subst g
  refine ⟨_, ht, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp t.uniformContinuous ε hε
  obtain ⟨p, hp0, hp, scale, hs⟩ := h δ hδ
  refine ⟨p, hp0, hp, scale, fun s => ?_⟩
  have hc := ContDiffAt.comp 0 (hp0.symm ▸ hf) hp
  have he : Trial.fourth s ((t ∘ f) ∘ p) = t (Trial.fourth s (f ∘ p)) :=
    mixD_clm t (by simpa using! hc)
  rw [he, ← map_smul, ← map_smul]
  exact hδ' (hs s)

lemma split_row (t : M × F →L[ℝ] ℝ) :
    ∃ (a : M →L[ℝ] ℝ) (b : F →L[ℝ] ℝ), t = a.coprod b := by
  refine ⟨t.comp (inl ..), t.comp (inr ..), ContinuousLinearMap.ext fun z => ?_⟩
  simp

lemma base_row {m : E → M} (hm : ContDiffAt ℝ 4 m e)
    (hs : Function.Surjective (fderiv ℝ m e)) :
    Detects n m e := by
  intro t ht hd
  exfalso
  apply ht
  rw [(t.hasFDerivAt.comp e (hm.differentiableAt (by decide)).hasFDerivAt).fderiv] at hd
  ext y
  obtain ⟨x, rfl⟩ := hs y
  exact DFunLike.congr_fun hd x

lemma more {m : E → M} {f : E → F} (hm : Detects n m e)
    (hf : ∀ (a : M →L[ℝ] ℝ) (b : F →L[ℝ] ℝ), b ≠ 0 →
      ∃ c, c ≠ 0 ∧ Diagonal n (fun t => a (m t) + b (f t)) e c) :
    Detects n (fun t => (m t, f t)) e := by
  intro t ht
  obtain ⟨a, b, rfl⟩ := split_row t
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by rintro rfl; apply ht; ext <;> simp
    simpa only [Function.comp_def, coprod_apply, zero_apply, add_zero] using hm a ha
  · exact fun _ => hf a b hb

variable {m : E → M} {A : E → Lin d} {Q : E → Quad d}

lemma first (h : Full n m A Q e) :
    Detects n (fun t => (m t, A t)) e := by
  apply more (base_row h.mark h.mark_surj)
  intro a b hb
  obtain ⟨y, z, hyz, ht⟩ := h.test b hb
  exact diag_post ((a.contDiff.contDiffAt.comp e h.mark).prodMk h.linear)
    (ht a).linear ((ContinuousLinearMap.id ℝ ℝ).coprod b) (by simpa [coprod_apply]) rfl

def joinRow (a : M →L[ℝ] ℝ) (b : F →L[ℝ] ℝ) (c : E →L[ℝ] F) :
    ((ℝ × M) × E) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.id ℝ ℝ).coprod a).coprod (b.comp c)

lemma joinRow_right (a : M →L[ℝ] ℝ) (b : F →L[ℝ] ℝ) (c : E →L[ℝ] F) (x : E) :
    joinRow a b c (0, x) = b (c x) := by simp [joinRow, coprod_apply]

lemma both (h : Full n m A Q e) (hk : Fintype.card (pairs k) ^ 2 ≤ d) :
    ∃ u : Fin k → V d, ∃ p, Detects n (fun t => ((m t, A t), cut u p (Q t))) e := by
  have hs : Spans (fun y z => ∀ a : M →L[ℝ] ℝ, Test n (a ∘ m) A Q e y z) := h.test
  obtain ⟨u, p, hup⟩ := cuts hs hk
  refine ⟨u, p, more (first h) ?_⟩
  intro l b hb
  obtain ⟨y, z, ht, hyz⟩ := hup b hb
  obtain ⟨a, c, rfl⟩ := split_row l
  exact diag_post (((a.contDiff.contDiffAt.comp e h.mark).prodMk h.linear).prodMk h.quad)
    (ht a).square (joinRow c b (cut u p)) (by rwa [joinRow_right]) rfl

/-! ### Exact disk and arming -/

lemma independent_near (T : Table k) :
    ∃ᶠ U in 𝓝 0, LinearIndependent ℝ (T + U) := by
  let B := Pi.basisFun ℝ (pairs k)
  let L := B.constr ℝ T
  have h : Tendsto (fun t : ℝ => -(t • (B : Table k))) (𝓝[≠] 0) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using! ((continuous_id.smul (continuous_const (y := (B : Table k)))).neg.tendsto (0 : ℝ))
  have ha : ∀ᶠ t in 𝓝[≠] 0, ¬ End.HasEigenvalue L t :=
    nhdsNE_le_cofinite _ (End.finite_hasEigenvalue L).compl_mem_cofinite
  intro hn
  obtain ⟨t, ht, ht'⟩ := ((h.eventually hn).and ha).exists
  apply ht
  let M := L - t • LinearMap.id
  have he : T + -(t • (B : Table k)) = M ∘ B := by
    funext i
    exact (congrArg (· - t • B i) (B.constr_basis ℝ T i)).symm
  rw [he]
  rw [End.hasEigenvalue_iff, End.eigenspace_def] at ht'
  exact B.linearIndependent.map' M (not_not.mp ht')

lemma armed {T : Quad d} {u : Fin k → V d} {p : V d →L[ℝ] Slots k}
    (h : LinearIndependent ℝ (cut u p T)) : Armed k T :=
  ⟨u, LinearIndependent.of_comp p.toLinearMap h⟩

lemma slice [FiniteDimensional ℝ F]
    {f : E → F × Table k} {y : H} {s : Set R}
    (hi : DenseRange i) (hj : DenseRange j)
    (hf : ContDiffAt ℝ 1 f (i (j y)))
    (hr : Function.Surjective (fderiv ℝ f (i (j y))))
    (h0 : (f (i (j y))).1 = 0) (hs : s ∈ 𝓝 (j y)) :
    ∃ g : F → H, j (g 0) ∈ s ∧ LinearIndependent ℝ (f (i (j (g 0)))).2 ∧
      ContDiffAt ℝ 1 g 0 ∧ ∀ᶠ t in 𝓝 0, (f (i (j (g t)))).1 = t := by
  obtain ⟨v, hv0, hv, hvf⟩ := Regular.disk_exact hf hr (j := i.comp j)
    (hi.comp hj i.continuous)
  let w z := y + v z
  have hw : ContDiffAt ℝ 1 w 0 := contDiffAt_const.add hv
  have ws : ∀ᶠ z in 𝓝 0, j (w z) ∈ s :=
    (j.continuous.continuousAt.comp hw.continuousAt) (by simpa [w, hv0])
  have wf : ∀ᶠ z in 𝓝 0, f (i (j (w z))) = f (i (j y)) + z := by
    simpa [w] using hvf
  have ht : Tendsto (fun U : Table k => ((0 : F), U)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨U, hu, hs, hc, hf⟩ := ((independent_near (f (i (j y))).2).and_eventually
    (ht.eventually (ws.and ((hw.eventually (by decide)).and wf.eventually_nhds)))).exists
  have hcd : ContDiffAt ℝ 1 (fun t : F => (t, U)) 0 := by fun_prop
  refine ⟨fun t => w (t, U), hs, ?_, hc.comp (g := w) 0 hcd, ?_⟩
  · rw [hf.self_of_nhds]
    exact hu
  · filter_upwards [hcd.continuousAt.eventually hf] with t ht
    rw [ht, Prod.fst_add, h0, zero_add]

public theorem surgery [FiniteDimensional ℝ M] {s : Set R}
    (hn : copies d (finrank ℝ X) (finrank ℝ M) ≤ n)
    (hk : Fintype.card (pairs k) ^ 2 ≤ d)
    (hi : DenseRange i) (hj : DenseRange j)
    (h : Full n m A Q (i r)) (hs : s ∈ 𝓝 r) :
    ∀ᶠ z in Regular X R ⊓ 𝓝 (x, r), z.2 ∈ Set.range j → m (i z.2) = 0 → A (i z.2) = 0 →
      ∃ f : M × Lin d → H, j (f 0) ∈ s ∧ Armed k (Q (i (j (f 0)))) ∧
        ContDiffAt ℝ 1 f 0 ∧
        ∀ᶠ t in 𝓝 0, (m (i (j (f t))), A (i (j (f t)))) = t := by
  obtain ⟨u, p, hd⟩ := both h hk
  have hk' : finrank ℝ (Table k) ≤ d := by
    simpa [Table, Slots, finrank_pi_fintype, pow_two] using hk
  have hl : finrank ℝ (Lin d) = d * d := by rw [finrank_clm]; simp [V]
  have hn' : 7 * (finrank ℝ X + finrank ℝ ((M × Lin d) × Table k)) < n := by
    rw [finrank_prod, finrank_prod, hl]
    unfold copies at hn
    omega
  have hc := (h.mark.prodMk h.linear).prodMk ((cut u p).contDiff.contDiffAt.comp _ h.quad)
  have hs' : ∀ᶠ z in 𝓝 (x, r), s ∈ 𝓝 z.2 :=
    (continuous_snd.tendsto (x, r)) (eventually_mem_nhds_iff.mpr hs)
  filter_upwards [rank (x := x) hi hc hn' hd, hs'.filter_mono inf_le_right]
  rintro ⟨_, _⟩ ⟨hd, hr⟩ hs ⟨y, rfl⟩ hm ha
  obtain ⟨g, hg, hg', hg''⟩ := slice (y := y) hi hj hd hr (Prod.ext hm ha) hs
  exact ⟨g, hg, armed hg', hg''⟩

end Surgery

/-!
## Normed transfer

Here we promote the gauge-valued trial criterion to one for normed spaces.
In particular, it's enough to estimate the quadratic coefficient on
diagonals of a finite set of inputs, once we have symmetry.
-/

section Provider

open ContinuousLinearMap Trial

variable {n d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def B := Pi.basisFun ℝ (Fin d)

def input (i : Fin d × Fin d) : V d :=
  if i.1 = i.2 then B i.1 else B i.1 + B i.2

lemma input_base (i : Fin d) : input (i, i) = B i := ite_eq_left rfl

def symm (d : ℕ) : Submodule ℝ (Quad d) where
  carrier := {Q | ∀ u v, Q u v = Q v u}
  zero_mem' := by intros u v; rfl
  add_mem' := by
    intro Q R h g u v
    exact congrArg₂ (· + ·) (h u v) (g u v)
  smul_mem' := by
    intro c Q h u v
    exact congrArg (fun v : V d => c • v) (h u v)

lemma by_basis (A : V d →L[ℝ] F) (h : ∀ i, A (B i) = 0) : A = 0 := by
  have he : A.toLinearMap = 0 := B.ext h
  exact ContinuousLinearMap.ext (LinearMap.congr_fun he)

lemma quad_zero (Q : Quad d) (hs : ∀ u v, Q u v = Q v u)
    (h : ∀ i, Q (input i) (input i) = 0) :
    Q = 0 := by
  have hb i : Q (B i) (B i) = 0 := by simpa only [input_base] using h (i, i)
  refine by_basis _ fun i => by_basis _ fun j => ?_
  by_cases he : i = j
  · rw [he, hb]
  have hij := h (i, j)
  simp only [input, he, ↓reduceIte, map_add, add_apply, hb, add_zero, zero_add] at hij
  rw [hs (B j) (B i)] at hij
  exact funext fun l => add_self_eq_zero.mp (congrFun hij l)

lemma detect [FiniteDimensional ℝ E] {I : Type} [Fintype I]
    (L : I → E →L[ℝ] F) (h : ∀ x, (∀ i, L i x = 0) → x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x, (∀ i, ‖L i x‖ < δ) → ‖x‖ < ε := by
  obtain ⟨K, hK, ha⟩ := (pi L).toLinearMap.injective_iff_antilipschitz.mp
    ((injective_iff_map_eq_zero _).mpr fun x hx => h x (congrFun hx))
  have hk : 0 < (K : ℝ) := hK
  have hd := div_pos hε hk
  refine ⟨_, hd, fun x hx => ?_⟩
  have hb : ‖x‖ ≤ K * ‖pi L x‖ := by simpa using! ha.le_mul_dist x 0
  exact hb.trans_lt ((lt_div_iff₀' hk).mp ((pi_norm_lt_iff hd).mpr hx))

lemma detectOn [FiniteDimensional ℝ E] {I : Type} [Fintype I]
    (S : Submodule ℝ E) (L : I → E →L[ℝ] F)
    (h : ∀ x ∈ S, (∀ i, L i x = 0) → x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ S, (∀ i, ‖L i x‖ < δ) → ‖x‖ < ε := by
  obtain ⟨δ, hδ, hx⟩ := detect (fun i => (L i).comp S.subtypeL)
    (fun x hx => Subtype.ext (h x.val x.property hx)) hε
  exact ⟨δ, hδ, fun x hs => hx ⟨x, hs⟩⟩

lemma precision {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ δ > (0 : ℝ), δ ≤ ε ∧
      (∀ A : Lin d, (∀ i, ‖A (input i)‖ < δ) → ‖A‖ < ε) ∧
      (∀ Q ∈ symm d, (∀ i, ‖Q (input i) (input i)‖ < δ) → ‖Q‖ < ε) := by
  obtain ⟨a, ha, h₁⟩ := detect (fun i => apply ℝ (V d) (input (d := d) i))
    (fun A h => by_basis _ fun i => by simpa only [apply_apply, input_base] using h (i, i)) hε
  obtain ⟨b, hb, h₂⟩ := detectOn (symm d)
    (fun i => pairEval (input i) (input i)) (fun Q h => quad_zero Q h) hε
  refine ⟨min ε (min a b), by positivity, min_le_left _ _,
    fun A h => h₁ A fun i => ?_, fun Q hs h => h₂ Q hs fun i => ?_⟩
  · exact (h i).trans_le (min_le_of_right_le (min_le_left ..))
  · exact (h i).trans_le (min_le_of_right_le (min_le_right ..))

lemma observe {f : Space n → E} (hf : ContDiffAt ℝ 4 f 0)
    (s : Fin 4 → Fin n) (L : E →L[ℝ] F) {g : Space n → F}
    (h : ∀ᶠ t in 𝓝 0, L (f t) = g t) :
    L (fourth s f) = fourth s g := by
  exact (mixD_clm L (by simpa using hf)).symm.trans (mixD_congr h)

lemma fourth_prod {f : Space n → E} {g : Space n → F}
    (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (s : Fin 4 → Fin n) :
    fourth s (fun t => (f t, g t)) = (fourth s f, fourth s g) :=
  Prod.ext (observe (hf.prodMk hg) s (fst ..) (.of_forall fun _ => rfl))
    (observe (hf.prodMk hg) s (snd ..) (.of_forall fun _ => rfl))

lemma symmetric {f : Space n → Quad d} (hf : ContDiffAt ℝ 4 f 0)
    (hs : ∀ᶠ t in 𝓝 0, ∀ u v, f t u v = f t v u)
    (s : Fin 4 → Fin n) :
    fourth s f ∈ symm d := by
  intro u v
  have h := observe hf s (pairEval v u) (g := fun t => f t v u) (.of_forall fun _ => rfl)
  exact (observe hf s (pairEval u v) (g := fun t => f t v u)
    (hs.mono fun _ h => h u v)).trans h.symm

/-- Promote the gauge-valued trial criterion to our normed-space test,
provided the trial paths admit lifts. -/
public theorem test {G : Type} [AddCommGroup G] [Module ℝ G]
    {p : Gauge G} {g : G} {mark : G → ℝ} {D₁ D₂ : G → V d → V d}
    {m : E → ℝ} {A : E → Lin d} {Q : E → Quad d} {e : E}
    {y : V d →L[ℝ] ℝ} {z : V d}
    (hm : ContDiffAt ℝ 4 m e) (hA : ContDiffAt ℝ 4 A e) (hQ : ContDiffAt ℝ 4 Q e)
    (hs : ∀ᶠ t in 𝓝 e, ∀ u v, Q t u v = Q t v u)
    (h : Wins n p g mark D₁ D₂ y z)
    (lift : ∀ b : Space n → G, b 0 = g → p.CdAt 4 b 0 →
      ∃ c : Space n → E, c 0 = e ∧ ContDiffAt ℝ 4 c 0 ∧
        ∀ᶠ t in 𝓝 0, m (c t) = mark (b t) ∧ (∀ v, A (c t) v = D₁ (b t) v) ∧
          ∀ v, Q (c t) v v = D₂ (b t) v) :
    Test n m A Q e y z := by
  let y2 := y.smulRight (y.smulRight z)
  have hy2 : y2 ∈ symm d := fun u v => smul_comm (y u) (y v) z
  have main (second : Bool) (ε : ℝ) (hε : 0 < ε) :
      ∃ c : Space n → E, c 0 = e ∧ ContDiffAt ℝ 4 c 0 ∧
        ∃ scale : Fin n → ℝ, ∀ s : Fin 4 → Fin n,
          dist (scale (s 3) • fourth s ((fun t => (m t, A t)) ∘ c))
            (diag s • ((0 : ℝ), if second then 0 else y.smulRight z)) < ε ∧
          (second = true →
            dist (scale (s 3) • fourth s (Q ∘ c)) (diag s • y2) < ε) := by
    obtain ⟨δ, hδ, hδε, pa, pq⟩ := precision hε d
    obtain ⟨b, scale, hb0, hb, meas⟩ := h input δ hδ second
    obtain ⟨c, hc0, hc, he⟩ := lift b hb0 hb
    refine ⟨c, hc0, hc, scale, fun s => ?_⟩
    subst e
    have ma := hm.comp _ hc
    have aa := hA.comp _ hc
    have qa := hQ.comp _ hc
    constructor
    · rw [show (fun t => (m t, A t)) ∘ c = fun t => ((m ∘ c) t, (A ∘ c) t) from rfl, fourth_prod ma aa, Prod.dist_eq]
      refine max_lt ?_ ?_
      · have he' : fourth s (m ∘ c) = fourth s (fun t => mark (b t)) :=
          mixD_congr (he.mono fun _ h => h.1)
        simpa [he'] using (meas.small s).trans_le hδε
      · rw [dist_eq_norm]
        apply pa
        intro i
        have ha : fourth s (A ∘ c) (input i) = fourth s (fun t => D₁ (b t) (input i)) :=
          observe aa s (apply ℝ _ (input i)) (he.mono fun _ h => h.2.1 _)
        cases second <;> simpa [ha, mul_smul] using meas.first s i
    · intro hsecond
      erw [dist_eq_norm _ (diag s • y2)]
      apply pq
      · exact (symm d).sub_mem
          ((symm d).smul_mem _ (symmetric qa (hc.continuousAt.eventually hs) s))
          ((symm d).smul_mem _ hy2)
      · intro i
        have hq : fourth s (Q ∘ c) (input i) (input i) = fourth s (fun t => D₂ (b t) (input i)) :=
          observe qa s (pairEval (input i) (input i)) (he.mono fun _ h => h.2.2 _)
        simpa [hq, y2, pow_two, mul_smul] using meas.second_test hsecond s i
  constructor
  · intro ε hε
    obtain ⟨c, hc0, hc, scale, h⟩ := main false ε hε
    exact ⟨c, hc0, hc, scale, fun s => (h s).1⟩
  · intro ε hε
    obtain ⟨c, hc0, hc, scale, h⟩ := main true ε hε
    refine ⟨c, hc0, hc, scale, fun s => ?_⟩
    subst e
    change dist (_ • fourth _ (fun t => (((fun t => (m t, A t)) ∘ c) t, (Q ∘ c) t))) _ < _
    rw [fourth_prod (((hm.prodMk hA).comp _ hc)) (hQ.comp _ hc), Prod.dist_eq]
    exact max_lt (h s).1 ((h s).2 rfl)

end Provider

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PRank
