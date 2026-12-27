module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Atlas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Monomial estimates via slicing

An analytic function near zero invertible off coordinate hyperplanes
is comparable to a monomial. We need no algebraicity or UFD argument:

* Univariate lemma via maximum modulus: if two functions have
  no zeros except possibly at zero, and first has at least as high
  order, then quotient bound reduces to boundary.
* Slice in a coordinate over the punctured polydisk in remaining
  coordinates: order of vanishing is locally constant.
  Indeed nearby slices are close uniformly on boundary circle,
  so if order jumped one way or the other, some ratio
  would vanish at zero while remaining close to 1, impossible.
* With all these orders fixed the estimate reduces to distinguished
  torus boundary by the univariate lemma.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Metric Topology

namespace BSD.P6.PoGeo.Bubble

namespace Slice

variable {r : ℝ}

/-- Univariate analytic function on closed disk with zeros supported at zero. -/
structure Good (r : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < r
  holo : AnalyticOnNhd ℂ f (closedBall 0 r)
  nz (z : ℂ) (hz : z ∈ closedBall 0 r) (h : z ≠ 0) : f z ≠ 0

variable {f g : ℂ → ℂ}

def ord (f : ℂ → ℂ) := analyticOrderNatAt f 0

lemma Good.germ (hf : Good r f) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, f z = z ^ ord f * a z := by
  have h : analyticOrderAt f 0 ≠ ⊤ := by
    intro hh
    obtain ⟨z, hz, hz', hz''⟩ := (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds
        ((eventually_mem_set.mpr (closedBall_mem_nhds (0 : ℂ) hf.pos)).and
          (analyticOrderAt_eq_top.mp hh))) :
        ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ ({0} : Set ℂ)ᶜ ∧ _).exists
    exact hf.nz z hz' hz hz''
  simpa [ord, EventuallyEq] using
    (hf.holo _ (mem_closedBall_self hf.pos.le)).analyticOrderAt_ne_top.mp h

lemma Good.ratio (hf : Good r f) (hg : Good r g) (h : ord g ≤ ord f) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (closedBall 0 r) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, f z = q z * g z) ∧
      (ord g < ord f → q 0 = 0) := by
  obtain ⟨a, ha, _, ea⟩ := hf.germ
  obtain ⟨b, hb, hb', eb⟩ := hg.germ
  let j z := z ^ (ord f - ord g) * a z / b z
  have ej : ∀ᶠ z in 𝓝 (0 : ℂ), f z = j z * g z := by
    filter_upwards [ea, eb, hb.continuousAt.eventually_ne hb'] with z ez ez' hzb
    rw [ez, ez', ← Nat.sub_add_cancel h, pow_add]
    unfold j
    field_simp
  let q z := if z = 0 then j z else f z / g z
  refine ⟨q, ?_, ?_, fun hlt => by simp [q, j, Nat.sub_ne_zero_of_lt hlt]⟩
  · intro z hz
    by_cases hz' : z = 0
    · subst z
      refine (show AnalyticAt ℂ j 0 by unfold j; fun_prop (disch := assumption)).congr ?_
      filter_upwards [ej, closedBall_mem_nhds (0 : ℂ) hf.pos] with z ez hz
      unfold q; split
      · rfl
      exact (eq_div_iff (hg.nz _ hz ‹_›)).mpr ez.symm
    refine ((hf.holo z hz).div (hg.holo z hz) (hg.nz _ hz hz')).congr ?_
    filter_upwards [eventually_ne_nhds hz'] with z hne
    exact (_root_.ite_eq_right hne).symm
  · intro z hz
    unfold q; split
    · subst z; exact ej.self_of_nhds
    exact (div_mul_cancel₀ _ (hg.nz _ hz ‹_›)).symm

lemma max_le (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    {C} (h : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ C) (z) (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖f z‖ ≤ C := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.differentiableOn.diffContOnCl_ball subset_rfl) ?_ ?_
  · rwa [frontier_ball _ hr.ne']
  · rwa [closure_ball _ hr.ne']

lemma Good.pos_sphere (hf : Good r f) {z} (hz : z ∈ sphere (0 : ℂ) r) : 0 < ‖f z‖ :=
  norm_pos_iff.mpr (hf.nz _ (sphere_subset_closedBall hz)
    (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hf.pos)))

lemma Good.bound (hf : Good r f) (hg : Good r g) (h : ord g ≤ ord f)
    {C} (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ C * ‖g z‖)
    (z) (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖f z‖ ≤ C * ‖g z‖ := by
  obtain ⟨q, hq, e, _⟩ := hf.ratio hg h
  rw [e z hz, norm_mul]
  refine mul_le_mul_of_nonneg_right (max_le hf.pos hq ?_ z hz) (norm_nonneg _)
  intro w hw
  specialize hb w hw
  rw [e _ (sphere_subset_closedBall hw), norm_mul] at hb
  exact le_of_mul_le_mul_right hb (hg.pos_sphere hw)

lemma Good.ord_le (hf : Good r f) (hg : Good r g)
    (h : ∀ z ∈ sphere (0 : ℂ) r, ‖f z - g z‖ ≤ 1/2 * ‖g z‖) :
    ord f ≤ ord g := by
  by_contra! he
  obtain ⟨q, hq, e, he'⟩ := hf.ratio hg he.le
  have : ‖q 0 - 1‖ ≤ 1/2 := by
    refine max_le (f := fun z => q z - 1) hf.pos
      (fun _ hz => (hq _ hz).sub analyticAt_const) ?_ _ (mem_closedBall_self hf.pos.le)
    intro z hz
    apply le_of_mul_le_mul_right _ (hg.pos_sphere hz)
    rw [← norm_mul, sub_mul, one_mul, ← e z (sphere_subset_closedBall hz)]
    exact h z hz
  rw [he' he] at this
  norm_num at this

lemma continuousOn_ord {X : Type} [TopologicalSpace X] (F : X → ℂ → ℂ) {s : Set X}
    (hc : ∀ x ∈ s, ∀ z ∈ sphere (0 : ℂ) r,
      ContinuousAt (fun p : X × ℂ => F p.1 p.2) (x, z))
    (hg : ∀ x ∈ s, Good r (F x)) :
    ContinuousOn (fun x => ord (F x)) s := by
  intro x hx
  have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) r,
      ‖F y z - F x z‖ < 1/2 * min ‖F y z‖ ‖F x z‖ := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun z hz => ?_
    have h := hc x hx z hz
    have h' : ContinuousAt (fun p : X × ℂ => F x p.2) (x, z) :=
      h.comp_of_eq (f := fun p : X × ℂ => (x, p.2)) (by fun_prop) rfl
    refine (h.sub h').norm.eventually_lt
      (continuousAt_const.mul (h.norm.min h'.norm)) ?_
    simp [(hg _ hx).pos_sphere hz]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds he]
    with y hy he
  refine le_antisymm ((hg _ hx).ord_le (hg _ hy) ?_) ((hg _ hy).ord_le (hg _ hx) ?_)
  · intro z hz
    rw [norm_sub_rev]
    exact (he z hz).le.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
  · intro z hz
    exact (he z hz).le.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))

open scoped Classical

variable {ι : Type}

/-- Product of punctured closed disks. -/
def toroidal (ι : Type) (r : ℝ) : Set (ι → ℂ) :=
  univ.pi (fun _ ↦ closedBall 0 r \ {0})

lemma connected_toroidal (hr : 0 < r) : IsPreconnected (toroidal ι r) := by
  apply isPreconnected_univ_pi
  intro i
  rw [show closedBall (0 : ℂ) r \ {0} = Complex.exp '' {z | z.re ≤ Real.log r} from ?_]
  · exact (convex_halfSpace_re_le _).isPreconnected.image _ Complex.continuous_exp.continuousOn
  ext z
  constructor
  · rintro ⟨hz, hz' : z ≠ 0⟩
    refine ⟨Complex.log z, ?_, Complex.exp_log hz'⟩
    rw [_root_.Set.mem_ofPred, Complex.log_re]
    exact Real.log_le_log (norm_pos_iff.mpr hz') (by simpa using hz)
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, Complex.exp_ne_zero w⟩
    rw [mem_closedBall, dist_zero_right, Complex.norm_exp, ← Real.le_log_iff_exp_le hr]
    exact hw

variable [Fintype ι] {x : ι → ℂ}

lemma toroidal_sub (hr : 0 < r) : toroidal ι r ⊆ closedBall 0 r := by
  rw [closedBall_pi _ hr.le]
  exact fun _ hx i hi => (hx i hi).1

lemma toroidal_dense (hr : 0 < r) : closedBall 0 r ⊆ closure (toroidal ι r) := by
  unfold toroidal
  rw [closedBall_pi _ hr.le, closure_pi_set]
  intro x hx i hi
  by_cases h : x i = 0
  · rw [h, mem_closure_iff_frequently]
    have he : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ closedBall 0 r \ {0} :=
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_mem_set.mpr (closedBall_mem_nhds _ hr))).and self_mem_nhdsWithin
    exact he.frequently.filter_mono nhdsWithin_le_nhds
  exact subset_closure ⟨hx _ hi, h⟩

structure Valid (r : ℝ) (F : (ι → ℂ) → ℂ) : Prop where
  pos : 0 < r
  holo : ∀ x ∈ closedBall 0 r, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ F y
  nz : ∀ x ∈ toroidal ι r, F x ≠ 0

variable {F G : (ι → ℂ) → ℂ}

lemma Valid.cont (h : Valid r F) (hx : x ∈ closedBall 0 r) : ContinuousAt F x :=
  (h.holo _ hx).self_of_nhds.continuousAt

open Function (update)

omit [Fintype ι] in
lemma update_t (i : ι) (hx : x ∈ toroidal ι r)
    {z} (hz : z ∈ closedBall (0 : ℂ) r) (hz' : z ≠ 0) :
    update x i z ∈ toroidal ι r := by
  intro j hj
  by_cases h : j = i
  · rw [h, Function.update_self]; exact ⟨hz, hz'⟩
  rw [Function.update_of_ne h]; exact hx _ hj

lemma Valid.update (h : Valid r F) (i : ι) (hx : x ∈ toroidal ι r)
    {z} (hz : z ∈ closedBall (0 : ℂ) r) :
    update x i z ∈ closedBall 0 r := by
  rw [closedBall_pi _ h.pos.le]
  intro j hj
  by_cases hj' : j = i
  · rw [hj', Function.update_self]; exact hz
  rw [Function.update_of_ne hj']; exact (hx _ hj).1

omit [Fintype ι] in
def line (F : (ι → ℂ) → ℂ) (i : ι) (x : ι → ℂ) (z : ℂ) :=
  F (update x i z)

lemma Valid.good (h : Valid r F) (i : ι) (hx : x ∈ toroidal ι r) :
    Good r (line F i x) := by
  refine ⟨h.pos, ?_, fun z hz hz' => h.nz _ (update_t i hx hz hz')⟩
  have hd : Differentiable ℂ (Function.update x i) := by
    rw [differentiable_pi]
    intro j
    by_cases h : j = i
    · simp [h]
    simp [h]
  intro z hz
  exact DifferentiableOn.analyticAt
    (fun w hw => (hw.comp w (hd w)).differentiableWithinAt)
    ((hd z).continuousAt (h.holo _ (h.update i hx hz)))

omit [Fintype ι] in
lemma corner (hr : 0 < r) : (fun _ ↦ (r : ℂ)) ∈ toroidal ι r := by
  intro _ _
  refine ⟨?_, ?_⟩
  · simp [abs_of_pos hr]
  simp [hr.ne']

omit [Fintype ι] in
def powers (F : (ι → ℂ) → ℂ) (r : ℝ) (i : ι) :=
  ord (line F i (fun _ ↦ (r : ℂ)))

lemma Valid.ord_eq (h : Valid r F) (i : ι) (hx : x ∈ toroidal ι r) :
    ord (line F i x) = powers F r i := by
  refine (connected_toroidal h.pos).constant
    (continuousOn_ord (line F i) ?_ (fun _ hy => h.good i hy)) hx (corner h.pos)
  intro y hy z hz
  exact (h.cont (h.update i hy (sphere_subset_closedBall hz))).comp
    (x := (y, z)) (f := fun p : (ι→ℂ) × ℂ ↦ Function.update p.1 i p.2) (by fun_prop)

lemma sphere_ne (hr : 0 < r) {z} (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 :=
  norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr)

lemma Valid.bound (h : Valid r F) (h' : Valid r G) (he : powers G r ≤ powers F r) :
    ∃ C ≥ 1, ∀ x ∈ closedBall 0 r, ‖F x‖ ≤ C * ‖G x‖ := by
  let K : Set (ι → ℂ) := univ.pi fun _ ↦ sphere 0 r
  have hc : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_sphere ..)
  have hs : K ⊆ toroidal ι r := fun _ hx _ hi =>
    ⟨sphere_subset_closedBall (hx _ hi), sphere_ne h.pos (hx _ hi)⟩
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (f := fun x ↦ F x / G x) (by
      intro x hx
      have hx' := toroidal_sub h.pos (hs hx)
      exact ((h.cont hx').div (h'.cont hx') (h'.nz _ (hs hx))).continuousWithinAt)
  let C := max 1 B
  have aux (s : Finset ι) : ∀ x ∈ toroidal ι r, (∀ i ∉ s, x i ∈ sphere 0 r) →
      ‖F x‖ ≤ C * ‖G x‖ := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx he
      apply (div_le_iff₀ (norm_pos_iff.mpr (h'.nz x hx))).mp
      rw [← norm_div]
      exact (hB _ (fun _ _ ↦ he _ (Finset.notMem_empty _))).trans (le_max_right ..)
    | @insert i s hi ih =>
      intro x hx hxi
      suffices h0 : ‖line F i x (x i)‖ ≤ C * ‖line G i x (x i)‖ by
        simpa [line] using h0
      refine (h.good i hx).bound (h'.good i hx) ?_ ?_ _ (hx i trivial).1
      · rw [h.ord_eq i hx, h'.ord_eq i hx]
        exact he i
      intro z hz
      refine ih _ (update_t i hx (sphere_subset_closedBall hz) (sphere_ne h.pos hz)) ?_
      intro j hj
      by_cases e : j = i
      · rw [e, Function.update_self]; exact hz
      rw [Function.update_of_ne e]
      exact hxi j (by simp [e, hj])
  refine ⟨C, le_max_left .., fun x hx => ?_⟩
  by_contra! he
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.mp (toroidal_dense h.pos hx)).and_eventually
      ((continuousAt_const.mul (h'.cont hx).norm).eventually_lt (h.cont hx).norm he)).exists
  exact hy'.not_ge (aux Finset.univ y hy (by simp))

def mono (n : ι → ℕ) (x : ι → ℂ) : ℂ := ∏ i, x i ^ n i

lemma valid_mono (n : ι → ℕ) (hr : 0 < r) : Valid r (mono n) := by
  refine ⟨hr, fun _ _ => Eventually.of_forall fun _ => ?_, fun x hx => ?_⟩
  · unfold mono
    fun_prop
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (hx i trivial).2)

lemma powers_mono (n : ι → ℕ) (hr : 0 < r) :
    powers (mono n) r = n := by
  funext i
  let x (_ : ι) := (r : ℂ)
  let f := line (mono n) i x
  change analyticOrderNatAt f 0 = _
  suffices analyticOrderAt f 0 = ↑(n i) by simp [analyticOrderNatAt, this]
  have hx := corner (ι := ι) hr
  refine (((valid_mono n hr).good i hx).holo 0
    (mem_closedBall_self hr.le)).analyticOrderAt_eq_natCast.mpr
      ⟨fun _ ↦ ∏ j ∈ Finset.univ.erase i, x j ^ n j,
       analyticAt_const, Finset.prod_ne_zero_iff.mpr
        (fun j _ ↦ pow_ne_zero _ (hx j trivial).2), Eventually.of_forall ?_⟩
  intro z
  unfold line mono
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      smul_eq_mul, sub_zero]
  refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma norm_mono (n : ι → ℕ) (x : ι → ℂ) :
    ‖mono n x‖ = Patch.monomial n x := by simp [mono, norm_prod, Patch.monomial]

lemma monomial_bounds
    (holo : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ F y)
    (axes : Set ι)
    (hnz : ∀ᶠ y in 𝓝 0, (∀ i ∈ axes, y i ≠ 0) → F y ≠ 0) :
    ∃ (n : ι → ℕ) (c C : ℝ), 0 < c ∧ c ≤ C ∧
      (∀ i, n i ≠ 0 → i ∈ axes) ∧
      ∀ᶠ y in 𝓝 0, c * Patch.monomial n y ≤ ‖F y‖ ∧ ‖F y‖ ≤ C * Patch.monomial n y := by
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((eventually_eventually_nhds.mpr holo).and hnz)
  have h : Valid r F := ⟨hr, fun _ hx => (hr' hx).1,
    fun _ hx => (hr' (toroidal_sub hr hx)).2 (fun i _ => (hx i trivial).2)⟩
  let n := powers F r
  have e : powers (mono n) r = powers F r := powers_mono _ hr
  obtain ⟨C, hC, hC'⟩ := h.bound (valid_mono n hr) e.le
  obtain ⟨B, hB, hB'⟩ := (valid_mono n hr).bound h e.ge
  have hp := zero_lt_one.trans_le hB
  refine ⟨n, B⁻¹, C, inv_pos.mpr hp, (inv_le_one_of_one_le₀ hB).trans hC, ?_, ?_⟩
  · intro i hi
    by_contra hn
    have hx := corner (ι := ι) hr
    refine (hr' (h.update i hx (mem_closedBall_self hr.le))).2 ?_
      (show line F i (fun _ ↦ (r : ℂ)) 0 = 0 from apply_eq_zero_of_analyticOrderNatAt_ne_zero hi)
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun he => hn (he ▸ hj))]
    exact (hx j trivial).2
  filter_upwards [closedBall_mem_nhds (0 : ι → ℂ) hr] with x hx
  rw [← norm_mono]
  exact ⟨(inv_mul_le_iff₀ hp).mpr (hB' x hx), hC' x hx⟩

end Slice

namespace Patch
variable {X ι δ : Type} [TopologicalSpace X] [Fintype ι] [Finite δ]
  {D : δ → Set X} {ρ : X → ℝ}

/-- Construction at a centered SNC chart. The gauge ρ must be nonzero off
the divisor and locally a unit multiple (continuous and positive at center)
of the absolute value of a holomorphic function. -/
public lemma exists_analytic (hD : ∀ d, IsClosed (D d))
    (hρ : ∀ x, (∀ d, x ∉ D d) → ρ x ≠ 0)
    (e : OpenPartialHomeomorph (ι → ℂ) X) (he : 0 ∈ e.source)
    (hd : ∀ d, e 0 ∈ D d → ∃ i, ∀ᶠ u in 𝓝 0, e u ∈ D d ↔ u i = 0)
    (F : (ι → ℂ) → ℂ)
    (holo : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ F y)
    (b : (ι → ℂ) → ℝ) (hb : ContinuousAt b 0) (hpos : 0 < b 0)
    (hg : ∀ᶠ u in 𝓝 0, ρ (e u) = b u * ‖F u‖) :
    ∃ P : Patch X ι, P.chart = e ∧ P.Adapted D ρ ∧ e 0 ∈ P.core := by
  choose j hj using fun d : {d // e 0 ∈ D d} => hd d.1 d.2
  have he' : ∀ᶠ u in 𝓝 0, ∀ d, e 0 ∉ D d → e u ∉ D d :=
    eventually_all.mpr fun d => eventually_all.mpr fun h =>
      (e.continuousAt he) ((hD d).isOpen_compl.mem_nhds h)
  have hj' := eventually_all.mpr hj
  have hnz : ∀ᶠ u in 𝓝 0, (∀ i ∈ range j, u i ≠ 0) → F u ≠ 0 := by
    filter_upwards [hg, hj', he'] with u hg hj he hu hf
    refine hρ _ ?_ (by rw [hg, hf, norm_zero, mul_zero])
    intro d
    by_cases h : e 0 ∈ D d
    · exact mt (hj ⟨d, h⟩).mp (hu _ (mem_range_self ..))
    exact he d h
  obtain ⟨n, c, C, hc, hC, hax, hm⟩ := Slice.monomial_bounds holo _ hnz
  obtain ⟨a, ha, ha'⟩ := exists_between hpos
  obtain ⟨A, hA⟩ := exists_gt (b 0)
  have hA' := hpos.trans hA
  have hbd : ∀ᶠ u in 𝓝 0,
      a*c*monomial n u ≤ ρ (e u) ∧ ρ (e u) ≤ A*C*monomial n u := by
    filter_upwards [hm, hg, hb (Icc_mem_nhds ha' hA)] with u hu hg hb
    rw [hg, mul_assoc a, mul_assoc A]
    exact ⟨(mul_le_mul_of_nonneg_left hu.1 ha.le).trans (mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _)),
      (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hu.2 hA'.le)⟩
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp (Eventually.and
    (eventually_mem_set.mpr (e.open_source.mem_nhds he)) (hj'.and (he'.and hbd)))
  let P : Patch X ι := {
    chart := e
    bump := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
    sub := fun _ hu => (hr' hu).1
    axes := range j }
  have ax (d) : P.Axis (D d.val) (j d) := fun _ hu => (hr' hu).2.1 d
  refine ⟨P, rfl, ⟨?_, ?_, ?_⟩, ⟨0, mem_ball_self P.bump.rIn_pos, rfl⟩⟩
  · rintro _ ⟨d, rfl⟩
    exact ⟨_, ax d⟩
  · intro d he'
    have hz : e 0 ∈ D d := by
      by_contra hn
      refine he' (disjoint_right.mpr ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact (hr' hu).2.2.1 d hn
    exact ⟨_, ax ⟨d, hz⟩⟩
  · exact ⟨n, a*c, A*C, mul_pos ha hc, mul_le_mul (ha'.trans hA).le hC hc.le hA'.le, hax,
      fun _ hu => (hr' hu).2.2.2⟩

end Patch
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
