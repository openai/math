module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ScoutStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ScoutHeader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Interpolation method for a quadratic readout

Tools to use nonlinear samples themselves in Taylor reconstruction.
First, to have a **linear** decoder on a given vector of features, up to
some error, it is enough that all short-budget relations among feature
vectors are respected by the corresponding targets up to this error.
We use this with quadratic features for finite measurements (and their
time jets).

To show that these relations hold it will be useful to have interpolation
nodes already for the raw measurements: this will arrange cancellation of
degree-two terms in analytic tests on families of samples, reducing
reconstruction to a stationary Jacobi problem.

See ADS Taylor reconstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Kiosk
open scoped Matrix FastAdd

section
variable [Zoom]

/-! ### Max-volume interpolation -/

variable {ι σ : Type}

/-- Given a bounded set of scalars, find one of near-minimum valuation. -/
private theorem nearMin (S : Set K) (hne : ∃ x ∈ S, x ≠ 0)
    {q : ℝ} (h : ∀ x ∈ S, Price q x) :
    ∃ x ∈ S, ∃ p, ExactPrice p x ∧ ∀ y ∈ S, Price (p-1) y := by
  let V : Set ℝ := {p | ∃ x ∈ S, ExactPrice p x}
  have hv : V.Nonempty :=
    let ⟨x,hx,h0⟩ := hne
    let ⟨p,hp⟩ := exists_exact h0
    ⟨p,x,hx,hp⟩
  have hb : BddBelow V := by
    refine ⟨q, ?_⟩
    rintro p ⟨x,hx,hp⟩
    exact hp.price_iff.mp (h x hx)
  obtain ⟨p, ⟨x,hx,hp⟩, hp'⟩ := exists_lt_of_csInf_lt hv (lt_add_one _)
  refine ⟨x,hx,p,hp, fun y hy => ?_⟩
  by_cases h0 : y = 0
  · exact h0 ▸ Price.zero
  obtain ⟨r,hr⟩ := exists_exact h0
  exact hr.price_iff.mpr ((sub_le_iff_le_add.mpr hp'.le).trans (csInf_le hb ⟨y,hy,hr⟩))

variable [Fintype ι]

private theorem pickFrame [DecidableEq ι] (S : Set (ι → K)) (p q : ℝ)
    (h : ∀ x ∈ S, Price q x) (hfill : ∀ x, Price p x → x ∈ S) :
    ∃ A : Matrix ι ι K, (∀ j, A.col j ∈ S) ∧ IsUnit A.det ∧
      ∀ x ∈ S, Price (-1) (A⁻¹ *ᵥ x) := by
  let V := Matrix.det '' {A : Matrix ι ι K | ∀ j, A.col j ∈ S}
  have hv : ∀ x ∈ V, Price (0 + ∑ _i : ι, q) x := by
    rintro _ ⟨A,hA,rfl⟩
    rw [Matrix.det_apply']
    refine .sum fun σ _ => .mul (.intCast _) (.prod fun i _ => ?_)
    exact (h _ (hA i)).apply _
  have hne : ∃ x ∈ V, x ≠ 0 := by
    let A : Matrix ι ι K := Matrix.diagonal (fun _ => mon p)
    refine ⟨_, ⟨A, fun j => hfill _ ?_, rfl⟩, ?_⟩
    · intro i
      change Price p (A i j)
      dsimp only [A]
      rw [Matrix.diagonal_apply]
      split
      · exact .mon _
      exact .zero
    · rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun _ _ => (mon_pos p).ne')
  obtain ⟨_, ⟨A,hA,rfl⟩, r, hr, hr'⟩ := nearMin V hne hv
  refine ⟨A, hA, hr.ne_zero.isUnit, fun x hx i => ?_⟩
  have hc : Price (r-1) (A.cramer x i) := by
    rw [Matrix.cramer_apply]
    refine hr' _ ⟨_, fun j => ?_, rfl⟩
    by_cases hj : j = i
    · rw [show (A.updateCol i x).col j = x by ext; simp [hj]]
      exact hx
    rw [show (A.updateCol i x).col j = A.col j by ext; simp [hj]]
    exact hA j
  rw [← A.det_smul_inv_mulVec_eq_cramer x hr.ne_zero.isUnit, Pi.smul_apply, smul_eq_mul] at hc
  zprice [hr, hc]

/-- Pick interpolation nodes with cutoff at price p.

Their weights are linear functionals, not necessarily computed from those
nodes alone. Interpolation uses weights costing at most one price unit
and closes up to price p−1. Both properties also hold for the zero input
with price-p noise.
-/
theorem pickNodes (x : σ → ι → K) (p : ℝ) (hx : ∃ q, ∀ s, Price q (x s)) :
    ∃ (κ : Type) (_ : Fintype κ) (s : κ → σ) (W : Matrix κ ι K),
      Price (-p-1) W ∧
      ∀ v, v ∈ Set.range x ∨ Price p v →
        Price (-1) (W *ᵥ v) ∧ Price (p-1) (v - ∑ j, (W *ᵥ v) j • x (s j)) := by
  classical
  obtain ⟨q,hq⟩ := hx
  let S := Set.range x ∪ {v | Price p v}
  have hb : ∀ v ∈ S, Price (min q p) v := by
    rintro v (⟨s,rfl⟩|h)
    · exact (hq s).mono (min_le_left ..)
    exact Price.mono h (min_le_right ..)
  obtain ⟨A,hA,hu,h⟩ := pickFrame S p _ hb (fun _ => Or.inr)
  have hw : Price (-p-1) A⁻¹ := by
    rw [price_matrix_iff]
    intro i j
    have hc : Price (-1) (A⁻¹ i j * mon p) := by
      have he := h (Pi.single j (mon p)) (.inr fun k => by
        rw [Pi.single_apply]; split
        · exact .mon _
        exact .zero)
      rw [Matrix.mulVec_single] at he
      exact he.apply i
    zprice [hc]
  let P := fun j => A.col j ∈ Set.range x
  let κ := {j // P j}
  choose s hs using show ∀ j : κ, ∃ s, x s = A.col j.val from fun j => j.property
  refine ⟨κ, inferInstance, s, A⁻¹.submatrix Subtype.val id,
    price_matrix_iff.mpr (fun _ _ => hw.entry _ _), fun v hv => ⟨fun j => (h v hv).apply _, ?_⟩⟩
  simp only [hs]
  let f := fun j => (A⁻¹ *ᵥ v) j • A.col j
  change Price (p-1) (v - ∑ j : κ, f j.val)
  have hall : ∑ j, f j = v := calc
      _ = A *ᵥ A⁻¹ *ᵥ v := by
        ext; simp only [f, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = _ := by rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv hu, Matrix.one_mulVec]
  rw [← hall, ← Fintype.sum_subtype_add_sum_subtype P f, add_sub_cancel_left]
  refine .sum fun j _ => ?_
  have hj := show P j.val ∨ Price p (A.col j.val) from hA j.val
  exact (((h v hv).apply _).smul (hj.resolve_left j.property)).mono (by linarith)

variable {κ E : Type} [Fintype κ] [AddCommGroup E] [Module K E]

/-- Prepend a sample to a finite list of nodes. -/
def prepend (s : σ) (u : κ → σ) : Option κ → σ :=
  (Option.elim · s u)

/-- Coefficients expressing an interpolation defect. -/
def defect (w : κ → K) := prepend 1 (-w)

omit [Fintype κ] in
theorem pay_defect {w : κ → K} (h : Price (-1) w) : Price (-1) (defect w) := by
  rintro (_|i)
  · exact Price.one.mono (by norm_num)
  exact (h.apply i).neg

theorem sum_defect (w : κ → K) (s : σ) (u : κ → σ) (f : σ → E) :
    ∑ i, defect w i • f (prepend s u i) = f s - ∑ j, w j • f (u j) := by
  rw [Fintype.sum_option]
  simp only [defect, prepend, Option.elim, one_smul, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

/-- Criterion for a linear decoder: it is enough to preserve all
approximate null relations up to the target price. -/
theorem learnLinear [Prices E] [PriceGroup E]
    (x : σ → ι → K) (y : σ → E) (p t : ℝ) (hx : ∃ q, ∀ s, Price q (x s))
    (h : ∀ (α : Type) [Fintype α] (s : α → σ) (a : α → K), Price (-1) a →
      Price p (∑ i, a i • x (s i)) → Price t (∑ i, a i • y (s i))) :
    ∃ L : (ι → K) →ₗ[K] E,
      (∀ s, Price t (L (x s) - y s)) ∧
      (∀ v, Price (p+1) v → Price t (L v)) := by
  obtain ⟨α, ha, u, W, -, hw⟩ := pickNodes x (p+1) hx
  rw [add_sub_cancel_right] at hw
  let L : (ι → K) →ₗ[K] E :=
    { toFun := fun v => ∑ i, (W *ᵥ v) i • y (u i)
      map_add' := fun v v' => by
        simp only [Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        rfl }
  refine ⟨L, fun s => ?_, fun v hv => ?_⟩
  · obtain ⟨h1,h2⟩ := hw _ (.inl ⟨s, rfl⟩)
    specialize h _ (prepend s u) _ (pay_defect h1)
    rw [sum_defect, sum_defect] at h
    exact (h h2).sub_symm
  · obtain ⟨h1,h2⟩ := hw _ (.inr hv)
    refine h α u _ h1 ?_
    simpa only [sub_sub_cancel] using (hv.mono (by linarith : p ≤ p+1)).sub h2

end

/-! ### Quadratic cancellation -/

section
variable [Zoom] {σ ι κ : Type} [Fintype σ]

/-- At price p, cancellation of all pairs of columns. -/
def Muted (p : ℝ) (a : σ → K) (z : σ → ι → K) : Prop :=
  ∀ j k, Price p (∑ s, a s * (z s j * z s k))

theorem Muted.mono {p q : ℝ} {a : σ → K} {z : σ → ι → K}
    (h : Muted p a z) (hp : q ≤ p) : Muted q a z :=
  fun j k => (h j k).mono hp

theorem Muted.weights [Fintype ι] {p q : ℝ} {a : σ → K} {z : σ → ι → K}
    (h : Muted p a z) {W : Matrix κ ι K} (hw : Price q W) :
    Muted (q+(q+p)) a (fun s => W *ᵥ z s) := by
  intro j k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine .sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine .sum fun l _ => ?_
  have hb := (hw.entry j i).mul ((hw.entry k l).mul (h i l))
  simp only [Finset.mul_sum] at hb
  convert hb using 1
  exact Finset.sum_congr rfl (fun s _ => by ring)

variable [Finite ι] [ArcTheory]
variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]

/-- Cancellation through second order for testing a finite family analytically.

Only the linearized term is allowed to survive. The hypothesis on sums
of products can be checked before adding higher-order errors to the points.
-/
theorem Muted.taylor {p q u t : ℝ} {a : σ → K} {z : σ → ι → K}
    (h : Muted t a z) (ha : Price u a) (hs : Price t (∑ s, a s))
    (hz : Price p z) (hp : 0 < p) (ht : t ≤ 3*p + u)
    {F : (ι → K) → E} (hf : Hol F (disc 0 0)) (hq : ∀ x ∈ disc 0 0, Price q (F x)) :
    Price (t+q) ((∑ s, a s • F (z s)) - difZ F 0 (∑ s, a s • z s)) := by
  let h0 : HolAt F 0 := ⟨_, hf⟩
  have he : Price (t+q)
      (∑ s, a s • (F (z s) - (F 0 + h0.difZLinear (z s) +
        (2:K)⁻¹ • iterZ 2 F 0 (fun _ => z s)))) := by
    refine .sum fun s _ => ?_
    have hp' : Price p (z s - 0) := by rw [sub_zero]; exact hz.apply s
    have h1 := (ha.apply s).smul (hf.price_taylor_disc hq (hp'.high hp) hp' 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    norm_num [iterZ_one, Nat.factorial] at h1
    rw [one_div] at h1
    exact h1.mono (by linarith)
  have hb : Price (t+q) (∑ s, a s • iterZ 2 F 0 (fun _ => z s)) := by
    let := Fintype.ofFinite (Cart.Index (ι → K))
    simp_rw [h0.iterZ_coord (v := fun _ : Fin 2 => z _), Finset.smul_sum]
    rw [Finset.sum_comm]
    refine .sum fun j _ => ?_
    simp only [smul_smul, ← Finset.sum_smul, Fin.prod_univ_two]
    refine Price.smul (show Price _ _ from h (j 0).1 (j 1).1) ?_
    simpa using hf.price_iterZ_disc hq mem_disc_self 2 (fun i => Cart.price_unit (j i))
  have hc : Price (t+q) (∑ s, a s • (2:K)⁻¹ • iterZ 2 F 0 (fun _ => z s)) := by
    simp only [smul_comm _ (2:K)⁻¹, ← Finset.smul_sum]
    simpa using (show Price 0 ((2:K)⁻¹) by zprice []).smul hb
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
  have hd : Price (t+q) (∑ s, a s • F 0) :=
    by rw [← Finset.sum_smul]; exact hs.smul (hq _ mem_disc_self)
  change Price _ (_ - h0.difZLinear _)
  rw [map_sum]
  simp only [map_smul]
  convert he.add (hd.add hc) using 1
  abel

end

/-! ### Measurements -/

namespace Tests

section
variable [Zoom]

abbrev Data (J : Tests) := Fin 3 → Fin 2 → KV J.n

abbrev Cell (J : Tests) := Option (Fin 3 × Fin 2 × Fin J.n)

/-- Raw measurements at time zero. -/
def scan (J : Tests) (p : Pilot) (g : Inn) : J.Data :=
  traceJets p.width ⟨J.n, J.test, fun _ => 0⟩ g 0

/-- The coordinate list for first-order interpolation: constant and
all scalar measurements. -/
def dots {J : Tests} (d : J.Data) : J.Cell → K
  | none => 1
  | some (j,i,k) => d j i k

private def square {J : Tests} (d : J.Data) (x : J.Cell × J.Cell) : K :=
  dots d x.1 * dots d x.2

theorem price_dots {J : Tests} {p : ℝ} (hp : p ≤ 0) {d : J.Data} (hd : Price p d) :
    Price p (dots d) := by
  rintro (_|⟨j,i,k⟩)
  · exact Price.one.mono hp
  exact ((hd.apply _).apply _).apply _

end

variable [Request] [Design] [Block]

abbrev Shelf (p : Pilot) := {s : Scroll // s.Valid p}

/-- Raw interpolation columns. -/
def column (J : Tests) {p : Pilot} (s : Shelf p) : J.Cell → K :=
  dots (J.scan p s.val.g)

theorem decoder (J : Tests) (p : Pilot)
    (hc : ∃ q, ∀ s : Shelf p, Price q (J.column s))
    (h : ∀ (ι : Type) [Fintype ι] (s : ι → Shelf p) (a : ι → K), Price (-1) a →
      Muted (8*life) a (fun i => J.column (s i)) →
      Price (life - 10^40 * lumen) (∑ i, a i • (s i).val.printInk)) :
    ∃ r : Reader, r.Ok ∧ ∀ s : Scroll, s.Valid p →
      Price (life - 10^40 * lumen) (r.decode (traceJets p.width r s.g 0) - s.printInk) := by
  obtain ⟨q,hq⟩ := hc
  obtain ⟨L,hL,hcost⟩ :=
    learnLinear (fun s : Shelf p => square (J.scan p s.val.g)) (fun s => s.val.printInk)
      (8*life) (life - 10^40 * lumen)
      ⟨q+q, fun s _ => ((hq s).apply _).mul ((hq s).apply _)⟩
      (fun _ _ s a ha he => h _ s a ha fun j k => by
        have hb := he.apply (j,k)
        rw [Finset.sum_apply] at hb
        exact hb)
  refine ⟨⟨J.n,J.test, fun d => L (square d)⟩, ⟨J.ok, ?_, ?_⟩, fun s hs => hL ⟨s,hs⟩⟩
  · have hd {S : Set J.Data} (i : J.Cell) : LiftsOn (fun d => dots d i) S := by
      rcases i with _ | ⟨j,k,m⟩
      · exact .const _
      exact (((LiftsOn.id (U := S)).apply j).apply k).apply m
    have hs {S : Set J.Data} : LiftsOn square S :=
      .pi fun i => (hd i.1).mul (hd i.2)
    refine ⟨hs.linear _, fun _ _ x hx _ => Arc.linear ?_ _⟩
    have ha (i : J.Cell) : Arc (fun t => dots (x t) i) := by
      rcases i with _ | ⟨j,k,m⟩
      · exact .const _
      exact ((hx.apply j).apply k).apply m
    exact fun i => (ha i.1).mul (ha i.2)
  · intro d hd
    have hp : Price (-lumen) d := by
      have := (mem_disc.mp hd).price
      rwa [sub_zero] at this
    have hm := price_dots (by zprice []) hp
    have hs : Price (-lumen + -lumen) (square d) :=
      fun i => (hm.apply i.1).mul (hm.apply i.2)
    have ht : Price (8*life+1) (mon (9*life) • square d) :=
      ((Price.mon _).smul hs).mono (by zprice [])
    have h' := hcost _ ht
    rw [map_smul] at h'
    change Price (-9 * life) (L (square d))
    zprice [h']

end Tests

/-! ### Charting a family for Taylor expansion -/

section
variable [Zoom]

/-- Changes of the metric, screen knob (the function component),
and sectional curvature parameter. The last entry captures a change
independent of location. We use price control on precisely the small
region `nook` with enough regularity for the collar operator and equations. -/
abbrev Page := Inn × (K → KS2 → K) × K

structure Paid (w q : ℝ) (d : Page) : Prop where
  lift : LiftsOn d.1 (nook w)
  hol : ∀ x ∈ nook w, Hol d.1 (disc w x)
  symm : ∀ x ∈ nook w, (d.1 x).IsSymm
  knob : ∀ T : K, High (-w) T → RegularZ w (d.2.1 T) Set.univ
  price : ∀ x ∈ nook w, Price q (d.1 x)
  price_knob : ∀ T : K, High (-w) T → ∀ n, Price q (d.2.1 T n)
  scalar : Price q d.2.2

namespace Paid

variable {w p q : ℝ} {d d' : Page}

theorem mono (h : Paid w q d) (le : p ≤ q) : Paid w p d where
  price _ hx := (h.price _ hx).mono le
  price_knob _ hx _ := (h.price_knob _ hx _).mono le
  scalar := h.scalar.mono le
  __ := h

theorem zero : Paid w p 0 :=
  ⟨.const _, fun _ _ => .const _, fun _ _ => Matrix.isSymm_zero,
    fun _ _ => .const _, fun _ _ => .zero, fun _ _ _ => .zero, .zero⟩

theorem add (h : Paid w p d) (h' : Paid w p d') : Paid w p (d + d') where
  lift := h.lift.add h'.lift
  hol _ hx := (h.hol _ hx).add (h'.hol _ hx)
  symm _ hx := (h.symm _ hx).add (h'.symm _ hx)
  knob _ hx :=
    let h1 := h.knob _ hx
    let h2 := h'.knob _ hx
    ⟨h1.lifts.add h2.lifts, fun _ hn => (h1.hol _ hn).add (h2.hol _ hn)⟩
  price _ hx := (h.price _ hx).add (h'.price _ hx)
  price_knob _ hx _ := (h.price_knob _ hx _).add (h'.price_knob _ hx _)
  scalar := h.scalar.add h'.scalar

theorem smul (h : Paid w p d) {c : K} (hc : Price q c) : Paid w (q+p) (c • d) where
  lift := .smul (.const c) h.lift
  hol _ hx := .smul (.const c) (h.hol _ hx)
  symm _ hx := (h.symm _ hx).smul c
  knob _ hx := ⟨.smul (.const c) (h.knob _ hx).lifts,
    fun _ hn => .smul (.const c) ((h.knob _ hx).hol _ hn)⟩
  price _ hx := hc.smul (h.price _ hx)
  price_knob _ hx _ := hc.smul (h.price_knob _ hx _)
  scalar := hc.smul h.scalar

theorem neg (h : Paid w p d) : Paid w p (-d) := by
  simpa using h.smul (show Price 0 (-1 : K) from Price.one.neg)

theorem sub (h : Paid w p d) (h' : Paid w p d') : Paid w p (d - d') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem sum {ι : Type} {s : Finset ι} {d : ι → Page}
    (h : ∀ i ∈ s, Paid w p (d i)) : Paid w p (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Paid

variable {σ : Type} [Fintype σ]

/-- A family admits a chart if it can be correlated, up to higher
order, using coefficients with quadratic cancellation. All chart
columns have been normalized; the higher-order errors are represented
by disjoint columns. -/
def Charted (w p t : ℝ) (a : σ → K) (d : σ → Page) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → Page) (z : σ → ι → K),
    (∀ j, Paid w 0 (u j)) ∧ Price p z ∧ Muted t a z ∧
    ∀ i, (∑ j, z i j • u j) = d i

variable {w p t : ℝ} {a : σ → K} {d : σ → Page}

theorem Charted.of_approx {ι : Type} [Fintype ι] {u : ι → Page} {v : σ → ι → K}
    {r s : ℝ}
    (hu : ∀ j, Paid w r (u j)) (hv : Price (p-r) v) (hm : Muted (t-r-r) a v)
    (hs : ∀ i, Paid w s (d i - ∑ j, v i j • u j))
    (ha : Price (-1) a) (hp : p ≤ s) (ht : t ≤ p + s - 1) :
    Charted w p t a d := by
  classical
  let f := fun j => (mon r)⁻¹ • u j
  let e := fun i => (mon s)⁻¹ • (d i - ∑ j, v i j • u j)
  let b := fun i j => mon r * v i j
  let c := fun (i k : σ) => if i = k then mon s else 0
  have hb (i j) : Price p (b i j) := by unfold b; zprice [(hv.apply i).apply j]
  have hc (i k) : Price s (c i k) := by
    unfold c
    split
    · exact .mon s
    exact .zero
  refine ⟨ι ⊕ σ, inferInstance, Sum.elim f e, fun i => Sum.elim (b i) (c i), ?_, ?_, ?_, ?_⟩
  · rintro (j|i)
    · rw [Sum.elim_inl]
      simpa using (hu j).smul (ExactPrice.mon r).inv.price
    rw [Sum.elim_inr]
    simpa using (hs i).smul (ExactPrice.mon s).inv.price
  · rintro i (j|k)
    · exact hb i j
    exact (hc i k).mono hp
  · rintro (j|k) (l|m) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have hm' := (Price.mon r).mul ((Price.mon r).mul (hm j l))
      rw [Finset.mul_sum, Finset.mul_sum] at hm'
      convert hm' using 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by unfold b; ring
    · exact Price.sum fun i _ => ((ha.apply i).mul ((hb i j).mul (hc i m))).mono (by linarith)
    · exact Price.sum fun i _ => ((ha.apply i).mul ((hc i k).mul (hb i l))).mono (by linarith)
    · exact Price.sum fun i _ => ((ha.apply i).mul ((hc i k).mul (hc i m))).mono (by linarith)
  · intro i
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have bf (j) : b i j • f j = v i j • u j := by
      rw [show b i j = v i j * mon r from mul_comm ..]
      unfold f
      rw [mul_smul, smul_smul (mon r), mul_inv_cancel₀ (mon_pos _).ne', one_smul]
    simp only [bf, c, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    unfold e
    rw [smul_smul, mul_inv_cancel₀ (mon_pos _).ne', one_smul, add_sub_cancel]

theorem Charted.of_price (hd : ∀ i, Paid w p (d i))
    (ha : Price (-1) a) (ht : t ≤ p + p - 1) :
    Charted w p t a d := by
  refine .of_approx (ι := Empty) (r := 0) (u := nofun) (v := 0)
    nofun .zero nofun ?_ ha le_rfl ht
  simpa using hd

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]

/-- Operator has through-price estimates on finite unit column families. -/
def Windowed (w q : ℝ) (F : Page → E) : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Page), (∀ i, Paid w 0 (u i)) →
    let G := fun x : ι → K => F (∑ i, x i • u i)
    Hol G (disc 0 0) ∧ ∀ x ∈ disc 0 0, Price q (G x)

theorem Charted.test [ArcTheory] [Cart E]
    (h : Charted w p t a d) (ha : Price (-1) a) (hs : Price t (∑ s, a s))
    (hp : 0 < p) (ht : t ≤ 3*p - 1) {q : ℝ} {F : Page → E} (hf : Windowed w q F) :
    Price (t+q) ((∑ i, a i • F (d i)) - difZ F 0 (∑ i, a i • d i)) := by
  obtain ⟨ι, _, u, z, hu, hz, hm, he⟩ := h
  let L : (ι → K) →ₗ[K] Page :=
    { toFun := fun x => ∑ j, x j • u j
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl }
  have he' (i) : L (z i) = d i := he i
  obtain ⟨h1,h2⟩ := hf _ _ hu
  have hm' := hm.taylor (F := fun x => F (L x)) ha hs hz hp (by linarith) h1 h2
  simp only [he'] at hm'
  convert hm' using 2
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  simp only [map_add, map_sum, map_zero, map_smul, he']

end

/-!
### Two stages

The geometric part of the argument will use a linearized problem at
two stages: leading (order 2) and full (order 4). Here we explain the
interface and conclude reconstruction from it.

* At either stage, consider a linear relation (coefficients `a`) among
  raw measurements of a finite family of samples. We assume quadratic
  cancellation for the fields themselves (`Charted`), **in suitable
  gauges**. For order 2 this condition is automatic; for order 4 we
  first need to apply the order 2 result.
* Indeed, at either stage, we will show the same linear relation then
  holds for the reading target (up to error). In addition, the leading
  stage will say we can straighten the relation by a stationary gauge:
  in effect get a new gauged sample realizing the desired linear
  interpolation through order 2.
* This lets us arrange quadratic cancellation at the full stage.
  We test an arbitrary linear relation among **quadratic** measurements.
  Gauge-fix each sample so that it agrees with its order 2 interpolation.
  This gives `Charted`. So we can conclude the same relation holds for
  the reading target.
-/

variable [Request] [Design] [Block]
open Tests SS

/-- Price accuracy for stage calculations. -/
def quota (k : ℤ) : ℝ :=
  (k+1)*life - (if k=2 then 10^12 else 10^25) * lumen

/-- Stationary gauge used to straighten a leading relation. -/
def Bend (p : Pilot) : Vec → Prop :=
  Rod p.width 3 (2*life - 100*lumen)

/-- Sample in this gauge (relative to pilot). -/
def writeOn {p : Pilot} (s : Shelf p) (X : Vec) : Page :=
  (gpull (fun x => x - X x) s.val.g - p.g, fun T => (s.val.a T).1, ftn^2)

variable {σ : Type} [Fintype σ] {p : Pilot} {J : Tests}

def settled (s : σ → Shelf p) (X : σ → Vec) : σ → Page :=
  fun i => writeOn (s i) (X i)

structure Stage (J : Tests) (k : ℤ) (s : σ → Shelf p) (X : σ → Vec) (a : σ → K) :
    Prop where
  order : k=2 ∨ k=4
  base : k=2 → X = 0
  bend : ∀ i, Bend p (X i)
  pay : Price (-1) a
  relation : Price (quota k) (∑ i, a i • J.column (s i))
  chart : Charted p.width (2*life - 10^3*lumen) (quota k) a (settled s X)

structure Recovery (J : Tests) (p : Pilot) : Prop where
  leading {ι : Type} [Fintype ι] {s : ι → Shelf p} {a : ι → K} :
    Stage J 2 s 0 a →
    Price (life - 10^40*lumen) (∑ i, a i • (s i).val.printInk.1) ∧
    ∃ X, Bend p X ∧
      ∀ t : Shelf p, Paid p.width (quota 2 - lumen)
        ((∑ i, a i • writeOn (s i) 0) + writeOn t X - writeOn t 0)
  final {ι : Type} [Fintype ι] {s : ι → Shelf p} {X : ι → Vec} {a : ι → K} :
    Stage J 4 s X a →
    Price (life - 10^40*lumen) (∑ i, a i • (s i).val.printInk.2)

theorem quota_two : quota 2 = 3*life - 10^12*lumen := by norm_num [quota]
theorem quota_four : quota 4 = 5*life - 10^25*lumen := by norm_num [quota]

theorem Recovery.decoder (h : Recovery J p) (hz : Bend p 0)
    (hc : ∃ q, ∀ s : Shelf p, Price q (J.column s))
    (hp : ∀ s : Shelf p, Paid p.width (2*life-500*lumen) (writeOn s 0)) :
    ∃ r : Reader, r.Ok ∧ ∀ s : Scroll, s.Valid p →
      Price (life - 10^40 * lumen) (r.decode (traceJets p.width r s.g 0) - s.printInk) := by
  refine J.decoder p hc ?_
  have low {ι : Type} [Fintype ι] (s : ι → Shelf p) (a : ι → K)
      (ha : Price (-1) a) (hr : Price (quota 2) (∑ i, a i • J.column (s i))) :
      Stage J 2 s 0 a :=
    ⟨Or.inl rfl, fun _ => rfl, fun _ => hz, ha, hr, .of_price
      (fun i => (hp _).mono (by zprice []))
      ha (by rw [quota_two]; zprice [])⟩
  intro ι _ s a ha hm
  have hr : Price (8*life) (∑ i, a i • J.column (s i)) := by
    intro j
    rw [Finset.sum_apply]
    simpa only [show ∀ t : Shelf p, J.column t none = 1 from fun _ => rfl,
      one_mul, Pi.smul_apply, smul_eq_mul] using hm none j
  rw [price_prod_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨(h.leading (low s a ha (hr.mono (by rw [quota_two]; zprice [])))).1, ?_⟩
  -- Interpolate leading deformations. Apply leading recovery to
  -- the interpolation relations, to align gauges.
  obtain ⟨κ, _, t, W, hW, hnode⟩ := pickNodes J.column (3*life) hc
  let v := fun i => W *ᵥ J.column (s i)
  have hv (i) := hnode _ (.inl ⟨s i, rfl⟩)
  let u := fun j => writeOn (t j) 0
  have hb (i) : ∃ X, Bend p X ∧
      Paid p.width (quota 2 - lumen) (writeOn (s i) X - ∑ j, v i j • u j) := by
    have hstage := low (prepend (s i) t) (defect (v i)) (pay_defect (hv i).1) (by
      rw [sum_defect]
      exact (hv i).2.mono (by rw [quota_two]; zprice []))
    obtain ⟨X,hX,he⟩ := (h.leading hstage).2
    specialize he (s i)
    rw [sum_defect _ _ _ (fun t => writeOn t 0)] at he
    refine ⟨X,hX,?_⟩
    convert he using 1
    dsimp only [u]
    abel
  choose X hX hd using hb
  refine h.final (X := X) ⟨Or.inr rfl, by simp, hX, ha,
    hr.mono (by rw [quota_four]; zprice []), ?_⟩
  exact Charted.of_approx (u := u) (v := v)
    (fun _ => hp _)
    (fun i => (hv i).1.mono (by zprice []))
    ((hm.weights hW).mono (by rw [quota_four]; zprice []))
    hd ha (by rw [quota_two]; zprice [])
    (by rw [quota_four, quota_two]; zprice [])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy
