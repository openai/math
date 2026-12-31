module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single.Profile

/-!
# Single-scale calculus: algebra

Continuing `Profile`, we now work with operators themselves, developing
estimates for both the kernel and its principal term. We give proofs
for `SnapAPI.Basic` and `SnapAPI.Gain`, and for adjoints, physical
conjugation, matrix multiplication and reflections. See `CapSys.API` for the context
and statements.

A small device for working simultaneously with basic and translated
estimates: testing at two points in a chart, linked by a translation h.
Use a norm on pairs that asks for bounds at both points and optionally
(at level k ≥ 2) a difference bound with relative factor δ. We use
δ = (r/p) (1 + p |h|), where p is the frequency and r the base rate.
Thus, for example, the principal term (as a function of the base) is
bounded at the full size, and an error bounded at size r/p with the
same δ is suitable for first-commutator computations.

Roadmap:

* The basic algebra of `Link`, and a restatement of `Snap` using it
  (`snap_link`, `linked`). Changes of scales, sizing and budgets
  are then easy.
* Linear operations up through `basicAPI`.
* Gains, in particular when the principal vanishes (`snap_gain`),
  up through `gainAPI`.
* `principal_sub` bounds differences in the base parameter (we are
  in a chart), for the principal term. The translation bound here
  is a mixed second-difference estimate.
* This gives `snap_dag` (adjoint). Also, `snap_bar` (conjugation),
  `snap_matrix` (multiplication, in physical space, by a matrix) and
  `Flip.snap` (reflection).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Filter MeasureTheory

open scoped Ultra.Grow
variable {b b' : Budget} {A B p q r r' δ δ' : Hy ℝ} {n m k n' k' : ℕ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-! ## Linked estimates -/

/-- Bounds at both endpoints with an optional extra estimate on
the difference. -/
structure Link (b : Budget) (k : ℕ) (δ A : Hy ℝ) (x : Hy (Bool → E)) : Prop where
  val (i : Bool) : ‖x i‖ ≲[b] A
  gap (hk : 2 ≤ k) : ‖x true - x false‖ ≲[b] A * δ

namespace Link
variable {x y : Hy (Bool → E)}

lemma adjust (h : Link b k δ A x) (hA : A ≲[b] B) (hδ : δ ≲[b] δ')
    (hk : k' ≤ k) : Link b k' δ' B x :=
  ⟨fun i => (h.val i).trans hA, fun k => (h.gap (k.trans hk)).trans (hA.mul hδ)⟩

lemma mono (h : Link b k δ A x) (hA : A ≲[b] B) : Link b k δ B x :=
  h.adjust hA .rfl le_rfl

lemma budget (h : Link b k δ A x) (hb : b ≤ b') : Link b' k δ A x :=
  ⟨fun i => (h.val i).mono hb, fun k => (h.gap k).mono hb⟩

lemma congr (h : Link b k δ A x) (he : ∀ i, Ev (x i = y i)) : Link b k δ A y := by
  refine ⟨fun i => b_congr ((he i).mono Eq.symm) (h.val i), fun hk => b_congr ?_ (h.gap hk)⟩
  filter_upwards [he true, he false] with _ h g
  rw [h, g]

lemma const {z : Hy E} (h : ‖z‖ ≲[b] A) : Link b k δ A (fun _ => z) :=
  ⟨fun _ => h, fun _ => b_zero' (.of_forall (sub_self _))⟩

lemma zero : Link b k δ A (fun _ => (0:E)) := const b_zero

lemma zero' (he : ∀ i, Ev (x i = 0)) : Link b k δ A x :=
  zero.congr fun i => (he i).mono Eq.symm

lemma add (h : Link b k δ A x) (g : Link b k δ A y) :
    Link b k δ A (fun i => x i + y i) :=
  ⟨fun i => b_add (h.val i) (g.val i), fun hk =>
    b_congr (.of_forall (add_sub_add_comm ..)) (b_add (h.gap hk) (g.gap hk))⟩

lemma neg (h : Link b k δ A x) : Link b k δ A (fun i => -x i) := by
  refine ⟨fun i => b_neg (h.val i), fun hk => b_congr ?_ (b_neg (h.gap hk))⟩
  exact .of_forall (by intro; abel)

lemma sub (h : Link b k δ A x) (g : Link b k δ A y) :
    Link b k δ A (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma sum {α : Type} {s : Finset α} {f : Hy (α → Bool → E)}
    (h : ∀ j ∈ s, Link b k δ A (f j)) :
    Link b k δ A (fun i => ∑ j ∈ s, f j i) :=
  ⟨fun i => b_sum (fun j hj => (h j hj).val i), fun hk => by
    simp only [← Finset.sum_sub_distrib]
    exact b_sum (fun j hj => (h j hj).gap hk)⟩

/-- The gap estimate is automatic if we have room in the size bound. -/
lemma tight (h : ∀ i, ‖x i‖ ≲[b] A) (hA : A ≲[b] B)
    (hδ : 2 ≤ k → A ≲[b] B * δ) : Link b k δ B x :=
  ⟨fun i => (h i).trans hA, fun hk => (b_sub (h _) (h _)).trans (hδ hk)⟩

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma map (T : E →L[ℝ] F) (h : Link b k δ A x) : Link b k δ A (fun i => T (x i)) :=
  ⟨fun i => b_map T (h.val i), fun hk =>
    b_congr (.of_forall (map_sub ..).symm) (b_map T (h.gap hk))⟩

lemma bi (T : E →L[ℝ] F →L[ℝ] G) {v : Hy (Bool → F)}
    (h : Link b k δ A x) (g : Link b k δ B v) :
    Link b k δ (A * B) (fun i => T (x i) (v i)) := by
  refine ⟨fun i => b_apply (b_map T (h.val i)) (g.val i), fun hk => ?_⟩
  apply b_congr (.of_forall (bi_sub ..).symm)
  exact b_add
    ((b_apply (b_map T (h.gap hk)) (g.val _)).trans (by ugrow []))
    ((b_apply (b_map T (h.val _)) (g.gap hk)).trans (by ugrow []))

lemma smul {c : Hy ℝ} (hc : c ≲[b] A) (h : Link b k δ B x) :
    Link b k δ (A * B) (fun i => c • x i) :=
  bi (.lsmul ℝ ℝ) (const hc.abs) h

end

lemma csmul [NormedSpace ℂ E] {c : Hy ℂ} (hc : ‖c‖ ≲[b] A) (h : Link b k δ B x) :
    Link b k δ (A * B) (fun i => c • x i) :=
  bi (.lsmul ℝ ℂ) (const hc) h

lemma mul {x : Hy (Bool → Matrix J I ℂ)} {y : Hy (Bool → Matrix I L ℂ)}
    (h : Link b k δ A x) (g : Link b k δ B y) :
    Link b k δ (A * B) (fun i => x i * y i) := by
  simpa only [mm_real] using h.bi (mm ℝ) g

end Link

lemma b_matrix {x : Hy (Matrix J I E)} :
    ‖x‖ ≲[b] A ↔ ∀ j i, ‖x j i‖ ≲[b] A := by
  constructor
  · exact fun h j i => (b_le (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm x ..))).trans h
  · exact fun h => b_pi (x := fun j i => x j i) (fun j => b_pi (h j))

lemma link_matrix {x : Hy (Bool → Matrix J I E)} :
    Link b k δ A x ↔ ∀ j i, Link b k δ A (fun s => x s j i) :=
  ⟨fun h j i => ⟨fun s => b_matrix.mp (h.val s) j i, fun hk => b_matrix.mp (h.gap hk) j i⟩,
   fun h => ⟨fun s => b_matrix.mpr fun j i => (h j i).val s,
     fun hk => b_matrix.mpr fun j i => (h j i).gap hk⟩⟩

/-! ## Decay arithmetic -/

/-- A tail, for nonnegative t. -/
def dust (n : ℕ) (t : ℝ) := ((1+t)^n)⁻¹

lemma dust_add (n j : ℕ) (t : ℝ) :
    dust (n+j) t = dust n t * dust j t := by
  simp only [dust, pow_add, mul_inv]

lemma dust_mono {x y : Hy ℝ} (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (h : (1+y) ≲[b] (1+x)) (hn : n' ≤ n) :
    dust n x ≲[b] dust n' y := by
  simpa only [dust, one_div] using
    bound_with_tail (A := 1) .rfl hx hy hn h

lemma dust_lower {x : Hy ℝ} (b : Budget) (hx : Ev (0 ≤ x)) (hn : n' ≤ n) :
    dust n x ≲[b] dust n' x := dust_mono hx hx .rfl hn

lemma dust_spend {x : Hy ℝ} {j : ℕ} (hx : Ev (0 ≤ x)) (hn : n'+j ≤ n)
    (h : A ≲[b] B * (1+x)^j) :
    A * dust n x ≲[b] B * dust n' x := by
  apply (h.mul (dust_lower b hx hn)).trans
  simp only [dust, pow_add]
  ugrow []

lemma dust_one {x : Hy ℝ} (hx : Ev (0 ≤ x)) (hn : n'+1 ≤ n)
    (h : A ≲[b] B * (1+x)) :
    A * dust n x ≲[b] B * dust n' x :=
  dust_spend hx hn (by simpa only [pow_one])

lemma fleet_val [NormedSpace ℝ E] {a : Hy (V m → E)}
    (h : Fleet b A n a) (z : Hy (V m)) : ‖a z‖ ≲[b] A * dust n ‖z‖ := by
  simpa only [dust, div_eq_mul_inv] using h.val z

lemma enn (x : Hy E) : Ev (0 ≤ ‖x‖) := .of_forall (norm_nonneg _)

lemma pos (hp : Ev (1 ≤ p)) : Ev (0 < p) := hp.mono fun h => zero_lt_one.trans_le h

lemma pnn (hp : Ev (1 ≤ p)) (x : Hy E) : Ev (0 ≤ p * ‖x‖) :=
  (pos hp).mono fun h => mul_nonneg h.le (norm_nonneg _)

lemma scale_norm [NormedSpace ℝ E] (hp : Ev (1 ≤ p)) (x : Hy E) :
    Ev (‖p • x‖ = p * ‖x‖) :=
  (pos hp).mono (fun h => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h])

attribute [irreducible] dust

lemma dust_scale [NormedSpace ℝ E] (b : Budget) (n : ℕ) (hp : Ev (1 ≤ p)) (x : Hy E) :
    dust n ‖p • x‖ ≐[b] dust n (p * ‖x‖) := by
  have h : Ev (dust n ‖p • x‖ = dust n (p * ‖x‖)) :=
    (scale_norm hp x).mono (congrArg (dust n))
  ugrow [h]

/-- Shift rate in a linked estimate. -/
abbrev tilt (p r : ℝ) (h : E) := (r/p) * (1+p*‖h‖)

lemma tilt_cost (b : Budget) (hp : Ev (1 ≤ p)) (r : Hy ℝ) (h : Hy E) :
    r * ‖h‖ ≲[b] tilt p r h := by unfold tilt; ugrow [hp]

lemma tilt_small (b : Budget) (hp : Ev (1 ≤ p)) (r : Hy ℝ) (h : Hy E) :
    r/p ≲[b] tilt p r h := by unfold tilt; ugrow [hp]

lemma err_small (hs : SnapRange b p r) : r/p ≲[b] 1 := by ugrow [hs.hrp]

/-! ## Pairs of points in chart tests -/

structure Rail (c : ℝ) (h : Hy E) (x : Hy (Bool → E)) : Prop where
  norm (i : Bool) : Ev (‖x i‖ ≤ c)
  shift : Ev (x true - x false = h)

/-- Two pairs with the same displacement (before frequency
scaling), each pair linked by the same translation. -/
structure Pair (c : ℝ) (h t : Hy E) (x y : Hy (Bool → E)) : Prop where
  left : Rail c h x
  right : Rail c h y
  disp (i : Bool) : Ev (x i - y i = t)

variable {c c' : ℝ}

section
variable {x y : Hy (Bool → E)} {h t : Hy E}

lemma Rail.widen (hx : Rail c h x) (hc : c ≤ c') : Rail c' h x :=
  ⟨fun i => (hx.norm i).mono fun h => h.trans hc, hx.shift⟩

lemma Pair.widen (hx : Pair c h t x y) (hc : c ≤ c') : Pair c' h t x y :=
  ⟨hx.left.widen hc, hx.right.widen hc, hx.disp⟩

lemma Pair.flip (hx : Pair c h t x y) : Pair c h (-t) y x :=
  ⟨hx.right, hx.left, fun i => (hx.disp i).mono fun e => by rw [← e, neg_sub]⟩

end

lemma big_of_c {x : Hy (V m)} (hc : c < 1/8) (hx : Ev (‖x‖ ≤ c)) : Wide x :=
  widen (hx.mono fun h => h.trans hc.le)

lemma Rail.big {x : Hy (Bool → V m)} {h : Hy (V m)}
    (hx : Rail c h x) (hc : c < 1/8) (i : Bool) : Wide (x i) :=
  big_of_c hc (hx.norm i)

variable {d : Page} {a a' : Hy (d.Sym I J)} {X X' : Hy (d.Op I J)}
variable {x y : Hy (Bool → d.Vec)} {h t : Hy d.Vec}

/-- Scaled chart kernel. -/
def block [Period] (s : d.Chart) (p : ℝ) (X : d.Op I J) (x y : d.Vec) :=
  (p ^ d.dim)⁻¹ • chartKernel d s X x y

lemma error_eq [Period] (s : d.Chart) (p : ℝ) (X : d.Op I J) (a : d.Sym I J) (x y : d.Vec) :
    chartError d s p X a x y = block s p X x y - principal s a x (p • (x-y)) := by
  unfold chartError principal block; rfl

attribute [irreducible] block

section
variable [HPeriod]

lemma snap_link (hs : Snap d b A p r n k X a) (s : Hy d.Chart) (hc : c < 1/8)
    (he : Pair c h t x y) :
    Link b k (tilt p r h) (A * (r/p) * dust n (p*‖t‖))
      (fun i => block s p X (x i) (y i) - principal s a (x i) (p • t)) := by
  suffices Link b k (tilt p r h) (A * (r/p) * dust n (p*‖t‖))
      (fun i => chartError d s p X a (x i) (y i)) from
    this.congr fun i => (he.disp i).mono fun e => by rw [error_eq, e]
  have cost (i) : dust n (p*‖x i - y i‖) ≲[b] dust n (p*‖t‖) :=
    .of_abs_le ((he.disp i).mono fun e => by rw [e])
  constructor
  · intro i
    apply (hs.lead s c hc _ _ (he.left.norm i) (he.right.norm i)).trans
    simpa only [dust, div_eq_mul_inv] using
      (Budget.Bound.refl (A * (r/p))).mul (cost i)
  · intro hk
    have ex : Ev (x true = x false + h) := he.left.shift.mono sub_eq_iff_eq_add'.mp
    have ey : Ev (y true = y false + h) := he.right.shift.mono sub_eq_iff_eq_add'.mp
    have j := hs.jet hk s c hc _ _ h (he.left.norm false) (he.right.norm false)
      (by filter_upwards [ex, he.left.norm true] with _ e g; rwa [← e])
      (by filter_upwards [ey, he.right.norm true] with _ e g; rwa [← e])
    refine (b_congr ?_ j).trans ?_
    · filter_upwards [ex, ey] with _ e f; rw [e, f]
    · have g := cost false
      unfold tilt dust
      unfold dust at g
      ugrow [g]

lemma linked (hx : Swift d b A p n X) (ha : Profile d b A r n k a)
    (hl : ∀ (s : Hy d.Chart) {c : ℝ}, c < 1/8 → ∀ {h t : Hy d.Vec} {x y},
      Pair c h t x y →
        Link b k (tilt p r h) (A * (r/p) * dust n (p*‖t‖))
          (fun i => block s p X (x i) (y i) - principal s a (x i) (p • t))) :
    Snap d b A p r n k X a where
  swift := hx
  profile := ha
  lead s c hc x y hx hy := by
    have hp : Pair c 0 (x-y) (fun _ => x) (fun _ => y) :=
      ⟨⟨fun _ => hx, .of_forall (sub_self _)⟩, ⟨fun _ => hy, .of_forall (sub_self _)⟩,
        fun _ => .of_forall rfl⟩
    simpa only [error_eq, div_eq_mul_inv, dust] using (hl s hc hp).val true
  jet hk s c hc x y h hx hy hxh hyh := by
    have hp : Pair c h (x-y) (fun i => cond i (x+h) x) (fun i => cond i (y+h) y) :=
      ⟨⟨by rintro (_|_); exact hx; exact hxh, .of_forall (add_sub_cancel_left ..)⟩,
       ⟨by rintro (_|_); exact hy; exact hyh, .of_forall (add_sub_cancel_left ..)⟩,
       by rintro (_|_); exact .of_forall rfl; exact .of_forall (add_sub_add_right_eq_sub ..)⟩
    simp only [error_eq, add_sub_add_right_eq_sub]
    apply ((hl s hc hp).gap hk).trans
    unfold tilt dust
    ugrow []

/-! ## Changes of scales and budget -/

variable [KernelAPI]

lemma snap_mono (hs : Snap d b A p r n k X a) (hA : A ≲[b] B) :
    Snap d b B p r n k X a := by
  apply linked (hs.swift.mono hA) (hs.profile.mono hA)
  intro s c hc h t x y e
  exact (snap_link hs s hc e).mono ((hA.mul .rfl).mul .rfl)

lemma snap_adjust (hs : Snap d b A p r n k X a) (hp : Ev (1 ≤ p))
    (hA : A ≲[b] B) (hr : r ≲[b] r') (hn : n' ≤ n) (hk : k' ≤ k) :
    Snap d b B p r' n' k' X a := by
  apply linked (hs.swift.adjust (pos hp) hA hn) (hs.profile.adjust hA hr hn hk)
  intro s c hc h t x y e
  refine (snap_link hs s hc e).adjust ?_ ?_ hk
  · ugrow [hA, hr, dust_lower b (pnn hp t) hn]
  · unfold tilt; ugrow [hr]

lemma snap_lower (hs : Snap d b A p r n k X a) (hp : Ev (1 ≤ p)) (hn : n' ≤ n) :
    Snap d b A p r n' k X a :=
  snap_adjust hs hp .rfl .rfl hn le_rfl

lemma snap_budget (hs : Snap d b A p r n k X a) (hb : b ≤ b') :
    Snap d b' A p r n k X a := by
  apply linked (hs.swift.mono_budget hb) (hs.profile.mono_budget hb)
  intro s c hc h t x y e
  exact (snap_link hs s hc e).budget hb

lemma snap_congr (hs : Snap d b A p r n k X a) (hX : Ev (X = X')) (ha : Ev (a = a')) :
    Snap d b A p r n k X' a' := by
  apply linked (hs.swift.congr hX) (hs.profile.congr ha)
  intro s c hc h t x y e
  refine (snap_link hs s hc e).congr fun i => ?_
  filter_upwards [hX, ha] with _ e f; rw [e, f]

end

lemma block_scale [Period] (s : d.Chart) {p q : ℝ} (hp : 0 < p) (X : d.Op I J) (x y) :
    (p/q)^d.dim • block s p X x y = block s q X x y := by
  unfold block
  rw [smul_smul, div_pow, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (pow_pos hp _).ne', one_mul]

lemma principal_scale [NormedSpace ℂ E] (s : d.Chart) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (a : d.M → d.Vec → E) (x t : d.Vec) :
    (p/q)^d.dim • principal s a x (p • t) =
      principal s (fun x ξ => a x ((q/p) • ξ)) x (q • t) := by
  have w := ift_comp_smul (d.chartSym s a x) (div_pos hq hp) (q • t)
  rw [← inv_pow, inv_div, smul_smul, div_mul_cancel₀ _ hq.ne', Fintype.card_fin] at w
  simpa only [principal, kift, Page.chartSym, Matrix.mulVec_smul] using! w.symm

lemma snap_scale [KernelAPI] [HPeriod] (hs : Snap d b A p r n k X a)
    (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q)) (hpq : p ≐[b] q) :
    Snap d b A q r n k X (fun x ξ => a x ((q/p) • ξ)) := by
  apply linked (hs.swift.rescale (pos hp) (pos hq) hpq)
    (hs.profile.rescale (by ugrow [hp, hq, hpq]))
  intro s c hc h t x y e
  have ratio : p/q ≲[b] 1 := by ugrow [hpq]
  have pow : (p/q)^d.dim ≲[b] 1 := by simpa only [one_pow] using ratio.pow d.dim
  refine (((snap_link hs s hc e).smul pow).adjust ?_ ?_ le_rfl).congr ?_
  · have tail : dust n (p*‖t‖) ≲[b] dust n (q*‖t‖) :=
      dust_mono (pnn hp t) (pnn hq t) (by ugrow [hp, hq, hpq]) le_rfl
    ugrow [tail, hp, hq, hpq]
  · unfold tilt; ugrow [hp, hq, hpq]
  · intro i
    filter_upwards [pos hp, pos hq] with _ hp hq
    rw [smul_sub, block_scale _ hp, principal_scale _ hp hq]

/-! ## Linear operations -/

section
variable [Period]

lemma block_zero (s : d.Chart) (p : ℝ) (x y) :
    block s p (0 : d.Op I J) x y = 0 := by
  simp only [block, chartKernel, kernel_zero, Pi.zero_apply, smul_zero]

lemma block_add (s : d.Chart) (p : ℝ) (X Y : d.Op I J) (x y) :
    block s p (X+Y) x y = block s p X x y + block s p Y x y := by
  simp only [block, chartKernel, kernel_add, Pi.add_apply, smul_add]

lemma block_sub (s : d.Chart) (p : ℝ) (X Y : d.Op I J) (x y) :
    block s p (X-Y) x y = block s p X x y - block s p Y x y := by
  simp only [block, chartKernel, kernel_sub, Pi.sub_apply, smul_sub]

lemma block_smul (s : d.Chart) (p : ℝ) (c : ℂ) (X : d.Op I J) (x y) :
    block s p (c • X) x y = c • block s p X x y := by
  simp only [block, chartKernel, kernel_smul, Pi.smul_apply]
  rw [smul_comm c, smul_comm c]

lemma block_cell (s : d.Chart) (p : ℝ) (X : d.Op I J) (j : J) (i : I) (x y j' i') :
    block s p (X.cell j i) x y j' i' = block s p X x y j i := by
  simp only [block, chartKernel, Matrix.smul_apply, kernel_cell]

end

section
variable [NormedSpace ℂ E] (s : d.Chart) (a : d.M → d.Vec → E)

lemma principal_zero (x z) : principal s (0 : d.M → d.Vec → E) x z = 0 := by
  simp only [principal, kernelIFT, Page.chartSym, Pi.zero_apply, smul_zero, integral_zero]

lemma principal_smul (g : d.M → ℂ) (x z) :
    principal s (fun v ξ => g v • a v ξ) x z = g (d.pt s x) • principal s a x z := by
  simp only [principal, kift]
  exact ift_smul _ _ _

lemma principal_csmul (c : ℂ) (x z) :
    principal s (c • a) x z = c • principal s a x z :=
  principal_smul s a (fun _ => c) x z

lemma principal_add {a g : d.M → d.Vec → E} {x : d.Vec}
    (h : Integrable (d.chartSym s a x)) (h' : Integrable (d.chartSym s g x)) (z) :
    principal s (a+g) x z = principal s a x z + principal s g x z := by
  simp only [principal, kift]
  exact ift_add h h' z

lemma principal_clm [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (g : d.M → E →L[ℂ] F) {x : d.Vec} (h : Integrable (d.chartSym s a x)) (z) :
    principal s (fun v ξ => g v (a v ξ)) x z = g (d.pt s x) (principal s a x z) := by
  simp only [principal, kift]
  exact ift_clm _ h z

end

lemma chart_integ [LocalGeoAPI] [HPeriod] [NormedSpace ℝ E] {v : Hy (d.M → d.Vec → E)}
    (h : Profile d b A r n k v) (hn : 5 ≤ n) (s : Hy d.Chart) {x : Hy d.Vec} (hx : Wide x) :
    Ev (Integrable (d.chartSym s v x)) :=
  fleet_integ (chart_fleet h s hx) (by have := dim_le d; omega)

section
variable [KernelAPI] [HPeriod]

lemma snap_zero : Snap (I := I) (J := J) d b A p r n k 0 0 := by
  apply linked .zero .zero
  intro s c hc h t x y _
  simp only [block_zero, principal_zero, sub_self]
  exact .zero

lemma snap_smul (hs : Snap d b A p r n k X a) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) :
    Snap d b (B*A) p r n k (c • X) (c • a) := by
  apply linked (hs.swift.smul hc) (hs.profile.const_smul_complex hc)
  intro s c' hc' h t x y e
  simp only [block_smul, principal_csmul, ← smul_sub]
  exact ((snap_link hs s hc' e).csmul hc).mono (by ugrow [])

lemma snap_neg (hs : Snap d b A p r n k X a) :
    Snap d b A p r n k (-X) (-a) := by
  simpa only [neg_smul, one_smul, one_mul] using snap_smul hs (c := -1) (.const _)

variable [LocalGeoAPI]

lemma snap_add (hs : Snap d b A p r n k X a) (hg : Snap d b A p r n k X' a') (hn : 5 ≤ n) :
    Snap d b A p r n k (X+X') (a+a') := by
  apply linked (hs.swift.add hg.swift) (hs.profile.add hg.profile)
  intro s c hc h t x y e
  refine ((snap_link hs s hc e).add (snap_link hg s hc e)).congr fun i => ?_
  have hx := e.left.big hc i
  filter_upwards [chart_integ hs.profile hn s hx, chart_integ hg.profile hn s hx] with _ f g
  rw [block_add, principal_add _ f g, sub_add_sub_comm]

lemma snap_sub (hs : Snap d b A p r n k X a) (hg : Snap d b A p r n k X' a') (hn : 5 ≤ n) :
    Snap d b A p r n k (X-X') (a-a') := by
  simpa only [sub_eq_add_neg] using snap_add hs (snap_neg hg) hn

lemma snap_sum {α : Type} {s : Finset α} {f : Hy (α → d.Op I J)} {g : Hy (α → d.Sym I J)}
    (hs : ∀ i ∈ s, Snap d b A p r n k (f i) (g i)) (hn : 5 ≤ n) :
    Snap d b A p r n k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact snap_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact snap_add (hs i (Finset.mem_insert_self ..))
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))) hn

end

section
variable [HPeriod]

lemma swift_cell :
    Swift d b A p n X ↔ ∀ j i, Swift d b A p n (X.cell j i) := by
  constructor
  · intro h j i
    exact ⟨h.reg.mono (fun g => (regularKernel_iff_cell d X).mp g j i),
      fun x y => b_matrix.mpr fun _ _ => by
        simp only [kernel_cell]
        exact b_matrix.mp (h.bound x y) j i⟩
  · intro h
    have hr : Ev (∀ j i, RegularKernel d (X.cell j i)) :=
      eventually_all.mpr fun j => eventually_all.mpr fun i => (h j i).reg
    exact ⟨hr.mono (fun g => (regularKernel_iff_cell d X).mpr g),
      fun x y => b_matrix.mpr fun j i => by
        simpa only [kernel_cell] using b_matrix.mp ((h j i).bound x y) () ()⟩

def extract (j : J) (i : I) : Matrix J I ℂ →L[ℂ] Matrix Unit Unit ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => Matrix.of (fun _ _ => M j i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

def atCell (a : d.Sym I J) (j : J) (i : I) : d.Sym Unit Unit :=
  fun x ξ => extract j i (a x ξ)

lemma profile_cell :
    Profile d b A r n k a ↔ ∀ j i, Profile d b A r n k (atCell a j i) :=
  ⟨fun h j i => h.map ((extract j i).restrictScalars ℝ), fun h =>
    Profile.matrix_iff.mpr fun j i => Profile.matrix_iff.mp (h j i) () ()⟩

variable [LocalGeoAPI]

lemma cell_terms (ha : Profile d b A r n k a) (hn : 5 ≤ n) (X : Hy (d.Op I J))
    (s : Hy d.Chart) (p : Hy ℝ) {x : Hy d.Vec} (hx : Wide x) (y z : Hy d.Vec) (j i j' i') :
    Ev ((block s p (X.cell j i) x y - principal s (atCell a j i) x z) j' i' =
        (block s p X x y - principal s a x z) j i) := by
  filter_upwards [chart_integ ha hn s hx] with _ h
  unfold atCell
  rw [Matrix.sub_apply, block_cell, principal_clm _ _ (fun _ => extract j i) h]
  rfl

lemma snap_cell (hn : 5 ≤ n) :
    Snap d b A p r n k X a ↔ ∀ j i, Snap d b A p r n k (X.cell j i) (atCell a j i) := by
  constructor
  · intro hs j i
    apply linked (swift_cell.mp hs.swift j i) (profile_cell.mp hs.profile j i)
    intro s c hc h t x y e
    exact link_matrix.mpr fun _ _ =>
      (link_matrix.mp (snap_link hs s hc e) j i).congr fun l =>
        (cell_terms hs.profile hn X s p (e.left.big hc l) ..).mono Eq.symm
  · intro hs
    have ha := profile_cell.mpr fun j i => (hs j i).profile
    apply linked (swift_cell.mpr fun j i => (hs j i).swift) ha
    intro s c hc h t x y e
    exact link_matrix.mpr fun j i =>
      (link_matrix.mp (snap_link (hs j i) s hc e) () ()).congr fun l =>
        cell_terms ha hn X s p (e.left.big hc l) ..

end

lemma basicAPI [KernelAPI] [LocalGeoAPI] : SnapAPI.Basic where
  mono := snap_mono
  lower := snap_lower
  adjust := snap_adjust
  mono_budget := snap_budget
  congr := snap_congr
  rescale h hp hq hpq _ := snap_scale h hp hq hpq
  zero := snap_zero
  smul := snap_smul
  neg := snap_neg
  add := snap_add
  sub := snap_sub
  sum := snap_sum
  cell_iff := snap_cell

/-! ## Bounds and gains

To gain globally from a small principal term, near the output point
use the linked estimate (in fact, its endpoint bound). Elsewhere,
spend a power from the global tail.
-/

section
variable [LocalGeoAPI]

lemma half_bound (b : Budget) (s : Hy d.Chart) {x : Hy d.Vec} (hx : Wide x) :
    d.half s x ≐[b] 1 := by
  have hp : Ev (0 < d.half s x) := .of_forall (d.half_pos s x)
  ugrow [(d.jet_half s b hx 0).val, (d.jet_half_inv s b hx 0).val, hp]

variable [HPeriod]

lemma cne (x y : Hy d.M) : Ev (0 ≤ d.cdist x y) := .of_forall (d.cdist_nonneg x y)

lemma cpn (hp : Ev (1 ≤ p)) (x y : Hy d.M) : Ev (0 ≤ p * d.cdist x y) :=
  (pos hp).mono fun h => mul_nonneg h.le (d.cdist_nonneg ..)

lemma dust_pt (b : Budget) (n : ℕ) (hp : Ev (1 ≤ p)) (s : Hy d.Chart)
    {x y : Hy d.Vec} (hx : Wide x) (hy : Wide y) :
    dust n (p * d.cdist (d.pt s x) (d.pt s y)) ≐[b] dust n (p * ‖x-y‖) := by
  have eq := cdist_pt b s hx hy
  have h := cpn hp (d.pt s x) (d.pt s y)
  constructor
  · exact dust_mono h (pnn hp _) (by ugrow [eq, hp, h]) le_rfl
  · exact dust_mono (pnn hp _) h (by ugrow [eq, hp, h]) le_rfl

/-- Single-point Swift bound. -/
abbrev Dot (b : Budget) (A p : Hy ℝ) (n : ℕ) (X : Hy (d.Op I J)) (x y : Hy d.M) :=
  ‖kernel d X x y‖ ≲[b] A * p ^ d.dim * dust n (p * d.cdist x y)

omit [LocalGeoAPI] in
lemma dot_iff (x y : Hy d.M) :
    (‖kernel d X x y‖ ≲[b] A * p ^ d.dim / (1 + p * d.cdist x y)^n) ↔
      Dot b A p n X x y := by simp only [div_eq_mul_inv, Dot, dust]

omit [LocalGeoAPI] in
lemma dot (hx : Swift d b A p n X) (x y : Hy d.M) : Dot b A p n X x y :=
  (dot_iff _ _).mp (hx.bound x y)

lemma dot_pt (hp : Ev (1 ≤ p)) (s : Hy d.Chart) {x y : Hy d.Vec}
    (hx : Wide x) (hy : Wide y) :
    Dot b A p n X (d.pt s x) (d.pt s y) ↔
      ‖block s p X x y‖ ≲[b] A * dust n (p * ‖x-y‖) := by
  have pp : Ev (0 < p ^ d.dim) := (pos hp).mono fun h => pow_pos h _
  simp only [Dot, block, chartKernel, norm_smul, Real.norm_eq_abs]
  constructor <;> intro h <;>
    ugrow [h, pp, dust_pt b n hp s hx hy, half_bound b s hx, half_bound b s hy]

lemma block_bound (hx : Swift d b A p n X) (hp : Ev (1 ≤ p)) (s : Hy d.Chart)
    {x y : Hy d.Vec} (h : Wide x) (g : Wide y) :
    ‖block s p X x y‖ ≲[b] A * dust n (p * ‖x-y‖) :=
  (dot_pt hp s h g).mp (dot hx _ _)

variable [KernelAPI]

lemma dot_right {x y z : Hy d.M} (h : Dot b A p n X x y)
    (he : Ev (d.cdist y z = 0)) : Dot b A p n X x z := by
  have e : Ev (kernel d X x z = kernel d X x y) :=
    he.mono fun g => ((d.per_iff _).mp ((kernel_per d X).2 x) _ _ g).symm
  refine (b_congr e h).trans (.of_abs_le (he.mono ?_))
  intro _ g
  rw [(d.per_iff _).mp (d.per_cdist x) _ _ g]

omit [LocalGeoAPI] [KernelAPI] in
lemma dot_left {x y z : Hy d.M} (h : Dot b A p n X x y)
    (he : Ev (x = z)) : Dot b A p n X z y :=
  (b_congr (he.mono fun e => by dsimp only; rw [e]) h).trans
    (.of_abs_le (he.mono fun e => by dsimp only; rw [e]))

omit [LocalGeoAPI] [KernelAPI] in
lemma lead_bound (hx : Snap d b A p r n k X a) (s : Hy d.Chart)
    (hc : c < 1/8) {x y : Hy d.Vec} (h : Ev (‖x‖ ≤ c)) (g : Ev (‖y‖ ≤ c)) :
    ‖block s p X x y - principal s a x (p • (x-y))‖ ≲[b]
      A * (r/p) * dust n (p*‖x-y‖) := by
  simpa only [dust, div_eq_mul_inv, error_eq] using hx.lead s c hc x y h g

lemma snap_at (hx : Snap d b A p r n' k X a) (hs : SnapRange b p r) (hn : n+1 ≤ n')
    {x : Hy d.M} (hf : Fleet b B (n+8) (a x)) (hB : A * (r/p) ≲[b] B) (y : Hy d.M) :
    Dot b B p n X x y := by
  obtain ⟨s,u,hu,e⟩ := cover x
  refine dot_left ?_ e
  rcases near_or_far b s (by norm_num) (r := 3/32) (by norm_num) hu y with g | g
  · let v : Hy d.Vec := d.focus s y
    have uv : 3/32 < (1/8 : ℝ) := by norm_num
    have hu' : Ev (‖u‖ ≤ 3/32) := hu.mono fun h => h.trans (by norm_num)
    have hv : Ev (‖v‖ ≤ 3/32) := g.mono fun h => h.2.le
    have w := big_of_c uv hu'
    refine dot_right ?_ (g.mono fun h => d.pt_focus s h.1)
    apply (dot_pt hs.hp s w (big_of_c uv hv)).mpr
    have ff : Fleet b B (n+8) (d.chartSym s a u) :=
      ((refr_freq b s).tame w).feed (hf.congr (e.mono fun e => by rw [e]))
    have fi : Fleet b B n (principal s a u) := by
      unfold principal; exact fleet_ift ff (dim_le d)
    refine b_congr (.of_forall (sub_add_cancel ..).symm) (b_add
      ((lead_bound hx s uv hu' hv).trans ?_)
      ((fleet_val fi _).trans (.mul .rfl (dust_scale b n hs.hp _).1)))
    exact hB.mul (dust_lower b (pnn hs.hp _) (by omega))
  · apply (dot hx.swift _ _).trans
    apply dust_one (cpn hs.hp _ _) hn
    ugrow [hB, g, hs.hp, hs.hr, cne (d.pt s u) y]

lemma snap_gain (hx : Snap d b A p r n' k X 0) (hs : SnapRange b p r) (hn : n+1 ≤ n') :
    Swift d b (A * (r/p)) p n X :=
  ⟨hx.swift.reg, fun _ _ => (dot_iff _ _).mpr (snap_at hx hs hn .zero .rfl _)⟩

/-- Profile size upgrade, testing the original condition with
a possibly different proxy operator at each output point. -/
lemma upgrade (hs : SnapRange b p r) (hs' : SnapRange b p r')
    (hX : Ev (RegularKernel d X)) (ha : Profile d b B r' (n+8) 1 a)
    (h : ∀ x : Hy d.M, ∃ A : Hy ℝ, ∃ Y : Hy (d.Op I J), ∃ g : Hy (d.Sym I J),
      Snap d b A p r (n+16) 1 Y g ∧ Ev (kernel d X x = kernel d Y x) ∧
        Ev (a x = g x) ∧ A * r ≲[b] B * r') :
    Snap d b B p r' n 1 X a where
  profile := ha.lower (by omega)
  swift := by
    refine ⟨hX, fun x y => ?_⟩
    obtain ⟨A,Y,g,hy,he,ea,hB⟩ := h x
    exact b_congr (he.mono fun e => congrFun e y) ((dot_iff _ _).mpr
      (snap_at hy hs (by omega) ((ha.fleet x).congr ea)
        (by ugrow [hB, hs'.hrp]) y))
  lead s c hc x y hx hy := by
    obtain ⟨A,Y,g,hg,he,ea,hB⟩ := h (d.pt s x)
    have hg' := snap_lower hg hs.hp (show n ≤ n+16 by omega)
    refine (b_congr ?_ (hg'.lead s c hc x y hx hy)).trans (by ugrow [hB])
    filter_upwards [he, ea] with _ e f
    unfold chartError chartKernel Page.chartSym
    rw [e, f]
  jet hk := by omega

end

lemma sop_mul [KernelAPI] [Period] {X : d.Op I J} (hx : RegularKernel d X)
    {μ : d.M → ℂ} (hc : Continuous μ) (hp : d.Per μ) :
    RegularKernel d (d.waves.sop μ ⊚ X) ∧
      ∀ x, kernel d (d.waves.sop μ ⊚ X) x = kernel d (μ x • X) x := by
  classical
  let M (x) : Matrix J J ℂ := scalarMat (μ x)
  have h₁ : d.Per M :=
    (d.per_iff _).mpr fun x y e => congrArg scalarMat ((d.per_iff _).mp hp x y e)
  have h₂ : Continuous M := by
    simp only [M, scalarMat_eq]
    exact hc.smul continuous_const
  refine ⟨hx.mop_mul h₁ h₂, fun x => funext fun y => ?_⟩
  rw [kernel_smul, Modes.sop_eq, hx.kernel_mop_mul h₁ h₂]
  simp only [M, scalarMat_eq, Matrix.smul_mul, Matrix.one_mul, Pi.smul_apply]

section
variable [KernelAPI] [LocalGeoAPI] [HPeriod]

lemma snap_of_swift (hx : Swift d b B p n X) (hs : SnapRange b p r)
    (hA : B ≲[b] A * (r/p)) (hk : 2 ≤ k → B ≲[b] A * (r/p)^2) :
    Snap d b A p r n k X 0 := by
  apply linked (hx.mono (by ugrow [hA, err_small hs])) .zero
  intro s c hc h t x y e
  simp only [principal_zero, sub_zero]
  apply Link.tight (A := B * dust n (p*‖t‖))
  · intro i
    apply (block_bound hx hs.hp s (e.left.big hc i) (e.right.big hc i)).trans
    exact .of_abs_le ((e.disp i).mono fun g => by rw [g])
  · exact hA.mul .rfl
  · intro h₂
    ugrow [hk h₂, tilt_small b hs.hp r h]

end

lemma norm_ev (b : Budget) {u v : Hy E} (e : Ev (u = v)) : ‖u‖ ≲[b] ‖v‖ :=
  b_congr e .rfl

lemma Panel.link [NormedSpace ℝ E] {f : Hy (V m → V m → E)} {v : Hy (V m)}
    {x : Hy (Bool → V m)} (hf : Panel b A r n k f) (hp : Ev (1 ≤ p))
    (hx : Rail (25/64) v x) (z : Hy (V m)) :
    Link b k (tilt p r v) (A * dust n ‖z‖) (fun i => f (x i) z) where
  val i := fleet_val (hf.fleet (hx.norm i)) z
  gap _ :=
    (fleet_val (hf.lip (hx.norm true) (hx.norm false)) z).trans
      (by ugrow [norm_ev b hx.shift, tilt_cost b hp r v])

lemma Rail.large {x : Hy (Bool → E)} {v : Hy E} (hx : Rail c v x) (hc : c < 1/8) :
    Rail (25/64) v x := hx.widen (hc.le.trans (by norm_num))

section
variable [LocalGeoAPI] [HPeriod]

lemma principal_link (ha : Profile d b A r (n+10) k a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hx : Rail (25/64) h x) (t : Hy d.Vec) :
    Link b k (tilt p r h) (A * dust n (p*‖t‖))
      (fun i => principal s a (x i) (p • t)) :=
  ((principal_panel ha hs.hr s).link hs.hp hx _).mono (.mul .rfl (dust_scale b n hs.hp t).1)

lemma zero_op [KernelAPI] (ha : Profile d b (A * (r/p)) r (n+10) k a)
    (hs : SnapRange b p r) : Snap d b A p r n k 0 a := by
  apply linked .zero ((ha.lower (by omega)).mono (by ugrow [err_small hs]))
  intro s c hc h t x y e
  simp only [block_zero, zero_sub]
  exact (principal_link ha hs s (e.left.large hc) t).neg

lemma revise [KernelAPI] (hx : Snap d b A p r (n+32) k X a)
    (ha : Profile d b (A * (r/p)) r (n+32) k (a'-a)) (hs : SnapRange b p r) :
    Snap d b A p r n k X a' := by
  have g := zero_op (n := n+22) ha hs
  have f := snap_add g (snap_lower hx hs.hp (by omega)) (by omega)
  simp only [zero_add, sub_add_cancel] at f
  exact snap_lower f hs.hp (by omega)

end

lemma gainAPI [KernelAPI] [LocalGeoAPI] : SnapAPI.Gain where
  bound_at h hs _ hf hB y := (dot_iff _ _).mpr (snap_at h hs (by omega) hf hB y)
  gain h hs := snap_gain h hs (by omega)
  of_swift h hs := snap_of_swift h hs (by ugrow [err_small hs]) (fun _ => .rfl)
  of_swift_one h hs := snap_of_swift h hs .rfl (by omega)
  zero_op h hs := zero_op (h.lower (by omega)) hs
  revise := revise
  improve h hs hs' ha hB := upgrade hs hs' h.swift.reg ha fun _ =>
    ⟨_, _, _, h, .of_forall rfl, .of_forall rfl, hB⟩
  of_multiply h hs hs' μ hc hp ha hB := by
    apply upgrade hs hs' _ ha
    · intro x
      refine ⟨_, _, _, snap_smul h (c := μ x) .rfl, ?_, .of_forall rfl, hB x⟩
      filter_upwards [h.swift.reg, hc, hp] with _ hx hc hp
      exact (sop_mul hx hc hp).2 x
    · filter_upwards [h.swift.reg, hc, hp] with _ hx hc hp
      exact (sop_mul hx hc hp).1

/-! ## Second differences and adjoints

The formula at principal level is immediate. However, by taking
adjoints we have also swapped the point (left vs right input to
the kernel) at which we sample the symbol. Returning to the original
convention requires a base difference of the principal, with a
controlled dependence on the translation. We formalize bounds for
such differences that also apply in the proof of composition.
-/

section
variable [NormedSpace ℝ E]
variable {f : Hy (V m → V m → E)}

private lemma diff2_aux (hf : Panel b A r n k f) (hk : 2 ≤ k) {x y u v : Hy (V m)}
    (hx : Small x) (hy : Small y) (hu : Small u) (hv : Small v)
    (he : Ev (u - x = v - y)) (hs : ‖u-x‖ ≲[b] ‖x-y‖) :
    Fleet b (A * r^2 * ‖x-y‖ * ‖u-x‖) n (f u - f x - (f v - f y)) := by
  refine ((hf.dx_lip hk hx hy (u-x)).add
    (Fleet.sub ((hf.quad hk hx hu).mono (by ugrow [hs]))
      ((hf.quad hk hy hv).mono (by ugrow [hs, norm_ev b (he.mono Eq.symm)])))).congr ?_
  · filter_upwards [he] with _ e
    unfold tailX
    rw [e]
    abel

/-- Mixed second difference via Taylor along the shorter edge. -/
lemma Panel.diff2 (hf : Panel b A r n k f) (hk : 2 ≤ k) {x y u v : Hy (V m)}
    (hx : Small x) (hy : Small y) (hu : Small u) (hv : Small v)
    (he : Ev (u - x = v - y)) :
    Fleet b (A * r^2 * ‖x-y‖ * ‖u-x‖) n (f u - f x - (f v - f y)) := by
  by_cases hs : ‖u-x‖ ≲[b] ‖x-y‖
  · exact diff2_aux hf hk hx hy hu hv he hs
  have he' : Ev (y - x = v - u) :=
    he.mono fun g => (sub_eq_sub_iff_sub_eq_sub.mp g.symm).symm
  have a : Ev (‖x-u‖ = ‖u-x‖) := .of_forall (norm_sub_rev ..)
  have g : Ev (‖y-x‖ = ‖x-y‖) := .of_forall (norm_sub_rev ..)
  refine ((diff2_aux hf hk hx hu hy hv he' ?_).mono ?_).congr (.of_forall (by intro; abel))
  · ugrow [a, g, hs]
  · ugrow [a, g]

lemma Panel.link_sub (hf : Panel b A r n k f) (hp : Ev (1 ≤ p)) {x y : Hy (Bool → V m)}
    {v w : Hy (V m)} (e : Pair (1/8) v w x y) (z : Hy (V m)) :
    Link b k (tilt p r v) (A * r * ‖w‖ * dust n ‖z‖) (fun i => f (x i) z - f (y i) z) where
  val i :=
    (fleet_val (hf.lip (widen (e.left.norm i)) (widen (e.right.norm i))) z).trans
      (by ugrow [norm_ev b (e.disp i)])
  gap hk := by
    have he : Ev (x true - x false = y true - y false) :=
      (e.left.shift.and e.right.shift).mono fun h => h.1.trans h.2.symm
    have g := fleet_val (hf.diff2 hk (e.left.norm _) (e.right.norm _)
      (e.left.norm _) (e.right.norm _) he) z
    simp only [Pi.sub_apply] at g
    exact (b_congr (.of_forall (sub_sub_sub_comm ..)) g).trans
      (by ugrow [norm_ev b (e.disp false), norm_ev b e.left.shift, tilt_cost b hp r v])

end

lemma principal_sub [LocalGeoAPI] [HPeriod] (ha : Profile d b A r (n+10) k a)
    (hs : SnapRange b p r) (s : Hy d.Chart) (e : Pair (1/8) h t x y) (z : Hy d.Vec) :
    Link b k (tilt p r h) (A * r * ‖t‖ * dust n ‖z‖)
      (fun i => principal s a (x i) z - principal s a (y i) z) :=
  (principal_panel ha hs.hr s).link_sub hs.hp e z

lemma principal_neg [NormedSpace ℂ E]
    (s : d.Chart) (f : d.M → d.Vec → E) (x z) :
    principal s (fun v ξ => f v (-ξ)) x z = principal s f x (-z) := by
  simpa only [principal, kift, Page.chartSym, Matrix.mulVec_neg] using!
    ift_comp_neg (d.chartSym s f x) z

lemma principal_conj [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : ∀ (c : ℂ) u, T (c • u) = conj c • T u)
    {s : d.Chart} {f : d.M → d.Vec → E} {x}
    (h : Integrable (d.chartSym s f x)) (z) :
    principal s (fun v ξ => T (f v ξ)) x z = T (principal s f x (-z)) := by
  simp only [principal, kift, ift_eq_ft, map_smul, neg_neg, ft]
  rw [← T.integral_comp_comm (integrable_ft_integrand h _)]
  simp only [hT, conj_cis, neg_dotProduct, neg_neg, Page.chartSym]

def adj : Matrix J I ℂ →L[ℝ] Matrix I J ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := fun c M => by rw [Matrix.conjTranspose_smul, star_trivial]; rfl
  }

lemma adj_eq (M : Matrix J I ℂ) : adj M = Mᴴ := rfl

lemma adj_mul (c : ℂ) (M : Matrix J I ℂ) : adj (c • M) = conj c • adj M :=
  Matrix.conjTranspose_smul ..

lemma block_adj [KernelAPI] [Period] {X : d.Op I J} (hx : RegularKernel d X)
    (s : d.Chart) (p : ℝ) (x y) :
    block s p X† x y = adj (block s p X y x) := by
  simp only [block, chartKernel, hx.kernel_dag, map_smul]
  rw [mul_comm]
  rfl

section
variable [KernelAPI] [LocalGeoAPI] [HPeriod]

attribute [irreducible] adj

lemma snap_right (hx : Snap d b A p r (n+11) k X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hc : c < 1/8) (e : Pair c h t x y) :
    Link b k (tilt p r h) (A * (r/p) * dust n (p*‖t‖))
      (fun i => block s p X (x i) (y i) - principal s a (y i) (p • t)) := by
  have f := snap_link (snap_lower (n' := n) hx hs.hp (by omega)) s hc e
  have g := principal_sub (n := n+1) hx.profile hs s (e.widen hc.le) (p • t)
  refine (f.add (g.mono ?_)).congr (fun i => .of_forall (sub_add_sub_cancel ..))
  apply (Budget.Bound.mul .rfl (dust_scale b _ hs.hp _).1).trans
  apply dust_one (pnn hs.hp t) le_rfl
  ugrow [hs.hp]

lemma snap_dag (hx : Snap d b A p r (n+32) k X a) (hs : SnapRange b p r) :
    Snap d b A p r n k X† (fun x ξ => adj (a x ξ)) := by
  have hn := snap_lower (n' := n) hx hs.hp (by omega)
  apply linked hn.swift.dag (hn.profile.map adj)
  intro s c hc h t x y e
  have f := snap_right (n := n) (snap_lower hx hs.hp (by omega)) hs s hc e.flip
  simp only [norm_neg, smul_neg] at f
  refine (f.map adj).congr fun i => ?_
  filter_upwards [hx.swift.reg,
    chart_integ hx.profile (by omega) s (e.left.big hc i)] with _ h g
  rw [principal_conj adj adj_mul g, block_adj h, map_sub]

end

/-! ## Physical conjugation -/

def bar : Matrix J I ℂ →L[ℝ] Matrix J I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M.map conj
    map_add' := fun _ _ => by ext j i : 1; exact map_add (starRingEnd ℂ) _ _
    map_smul' := fun c M => by ext j i : 1; exact map_smul Complex.conjCLE c (M j i)
  }

lemma bar_mul (c : ℂ) (M : Matrix J I ℂ) : bar (c • M) = conj c • bar M := by
  ext j i : 1; exact map_mul (starRingEnd ℂ) c (M j i)

lemma bar_eq (M : Matrix J I ℂ) : bar M = M.map conj := rfl

attribute [irreducible] bar

lemma snap_bar [KernelAPI] [LocalGeoAPI] [HPeriod] {X : Hy (SOp I J)}
    {a : Hy (Page.space.Sym I J)} (hx : Snap .space b A p r n k X a) (hn : 5 ≤ n) :
    Snap .space b A p r n k (sbarMat X) (fun x ξ => bar (a x (-ξ))) := by
  apply linked
  · refine ⟨hx.swift.reg.mono (fun g => g.sbar), fun x y => ?_⟩
    have g := b_map bar (hx.swift.bound x y)
    exact b_congr (hx.swift.reg.mono (fun g => (g.kernel_sbar x y).trans (bar_eq _).symm)) g
  · have prof := (hx.profile.map bar).rescale (l := -1) (by ugrow [])
    simpa only [neg_smul, one_smul] using prof
  intro s c hc h t x y e
  refine ((snap_link hx s hc e).map bar).congr fun i => ?_
  filter_upwards [hx.swift.reg, chart_integ hx.profile hn s (e.left.big hc i)] with _ g f
  rw [principal_neg s (fun x ξ => bar (a x ξ)), principal_conj bar bar_mul f, neg_neg,
    map_sub]
  simp only [block, chartKernel, g.kernel_sbar, map_smul]
  rw [bar_eq]

/-! ## Multiplication by a matrix -/

lemma b_mul {x : Hy (Matrix J I ℂ)} {y : Hy (Matrix I L ℂ)}
    (h : ‖x‖ ≲[b] A) (g : ‖y‖ ≲[b] B) : ‖x * y‖ ≲[b] A*B := by
  simpa only [mm_real] using b_apply (b_map (mm ℝ) h) g

lemma principal_mul (s : d.Chart) (a : d.Sym I J) (v : d.M → Matrix L J ℂ) {x}
    (h : Integrable (d.chartSym s a x)) (z) :
    principal s (fun y ξ => v y * a y ξ) x z = v (d.pt s x) * principal s a x z := by
  simpa only [mm_complex] using principal_clm s a (fun y => mm ℂ (v y)) h z

lemma link_jet [NormedSpace ℝ E] {v : Hy (V m → E)}
    (hv : ∀ x, Small x → JetAt b 2 B v x)
    (hs : SnapRange b p r) {h : Hy (V m)} {x : Hy (Bool → V m)} (hx : Rail (1/8) h x) :
    Link b k (tilt p r h) B (fun i => v (x i)) where
  val i := (hv _ (hx.norm i)).val
  gap _ :=
    (mvt (fun _ hz => (hv _ (small_segment (hx.norm _) (hx.norm _) hz)).of_le
      (.of_forall (by intro; decide)))).trans
        (by ugrow [norm_ev b hx.shift, hs.hr, tilt_cost b hs.hp r h])

section
variable [KernelAPI] [LocalGeoAPI] [BaseAPI] [HPeriod]

lemma snap_matrix (hx : Snap d b A p r n k X a) (hs : SnapRange b p r)
    (hn : 5 ≤ n) {v : Hy (d.M → Matrix L J ℂ)}
    (hc : Ev (Continuous v)) (hp : Ev (d.Per v))
    (hv : ∀ (s : Hy d.Chart) (x : Hy d.Vec), Small x → JetAt b 2 B (here s v) x) :
    Snap d b (B*A) p r n k (d.waves.mop v ⊚ X) (fun x ξ => v x * a x ξ) := by
  apply linked
  · constructor
    · filter_upwards [hx.swift.reg, hc, hp] with _ g c p; exact g.mop_mul p c
    · intro x y
      have h : ‖v x‖ ≲[b] B := by
        obtain ⟨s,u,g,e⟩ := cover x
        exact b_congr (e.mono fun e => congrArg v e.symm) (hv s u (small_of_half g)).val
      refine (b_congr ?_ (b_mul h (hx.swift.bound x y))).trans (by ugrow [])
      filter_upwards [hx.swift.reg, hc, hp] with _ g c p; exact g.kernel_mop_mul p c x y
  · simpa only [mm_real] using with_base (mm ℝ) hx.profile hs.hr hp hv
  intro s c g h t x y e
  have f := link_jet (k := k) (hv s) hs (e.left.widen g.le)
  refine ((f.mul (snap_link hx s g e)).mono (by ugrow [])).congr fun i => ?_
  filter_upwards [hx.swift.reg, hc, hp, chart_integ hx.profile hn s (e.left.big g i)]
    with _ r c p h
  rw [principal_mul s a v h]
  simp only [here, block, chartKernel, r.kernel_mop_mul p c, Matrix.mul_sub, Matrix.mul_smul]

lemma snap_smatrix {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
    (hx : Snap .space b A p r n k X a) (hs : SnapRange b p r)
    {v : S3 → Matrix L J ℂ} (hv : Cm S3 2 v) (hn : 5 ≤ n) :
    Snap .space b A p r n k (smatrixOp v ⊚ X) (fun x ξ => v x * a x ξ) := by
  simpa only [one_mul] using! snap_matrix hx hs hn (v := v)
    (.of_forall hv.continuous) (.of_forall trivial) (smooth_space hv)

end

/-! ## Reflections

The atlas is chosen so that both spatial reflections translate simply
to linear maps on the charts, also transforming frequency. Thus we
achieve exact covariance at the level of chart kernels.
-/

section
variable [NormedSpace ℝ E] {f : Hy (d.M → d.Vec → E)}

lemma profile_here [BaseAPI] [LocalGeoAPI] [HPeriod] (hr : Ev (1 ≤ r)) (hp : Ev (d.Per f))
    (hf : ∀ s : Hy d.Chart, Panel b A r n k (here s f)) :
    Profile d b A r n k f :=
  profile_mk hr hp (fun s _ h => (hf s).fleet (widen h))
    (fun s _ _ h g => (hf s).lip (widen h) (widen g))
    (fun hk s _ _ => (hf s).quad hk)
    (fun hk s _ => (hf s).diff hk)

lemma chart_here [LocalGeoAPI] [CompleteSpace E] (hr : Ev (1 ≤ r))
    {s : Hy d.Chart} (hf : Panel b A r (n+2) k (d.chartSym s f)) :
    Panel b A r n k (here s f) := by
  have e (s : d.Chart) (f : d.M → d.Vec → E) :
      feedX (d.chartSym s f) (fun x => mv (d.cot s x)) = here s f := by
    funext x ξ
    change f _ (d.freq s x *ᵥ (d.cot s x *ᵥ ξ)) = f _ ξ
    rw [Matrix.mulVec_mulVec, d.freq_cot, Matrix.one_mulVec]
  simpa only [e] using hf.feed hr (refr_cot b s)

lemma profile_chart [BaseAPI] [LocalGeoAPI] [HPeriod] [CompleteSpace E]
    (hr : Ev (1 ≤ r)) (hp : Ev (d.Per f))
    (hf : ∀ s : Hy d.Chart, Panel b A r (n+2) k (d.chartSym s f)) :
    Profile d b A r n k f :=
  profile_here hr hp fun _ => chart_here hr (hf _)

lemma Panel.iso {u : Hy (V m → V m → E)} (hu : Panel b A r n k u)
    (T : V m →L[ℝ] V m) (hi : ∀ x, ‖T x‖ = ‖x‖) :
    Panel b A r n k (fun x ξ => u (T x) (T ξ)) := by
  have w {x : Hy (V m)} (hx : Wide x) : Wide (T x) := hx.mono fun h => by rwa [hi]
  have s {x : Hy (V m)} (hx : Small x) : Small (T x) := hx.mono fun h => by rwa [hi]
  have t : Tempered b T := ⟨.const _, fun _ => by simp only [hi]; exact .rfl⟩
  refine ⟨fun hx => t.feed (hu.fleet (w hx)), ?_, ?_, ?_⟩
  · intro x y hx hy
    exact (t.feed (hu.lip (w hx) (w hy))).mono (by simp only [← map_sub, hi]; exact .rfl)
  · intro x y hk hx hy
    refine ((t.feed (hu.quad hk (s hx) (s hy))).mono ?_).congr ?_
    · simp only [← map_sub, hi]; exact .rfl
    filter_upwards [hu.diff hk (s hx)] with _ g
    funext ξ
    have e := ((g (T ξ)).hasFDerivAt.comp x T.hasFDerivAt).fderiv
    simp only [Function.comp_def] at e
    simp only [tailX, Pi.sub_apply, dx, dex, e, ContinuousLinearMap.comp_apply, map_sub]
  · intro x hk hx
    exact (hu.diff hk (s hx)).mono fun g _ => (g _).comp x T.differentiableAt

end

namespace Flip

def acts : (d : Page) → Reflection → d.M → d.M
  | .space => Reflection.space
  | .cyl => Reflection.map

def rot : (d : Page) → d.M → Mat d.dim d.dim
  | .space => Reflection.rot
  | .cyl => fun p => Reflection.rot4 p.2

def sign : (d : Page) → Reflection → Mat d.dim d.dim
  | .space => SPatch.flipMat
  | .cyl => Patch.flipMat

def chart : (d : Page) → d.Chart → Reflection → d.Chart
  | .space => SPatch.flip
  | .cyl => Patch.flip

variable (d) (rfln : Reflection)

lemma dist_space (p q : S3) :
    dist (rfln.space p) (rfln.space q) = dist p q := by
  have h : dist p⁻¹.1 q⁻¹.1 = dist p.1 q.1 := by
    have e (i : Fin 4) : dist (p⁻¹.1 i) (q⁻¹.1 i) = dist (p.1 i) (q.1 i) := by
      fin_cases i
      · exact dist_neg_neg _ _
      · exact dist_neg_neg _ _
      · exact dist_neg_neg _ _
      · rfl
    have e' {r : ℝ} (hr : 0 ≤ r) : dist p⁻¹.1 q⁻¹.1 ≤ r ↔ dist p.1 q.1 ≤ r := by
      simp only [dist_pi_le_iff hr, e]
    exact le_antisymm ((e' dist_nonneg).mpr le_rfl) ((e' dist_nonneg).mp le_rfl)
  cases rfln
  · change dist (-p⁻¹.1) (-q⁻¹.1) = dist p.1 q.1; rw [dist_neg_neg, h]
  · exact h

lemma cdist [Period] (p q : d.M) :
    d.cdist (acts d rfln p) (acts d rfln q) = d.cdist p q := by
  cases d
  · exact dist_space ..
  · exact congrArg (max _) (dist_space ..)

variable [LocalGeoAPI]

def S := mv (sign d rfln)

lemma isom (x) : ‖S d rfln x‖ = ‖x‖ := by
  cases d
  · exact SPatch.norm_flipMat ..
  · exact Patch.norm_flipMat ..

lemma square : sign d rfln * sign d rfln = 1 := by
  cases d
  · exact SPatch.flipMat_sq _
  · exact Patch.flipMat_sq _

lemma transpose : (sign d rfln)ᵀ = sign d rfln := by
  cases d
  · exact SPatch.transpose_flipMat _
  · exact Patch.transpose_flipMat _

lemma pt (s x) : d.pt (chart d s rfln) (S d rfln x) = acts d rfln (d.pt s x) := by
  cases d
  · exact SPatch.flip_pt ..
  · exact Patch.flip_pt ..

lemma half (s x) : d.half (chart d s rfln) (S d rfln x) = d.half s x := by
  cases d
  · exact SPatch.flip_half s ..
  · exact Patch.flip_half s ..

lemma freq (s x) : d.freq (chart d s rfln) (S d rfln x) * sign d rfln =
    rot d (d.pt s x) * d.freq s x := by
  cases d
  · exact SPatch.flip_freq ..
  · exact Patch.flip_freq ..

variable {d}

def act (f : d.M → d.Vec → E) (x : d.M) (ξ : d.Vec) :=
  f (acts d rfln x) (rot d x *ᵥ ξ)

omit [NormedAddCommGroup E] in
lemma sym (s) (f : d.M → d.Vec → E) :
    d.chartSym s (act rfln f) =
      fun x ξ => d.chartSym (chart d s rfln) f (S d rfln x) (S d rfln ξ) := by
  funext x ξ
  unfold Page.chartSym act
  rw [pt, Matrix.mulVec_mulVec, ← freq _ rfln, ← Matrix.mulVec_mulVec]
  rfl

omit [NormedAddCommGroup E] [LocalGeoAPI] in
lemma per [Period] {f : d.M → d.Vec → E} (hp : d.Per f) : d.Per (act rfln f) := by
  cases d
  · trivial
  · exact fun x => funext fun ξ => congrFun (hp (rfln.map x)) _

lemma prof [BaseAPI] [HPeriod] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Hy (d.M → d.Vec → E)} (hf : Profile d b A r (n+4) k f) (hr : Ev (1 ≤ r)) :
    Profile d b A r n k (act rfln f) := by
  apply profile_chart hr ((continuous_per hf).mono fun g => per rfln g.2)
  intro s
  simp only [sym]
  exact (chart_panel hf hr _).iso _ (isom d rfln)

lemma princ [NormedSpace ℂ E] (s) (f : d.M → d.Vec → E) (x z) :
    principal s (act rfln f) x z =
      principal (chart d s rfln) f (S d rfln x) (S d rfln z) := by
  have hd : |(sign d rfln).det| = 1 := by
    have h : (sign d rfln).det ^ 2 = 1 := by rw [sq, ← Matrix.det_mul, square, Matrix.det_one]
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using congrArg Real.sqrt h
  have e := kift_cov (square d rfln) (d.chartSym (chart d s rfln) f (S d rfln x)) z
  rw [abs_inv, hd, inv_one, one_smul, transpose] at e
  unfold principal
  rw [sym]
  exact e

lemma err [Period] (s) {X Y : d.Op I J}
    (he : kernel d Y = fun x y => kernel d X (acts d rfln x) (acts d rfln y))
    (f : d.Sym I J) (p : ℝ) (x y) :
    chartError d s p Y (act rfln f) x y =
      chartError d (chart d s rfln) p X f (S d rfln x) (S d rfln y) := by
  simp only [error_eq, block, chartKernel, pt, half, he, princ, map_smul, map_sub]

lemma snap [BaseAPI] [KernelAPI] [HPeriod]
    (hx : Snap d b A p r (n+32) k X a) (hs : SnapRange b p r)
    (hr : Ev (RegularKernel d X'))
    (he : Ev (kernel d X' = fun x y => kernel d X (acts d rfln x) (acts d rfln y))) :
    Snap d b A p r n k X' (act rfln a) := by
  have g := snap_lower (n' := n) hx hs.hp (by omega)
  refine ⟨⟨hr, fun x y => ?_⟩, prof rfln (hx.profile.lower (by omega)) hs.hr, ?_, ?_⟩
  · have h := g.swift.bound (acts d rfln x) (acts d rfln y)
    simp only [cdist] at h
    exact b_congr (he.mono fun e => congrFun (congrFun e x) y) h
  · intro s c hc x y hx hy
    have h := g.lead (chart d s rfln) c hc (S d rfln x) (S d rfln y)
      (by simpa only [isom]) (by simpa only [isom])
    simp only [← map_sub, isom] at h
    exact b_congr (he.mono fun e => err _ _ e ..) h
  · intro hk s c hc x y h hx hy hx' hy'
    have m := g.jet hk (chart d s rfln) c hc (S d rfln x) (S d rfln y) (S d rfln h)
      (by simpa only [isom]) (by simpa only [isom])
      (by simpa only [← map_add, isom]) (by simpa only [← map_add, isom])
    simp only [← map_add, ← map_sub, isom] at m
    exact b_congr (he.mono fun e => congrArg₂ _ (err _ _ e ..) (err _ _ e ..)) m

end Flip

lemma cyl_regular [KernelAPI] [Period] {X : COp I J} (hx : RegularKernel .cyl X)
    (u : Reflection) :
    let K := fun x y => kernel .cyl X (u.map x) (u.map y)
    RegularKernel .cyl (kernelOp .cyl K) ∧ kernel .cyl (kernelOp .cyl K) = K := by
  intro K
  have hc : Continuous (Function.uncurry K) := by
    have h : Isometry u.space := Isometry.of_dist_eq (Flip.dist_space u)
    have c : Continuous u.map :=
      continuous_fst.prodMk (h.continuous.comp continuous_snd)
    exact hx.cont.comp ((c.comp continuous_fst).prodMk (c.comp continuous_snd))
  have h₁ : Page.cyl.Per K := fun x => funext fun y =>
    congrFun ((kernel_per .cyl X).1 (u.map x)) (u.map y)
  have h₂ (x) : Page.cyl.Per (K x) := fun y => (kernel_per .cyl X).2 (u.map x) (u.map y)
  exact ⟨regularKernel_kernelOp hc h₁ h₂, kernel_kernelOp hc h₁ h₂⟩

variable [KernelAPI] [BaseAPI] [LocalGeoAPI] [HPeriod]

lemma reflect_space {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
    (hx : Snap .space b A p r (n+32) k X a) (hs : SnapRange b p r) (u : Reflection) :
    Snap .space b A p r n k (sreflectOp u ⊚ X ⊚ sreflectOp u) (Flip.act u a) :=
  Flip.snap u hx hs (hx.swift.reg.mono fun g => g.reflect u)
    (hx.swift.reg.mono fun g => funext fun _ => funext fun _ => g.kernel_reflect u _ _)

lemma reflect_cyl {X : Hy (COp I J)} {a : Hy (Page.cyl.Sym I J)}
    (hx : Snap .cyl b A p r (n+32) k X a) (hs : SnapRange b p r) (u : Reflection) :
    let K : Hy (ESU → ESU → Matrix J I ℂ) :=
      fun x y => kernel .cyl X (u.map x) (u.map y)
    Snap .cyl b A p r n k (kernelOp .cyl K) (Flip.act u a) ∧
      Ev (kernel .cyl (kernelOp .cyl K) = K) := by
  intro K
  have e : Ev (kernel .cyl (kernelOp .cyl K) = K) :=
    hx.swift.reg.mono fun g => (cyl_regular g u).2
  exact ⟨Flip.snap u hx hs (hx.swift.reg.mono fun g => (cyl_regular g u).1) e, e⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single
