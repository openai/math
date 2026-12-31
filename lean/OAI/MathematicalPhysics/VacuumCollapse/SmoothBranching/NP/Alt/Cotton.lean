module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelNewsSide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Table
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelCottonDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.DividedCotton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Rose.At
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelSphereSky

/-!
# Control of the visible slots (CottonAPI)

Here we paint in the ink slots by the moving frame formula first (`Print`),
then transfer control to the limiting frame.

Prices for frame changes only use visible components: the radial slot
moves purely radially by the latitude property. Components with radial
slot stay bounded, from the printing formulas. We don't need estimates
or matching in the component invisible to the cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Cotton

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Ultra Cartan News
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open G G.Proof

/-!
## Exact printing formulas in moving null frames

The contraction of divided Weyl with the scale gradient is fixed by
the tractor curvature (a Cotton projection). Evaluating in marked frame
slots reads off the charges from the curvature table.
-/

section printing

abbrev Axes := G.Proof.Slot → V 4

def axes (L N : V 4) (E : Fin 3 → V 4) : Axes
| .l => L
| .n => N
| .e i => E i

def mark (R : T4 4) (U : Axes) (s t u : G.Proof.Slot) : ℝ :=
  eval4 R (U .l) (U s) (U t) (U u)

/-- The measured components, also controlling every component with radial
first slot. `q0` is the round projector. -/
structure Print (R : T4 4) (U : Axes) (q0 : Mat 3 3) (z : Ink) : Prop where
  flip (s t u) : mark R U s t u = -mark R U s u t
  zero (t u) : mark R U .l t u = 0
  ee (i j) : mark R U (.e i) .l (.e j) = z.1 i j
  ne (i) : mark R U .n .l (.e i) = z.2.1 i
  nn : mark R U .n .l .n = z.2.2.1
  ang (i j) : mark R U .n (.e i) (.e j) = z.2.2.2.1 i j
  out (i) : mark R U .n .n (.e i) = z.2.2.2.2 i
  en (i) : mark R U (.e i) .l .n = z.2.1 i
  side (i j k) : mark R U (.e k) (.e i) (.e j) = z.2.1 i * q0 j k - z.2.1 j * q0 i k
  cross (i j) : mark R U (.e j) .n (.e i) = (z.2.2.1 * q0 i j - z.2.2.2.1 i j) / 2

/-- How much each frame vector costs: cone parameter weight on
the radial null vector, reciprocal on the transverse null
vector. `put` below converts vectors via the marking (`Match`). -/
def price (d : ℝ) : G.Proof.Slot → ℝ
| .l => d
| .n => d⁻¹
| .e _ => 1

lemma price_ne {d : ℝ} (hd : d ≠ 0) (s : G.Proof.Slot) : price d s ≠ 0 := by
  cases s
  · exact hd
  · exact one_ne_zero
  · exact inv_ne_zero hd

variable {r : Rig} {k : Reference} {A : Conn} {f : News} {p : V 4}

abbrev Grid (k : Reference) (A : Conn) (f : News) (p : V 4) : Prop :=
  G.Proof.Trace k.T A k.z k.w k.v (dataS f) p

abbrev Mixed (k : Reference) (A : Conn) (f : News) (p : V 4) : Prop :=
  MixedAt k.T A k.z k.v (dataS f) (dataC f) (dataB f) p

lemma outer (t : Grid k A f p) (m : Mixed k A f p) (i) :
    R A k.z k.v .n (.e i) p *ᵥ k.T.N p = dataB f p i • k.T.ξ p := by
  rw [G.Proof.Trace.ne m]
  frame_linear t.b unfolding [goalVA]

lemma stamped_print (t : Grid k A f p) (m : Mixed k A f p)
    {d : ℝ} (hd : d ≠ 0) (hw : k.w p = d⁻¹) (W : T4 4) (U : Axes)
    (h : ∀ s i j,
      price d s * price d i * price d j * mark W U s i j =
        -pair (Y (A (k.z p))) (R A k.z k.v i j p *ᵥ vec k.T s p)) :
    Print W U (q p) (stamped f d p) := by
  have n s i j := mul_ne_zero (mul_ne_zero (price_ne hd s) (price_ne hd i)) (price_ne hd j)
  have x : pair (Y (A (k.z p))) (k.T.ξ p) = d⁻¹ := by
    rw [t.ξ, pair_smul_right, hw]
    rw [t.reg.good.basis.unit', mul_one]
  have k' s i j (v : ℝ) (e : R A k.z k.v i j p *ᵥ vec k.T s p = v • k.T.ξ p) :
      mark W U s i j = -(v * d⁻¹) / (price d s * price d i * price d j) := by
    rw [eq_div_iff (n _ _ _), mul_comm, h, e, pair_smul_right, x]
  constructor
  · intro s i j
    apply mul_left_cancel₀ (n s i j)
    rw [h, mul_neg, mul_right_comm (price d s), h, R_flip, Matrix.neg_mulVec, pair_neg_right]
  · intro i j
    apply mul_left_cancel₀ (n .l i j)
    rw [h, vec, t.RL m, pair_zero_right, neg_zero, mul_zero]
  case' ee =>
    intro i j
    rewrite [k' (.e i) _ _ _ (t.leE j i), Matrix.IsSymm.apply t.sh.radA_shear.stf.sy]
  case' ne =>
    intro i
    rewrite [k' .n _ _ _ (t.leN i)]
  case' nn => rewrite [k' .n _ _ _ (t.lnN m)]
  case' ang =>
    intro i j
    rewrite [k' .n _ _ _ (t.eeN i j)]
  case' out =>
    intro i
    rewrite [k' .n _ _ _ (outer t m i)]
  case' en =>
    intro i
    rewrite [k' (.e i) _ _ _ (t.lnE m i)]
  case' side =>
    intro i j s
    rewrite [k' (.e s) _ _ _ (t.eeE i j s)]
  case' cross =>
    intro i j
    rewrite [k' (.e j) _ _ _ (t.neE m i j)]
  all_goals
    simp only [price, stamped, Pi.neg_apply, Pi.smul_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp
    <;> ring

def horiz (A : Conn) (I : V 4 → V 6) (x : V 4) : V 4 := horizontal (e (A x)) (I x)

/-- Scale gradient as a multiple of the marked time vector. -/
lemma weight (t : Grid k A f p) {I : V 4 → V 6} (he : k.T.L p = I (k.z p)) :
    horiz A I (k.z p) = k.w p • pd 0 k.z p := by
  obtain ⟨u, eq⟩ := t.rep .l
  rw [vec, arg, he, ← evalOne_smul] at eq
  refine Eq.trans ?_ (horizontal_evalOne t.reg.good.det _)
  simp only [horiz, horizontal, eq, pair_add_right, pair_smul_right, t.reg.good.frame.orth',
    mul_zero, add_zero]

section
open scoped TensorLinear
variable {I : V 4 → V 6} (s : CapFields r A I) {x : V 4} [GeometryAPI]
include s

lemma contraction (h : x ∈ r.K) (hn : x ≠ 0) (i j k : Fin 4) :
    pair (Y (A x)) (F A x i j *ᵥ e (A x) k) =
      -∑ l, horiz A I x l * sectionsW A I x l k i j := by
  have c : ContinuousAt (horiz A I) x :=
    (cd_horizontal (cd_e (s.reg h).cd) (s.reg h).good.det (s.cdI h)).continuousAt
  refine divided_cotton ((s.reg h).of_le (by decide)) (s.cdW h hn).continuousAt c ?_ i j k
  refine ((s.freq h).and_eventually (eventually_ne_nhds hn)).mono ?_
  rintro y ⟨hy, ny⟩
  have p := interior_subset hy
  refine ⟨(s.vac p).normal.1, _, s.ne hy, s.mult p ny, pair (Y (A y)) (I y), ?_⟩
  have e := (s.reg p).good.basis.decomp (I y)
  rw [pair_X_left] at e
  intro a b
  rw [omegaOf, horiz, ← e]
  exact s.FI p a b

lemma projected (h : x ∈ r.K) (hn : x ≠ 0) (a b c : V 4) :
    eval4 (sectionsW A I x) (horiz A I x) a b c =
      -pair (Y (A x)) (G.Proof.field A x b c *ᵥ evalOne (e (A x)) a) := by
  tensor_linear unfolding [eval4, G.Proof.field, evalTwo, evalOne, pair, bil] [contraction s h hn]

end

variable {d : ℝ} {y L N : V 4} {E : Fin 3 → V 4}

lemma put (hd : d ≠ 0) (h : Match r k d y p L N E) (i : G.Proof.Slot) :
    arg k.z k.v i p = (d * price d i) • (jacmat r.YZ y *ᵥ axes L N E i) := by
  cases i with
  | l =>
    rw [price, ← pow_two]
    exact h.time
  | e j =>
    rw [price, mul_one]
    exact h.angle j
  | n =>
    rw [price, mul_inv_cancel₀ hd, one_smul]
    exact h.transverse

lemma multilinear (R : T4 4) (a b c e : V 4) (t u v w : ℝ) :
    eval4 R (t • a) (u • b) (v • c) (w • e) =
      t * (u * (v * (w * eval4 R a b c e))) := by
  rw [show eval4 R (t • a) _ _ _ = _ from eval4_linear1.map_smul t a,
    show eval4 R a (u • b) _ _ = _ from eval4_linear2.map_smul u b,
    show eval4 R a b (v • c) _ = _ from eval4_linear3.map_smul v c,
    show eval4 R a b c (w • e) = _ from eval4_linear4.map_smul w e]
  rfl

variable [GeometryAPI] {I : V 4 → V 6}

/-- Exact values in a moving frame from the marked cone. -/
lemma print_match (hs : Seal r k f A I)
    (hd : d ≠ 0) (h : Match r k d y p L N E) (hp : p ∈ cyl) :
    Print (d ^ 3 • pulled r A I y) (axes L N E) (q p) (stamped f d p) := by
  have t : Grid k A f p := ⟨hp, (eventually_mem_nhdsWithin).mono fun x hx => hs.config _ hx⟩
  have m := hs.mixed p hp
  have hx := hs.ref.parametrizes.bij.mapsTo hp
  have wg := weight t ((hs.ref.L_eq _ hp).trans (hs.trace hx.1).symm)
  rw [h.weight, h.time, smul_smul, pow_two, inv_mul_cancel_left₀ hd] at wg
  refine stamped_print t m hd h.weight _ _ (fun a i j => ?_)
  rw [t.apply_rep m, pair_smul_right, h.weight, neg_mul_eq_mul_neg, mark, pulled,
    eval_smul, eval4_pull4]
  rw [R, ← projected hs.toCapFields (hs.rig.lower hx.1) hx.2,
    wg, put hd h a, put hd h i, put hd h j, multilinear, h.point]
  rw [inv_mul_cancel_left₀ hd, show axes L N E .l = L from rfl]
  ring

end printing

/-! ## Stability estimates for frames -/

open Asymptotics

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {a b : Hy E} {r : Hy ℝ}

lemma niff : ‖a‖ ≲ r ↔ @a =O[uf] @r := bound_iff_isBigO.trans isBigO_norm_left

lemma nprod {p : Hy (E × F)} :
    ‖p‖ ≲ r ↔ ‖p.1‖ ≲ r ∧ ‖p.2‖ ≲ r := by
  rw [niff, niff, niff]
  exact isBigO_prod_left

lemma npi {ι : Type*} [Fintype ι] {p : Hy (ι → E)} :
    ‖p‖ ≲ r ↔ ∀ i, ‖p i‖ ≲ r := by
  simp only [niff, isBigO_pi]

lemma nreal {p : Hy ℝ} : ‖p‖ ≲ r ↔ p ≲ r := niff.trans bound_iff_isBigO.symm

lemma nadd (h : ‖a‖ ≲ r) (k : ‖b‖ ≲ r) : ‖a + b‖ ≲ r :=
  niff.mpr ((niff.mp h).add (niff.mp k))

lemma dist_step {c : Hy E} (h : ‖a - b‖ ≲ r) (k : ‖b - c‖ ≲ r) : ‖a - c‖ ≲ r := by
  simpa using nadd h k

lemma near_step {b₀ : E} (h : ‖a - b‖ ≲ r) (hr : r ≺ 1) (k : Near (𝓝 b₀) b) :
    Near (𝓝 b₀) a := by
  have n : Near (𝓝 (0 : E)) (a - b) := near_nhds_iff.mpr (by
    simpa only [dist_zero_right] using h.trans_strict hr)
  simpa using n.add k
end

lemma mul {a b c : Hy ℝ} (h : a ≲ 1) (k : b ≲ c) : a * b ≲ c := by
  simpa using h.mul k

/-! ## A moving frame controls linear forms -/

abbrev Dual4 := V 4 →L[ℝ] ℝ

def Stable (U : Hy Axes) : Prop :=
  ∃ U₀ : Axes, (∀ i, Near (𝓝 (U₀ i)) (U i)) ∧
    ∀ L : Dual4, (∀ i, L (U₀ i) = 0) → L = 0

namespace Stable
variable {U : Hy Axes} (u : Stable U)
include u

lemma dual {r : Hy ℝ} (L : Hy Dual4) (hb : ∀ i, L (U i) ≲ r) : ‖L‖ ≲ r := by
  by_contra! e
  have e' : r ≺ ‖L‖ := e
  have n := e'.nz
  have w : ‖‖L‖⁻¹ • L‖ ≐ 1 := by
    apply SameOrder.of_ev_eq
    filter_upwards [n] with _ hn
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨x, hx, h⟩ := w.shadowOne_norm
  obtain ⟨U₀, hu, basis⟩ := u
  apply hx
  refine basis _ (fun i => (h.clm_apply (hu i)).unique ?_)
  apply near_zero_iff.mpr
  change ‖L‖⁻¹ * L (U i) ≺ 1
  have k := (Bound.refl (‖L‖⁻¹)).mul_little ((hb i).trans_little e'.little)
  exact little_one_iff.mp (k.trans_bound (.of_ev_eq (n.mono fun h => inv_mul_cancel₀ h)))

lemma at_vec (f : Hy (V 4 → ℝ)) (lin : ∀ [UIdx], IsLinearMap ℝ f)
    {p q : Hy ℝ} {x : Hy (V 4)} (hx : ‖x‖ ≲ p) (h : ∀ i, f (U i) ≲ q) :
    f x ≲ q * p := by
  let L : Hy Dual4 := (IsLinearMap.mk' f lin).toContinuousLinearMap
  have b := u.dual L h
  have e : ‖f x‖ ≲ ‖L‖ * ‖x‖ := .of_le (.of_forall (norm_nonneg _))
    (.of_forall (L.le_opNorm x))
  exact (nreal.mp e).trans (b.mul hx)

lemma trilinear {W : Hy (T4 4)} (h : ∀ i j k, mark W U i j k ≲ 1)
    {x y z : Hy (V 4)} {p q r : Hy ℝ} (hx : ‖x‖ ≲ p) (hy : ‖y‖ ≲ q) (hz : ‖z‖ ≲ r) :
    eval4 W (U .l) x y z ≲ p * q * r := by
  refine u.at_vec (eval4 W (U .l) x y) eval4_linear4 hz (fun k => ?_)
  refine u.at_vec (fun b => eval4 W (U .l) x b (U k)) eval4_linear3 hy (fun j => ?_)
  simpa using u.at_vec (fun a => eval4 W (U .l) a (U j) (U k)) eval4_linear2 hx
    (fun i => h i j k)

lemma change {W : Hy (T4 4)} (h : ∀ i j k, mark W U i j k ≲ 1)
    (M : Hy Axes) (δ a : Hy ℝ) (d : δ ≺ 1) (ha : a - 1 ≲ δ)
    (gap : ∀ i, ‖M i - U i‖ ≲ δ)
    (he : ∀ [UIdx], U .l = a • M .l)
    (i j k : G.Proof.Slot) :
    mark W M i j k - mark W U i j k ≲ δ := by
  obtain ⟨U₀, n, _⟩ := id u
  have ub i := (n i).boundOne_norm
  have mb i := (near_step (gap i) d (n i)).boundOne_norm
  let g : Hy (V 4 → V 4 → V 4 → ℝ) := eval4 W (U .l)
  have tx : g (M i - U i) (M j) (M k) ≲ δ := by
    simpa using u.trilinear h (gap i) (mb j) (mb k)
  have ty : g (U i) (M j - U j) (M k) ≲ δ := by
    simpa using u.trilinear h (ub i) (gap j) (mb k)
  have tz : g (U i) (U j) (M k - U k) ≲ δ := by
    simpa using u.trilinear h (ub i) (ub j) (gap k)
  have comb : a * mark W M i j k - mark W U i j k ≲ δ := by
    refine ((tx.add ty).add tz).congr (.of_forall ?_) (.of_forall rfl)
    intro idx
    rw [show g (M i - U i) (M j) (M k) = _ from eval4_linear2.map_sub _ _,
      show g (U i) (M j - U j) (M k) = _ from eval4_linear3.map_sub _ _,
      show g (U i) (U j) (M k - U k) = _ from eval4_linear4.map_sub _ _,
      sub_add_sub_cancel, sub_add_sub_cancel]
    congr 1
    rw [he]
    exact eval4_linear1.map_smul _ _
  have na : Near (𝓝 1) a := near_step (nreal.mpr ha) d (.const _)
  have z := comb.sub (mul (h i j k) ha)
  refine (mul (na.inv one_ne_zero).boundOne z).congr ?_ (.of_forall rfl)
  filter_upwards [na.ev_ne (.const _) one_ne_zero] with _ hn
  rw [inv_mul_eq_iff_eq_mul₀ hn]
  ring

end Stable

/-! ## Bound every visible component on a printed frame -/

lemma nvec {x : Hy (V 3)} {r : Hy ℝ} : ‖x‖ ≲ r ↔ ∀ i, x i ≲ r :=
  npi.trans (forall_congr' fun _ => nreal)

lemma nmat {x : Hy (Mat 3 3)} {r : Hy ℝ} : ‖x‖ ≲ r ↔ ∀ i j, x i j ≲ r :=
  (npi (p := x)).trans (forall_congr' fun _ => nvec)

variable {W : Hy (T4 4)} {U : Hy Axes} {q0 : Hy (Mat 3 3)} {z : Hy Ink}

lemma printed_bound (hp : Ev (Print W U q0 z)) (q : ‖q0‖ ≲ 1) (p : ‖z‖ ≲ 1) :
    ∀ s i j, mark W U s i j ≲ 1 := by
  rw [nprod, nmat, nprod, nvec, nprod, nreal, nprod, nmat, nvec] at p
  obtain ⟨p1, p2, p3, p4, p5⟩ := p
  rw [nmat] at q
  intro s
  have via i j (a : Hy ℝ) (h : a ≲ 1) (e : ∀ [UIdx], Print W U q0 z → mark W U s i j = a) :
      mark W U s i j ≲ 1 := (Bound.of_ev_eq (hp.mono e)).trans h
  by_cases sl : s = .l
  · subst s
    exact fun i j => via i j 0 .zero (fun h => h.zero ..)
  refine G.Proof.pairs _ (fun i j h => via i j _ h.neg (fun p => p.flip ..)) ?_ ?_ ?_ ?_ ?_
  · intro i
    refine via i i 0 .zero ?_
    intro _ k
    exact eq_zero_of_neg_eq (k.flip s i i).symm
  · intro j
    cases s with
    | l => contradiction
    | e i => exact via _ _ _ (p1 i j) (fun k => k.ee ..)
    | n => exact via _ _ _ (p2 j) (fun k => k.ne ..)
  · cases s with
    | l => contradiction
    | e i => exact via _ _ _ (p2 i) (fun k => k.en ..)
    | n => exact via _ _ _ p3 (fun k => k.nn)
  · intro i
    cases s with
    | l => contradiction
    | n => exact via _ _ _ (p5 i) (fun k => k.out ..)
    | e j =>
      refine via _ _ _ ?_ (fun k => k.cross ..)
      simp only [div_eq_mul_inv]
      exact mul ((mul p3 (q i j)).sub (p4 i j)) (.const _)
  · intro i j
    cases s with
    | l => contradiction
    | n => exact via _ _ _ (p4 i j) (fun k => k.ang ..)
    | e a =>
      exact via _ _ _ ((mul (p2 i) (q j a)).sub (mul (p2 j) (q i a))) (fun k => k.side ..)

def impressions (W : T4 4) (U : Axes) : Ink :=
  printSlots (U .l) (U .n) (fun i => U (.e i)) W

lemma impressions_eq {W : T4 4} {U : Axes} {z : Ink} {q0 : Mat 3 3} (h : Print W U q0 z) :
    impressions W U = z :=
  Prod.ext (Matrix.ext h.ee) (Prod.ext (funext h.ne) (Prod.ext h.nn
    (Prod.ext (Matrix.ext h.ang) (funext h.out))))

/-- The impressions in our moving screen `M` are close to a given palette,
provided we have exact printing formulas at some nearby screen `U`. This
requires the radial slots (`l`) exactly proportional. -/
lemma transition {M : Hy Axes} {δ a : Hy ℝ} {palette : Hy Ink}
    (m : Stable M)
    (d : δ ≺ 1)
    (ha : a - 1 ≲ δ)
    (gap : ∀ i, ‖U i - M i‖ ≲ δ)
    (he : ∀ [UIdx], U .l = a • M .l)
    (hp : Ev (Print W U q0 z))
    (b : ‖palette‖ ≲ 1)
    (q : ‖q0‖ ≲ 1)
    (matchInk : ‖z - palette‖ ≲ δ) :
    ‖impressions W M - palette‖ ≲ δ := by
  obtain ⟨M₀, n, g⟩ := m
  have s : Stable U := ⟨M₀, fun i => near_step (gap i) d (n i), g⟩
  have zB : ‖z‖ ≲ 1 := by simpa using nadd (matchInk.trans d.bound) b
  have e := s.change (printed_bound hp q zB) M δ a d ha
    (fun i => (Bound.of_ev_eq (.of_forall (norm_sub_rev ..))).trans (gap i)) he
  have dst : ‖impressions W U - palette‖ ≲ δ := by
    refine matchInk.congr ?_ (.of_forall rfl)
    filter_upwards [hp] with _ h
    rw [impressions_eq h]
  refine dist_step ?_ dst
  rw [nprod, nmat, nprod, nvec, nprod, nreal, nprod, nmat, nvec]
  exact ⟨fun i j => e (.e i) .l (.e j),
    fun i => e .n .l (.e i), e .n .l .n, fun i j => e .n (.e i) (.e j), fun i => e .n .n (.e i)⟩

/-! ## Applying the estimates -/

variable {o : Rose} {c : Charge}
section
open SmoothBranching.Extensions
variable {n : V 3}

lemma da_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 3 → E}
    (i : Fin 3) (hf : ContDiffAt ℝ ∞ f n) : ContDiffAt ℝ ∞ (da3 i f) n := cd_da3 i hf

lemma palette_cd (hc : c.Valid) (hn : n ∈ sky) : ContDiffAt ℝ ∞ c.palette n := by
  have f := hc.cd _ hn
  have g := hc.cdM _ hn
  refine contDiffAt_const.prodMk (contDiffAt_const.prodMk (f.neg.prodMk (g.neg.prodMk ?_)))
  exact contDiffAt_pi.mpr fun i => ((da_cd i f).add (.sum fun j _ =>
    (da_cd j g).matrix_elem j i)).neg.div_const _

def screen (o : Rose) (n : V 3) : Axes := axes (o.U n) (o.N n) (o.e n)

lemma span (h : o.At n) (hn : n ∈ sky) (L : Dual4) (hL : ∀ i, L (screen o n i) = 0) : L = 0 := by
  ext v
  have u : L (o.U n) = 0 := hL .l
  have q : L (o.N n) = 0 := hL .n
  have e i : L (o.e n i) = 0 := hL (.e i)
  change L v = 0
  rw [h.expand hn v]
  simp [map_sum, u, q, e]

end

variable {n : Hy (V 3)} {n₀ : V 3}

lemma screen_stable (ho : o.Valid) (hn : n₀ ∈ sky) (h : Near (𝓝 n₀) n) :
    Stable (screen o n) := by
  refine ⟨screen o n₀, ?_, span (ho.frame _ hn) hn⟩
  intro i
  cases i with
  | l => exact h.map_nhds (ho.cd _ hn).continuousAt
  | n => exact h.map_nhds (ho.cdN _ hn).continuousAt
  | e i => exact h.map_nhds (da_cd i (ho.cd _ hn)).continuousAt

lemma rate {d : Hy ℝ} (hd : Ev (0 < d)) (h : d ≺ 1) :
    (d ^ (0.62 : ℝ) ≲ d ^ (0.615 : ℝ)) ∧ d ^ (0.615 : ℝ) ≺ 1 := by
  constructor
  · refine .of_le (hd.mono fun h => Real.rpow_nonneg h.le _) ?_
    filter_upwards [hd, h.lt] with _ p q
    rw [abs_of_pos p, abs_one] at q
    exact Real.rpow_le_rpow_of_exponent_ge p q.le (by norm_num)
  · have n := (near_zero_iff.mpr h).map_nhds (continuousAt_id.rpow_const
      (Or.inr (by norm_num : 0 ≤ (0.615 : ℝ))))
    rw [id_eq, Real.zero_rpow (by norm_num)] at n
    exact near_zero_iff.mp n

lemma text_eq (o : Rose) (n : V 3) (W : T4 4) : o.slots n W = impressions W (screen o n) := rfl

public theorem provider [CurvatureAPI] [BianchiAPI] [GeometryAPI] : CottonAPI where
  etched {r k o f c A I} lat tint s := by
    refine ⟨pulled r A I, s.division, ?_⟩
    intro d n hd h hn
    obtain ⟨u, a, N, E, m, hu, ha, hN, hE⟩ := lat.approx d n hd h hn
    obtain ⟨n₀, hn₀, h₀⟩ := (show IsCompact sky from isCompact_rad_eq _).exists_near hn
    have st := screen_stable lat.rose hn₀ h₀
    let U : Hy Axes := axes (a • o.U n) N E
    let W : Hy (T4 4) := d ^ 3 • pulled r A I (d • o.U n)
    have hp : Ev (Print W U (proj n) (stamped f d (tx u n))) := by
      filter_upwards [hd, hn, m] with _ hd hn m
      rw [show proj n = q (tx u n) by simp [proj, q]]
      exact print_match s hd.ne' m (by rw [cyl, mem_ofPred, sp_tx]; exact hn)
    have b := (h₀.map_nhds (palette_cd tint.valid hn₀).continuousAt).boundOne_norm
    have q := (h₀.map_nhds (cd_proj (k := ∞) _).continuousAt).boundOne_norm
    obtain ⟨lo, lt⟩ := rate hd h
    simp only [text_eq]
    refine transition st lt (ha.trans lo) ?_ rfl hp b q (tint.matches_ink d u n hd h hn hu)
    intro i
    apply Bound.trans _ lo
    cases i with
    | n => exact hN
    | e i => exact npi.mp hE i
    | l =>
      have l := (h₀.map_nhds (lat.rose.cd _ hn₀).continuousAt).boundOne_norm
      change ‖a • o.U n - o.U n‖ ≲ _
      refine (mul l ha.abs).congr (.of_forall ?_) (.of_forall rfl)
      intro
      rw [show a • o.U n - o.U n = (a - 1) • o.U n by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, mul_comm]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.Cotton.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Cotton
