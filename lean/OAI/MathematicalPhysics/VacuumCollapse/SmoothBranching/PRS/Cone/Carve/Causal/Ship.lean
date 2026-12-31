module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Waves as positive systems

For the causal solvability in PRS I.G. We reduce waves to the positive
first-order system solver, allowing

* a lower-order coupling to another first-order system (for solving
  constraints);
* a feedback term (for gas).

The same reduction also works for uniqueness (as needed to propagate
the gauge condition). We use physical Hessians scaled by radius squared.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Filter Cyl
open scoped ContDiff Topology FastInstances
open scoped FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {L : Cloak n} {r : Reach n} {k s : ℕ} {x : V n}

/-! ## Cylinder derivatives -/

abbrev Data1 (n : ℕ) (E : Type) := E × (Fin n → E)

def slope (u : V n → E) (x : V n) (i : Fin n) : E := rpd i u x
def jet (u : V n → E) (x : V n) : Data1 n E := (u x, slope u x)
/-- Physical Hessian scaled by radius squared. -/
def bend (u : V n → E) (x : V n) (i j : Fin n) : E :=
  rpd i (rpd j u) x - dir x i • rpd j u x

variable {u : V n → E}

lemma Good.slope (h : Good L k u) (hs : s + 1 ≤ k := by omega) : Good L s (slope u) :=
  .pi fun i => h.D i hs

lemma Good.jet (h : Good L k u) (hs : s + 1 ≤ k := by omega) : Good L s (jet u) :=
  .pair h.low (h.slope hs)

lemma Good.bend (h : Good L k u) (hs : s + 2 ≤ k := by omega) : Good L s (bend u) :=
  .pi fun i => .pi fun j => ((h.D (l := s+1) j).D i).sub ((h.D j).smul (Tame.dir.val i))

lemma Good.comm (h : Good L k u) (x : V n) (i j : Fin n) (hs : 2 ≤ k := by omega) :
    Causal.bend u x i j = Causal.bend u x j i :=
  D_comm (fun hx => by simpa using (h.low hs).cd hx) i j

lemma jet_add {v : V n → E} (hu : DF u x) (hv : DF v x) :
    jet (u + v) x = jet u x + jet v x :=
  Prod.ext rfl (funext fun _ => D_add hu hv)

lemma bend_add {v : V n → E} (hu : Good L 2 u) (hv : Good L 2 v)
    (x : V n) (i j : Fin n) :
    bend (u + v) x i j = bend u x i j + bend v x i j := by
  unfold bend
  rw [show rpd j (u + v) = fun y => rpd j u y + rpd j v y from funext fun _ => D_add hu.d hv.d,
    D_add (hu.D (l := 1) j).d (hv.D (l := 1) j).d, smul_add, add_sub_add_comm]

/-! ## Wave equation -/

structure Wave (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : V n → Mat n n
  low : V n → Data1 n E →L[ℝ] E

namespace Wave

variable (W : Wave n E)

/-- Principal coefficients minus a Lorentzian form. -/
def op (u : V n → E) (x : V n) :=
  -(∑ i, ∑ j, W.A x i j • bend u x i j) + W.low x (jet u x)

lemma op_add {v : V n → E} (hu : Good L 2 u) (hv : Good L 2 v) :
    W.op (u + v) = W.op u + W.op v :=
  funext fun x => by
    simp only [Pi.add_apply, op, bend_add hu hv, jet_add hu.d hv.d, smul_add, map_add,
      Finset.sum_add_distrib, neg_add]
    exact add_add_add_comm ..

structure Sound (k : ℕ) : Prop where
  A (i j : Fin n) : Tame k (fun x => W.A x i j)
  low : Tame k W.low

def Proper (z : Mat n n × V n) : Prop :=
  Lorentz z.1 ∧ bil z.1 z.2 z.2 < 0

def Time (r : Reach n) : Prop :=
  ∃ K, IsCompact K ∧ (∀ z ∈ K, Proper z) ∧ ∀ x, x ≠ 0 → (W.A x, r.e x) ∈ K

variable {W}

lemma Sound.down (h : W.Sound k) (hs : s ≤ k := by omega) : W.Sound s :=
  ⟨fun i j => (h.A i j).low hs, h.low.low hs⟩

lemma Sound.op (h : W.Sound k) (hu : Good L (k+2) u) :
    Good L k (W.op u) :=
  .add (.neg (.sum_all fun i => .sum_all fun j =>
    ((hu.bend.val i).val j).smul (h.A i j))) (hu.jet.act h.low)

lemma Time.at_x (h : W.Time r) (hx : x ≠ 0) : Proper (W.A x, r.e x) := by
  obtain ⟨_, _, hp, hr⟩ := h
  exact hp _ (hr _ hx)

end Wave

/-! ## Positive pairings -/

lemma compact_floor {X : Type} [TopologicalSpace X] {K : Set X} (h : IsCompact K)
    {f : X → ℝ} (hf : ContinuousOn f K) (hp : ∀ z ∈ K, 0 < f z) :
    ∃ c > 0, ∀ z ∈ K, c ≤ f z := by
  by_cases he : K.Nonempty
  · obtain ⟨z,hz,hz'⟩ := h.exists_isMinOn he hf
    exact ⟨f z, hp z hz, fun _ h => hz' h⟩
  · exact ⟨1, one_pos, fun z hz => (he ⟨z,hz⟩).elim⟩

lemma UPos.compact [FiniteDimensional ℝ E] {b : Pairing E} {A : V n → Endo E}
    {X : Type} [TopologicalSpace X] {K : Set X} (h : IsCompact K)
    (q : X → E → ℝ) (hc : Continuous (fun p : X × E => q p.1 p.2))
    (hp : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < q z v)
    (hr : ∀ x, x ≠ 0 → ∃ z ∈ K, ∀ v, b v (A x v) = q z v) :
    UPos b A := by
  obtain ⟨c, hc, he⟩ := compact_floor (h.prod (isCompact_sphere 0 1)) hc.continuousOn
    (fun _ hz => hp _ hz.1 _ (ne_zero_of_mem_unit_sphere ⟨_,hz.2⟩))
  refine ⟨c, hc, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨z,hz,hq⟩ := hr x hx
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0:E) 1 := by simp [norm_smul, hv]
  have hl := he (z,_) ⟨hz,hw⟩
  rw [← hq, map_smul, map_smul, smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow] at hl
  rwa [mul_comm, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr hv) _)]

namespace Pairing

def pull (b : Pairing F) (L : E →L[ℝ] F) : Pairing E :=
  b.bilinearComp L L

def pair (b : Pairing E) (d : Pairing F) : Pairing (E × F) :=
  pull b (.fst ℝ E F) + pull d (.snd ℝ E F)

lemma pair_eval (b : Pairing E) (d : Pairing F) (v w : E × F) :
    pair b d v w = b v.1 w.1 + d v.2 w.2 := rfl

variable {ι : Type} [Fintype ι]

def rows (b : Pairing E) : Pairing (ι → E) :=
  ∑ i, pull b (.proj i)

lemma rows_eval (b : Pairing E) (p q : ι → E) :
    rows b p q = ∑ i, b (p i) (q i) := by
  rw [rows, sum_apply, sum_apply]
  rfl

end Pairing

lemma UPos.prod {A : V n → Endo E} {B : V n → Endo F} {D : V n → Endo (E × F)}
    {b : Pairing E} {d : Pairing F} (ha : UPos b A) (hb : UPos d B)
    (hd : ∀ x, x ≠ 0 → ∀ v, D x v = (A x v.1, B x v.2)) :
    UPos (b.pair d) D := by
  obtain ⟨c,hc,h⟩ := ha
  obtain ⟨m,hm,g⟩ := hb
  refine ⟨min c m, lt_min hc hm, fun x hx v => ?_⟩
  rw [hd x hx, Pairing.pair_eval, Prod.norm_def]
  refine le_trans ?_ (add_le_add (h _ hx _) (g _ hx _))
  rcases max_choice ‖v.1‖ ‖v.2‖ with e | e
  · rw [e]
    rarith [min_le_left c m * sq_nonneg ‖v.1‖, hm * sq_nonneg ‖v.2‖]
  · rw [e]
    rarith [min_le_right c m * sq_nonneg ‖v.2‖, hc * sq_nonneg ‖v.1‖]

section

variable [FiniteDimensional ℝ E]

def chip (l : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord l).toContinuousLinearMap

lemma chip_sep {v : E} (h : v ≠ 0) : ∃ l, chip l v ≠ 0 := by
  by_contra! he
  exact h ((Module.finBasis ℝ E).ext_elem fun i => by
    change chip i v = chip i 0
    rw [he, map_zero])

variable (E) in
def dial : Pairing E := ∑ l, Pairing.pull (.mul ℝ ℝ) (chip l)

lemma dial_eval (v w : E) : dial E v w = ∑ l, chip l v * chip l w := by
  rw [dial, sum_apply, sum_apply]
  rfl

lemma dial_comm (v w : E) : dial E v w = dial E w v := by simp only [dial_eval, mul_comm]

lemma dial_pos (v : E) (h : v ≠ 0) : 0 < dial E v v := by
  obtain ⟨l,hl⟩ := chip_sep h
  rw [dial_eval]
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨l, Finset.mem_univ l, mul_self_pos.mpr hl⟩

lemma rows_chip (p q : Fin n → E) :
    (dial E).rows p q = ∑ l, (fun i => chip l (p i)) ⬝ᵥ (fun i => chip l (q i)) := by
  rw [Pairing.rows_eval]
  simp only [dial_eval]
  exact Finset.sum_comm

end

/-! ## First-order reduction: algebra of the principal matrices

Along with a wave variable we use a covector variable for its cylinder
derivative. Write `A` for the Lorentz form and take `v := - A e` (where
`e` is the clock covector). On the covector component the first-order
symbol of our reduction will be

  `(v · ξ) A − v (A ξ)ᵀ − (A ξ) vᵀ`.

This is positive at the clock covector. Here we set up the pointwise
matrices (extended to E-valued covectors).
-/

namespace Wave

abbrev Pair (n : ℕ) := Mat n n × V n

variable (z : Pair n)

def v := -(z.1 *ᵥ z.2)

def mass := z.2 ⬝ᵥ v z

lemma mass_eq : mass z = - bil z.1 z.2 z.2 := dotProduct_neg ..

lemma Proper.pos {z : Pair n} (h : Proper z) : 0 < mass z := by
  rw [mass_eq]; exact neg_pos.mpr h.2

lemma cont_v : Continuous (v (n := n)) :=
  (continuous_fst.matrix_mulVec continuous_snd).neg

lemma cont_mass : Continuous (mass (n := n)) :=
  continuous_snd.dotProduct cont_v

def bar (i m j : Fin n) :=
  -(v z m * z.1 i j) + (z.1 m j * v z i - z.1 m i * v z j)

lemma bar_swap (h : Proper z) (i m j : Fin n) : bar z i m j = bar z i j m := by
  unfold bar
  rw [h.1.1.apply j i, h.1.1.apply j m, h.1.1.apply m i]
  rarith

def pink (m j : Fin n) := mass z * z.1 m j + 2 * v z m * v z j

lemma bar_time (h : Proper z) (m j : Fin n) :
    ∑ i, z.2 i * bar z i m j = pink z m j := by
  have eq i : z.2 i * bar z i m j =
      z.2 i * v z i * z.1 m j - v z m * (z.1 j i * z.2 i) - z.1 m i * z.2 i * v z j := by
    rw [bar, h.1.isSymm.apply j i]
    rarith
  simp only [eq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have eq' j : ∑ i, z.1 j i * z.2 i = - v z j := (neg_neg _).symm
  rw [eq', eq']
  change mass z * _ - _ - _ = mass z * _ + _
  rarith

lemma pink_pos (h : Proper z) {q : V n} (hq : q ≠ 0) :
    0 < q ⬝ᵥ fun m => ∑ j, pink z m j * q j := by
  have eq : (fun m => ∑ j, pink z m j * q j) =
      mass z • (z.1 *ᵥ q) + (2 * (v z ⬝ᵥ q)) • v z := by
    funext m
    simp only [pink, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rarith
  rw [eq, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm (v z)]
  have eq' : q ⬝ᵥ v z = - bil z.1 z.2 q := by
    rw [h.1.bil_comm]
    exact dotProduct_neg ..
  rw [eq']
  change 0 < mass z * bil z.1 q q + _ * _
  by_cases hp : bil z.1 z.2 q = 0
  · rw [hp, neg_zero, mul_zero, add_zero]
    exact mul_pos h.pos (h.1.perp_pos h.2 hp hq)
  · rw [mass_eq]
    rarith [h.1.cauchy h.2.le q, sq_pos_of_ne_zero hp]

def fin (i : Fin n) : Endo (Fin n → E) :=
  .pi fun m => ∑ j, bar z i m j • .proj j

lemma fin_eval (i : Fin n) (p : Fin n → E) (m : Fin n) :
    fin z i p m = ∑ j, bar z i m j • p j := by
  rw [fin, ContinuousLinearMap.pi_apply, sum_apply]
  rfl

def rose (p : Fin n → E) (m : Fin n) : E :=
  ∑ j, pink z m j • p j

lemma fin_time (h : Proper z) (p : Fin n → E) :
    ∑ i, z.2 i • fin z i p = rose z p := by
  funext m
  simp only [Finset.sum_apply, Pi.smul_apply, fin_eval, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, bar_time z h]
  rfl

lemma cont_pink (m j : Fin n) : Continuous (fun z => pink z m j) :=
  (cont_mass.mul (continuous_fst.matrix_elem m j)).add
    ((continuous_const.mul ((continuous_apply m).comp cont_v)).mul
      ((continuous_apply j).comp cont_v))

lemma cont_rose : Continuous (fun q : Pair n × (Fin n → E) => rose q.1 q.2) :=
  continuous_pi fun m => continuous_finsetSum _ fun j _ =>
    ((cont_pink m j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)

section

variable [FiniteDimensional ℝ E]

lemma fin_sym (h : Proper z) (i : Fin n) (p q : Fin n → E) :
    (dial E).rows p (fin z i q) = (dial E).rows q (fin z i p) := by
  simp only [Pairing.rows_eval, fin_eval, map_sum, map_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by
    rw [bar_swap z h, dial_comm]

lemma rose_pos (h : Proper z) (p : Fin n → E) (hp : p ≠ 0) :
    0 < (dial E).rows p (rose z p) := by
  rw [rows_chip]
  simp only [rose, map_sum, map_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! he
    exact hp (funext he)
  let q l i := chip l (p i)
  change 0 < ∑ l, q l ⬝ᵥ fun m => ∑ j, pink z m j * q l j
  obtain ⟨l, hl⟩ := chip_sep hi
  refine Finset.sum_pos' ?_ ⟨l, Finset.mem_univ l, pink_pos z h fun e => hl (congrFun e i)⟩
  intro l _
  by_cases he : q l = 0
  · rw [he, zero_dotProduct]
  · exact (pink_pos z h he).le

end

def turn (d : Fin n → Fin n → E) (i : Fin n) :=
  ∑ j, v z j • (d j i - d i j)

lemma fin_sum (d : Fin n → Fin n → E) (m : Fin n) :
    ∑ i, fin z i (d i) m =
      v z m • (-(∑ i, ∑ j, z.1 i j • d i j)) + ∑ i, z.1 m i • turn z d i := by
  simp only [fin_eval, bar, turn, add_smul, sub_smul, neg_smul, mul_smul,
    smul_sub, Finset.smul_sum, smul_neg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  exact congrArg (_ + ·) (congrArg (· - _) Finset.sum_comm)

lemma turn_annihilate (d : Fin n → Fin n → E) :
    ∑ i, v z i • turn z d i = 0 := by
  simp only [turn, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

/-- From the covector equations, recover the wave and vanishing of the
contracted curl. -/
lemma crack (h : Proper z) (d : Fin n → Fin n → E) (r : E)
    (he : ∀ m, v z m • r + ∑ i, z.1 m i • turn z d i = 0) :
    r = 0 ∧ ∀ i, turn z d i = 0 := by
  let p i := turn z d i - z.2 i • r
  have e m : ∑ i, z.1 m i • p i = 0 := by
    simp only [p, smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
    rw [sub_eq_add_neg, ← neg_smul, add_comm]
    exact he m
  have eq i : turn z d i = z.2 i • r := by
    have w : ∑ m, z.1⁻¹ i m • (∑ j, z.1 m j • p j) = 0 := by
      simp only [e, smul_zero, Finset.sum_const_zero]
    simp only [Finset.smul_sum, ← mul_smul] at w
    rw [Finset.sum_comm] at w
    apply sub_eq_zero.mp
    change p i = 0
    simpa [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.1.det_ne), Matrix.one_apply,
      ite_smul] using w
  have hr : r = 0 := by
    apply (smul_eq_zero_iff_right h.pos.ne').mp
    rw [mass, dotProduct_comm, dotProduct, Finset.sum_smul]
    simp only [mul_smul, ← eq]
    exact turn_annihilate ..
  exact ⟨hr, fun i => by rw [eq, hr, smul_zero]⟩

end Wave

/-! ## Combining systems -/

namespace Sys

variable (P : Sys n E) (Q : Sys n F) (M : V n → Endo (E × F))

def join : Sys n (E × F) where
  B i x := (P.B i x).prodMap (Q.B i x)
  C x := (P.C x).prodMap (Q.C x) + M x

lemma join_op {y : V n → E × F} (hy : DF y x) :
    (P.join Q M).op y x =
      (P.op (fun t => (y t).1) x, Q.op (fun t => (y t).2) x) + M x (y x) := by
  unfold op
  rw [show (P.join Q M).C x (y x) = (_,_) + M x (y x) from rfl, ← add_assoc]
  congr 1
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, D_fst hy]; rfl
  · simp only [Prod.snd_add, Prod.snd_sum, D_snd hy]; rfl

variable {P Q} {b : Pairing E} {d : Pairing F}

lemma Time.join (hp : P.Time r b) (hq : Q.Time r d) :
    (P.join Q M).Time r (b.pair d) := by
  refine UPos.prod hp hq fun x _ y => ?_
  rw [symbol_apply, symbol_apply, symbol_apply]
  exact Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..)

variable {M}

lemma Sound.join [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hp : P.Sound b k) (hq : Q.Sound d k) (hm : Tame k M) :
    (P.join Q M).Sound (b.pair d) k where
  sym x hx i y t := congrArg₂ (· + ·) (hp.sym x hx i y.1 t.1) (hq.sym x hx i y.2 t.2)
  B i := .clm fun y =>
    ((hp.B i).app (.const y.1)).pair ((hq.B i).app (.const y.2))
  C := .clm fun y =>
    (((hp.C.app (.const y.1)).pair (hq.C.app (.const y.2))).add (hm.app (.const y)))

end Sys

/-! ## The system -/

namespace Wave

variable (W : Wave n E) (r : Reach n)

def frame (x : V n) : Pair n := (W.A x, r.e x)
def wind (x : V n) := v (W.frame r x)

def drift (C : V n → Endo F) : Sys n F :=
  ⟨fun i x => W.wind r x i • .id ℝ F, C⟩

def plate : Sys n (Fin n → E) where
  B i x := fin (W.frame r x) i
  C x := -(∑ i, dir x i • fin (W.frame r x) i)

open ContinuousLinearMap

def input (x : V n) : E →L[ℝ] Data1 n E :=
  .prod 0 (.pi fun i => W.wind r x i • .id ℝ E)

def potential (x : V n) : Endo (Data1 n E) :=
  .prod (-∑ i, W.wind r x i • (ContinuousLinearMap.proj i).comp (.snd ℝ E _))
    (.pi fun i => W.wind r x i • W.low x)

/-- Reduction on `(u,p)` (wave variable and would-be slope).
The first component says the contraction of the slope defect with
`v` (`wind`) is zero. The second component sets

  `v ⊗ wave + A (v ⌟ curl p)`

equal to `v ⊗ source`, with `curl` the antisymmetric part of
the array `dᵢⱼ = Dᵢ pⱼ - dirᵢ pⱼ` and the wave operator using `d` as
the scaled Hessian. See `load`, `turn`, `row` and `col`. -/
def sys : Sys n (Data1 n E) :=
  (W.drift r 0).join (W.plate r) (W.potential r)

variable (n E) in
def energy [FiniteDimensional ℝ E] : Pairing (Data1 n E) :=
  (dial E).pair (dial E).rows

lemma potential_eval (s : Data1 n E) :
    W.potential r x s =
      (-(∑ i, W.wind r x i • s.2 i), fun m => W.wind r x m • W.low x s) := by
  rw [potential, prod_apply, neg_apply, sum_apply]
  rfl

variable {W r}

lemma Sound.wind (h : W.Sound k) (r : Reach n) : Tame k (W.wind r) :=
  .pi fun i => .neg (.sum_all fun j => (h.A i j).mul (r.tame_e.val j))

section

variable [FiniteDimensional ℝ F]

lemma Sound.drift (h : W.Sound k) (r : Reach n) {C : V n → Endo F} (hc : Tame k C) :
    (W.drift r C).Sound (dial F) k where
  sym x _ i s t := by
    change dial F s (W.wind r x i • t) = dial F t (W.wind r x i • s)
    rw [map_smul, map_smul, dial_comm]
  B i := ((h.wind r).val i).smul (.const _)
  C := hc

lemma Time.drift (h : W.Time r) (C : V n → Endo F) :
    (W.drift r C).Time r (dial F) := by
  obtain ⟨K,hK,hp,hr⟩ := h
  refine UPos.compact hK (fun z s => mass z * dial F s s)
    ((cont_mass.comp continuous_fst).mul
      (((dial F).continuous.comp continuous_snd).clm_apply continuous_snd))
    (fun z hz s hs => mul_pos (hp z hz).pos (dial_pos _ hs))
    (fun x hx => ⟨_, hr x hx, fun s => ?_⟩)
  rw [Sys.symbol_apply]
  change dial F s (∑ i, r.e x i • W.wind r x i • s) = _
  simp only [← mul_smul, ← Finset.sum_smul, map_smul]
  rfl

end

section

variable [FiniteDimensional ℝ E]

lemma Sound.input (h : W.Sound k) (r : Reach n) : Tame k (W.input r) :=
  .clm fun s => .pair .zero (.pi fun i => ((h.wind r).val i).smul (.const s))

lemma Time.sys (h : W.Time r) : (W.sys r).Time r (energy n E) := by
  refine Sys.Time.join _ (h.drift _) ?_
  obtain ⟨K,hK,hp,hr⟩ := h
  refine UPos.compact hK (fun z p => (dial E).rows p (rose z p))
    (((dial E).rows.continuous.comp continuous_snd).clm_apply cont_rose)
    (fun z hz => rose_pos z (hp z hz)) (fun x hx => ⟨_, hr x hx, fun p => ?_⟩)
  rw [Sys.symbol_apply, ← fin_time _ (hp _ (hr x hx))]
  rfl

lemma Sound.sys (h : W.Sound k) (hp : W.Time r) : (W.sys r).Sound (energy n E) k := by
  have w := (h.wind r).val
  have b i m j : Tame k (fun x => bar (W.frame r x) i m j) :=
    ((w m).mul (h.A i j)).neg.add (((h.A m j).mul (w i)).sub ((h.A m i).mul (w j)))
  have f i : Tame k (fun x => fin (E := E) (W.frame r x) i) := by
    refine .clm fun p => .pi fun m => ?_
    simp only [fin_eval]
    exact .sum_all fun j => (b i m j).smul (.const _)
  refine (h.drift r .zero).join ⟨fun x hx => fin_sym _ (hp.at_x hx), f,
    .neg (.sum_all fun i => (Tame.dir.val i).smul (f i))⟩ (.clm fun s => ?_)
  simp only [potential_eval]
  exact .pair (.neg (.sum_all fun i => (w i).smul (.const _)))
    (.pi fun m => (w m).smul (h.low.app (.const s)))

end

/-! ## Equations -/

def edge (p : V n → Fin n → E) (x : V n) (i : Fin n) :=
  rpd i p x - dir x i • p x

lemma edge_slope (h : Good L 2 u) (x : V n) :
    edge (slope u) x = bend u x :=
  funext fun _ => funext fun j =>
    congrArg (· - _) (D_val (h.slope (s := 1)).d j).symm

lemma turn_bend (h : Good L 2 u) (x : V n) (z : Pair n) (i : Fin n) :
    turn z (bend u x) i = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [h.comm x j i, sub_self, smul_zero]

def body (y : V n → Data1 n E) (x : V n) := (y x).1
def rods (y : V n → Data1 n E) (x : V n) := (y x).2
def gap (y : V n → Data1 n E) := slope (body y) - rods y

variable (W r) {y : V n → Data1 n E}

def load (y : V n → Data1 n E) (x : V n) :=
  -(∑ i, ∑ j, W.A x i j • edge (rods y) x i j) + W.low x (y x)

lemma load_jet (hu : Good L 2 u) : W.load (jet u) = W.op u :=
  funext fun x => by rw [load, op, ← edge_slope hu]; rfl

lemma plate_op (p : V n → Fin n → E) (x : V n) :
    (W.plate r).op p x = ∑ i, fin (W.frame r x) i (edge p x i) := by
  simp only [plate, Sys.op, neg_apply, sum_apply, smul_apply,
    edge, map_sub, map_smul, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]

lemma drift_op (C : V n → Endo F) (p : V n → F) (x : V n) :
    (W.drift r C).op p x = ∑ i, W.wind r x i • rpd i p x + C x (p x) := rfl

lemma row (hy : DF y x) :
    ((W.sys r).op y x).1 = ∑ i, W.wind r x i • gap y x i := by
  simp only [sys, Sys.join_op _ _ _ hy, potential_eval, Prod.fst_add, drift_op, Pi.zero_apply,
    zero_apply, add_zero, gap, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  exact (sub_eq_add_neg _ _).symm

lemma col (hy : DF y x) (m : Fin n) :
    ((W.sys r).op y x).2 m =
      W.wind r x m • W.load y x +
      ∑ i, W.A x m i • turn (W.frame r x) (edge (rods y) x) i := by
  simp only [sys, Sys.join_op _ _ _ hy, potential_eval, Prod.snd_add, Pi.add_apply,
    plate_op, Finset.sum_apply]
  rw [fin_sum, load, smul_add]
  exact add_right_comm ..

lemma sys_jet (hu : Good L 2 u) :
    (W.sys r).op (jet u) = shoot (W.input r) (W.op u) := by
  funext x
  have h := (hu.jet (s := 1)).d (x := x)
  refine Prod.ext ?_ (funext fun m => ?_)
  · rw [row _ _ h, gap, show rods (jet u) = slope (body (jet u)) from rfl, sub_self]
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero]
    rfl
  · rw [col _ _ h, W.load_jet hu, show rods (jet u) = slope u from rfl, edge_slope hu]
    simp only [turn_bend hu, smul_zero, Finset.sum_const_zero, add_zero]
    rfl

variable {W r}

lemma split_col (hp : W.Time r) (hx : x ≠ 0) (hy : DF y x)
    {f : E} (he : (W.sys r).op y x = W.input r x f) :
    W.load y x = f ∧ ∀ i, turn (W.frame r x) (edge (rods y) x) i = 0 := by
  rw [← sub_eq_zero]
  refine crack _ (hp.at_x hx) _ _ fun m => ?_
  have h := col W r hy m
  rw [he] at h
  rw [smul_sub, sub_add_eq_add_sub]
  exact sub_eq_zero.mpr h.symm

/-! The difference between actual and purported slope has zero
wind contraction and its curl has as well. Thus it solves a
homogeneous transport. -/

lemma turn_gap (hy : Good L 2 y) (x : V n) (z : Pair n) (i : Fin n) :
    turn z (edge (gap y) x) i = -turn z (edge (rods y) x) i := by
  have hb : Good L 2 (body y) := hy.fst
  have hr : Good L 2 (rods y) := hy.snd
  have e : edge (gap y) x = bend (body y) x - edge (rods y) x := by
    rw [← edge_slope hb]
    funext i
    rw [Pi.sub_apply, edge, edge, edge]
    unfold gap
    rw [show slope (body y) - rods y = fun z => slope (body y) z - rods y z from rfl,
      D_sub (hb.slope (s := 1)).d hr.d, smul_sub, sub_sub_sub_comm]
  simp only [e, turn, Pi.sub_apply]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [hb.comm x j i, sub_sub_sub_cancel_left, ← smul_neg, neg_sub]

def bias (W : Wave n E) (r : Reach n) (x : V n) : Endo (Fin n → E) :=
  .pi fun i => ∑ j,
    (rpd i (fun t => W.wind r t j) x • .proj j -
      W.wind r x j • dir x j • .proj i)

lemma Sound.bias [FiniteDimensional ℝ E] (h : W.Sound 2) (r : Reach n) :
    Tame 1 (W.bias r) := by
  refine .clm fun p => .pi fun i => ?_
  simp only [Wave.bias, pi_apply, sum_apply]
  exact .sum_all fun j => (((h.wind r).val j).D i).smul (.const (p j)) |>.sub
    (((h.wind r).val j).low.smul ((Tame.dir.val j).smul (.const (p i))))

lemma turn_drift (h : W.Sound 2) {p : V n → Fin n → E} (hp : Good L 1 p)
    (hz : ∀ t, ∑ j, W.wind r t j • p t j = 0)
    (x : V n) (i : Fin n) :
    (W.drift r (W.bias r)).op p x i = turn (W.frame r x) (edge p x) i := by
  let g j t := W.wind r t j • p t j
  have hg j : Good L 1 (g j) := (hp.val j).smul ((h.wind r).val j).low
  have e : ∑ j, (rpd i (g j) x - dir x i • g j x) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← D_sum (fun j => (hg j).d)]
    unfold g
    rw [hz, funext hz, D_const, smul_zero, sub_zero]
  rw [← add_zero (turn _ _ _), ← e, turn, drift_op, Pi.add_apply, Finset.sum_apply,
    bias, pi_apply, sum_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [D_smul ((h.wind r).val j).d (hp.val j).d, D_val hp.d, smul_comm (dir x i)]
  simp only [edge, Pi.sub_apply, Pi.smul_apply, smul_sub, sub_apply, smul_apply,
    proj_apply, wind]
  abel

lemma drift_gap (h : W.Sound 2) (hp : W.Time r) (hy : Good L 2 y) {f}
    (he : (W.sys r).op y = shoot (W.input r) f) :
    (W.drift r (W.bias r)).op (gap y) = 0 := by
  have hg : Good L 1 (gap y) := hy.fst.slope.sub hy.snd.low
  have hz t : ∑ i, W.wind r t i • gap y t i = 0 := by
    rw [← W.row r hy.d, he]
    rfl
  funext x
  by_cases hx : x = 0
  · simp [hx, Sys.op, hg.az]
  funext i
  rw [turn_drift h hg hz, turn_gap hy, (split_col hp hx hy.d (congrFun he x)).2]
  exact neg_zero

/-- Can recover a wave solution from the first-order one on that side. -/
def Clean (W : Wave n E) (r : Reach n) (L : Cloak n) : Prop :=
  ∀ y, Good L 2 y → r.Keeps y → ∀ f, (W.sys r).op y = shoot (W.input r) f →
    jet (body y) = y ∧ (f 0 = 0 → W.op (body y) = f)

variable [FiniteDimensional ℝ E]

lemma Sound.clean (h : W.Sound 2) (hp : W.Time r) :
    ∀ᶠ a in atTop, ∀ L, L.Same (Cloak.power a) → W.Clean r L := by
  filter_upwards [(h.down.drift r (h.bias r)).no_kept (hp.drift _)] with a ha L hL y hy hs f he
  have hg : Good L 1 (gap y) := hy.fst.slope.sub hy.snd.low
  have hb : r.Keeps (body y) := fun x hx => congrArg Prod.fst (hs x hx)
  have hr : r.Keeps (rods y) := fun x hx => congrArg Prod.snd (hs x hx)
  have hd : r.Keeps (slope (body y)) := fun x hx => funext fun i => hb.D i x hx
  have eq := ha _ (hg.same hL) (hd.sub hr) (drift_gap h hp hy he)
  have ey : jet (body y) = y := funext fun x => Prod.ext rfl (congrFun (sub_eq_zero.mp eq) x)
  refine ⟨ey, fun hf => funext fun x => ?_⟩
  have hb' : Good L 2 (body y) := hy.fst
  by_cases hx : x = 0
  · rw [hx, hf]
    exact ((h.down (s := 0)).op hb').az
  rw [← W.load_jet hb', ey]
  exact (split_col hp hx hy.d (congrFun he x)).1

theorem Sound.no_out (h : W.Sound 1) (hp : W.Time r) :
    ∀ᶠ a in atTop, ∀ u, Good (Cloak.power a) 2 u →
      (∀ x, r.lat x = 0 → jet u x = 0) → W.op u = 0 → ∀ x, 0 < r.lat x → u x = 0 := by
  filter_upwards [(h.sys hp).no_out hp.sys] with a ha u hu hz he x hx
  have eq : (W.sys r).op (jet u) = 0 := by rw [W.sys_jet r hu, he, map_zero]
  exact congrArg Prod.fst (ha (jet u) hu.jet hz (fun y _ _ => congrFun eq y) x hx)

end Wave

/-! ## Feedback for waves -/

open Micro

lemma crate_jet [FiniteDimensional ℝ E] [TorBoxAPI] [DilationAPI]
    (L : Cloak n) (h : (n : ℝ) / 2 < k) :
    ∃ C ≥ 0, ∀ {u : V n → E} {m}, Good L 1 u →
      crate L k (jet u) m → crate L (k+1) u (C*m) := by
  let A (x : V n) : Endo (Data1 n E) :=
    .prod (.fst ℝ _ _) (.pi fun i => (ContinuousLinearMap.proj i).comp (.snd ℝ _ _) -
      rpd i L.p x • .fst ℝ _ _)
  have hA : Tame k A := .clm fun p => .pair (.const p.1)
    (.pi fun i => (.sub (.const (p.2 i)) ((L.tame i).smul (.const p.1))))
  obtain ⟨D,hD,hD'⟩ := hA.link (SobProd.self h)
  obtain ⟨C,hC,hC'⟩ := of_rpd_bound (n := n) (E := E) k
  refine ⟨C * D, mul_nonneg hC.le hD, fun {u m} hu hm => ?_⟩
  have he : jet (L.peel u) = fun x => A x (L.peel (jet u) x) := by
    refine funext fun x => Prod.ext rfl (funext fun i => ?_)
    change rpd i (L.peel u) x = L.peel (rpd i u) x - rpd i L.p x • L.peel u x
    rw [L.twist_D i hu.peel.d, add_sub_cancel_right]
  have hj : LocBall (sob k) (jet (L.peel u)) (D*m) := by rw [he]; exact hD' hm
  obtain ⟨hv,hp⟩ := loc_prod_exact.mp hj
  rw [mul_assoc]
  exact hC' (Good.plain.mpr hu).isCd hv (loc_pi_exact.mp hp).2

lemma crate_zero {t m} (h : crate L t u m) : u 0 = 0 :=
  L.peel_ker.mp (crate_ball.mp h).at_zero

namespace Wave

/-- Admissible feedback from the wave variable. Low cost measured using
the physically differentiated first jet as input, in the indicated
weight. High estimate gains over order one; its size does not matter. -/
structure Load (r : Reach n) (L : Cloak n) (k s : ℕ) (cost : ℝ)
    (T : (V n → E) → V n → E) : Prop where
  sub : ∀ {u v}, Good L s u → Good L s v → T (u - v) = T u - T v
  keeps : ∀ {u}, Good L s u → r.Keeps u → r.Keeps (T u)
  gain : ∃ t > (k : ℝ), Link (crate L (k+1)) (crate L t) T
  low : ∀ {u m}, Good L s u → r.Keeps u → crate L 0 (jet u) m →
    crate L 0 (T u) (cost*m)

/-- Can solve in that weight for supported smooth forcing,
even with that budget for feedback. -/
def Float (W : Wave n E) (r : Reach n) (L : Cloak n) (k s : ℕ) (cost : ℝ) : Prop :=
  ∀ T, Load r L k s cost T →
    ∀ f, Good L k f → r.Keeps f →
    ∃ u, Good L s u ∧ r.Keeps u ∧ W.op u - T u = f

variable {W : Wave n E} [FiniteDimensional ℝ E] [TorBoxAPI] [DilationAPI]

lemma to_float {cost} (h : (W.sys r).Reactive (W.input r) r L k cost)
    (hc : W.Clean r L) (hk : (s : ℝ) + n/2 < k) (hs : 2 ≤ s) :
    W.Float r L k s cost := by
  intro T hT f hf hr
  let S := (W.sys r).Active (W.input r) r L k
  let neg y := -T (body y)
  have hg {y} (hy : S y) : Good L s (body y) := (of_crate hk hy.1).fst
  have keep {y} (hy : S y) : r.Keeps (body y) :=
    fun x hx => congrArg Prod.fst (hy.2.1 x hx)
  have ey {y} (hy : S y) : jet (body y) = y :=
    (hc y (of_crate hk hy.1).low hy.2.1 _ hy.2.2.choose_spec).1
  have fb : Feedback r L k cost S neg := by
    constructor
    · intro y z hy hz
      change - T (body y - body z) = - T (body y) - - T (body z)
      rw [hT.sub (hg hy) (hg hz)]
      abel
    · intro y hy x hx
      change - T (body y) x = 0
      rw [hT.keeps (hg hy) (keep hy) x hx, neg_zero]
    · obtain ⟨t,ht,D,hD,hD'⟩ := hT.gain
      obtain ⟨M,hM,hM'⟩ := crate_jet (E := E) L (k := k)
        (by rarith [hk, Nat.cast_nonneg (α := ℝ) s])
      refine ⟨t, ht, D*M, mul_nonneg hD hM, fun {y m} hy hm => ?_⟩
      rw [mul_assoc]
      exact (crate_valid _ _).neg (hD' (hM' (hg hy).low (by rwa [ey hy])))
    · exact fun hy hm => (crate_valid _ _).neg (hT.low (hg hy) (keep hy) (by rwa [ey hy]))
  obtain ⟨y,⟨m,hm⟩,hs',he⟩ := h neg fb f hr (hf.crateMem le_rfl)
  have hy : S y := ⟨⟨_,hm⟩,hs',_,he⟩
  have hz := crate_zero (fb.low hy (crate_lower (Nat.cast_nonneg k) hm))
  refine ⟨_,hg hy,keep hy,?_⟩
  rw [(hc y (of_crate hk hy.1).low hs' _ he).2 (by rw [Pi.sub_apply, hf.az, hz, sub_zero])]
  rw [show neg y = - T (body y) from rfl, sub_neg_eq_add, add_sub_cancel_right]

theorem Sound.float [Nonempty (Fin n)] (h : W.Sound k) (hp : W.Time r)
    (hk : (s : ℝ) + n/2 < k) (hs : 2 ≤ s) :
    ∀ᶠ d in atTop, ∀ cost, ∀ᶠ a in atTop, W.Float r (r.hood d a) k s cost := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hk' : 2 ≤ k := by
    exact_mod_cast (by rarith [hs',hk,Nat.cast_nonneg (α := ℝ) n] : (2:ℝ) ≤ k)
  filter_upwards [(h.sys hp).reactive (by rarith [hs', hk]) hp.sys (h.input r)] with d hd cost
  filter_upwards [hd cost, h.down.clean hp] with a ha hc
  exact to_float ha (hc _ (r.same d a)) hk hs

end Wave

/-! ## Radial solver, also for a wave coupled to a first-order system
through lower-order terms -/

def radial (n : ℕ) : Reach n := ⟨_, Tame.const 1⟩

lemma radial_e (x : V n) : (radial n).e x = dir x := by
  funext i
  change rpd i (fun _ => (1:ℝ)) x + 1 * dir x i = _
  rw [D_const, one_mul, zero_add]

lemma radial_keeps {α : Type} [Zero α] (f : V n → α) : (radial n).Keeps f :=
  fun _ h => (zero_le_one.not_gt h).elim

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Sys.Sound.radial_solve [TorBoxAPI] [DilationAPI] [Nonempty (Fin n)]
    {P : Sys n E} {b : Pairing E} (h : P.Sound b k) (hp : P.Time (radial n) b)
    (hk : (s : ℝ) + n/2 < k) (hs : 1 ≤ s) :
    ∀ᶠ a in atTop, ∀ f, Good (Cloak.power a) k f →
      ∃ u, Good (Cloak.power a) s u ∧ P.op u = f := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨d,hd⟩ := (h.ready (by rarith [hs',hk]) hp).exists
  filter_upwards [hd 1 one_pos] with a ha f hf
  obtain ⟨_,_,solve⟩ := ha.solves
  have e := (radial n).same d a
  obtain ⟨_,hf'⟩ := (hf.same e.symm).crateMem le_rfl
  obtain ⟨_,he,_,hu⟩ := solve (radial_keeps _) hf'
  exact ⟨_, (of_crate hk ⟨_,hu⟩).same e, he⟩

lemma Cloak.Same.refl (L : Cloak n) : L.Same L :=
  fun _ => Tame.zero.congr fun _ _ => (sub_self _).symm

namespace Wave

theorem Sound.joint_solve [TorBoxAPI] [DilationAPI] [Nonempty (Fin n)]
    {W : Wave n E} {P : Sys n F} {b : Pairing F}
    {N : V n → (Data1 n E × F) →L[ℝ] E × F}
    (h : W.Sound k) (hp : W.Time (radial n))
    (p : P.Sound b k) (pt : P.Time (radial n) b) (hn : Tame k N)
    (hk : (s : ℝ) + n/2 < k) (hs : 2 ≤ s) :
    ∀ᶠ a in atTop, ∀ f, Good (Cloak.power a) k f →
      ∃ u v, Good (Cloak.power a) s u ∧ Good (Cloak.power a) s v ∧
        ∀ x, (W.op u x, P.op v x) + N x (jet u x, v x) = f x := by
  have hk' : s ≤ k := by
    exact_mod_cast (by rarith [hk,Nat.cast_nonneg (α := ℝ) n] : (s:ℝ) ≤ k)
  let r := radial n
  let I x := (W.input r x).prodMap (.id ℝ F)
  let M x := (I x).comp (N x)
  have hi : Tame k I :=
    .clm fun q => ((h.input r).app (.const q.1)).pair (.const q.2)
  have hm : Tame k M :=
    .clm fun q => hi.app (hn.app (.const q))
  filter_upwards [((h.sys hp).join p hm).radial_solve (hp.sys.join M pt) hk (by omega),
    h.down.clean hp] with a ha hc f hf
  obtain ⟨z,hz,he⟩ := ha _ (hf.act hi)
  let y x := (z x).1
  let v x := (z x).2
  let q x := f x - N x (z x)
  have eq x : ((W.sys r).op y x, P.op v x) = I x (q x) := by
    have e := congrFun he x
    rw [Sys.join_op _ _ _ hz.d] at e
    rw [show q x = f x - N x (z x) from rfl, map_sub]
    exact eq_sub_of_add_eq e
  have hq : Good (Cloak.power a) s q := hf.low.sub (hz.act hn.low)
  obtain ⟨ey,hw⟩ := hc _ (.refl _) y hz.low.fst (radial_keeps y) (fun x => (q x).1)
    (funext fun x => congrArg Prod.fst (eq x))
  refine ⟨body y,v,hz.fst.fst,hz.snd,fun x => ?_⟩
  rw [ey]
  have ev : P.op v x = (I x (q x)).2 := congrArg Prod.snd (eq x)
  exact eq_sub_iff_add_eq.mp (show (W.op (body y) x, P.op v x) = q x from
    Prod.ext (congrFun (hw hq.fst.az) x) ev)

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal
