module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Dyadic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough.Separation

/-!
# A pointwise envelope form of the Moser argument

Take an energy order n and spatial scales N, derivative cost L and a top Sobolev
budget X (all ≥1, L≲N).

Estimate products of differentiated slot fields using `Stack`. At level k and moment m,
the field has pointwise cost

```
aᵐ (N r)ᵏ
```

at a test scale (`Lens`). Here 1 ≲ a ≲ L, 1 ≤ r, and either r ≲ 1 (coarse) or L ≲ a (fine).
We require the cost only when some L² envelope h of cost X satisfies h(x) ≲ a·r^w,
where w=max(n,1). Thus on calibrating the scale at any given point to make that
condition barely true, we get an L² cost Nᵏ L^(m−1) X for k≤n,m≥1.

Levels and moments add under products, and spatial derivatives raise the level.
`Button.commutator` pays for commuting derivatives through coefficients that
satisfy the stronger bounds of `Button`.

We also give a payment mechanism for building the stack estimates themselves.
Our test scales use r=d^w, d a dyadic scale ≥1. To get moment 1 we may use a
low-frequency approximation chosen at that scale, with

* sup cost L·(Nr)^k;
* error in L² costing X·N^k / r^(w−k), with an extra summable gain 1/d.

Include in h the weighted sum of all errors. Pay them pointwise by the scale test;
thus a small gain in approximability ensures the product estimate.

See `stamp_top`, `stamp_zero`, `stamp_high`; `Stack.bi`, `Stack.array`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Moser

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll

section

open Micro Ultra
open scoped FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Fabric (E : Type) := V 3 → E

abbrev Sq (f : Hy (Fabric E)) (A : Hy ℝ) :=
  GBound sharp.Bound (torGauge 1) f A

variable {f : Hy (Fabric E)} {A B : Hy ℝ}

lemma Sq.plus {g : Hy (Fabric E)} (h : Sq f A) (k : Sq g A) : Sq (f + g) A :=
  (torGauge_evValid _).add h k

lemma Sq.smul (h : Sq f A) (c : Hy ℝ) : Sq (c • f) (c * A) :=
  (torGauge_evValid _).smul .rfl h

lemma Sq.one : Sq (fun _ => (1 : ℝ)) 1 :=
  ⟨1, .of_forall (torBall_of_bound (fun _ _ => rfl) continuous_const (fun _ => (norm_one).le)), .rfl⟩

lemma Sq.norm [FiniteDimensional ℝ E] (h : Sq f A) :
    Sq (fun x => ‖f x‖) A :=
  let ⟨_, hv, hr⟩ := h
  ⟨_, hv.mono (fun g => TorBall.one_norm g), Budget.Bound.mul_left (.const _) hr⟩

lemma Sq.dom {g : Hy (Fabric ℝ)} (hg : Sq g A)
    (hp : Ev (TPer f)) (hc : Ev (Continuous f))
    (h : ∀ x : Hy (V 3), ‖f x‖ ≲[sharp] g x) : Sq f A := by
  obtain ⟨c, co, cp, ch⟩ := sharp.uniform (fun _ => True)
    (fun x => ‖f x‖) g fun x _ => h x
  obtain ⟨r, hr, ra⟩ := hg.smul c
  refine ⟨r, ?_, ra.trans (.mul_left ?_ .rfl)⟩
  · exact filter_all _i => TorBall.one_dom_real ¡hr ¡hp ¡hc (fun x => by
      change _ ≤ ‖c • g x‖
      rw [norm_smul, Real.norm_of_nonneg (¡cp).le]
      exact (le_abs_self _).trans ((¡ch) x trivial))
  · exact sharp.bound_one.mpr co

structure Loom where
  n : ℕ
  N : Hy ℝ
  X : Hy ℝ
  L : Hy ℝ
  oneN : Ev (1 ≤ N)
  oneX : Ev (1 ≤ X)
  oneL : Ev (1 ≤ L)
  safe : L ≲[sharp] N

def Loom.w (s : Loom) : ℕ := max s.n 1

def dy (j : ℕ) : ℝ := 2^j
lemma one_dy (j : ℕ) : 1 ≤ dy j := one_le_pow₀ (by norm_num)

structure Lens (s : Loom) where
  x : Hy (V 3)
  j : Hy ℕ
  a : Hy ℝ
  one : 1 ≲[sharp] a
  up : a ≲[sharp] s.L
  fine : dy j ≲[sharp] 1 ∨ s.L ≲[sharp] a

variable {s : Loom}

def Lens.r (v : Lens s) : Hy ℝ := dy v.j ^ s.w

def Lens.rate (v : Lens s) : Hy ℝ := v.a * v.r ^ s.w

lemma from_one (h : Ev (1 ≤ A)) : 1 ≲[sharp] A :=
  .of_le (.of_forall zero_le_one) h

lemma Lens.r_one (v : Lens s) : 1 ≲[sharp] v.r :=
  from_one (.of_forall (one_le_pow₀ (one_dy _)))

/-- A test for envelopes. -/
def Often (s : Loom) (P : Lens s → Prop) : Prop :=
  ∃ h : Hy (Fabric ℝ), Sq h s.X ∧
    ∀ v : Lens s, h v.x ≲[sharp] v.rate → P v

variable {P Q : Lens s → Prop}

lemma Often.all (h : ∀ v, P v) : Often s P :=
  ⟨_, Sq.one.trans (from_one s.oneX), fun v _ => h v⟩

lemma Often.mono (h : Often s P) (p : ∀ v, P v → Q v) : Often s Q :=
  let ⟨f, hf, h⟩ := h
  ⟨f, hf, fun v g => p v (h v g)⟩

lemma Often.and (h : Often s P) (g : Often s Q) : Often s (fun v => P v ∧ Q v) :=
  let ⟨_, hp, h⟩ := h
  let ⟨_, hq, g⟩ := g
  ⟨_, hp.norm.plus hq.norm, fun v b =>
    ⟨h v (.trans (.of_abs_le (.of_forall ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_abs_self _)))) b),
     g v (.trans (.of_abs_le (.of_forall ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_abs_self _)))) b)⟩⟩

lemma calibrate (s : Loom) (ht : Ev (1 ≤ A)) :
    ∃ (j : Hy ℕ) (a : Hy ℝ), 1 ≲[sharp] a ∧ a ≲[sharp] s.L ∧
      (dy j ≲[sharp] 1 ∨ s.L ≲[sharp] a) ∧ a * (dy j ^ s.w)^s.w ≐[sharp] A := by
  rcases ev_or.mp (show Ev (A ≤ s.L ∨ s.L ≤ A) from .of_forall (le_total ..)) with h|h
  · refine ⟨0, A, from_one ht, .of_le (ht.mono fun x => zero_le_one.trans x) h,
      .inl (.const _), ?_⟩
    simp only [dy, pow_zero, one_pow, mul_one]
    exact ⟨.rfl, .rfl⟩
  let b : ℝ := (2 ^ s.w)^s.w
  have hp : s.w ≠ 0 := by unfold Loom.w; omega
  have hb : 1 < b := one_lt_pow₀ (one_lt_pow₀ (by norm_num) hp) hp
  have ex : Ev (∃ j : ℕ, b^j ≤ A / s.L ∧ A / s.L < b^(j+1)) :=
    filter_all _i => exists_nat_pow_near ((one_le_div
      (zero_lt_one.trans_le ¡s.oneL)).mpr ¡h) hb
  obtain ⟨j, hj⟩ := ev_exists.mp ex
  have nz : Ev (0 < s.L) := s.oneL.mono fun x => zero_lt_one.trans_le x
  refine ⟨j, s.L, from_one s.oneL, .rfl, .inr .rfl, ?_⟩
  have e (j : ℕ) : (dy j ^ s.w)^s.w = b^j := by
    simp only [b, dy, ← pow_mul]; congr 1; ring
  simp only [e]
  constructor
  · refine .of_le (nz.mono fun p => mul_nonneg p.le (pow_nonneg (zero_le_one.trans hb.le) _)) ?_
    exact filter_all _i => (le_div_iff₀' ¡nz).mp (¡hj).1
  · refine .trans (.of_le (ht.mono fun x => zero_le_one.trans x) ?_) (.mul_right .rfl (.const b))
    exact filter_all _i => by
      rw [mul_assoc, ← pow_succ]
      exact (div_le_iff₀' ¡nz).mp (¡hj).2.le

lemma Often.redeem
    (h : Often s (fun v => ‖f v.x‖ ≲[sharp] A * v.rate))
    (hp : Ev (TPer f)) (hc : Ev (Continuous f)) :
    Sq f (A * s.X) := by
  obtain ⟨g, hg, h⟩ := h
  have one : Sq (fun _ => (1 : ℝ)) s.X := Sq.one.trans (from_one s.oneX)
  refine ((one.plus hg.norm).smul A).dom hp hc fun x => ?_
  obtain ⟨j, a, h1, h2, h3, h4⟩ := calibrate s (show Ev (1 ≤ 1 + ‖g x‖) from
    .of_forall (le_add_of_nonneg_right (norm_nonneg _)))
  let v : Lens s := ⟨x, j, a, h1, h2, h3⟩
  have gx : g x ≲[sharp] v.rate :=
    .trans (.of_abs_le (.of_forall ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))))
      h4.2
  exact (h v gx).trans (.mul .rfl h4.1)

def Stamp (s : Loom) (k m : ℕ) (f : Hy (Fabric E)) :=
  Often s (fun v => ‖f v.x‖ ≲[sharp] v.a^m * (s.N * v.r)^k)

lemma higherPower (h : 1 ≲[sharp] A) {k i : ℕ} (hle : k ≤ i) :
    A^k ≲[sharp] A^i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa only [pow_add, one_pow, mul_one] using
    (show A^k ≲[sharp] A^k from .rfl).mul (h.pow j)

variable {k m : ℕ}

lemma Stamp.sq (h : Stamp s k (m+1) f)
    (hp : Ev (TPer f)) (hc : Ev (Continuous f)) (hk : k ≤ s.n) :
    Sq f (s.N^k * s.L^m * s.X) := by
  refine Often.redeem (h.mono fun v p => p.trans ?_) hp hc
  have a := v.up.pow m
  have r := higherPower v.r_one (hk.trans (le_max_left _ 1))
  change v.r ^ k ≲[sharp] v.r ^ s.w at r
  simp only [Lens.rate, pow_succ, mul_pow]
  refine .trans ((a.mul .rfl).mul (.mul .rfl r)) (.of_ev_eq (.of_forall ?_))
  intro; ring

/-! ## Paying the stamps by dyadic approximation -/

section Payment

variable [FiniteDimensional ℝ E]

lemma often_sq (s : Loom) (h : Sq f (A * s.X)) (nz : Ev (A ≠ 0)) :
    Often s (fun v => ‖f v.x‖ ≲[sharp] A * v.rate) := by
  refine ⟨_, (h.norm.smul A⁻¹).trans (.of_ev_eq ?_), fun v g => ?_⟩
  · exact nz.mono (fun g => inv_mul_cancel_left₀ g _)
  · refine .trans (.of_ev_eq ?_) (.mul .rfl g)
    exact filter_all _i => (mul_inv_cancel_left₀ ¡nz _).symm

lemma often_pool (s : Loom) {e : Hy (ℕ → Fabric E)} {c : Hy (ℕ → ℝ)}
    (h : ∀ j : Hy ℕ, Sq (e j) (c j * s.X / 2^j))
    (cut : Ev (∃ J, ∀ j ≥ J, e j = 0))
    (pos : Ev (∀ j, 0 < c j)) :
    Often s (fun v => ‖e v.j v.x‖ ≲[sharp] c v.j * v.rate) := by
  obtain ⟨J, hJ⟩ := ev_exists.mp cut
  let g : Hy (ℕ → Fabric ℝ) := fun k => ∑ j ∈ Finset.range k, (c j)⁻¹ • (fun x => ‖e j x‖)
  have pay : Sq (g J - g 0) (2 * s.X) := by
    refine Rough.tail_cost (torGauge_evValid _) (f := g) (fun j => ?_) J
    simp only [g, Finset.sum_range_succ, add_sub_cancel_left]
    refine ((h j).norm.smul _).trans (.of_ev_eq ?_)
    filter_upwards [pos] with i p
    have := p j
    rw [pow_succ]
    field_simp
  refine ⟨_, pay.trans (.mul_left (.const _) .rfl), fun v hv => ?_⟩
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.mul .rfl hv)
  filter_upwards [pos, hJ] with i p hk
  simp only [g, Finset.range_zero, Finset.sum_empty, sub_zero, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← inv_mul_le_iff₀ (p _)]
  have nn (j) : 0 ≤ (c j)⁻¹ * ‖e j v.x‖ :=
    mul_nonneg (inv_pos.mpr (p j)).le (norm_nonneg _)
  by_cases hlt : v.j < J
  · exact Finset.single_le_sum (fun j _ => nn j) (Finset.mem_range.mpr hlt)
  · conv_lhs => rw [hk _ (le_of_not_gt hlt), Pi.zero_apply, norm_zero, mul_zero]
    exact Finset.sum_nonneg (fun j _ => nn j)

lemma often_base (h : Sq f (s.N^k * s.X)) :
    Often s (fun v => ‖f v.x‖ ≲[sharp] s.N^k * v.rate) :=
  often_sq s h (s.oneN.mono fun h => pow_ne_zero _ (zero_lt_one.trans_le h).ne')

lemma stamp_top (h : Sq f (s.N^s.w * s.X)) :
    Stamp s s.w 1 f :=
  (often_base h).mono fun v hv => hv.trans (.of_ev_eq (.of_forall (by
    intro; rw [Lens.rate, pow_one, mul_pow]; ring)))

lemma coarse_rate (v : Lens s) (g : dy v.j ≲[sharp] 1) (k : ℕ) :
    s.N^k * v.rate ≲[sharp] v.a * (s.N * v.r)^k := by
  have r : v.r ≲[sharp] 1 := by simpa [Lens.r] using g.pow s.w
  have h : v.r^s.w ≲[sharp] v.r^k := by
    have i : v.r^s.w ≲[sharp] 1 := by simpa using r.pow s.w
    simpa using i.trans (by simpa using v.r_one.pow k : 1 ≲[sharp] v.r^k)
  refine .trans (.mul .rfl (.mul .rfl h)) (.of_ev_eq (.of_forall ?_))
  intro; rw [mul_pow]; ring

lemma stamp_zero (h : Sq f s.X) (g : ∀ x : Hy (V 3), ‖f x‖ ≲[sharp] s.L) :
    Stamp s 0 1 f := by
  refine (often_base (k := 0) (s := s) (by simpa using h)).mono fun v p => ?_
  simp only [pow_one]
  rcases v.fine with r|z
  · exact p.trans (coarse_rate v r 0)
  · simpa using (g v.x).trans z

def Loom.speed (s : Loom) (j : ℕ) : ℝ := dy j ^ s.w

lemma stamp_high {lo : Hy (ℕ → Fabric E)} (hk : k ≤ s.w)
    (h : Sq f (s.N^k * s.X))
    (approx : ∀ j : Hy ℕ, ∀ x : Hy (V 3), ‖lo j x‖ ≲[sharp] s.L * (s.N * s.speed j)^k)
    (error : ∀ j : Hy ℕ,
      Sq (f - lo j) (s.N^k / (s.speed j)^(s.w-k) * s.X / 2^j))
    (cut : Ev (∃ J, ∀ j ≥ J, lo j = f)) :
    Stamp s k 1 f := by
  have pos (j) : 0 < s.speed j := pow_pos (zero_lt_one.trans_le (one_dy j)) _
  have p := often_pool s (e := fun j => f - lo j)
    (c := fun j => s.N^k / (s.speed j)^(s.w-k)) error
    (cut.mono (fun ⟨J,h⟩ => ⟨J, fun j g => sub_eq_zero.mpr (h j g).symm⟩))
    (s.oneN.mono fun h j =>
      div_pos (pow_pos (zero_lt_one.trans_le h) _) (pow_pos (pos j) _))
  refine ((often_base h).and p).mono fun v q => ?_
  simp only [pow_one]
  rcases v.fine with r|z
  · exact q.1.trans (coarse_rate v r k)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (norm_le_norm_sub_add _ (lo v.j v.x)))) (.add (q.2.trans (.of_ev_eq (.of_forall ?_)))
      ((approx _ _).trans (.mul z .rfl)))
  intro
  change s.N^k / v.r^(s.w-k) * (v.a * v.r^s.w) = _
  have pr : 0 < v.r := pos v.j
  rw [mul_pow, pow_sub₀ _ pr.ne' hk]
  field_simp

end Payment

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : Hy (Fabric E)} {d : Hy (Fabric F)} {j i l : ℕ}

namespace Stamp
omit [NormedSpace ℝ E]

lemma congr (h : Stamp s k m f) (e : Ev (f = g)) : Stamp s k m g :=
  h.mono fun _ p => Budget.Bound.trans
    (.of_ev_eq (e.mono fun e => congrArg (‖·‖) (congrFun e.symm _))) p

lemma add (h : Stamp s k m f) (q : Stamp s k m g) : Stamp s k m (f + g) :=
  (h.and q).mono fun _ t => Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (t.1.add t.2)

lemma zero : Stamp s k m (0 : Hy (Fabric E)) :=
  Often.all fun _ => Budget.Bound.trans (.of_ev_eq (.of_forall (norm_zero))) .zero

lemma const (z : E) : Stamp s 0 0 (fun _ => z) :=
  Often.all fun _ => by simp only [pow_zero, mul_one]; exact .const _

lemma moment (h : Stamp s k m f) (hle : m ≤ i) : Stamp s k i f :=
  h.mono fun v p => p.trans (.mul (higherPower v.one hle) .rfl)

lemma trade (h : Stamp s k 1 f) : Stamp s (k+1) 0 f := by
  refine h.mono fun v p => ?_
  simp only [pow_zero, one_mul, pow_succ']
  simp only [pow_one] at p
  refine p.trans (.mul ((v.up.trans s.safe).trans ?_) .rfl)
  simpa only [mul_one] using Budget.Bound.mul (Budget.Bound.refl s.N) v.r_one

end Stamp

lemma Stamp.map (h : Stamp s k m f) (T : E →L[ℝ] F) : Stamp s k m (T ∘ f) :=
  h.mono fun _ p => Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (T.le_opNorm _)))
    (.mul_left (.const _) p)

lemma Stamp.bi (h : Stamp s k m f) (q : Stamp s i l d) (T : E →L[ℝ] F →L[ℝ] G) :
    Stamp s (k+i) (m+l) (fun x => T (f x) (d x)) := by
  refine (h.and q).mono fun _ p => Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (T.le_opNorm₂ ..))) ?_
  refine ((Budget.Bound.mul_left (.const _) p.1).mul p.2).trans (.of_ev_eq (.of_forall ?_))
  intro; rw [pow_add, pow_add, mul_mul_mul_comm]

structure Stack (s : Loom) (j k m : ℕ) (f : Hy (Fabric E)) : Prop where
  nice : NicePer f
  stamp (l : List (Fin 3)) : k + l.length ≤ j → Stamp s (k + l.length) m (pds l f)

lemma nice_diff (h : NicePer f) : Ev (Differentiable ℝ f) :=
  (h.smooth 1).mono fun h => h.differentiable (by simp)

lemma nice_pds_add (h : NicePer f) (q : NicePer g) (l) :
    Ev (pds l (f + g) = pds l f + pds l g) :=
  filter_all _i => funext fun _ => pds_add
    (¡(h.smooth l.length)).contDiffAt (¡(q.smooth l.length)).contDiffAt

namespace Stack

lemma congr (h : Stack s j k m f) (e : Ev (f = g)) : Stack s j k m g where
  nice := h.nice.congr e
  stamp l c := (h.stamp l c).congr (e.mono (fun e => congrArg (pds l) e))

lemma add (h : Stack s j k m f) (q : Stack s j k m g) :
    Stack s j k m (f+g) where
  nice := h.nice.add q.nice
  stamp l c := ((h.stamp l c).add (q.stamp l c)).congr
    ((nice_pds_add h.nice q.nice l).mono Eq.symm)

lemma map (h : Stack s j k m f) (T : E →L[ℝ] F) : Stack s j k m (T ∘ f) where
  nice := h.nice.map T
  stamp l c := ((h.stamp l c).map T).congr (filter_all _i => funext fun _ =>
    (pds_clm_comp T (¡(h.nice.smooth l.length)).contDiffAt).symm)

lemma zero : Stack s j k m (0 : Hy (Fabric E)) where
  nice := nicePer_zero
  stamp _ _ := Stamp.zero.congr (.of_forall (funext fun _ => pds_zero.symm))

lemma const (z : E) : Stack s j 0 0 (fun _ => z) where
  nice := ⟨.of_forall (fun _ _ => rfl), fun _ => .of_forall contDiff_const⟩
  stamp l _ := by
    by_cases hl : l = []
    · subst l; simpa only [pds_nil] using! Stamp.const z
    · exact Stamp.zero.congr (.of_forall (funext fun _ => (pds_const hl z).symm))

lemma base (h : Stack s j k m f) (hle : k ≤ j) :
    Stamp s k m f := by simpa only [pds_nil] using! h.stamp [] hle

lemma through (h : Stack s j k m f) (hle : i ≤ j) : Stack s i k m f :=
  ⟨h.nice, fun l hl => h.stamp l (hl.trans hle)⟩

lemma moment (h : Stack s j k m f) (hle : m ≤ i) : Stack s j k i f :=
  ⟨h.nice, fun l hl => (h.stamp l hl).moment hle⟩

lemma trade (h : Stack s j k 1 f) : Stack s (j+1) (k+1) 0 f where
  nice := h.nice
  stamp l hl := by
    rw [add_right_comm]
    exact (h.stamp l (by omega)).trade

lemma partials (h : Stack s j k m f) (l) :
    Stack s j (k+l.length) m (pds l f) where
  nice := h.nice.pds _
  stamp r c := by
    simpa only [pds_append, List.length_append, add_assoc, Nat.add_comm r.length l.length]
      using h.stamp (r++l) (by rw [List.length_append]; omega)

lemma step (h : Stack s j k m f) (a) : Stack s j (k+1) m (pd a f) := by
  simpa only [pds_cons, pds_nil] using! h.partials [a]

lemma via_step (hf : NicePer f) (base : k ≤ j → Stamp s k m f)
    (step : k < j → ∀ a, Stack s j (k+1) m (pd a f)) :
    Stack s j k m f where
  nice := hf
  stamp l c := by
    cases l using List.reverseRecOn with
    | nil => simpa only [pds_nil] using! base c
    | append_singleton l a =>
      simp only [List.length_append, List.length_singleton] at c ⊢
      simp only [pds_append, pds_cons, pds_nil]
      rw [add_comm _ 1, ← add_assoc]
      exact (step (by omega) a).stamp l (by omega)

lemma bi (h : Stack s j k m f) (q : Stack s j i l d) (T : E →L[ℝ] F →L[ℝ] G) :
    Stack s j (k+i) (m+l) (fun x => T (f x) (d x)) := by
  suffices ∀ n : ℕ, j ≤ k + i + n → Stack s j (k+i) (m+l) (fun x => T (f x) (d x))
    from this j (by omega)
  intro n
  induction n generalizing f d k i with
  | zero =>
    intro hn
    exact via_step (h.nice.bilinear q.nice T)
      (fun c => (h.base (by omega)).bi (q.base (by omega)) T) (by intro; omega)
  | succ n ih =>
    intro hn
    refine via_step (h.nice.bilinear q.nice T)
      (fun c => (h.base (by omega)).bi (q.base (by omega)) T) (fun _ a => ?_)
    have hg := ih (h.step a) q (by omega)
    have g := ih h (q.step a) (by omega)
    rw [add_right_comm k 1] at hg
    rw [← add_assoc] at g
    exact (hg.add g).congr (filter_all _i => funext fun x =>
      (pd_bilinear T ((¡(nice_diff h.nice)) x) ((¡(nice_diff q.nice)) x)).symm)

lemma pair (h : Stack s j k m f) (q : Stack s j k m d) :
    Stack s j k m (fun x => (f x, d x)) :=
  ((h.map (ContinuousLinearMap.inl ℝ E F)).add
    (q.map (ContinuousLinearMap.inr ℝ E F))).congr
      (.of_forall (funext fun _ => Prod.ext (add_zero _) (zero_add _)))

lemma sob_cost (h : Stack s s.n k m f) (hm : m ≤ 2) (v : ℕ) (hv : k + v ≤ s.n) :
    GBound sharp.Bound (torGauge (sob v)) f (s.N^s.n * (s.L*s.X)) := by
  induction v generalizing f k with
  | zero =>
    simp only [Nat.cast_zero, sob_zero]
    have g : Stamp s k (1+1) f := (h.base hv).moment hm
    refine (g.sq h.nice.per h.nice.continuous hv).trans ?_
    simp only [pow_one, mul_assoc]
    exact (higherPower (from_one s.oneN) hv).mul .rfl
  | succ v ih =>
    rw [Nat.cast_succ]
    exact (ih h (by omega)).tor_pd_up (by simpa using h.nice.smooth 1)
      (fun i => ih (h.step i) (by omega))

lemma array {I : Type} [Fintype I] {a : Hy (Fabric (I → ℂ))}
    (h : Stack s s.n k m a) (hm : m ≤ 2) (v : ℕ) (hv : k + v ≤ s.n) :
    OBall sharp (vsob v) (vanalyze a) (s.N^s.n * (s.L*s.X)) :=
  (h.sob_cost hm v hv).tor_vanalyze

end Stack

structure Button (s : Loom) (f : Hy (Fabric E)) : Prop where
  stack : Stack s s.n 0 0 f
  grad (i : Fin 3) : Stack s s.n 0 1 (pd i f)

/-- Product-rule remainder after the pure top term. Saves one full level. -/
lemma Button.commutator (h : Button s f) (q : Stack s s.n k 1 d)
    (T : E →L[ℝ] F →L[ℝ] G) (l : List (Fin 3)) :
    Stack s s.n (k+l.length-1) 2
      (pds l (fun x => T (f x) (d x)) - fun x => T (f x) (pds l d x)) := by
  induction l with
  | nil => simp only [pds_nil, sub_self]; exact .zero
  | cons a l ih =>
    have low : Stack s s.n (k+l.length) 2
        (pd a (pds l (fun x => T (f x) (d x)) - fun x => T (f x) (pds l d x))) := by
      by_cases hl : l = []
      · subst l
        simp only [pds_nil, sub_self]
        exact Stack.zero.congr (.of_forall (funext fun _ => pd_zero.symm))
      · have := List.length_pos_iff.mpr hl
        rw [← Nat.sub_add_cancel (show 1 ≤ k+l.length by omega)]
        exact ih.step a
    have high := (h.grad a).bi (q.partials l) T
    rw [zero_add] at high
    rw [List.length_cons, ← add_assoc, Nat.add_sub_cancel]
    refine (low.add high).congr ?_
    have left := nice_diff ((h.stack.bi q T).nice.pds l)
    have right := nice_diff (h.stack.bi (q.partials l) T).nice
    filter_upwards [left, right, nice_diff h.stack.nice, nice_diff (q.nice.pds l)] with _ L R A B
    funext x
    rw [Pi.add_apply, pd_sub (L x) (R x), pd_bilinear T (A x) (B x)]
    simp only [pds_cons, Pi.sub_apply]
    abel

end

/-!
# From LP profiles to the top commuted equation (Rf8)

Summing dyads using smooth symbol calculus gives direct estimates for the
-1,0,1 slots, including that the -1 slot is very small.

With additional top Sobolev bounds for the input we obtain a stack
estimate for each slot, by envelope approximation: the high portion
of the input is small in lower Sobolev norms, and the low portion satisfies
the improved pointwise estimates.

We then commute through the principal rows. With v+k=1 the output/input row
orders and n≥1 differentiations:

* commuting through the output slot gives an InkOp of order n−k; the
  pointwise product at level k has enough stack budget for this.
* commuting through input costs order k+n−1; or commuting through
  multiplication leaves a Stack remainder also at level k+n−1.
  High norms of the resulting products thus cost within budget (v derivatives).

`sewn` collects the result at a time slice with assumed Sobolev budgets
and rate L=(log N)^.8 (`lace`).
-/

open Micro Ultra
open scoped FastInstances

variable [Freq]
local notation "N" => Freq.N

def lace : Hy ℝ := Real.log N ^ (0.8 : ℝ)

lemma lace_one : Ev (1 ≤ lace) :=
  Freq.huge.log.one_lt.mono fun h => Real.one_le_rpow h.le (by norm_num)

lemma lace_positive : Ev (0 < lace) := lace_one.mono (zero_lt_one.trans_le ·)

lemma lace_slow [Later] : lace ≺[sharp] Real.log N := by
  unfold lace
  fgrow [log_large, log_pos]

lemma lace_safe : lace ≲[sharp] N :=
  Budget.Bound.of_le (lace_positive.mono le_of_lt) (filter_all _i =>
    (Real.rpow_le_self_of_one_le (¡Freq.huge.log.one_lt).le (by norm_num)).trans
      (Real.log_le_self (¡Freq.huge.pos).le))

omit [Freq] in
lemma by_eq {a b : Hy ℝ} (h : Ev (a = b)) : a ≲[sharp] b :=
  .of_abs_le (h.mono fun h => by rw [h])

omit [Freq] in
lemma power_sum (r : Hy ℝ) {s : ℝ} (hs : s < 0) :
    ∑ p ∈ powers r, p ^ s ≲[sharp] 1 := by
  have e (j : ℕ) : ((2 : ℝ)^j)^s = ((2:ℝ)^s)^j := by
    rw [← Real.rpow_natCast_mul zero_le_two, mul_comm, Real.rpow_mul_natCast zero_le_two]
  have h := hasSum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two s)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs)
  simp only [sum_powers, e]
  exact (Budget.Bound.of_le (.of_forall (Finset.sum_nonneg fun _ _ => by positivity))
    (.of_forall (h.summable.sum_le_tsum _ fun _ _ => by positivity))).trans (.const _)

lemma profile_sum (r a : Hy ℝ) :
    ∑ p ∈ powers r, |profile N p * a| ≲[sharp] lace * a := by
  have h : ∑ p ∈ powers r, profile N p ≲[sharp] lace := by
    simp_rw [profile, ← Finset.mul_sum, Finset.sum_add_distrib, ← Real.rpow_neg_one]
    exact Budget.Bound.rfl.mul_right ((power_sum _ (by norm_num)).add
      (wt_sum sharp _ Freq.huge.pos (by norm_num)))
  refine (by_eq ?_).trans (h.mul (Budget.Bound.refl a).abs)
  exact filter_all _i => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp := zero_lt_one.trans_le (one_le_of_mem_powers hp)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ profile N p from mul_nonneg
      (¡lace_positive).le (add_nonneg (by positivity) (inv_nonneg.mpr (wt_pos ¡Freq.huge.pos hp).le)))]

variable {I J : Type} [Fintype I] [Fintype J]

structure Card (K : Hy ℝ) (g : Hy (ℝ → ℝ)) (u : Hy (FSeq 3 I)) : Prop where
  large : Ev (1 ≤ K)
  supp : Ev (Supported (fball (3*K)) u)
  shape {p : Hy ℝ} : Ev (p ∈ powers (8*K)) →
    ∀ x : Hy (V 3), ‖vsynth (lpBand p u) x‖ ≲[sharp] profile N p * g p

variable {K : Hy ℝ} {u : Hy (FSeq 3 I)} {g : Hy (ℝ → ℝ)}

lemma Card.fin (h : Card K g u) : Ev (FinSupp u) :=
  h.supp.mono fun h => h.finSupp (finite_fball _)

variable [QTAPI] {T : Hy (FOp 3 I J)} {m : ℝ} {A : Hy ℝ}
variable {Pa : Paint} [Pa.Law]

lemma Card.weigh (h : Card K g u) (t : InkOp Pa sharp m T)
    (cost : ∀ p : Hy ℝ, Ev (1 ≤ p) → Ev (T (lpBand p u) ≠ 0) → p^m * g p ≲[sharp] A)
    (x : Hy (V 3)) : ‖vsynth (T u) x‖ ≲[sharp] lace * A := by
  refine (by_eq ?_).trans ((GRel.norm_hsum (R := sharp.Bound) (f := fun p => vsynth (T (lpBand p u)) x)
    (w := fun p => profile N p * A) ?_).trans (profile_sum (8*K) A))
  · exact filter_all _i => by
      rw [← Finset.sum_apply, ← map_sum, ← map_sum, sum_powers_lpBand_eq]
      · linarith only [¡h.large]
      · exact (¡h.supp).mono (fball_mono (by linarith only [¡h.large]))
  intro p hp
  have one := hp.mono fun h => one_le_of_mem_powers h
  by_cases z : Ev (T (lpBand p u) = 0)
  · exact (by_eq (b := 0) (z.mono fun h => by rw [h, map_zero, Pi.zero_apply, norm_zero])).trans
      .zero
  have core : Annular sharp p {k : Λ 3 | brk (freq k) ∈ Set.Icc (p/3) (3*p)} :=
    .of_bounds one .rfl .rfl (one.mono fun h _ g => ⟨le_trans (by linarith only [h]) g.1, g.2⟩)
  refine (t.sup_band one core (one.mono fun h => supported_lpBand h u) (h.shape hp) x).trans ?_
  simp_rw [mul_left_comm (_ ^ m)]
  exact .mul .rfl (cost p one (ev_not.mpr z))

abbrev Yarn (K : Hy ℝ) (u : Hy (FSeq 3 I)) :=
  Card K (fun p => (wt N p)⁻¹) u

omit [QTAPI] in
lemma long_rate {p : Hy ℝ} (hp : Ev (1 ≤ p)) :
    p * (wt N p)⁻¹ ≲[sharp] N :=
  .of_le (filter_all _i => mul_nonneg (zero_le_one.trans ¡hp) (inv_nonneg.mpr
    (wt_pos ¡Freq.huge.pos (zero_lt_one.trans_le ¡hp)).le))
    (filter_all _i => by
      rw [← div_eq_mul_inv, div_le_iff₀ (wt_pos ¡Freq.huge.pos (zero_lt_one.trans_le ¡hp)),
        mul_comm, ← div_le_iff₀ ¡Freq.huge.pos]
      exact div_le_wt (¡Freq.huge.pos).le (zero_le_one.trans ¡hp))

lemma Yarn.first (h : Yarn K u) (t : InkOp Pa sharp 1 T) (x : Hy (V 3)) :
    ‖vsynth (T u) x‖ ≲[sharp] lace * N :=
  h.weigh t (fun _ hp _ => by simpa only [Real.rpow_one] using long_rate hp) x

lemma Yarn.zero (h : Yarn K u) (t : InkOp Pa sharp 0 T) (x : Hy (V 3)) :
    ‖vsynth (T u) x‖ ≲[sharp] lace := by
  refine (h.weigh (A := 1) t ?_ x).trans (.mul_right .rfl .rfl)
  intro p hp _
  simp only [Real.rpow_zero, one_mul]
  have hw := wt_lower Freq.huge.pos (hp.mono (zero_lt_one.trans_le ·))
  exact .of_le (hw.mono fun h => inv_nonneg.mpr (zero_le_one.trans h))
    (hw.mono fun h => inv_le_one_of_one_le₀ h)

lemma Yarn.small (h : Yarn K u) (t : InkOp Pa sharp (-1) T) (x : Hy (V 3)) :
    ‖vsynth (T u) x‖ ≲[sharp] lace * N⁻¹ := by
  refine h.weigh t ?_ x
  intro p hp _
  simp only [Real.rpow_neg_one, ← mul_inv]
  have high : Ev (N ≤ p * wt N p) :=
    filter_all _i => by
      rw [mul_comm, ← div_le_iff₀ (zero_lt_one.trans_le ¡hp), wt_symm N]
      exact div_le_wt (zero_le_one.trans ¡hp) (¡Freq.huge.pos).le
  exact .of_le (filter_all _i => inv_nonneg.mpr ((¡Freq.huge.pos).le.trans ¡high))
    (filter_all _i => by simpa only [one_div] using one_div_le_one_div_of_le ¡Freq.huge.pos ¡high)

lemma Card.velocity (h : Card K (fun p => p) u) (t : InkOp Pa sharp (-1) T) (x : Hy (V 3)) :
    ‖vsynth (T u) x‖ ≲[sharp] lace := by
  refine (h.weigh (A := 1) t ?_ x).trans (.mul_right .rfl .rfl)
  intro p hp _
  exact by_eq (hp.mono fun h => by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le h))])

lemma Yarn.approx (h : Yarn K u) {j : ℕ} (t : InkOp Pa sharp (j+1) T)
    {q : Hy ℝ} (hq : Ev (1 ≤ q)) (x : Hy (V 3)) :
    ‖vsynth (T (lpLow q u)) x‖ ≲[sharp] lace * (q ^ j * N) := by
  refine h.weigh ((t.comp (.lpLow (from_one hq))).cong_order (add_zero _)) ?_ x
  intro p hp nz
  have pq : Ev (p ≤ 9 * q) := filter_all _i => by
    by_contra! lt
    apply ¡nz
    rw [LinearMap.comp_apply]
    suffices lpLow q (lpBand p u) = 0 by rw [this, map_zero]
    funext i
    by_cases hi : i ∈ fball (3*q)
    · apply (supported_lpBand ¡hp u).lpLow
      intro hz
      linarith only [hz.1, mem_fball.mp hi, lt]
    · exact supported_lpLow ¡hq _ i hi
  have cost : p ≲[sharp] q :=
    (Budget.Bound.of_le (hp.mono (zero_le_one.trans ·)) pq).trans (.mul_left (.const _) .rfl)
  refine (by_eq ?_).trans ((cost.pow j).mul (long_rate hp))
  exact hp.mono fun h => by
    rw [Real.rpow_add (zero_lt_one.trans_le h), Real.rpow_natCast, Real.rpow_one, mul_assoc]

section
omit [QTAPI]

variable {X : Indices} {s : Hy (Sys I X)} {Z : Hy ℝ} {y : Hy (ℝ → FSeq 3 I)}
variable (h : TopSetup s K Z y) {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc 0 Z))
include h

lemma cutoff_one : Ev (1 ≤ K) :=
  filter_all _i => (¡Freq.huge.one_lt).le.trans ¡h.cutoff

include ht

lemma fibers : Yarn K (y t) where
  large := cutoff_one h
  supp := filter_all _i => (¡h.supp) t ¡ht
  shape := fun hp => h.lp ht hp

lemma tangent (hp : Ev (0 < Z)) :
    Card K (fun p => p) (s.gal K t (y t)) where
  large := cutoff_one h
  supp := (cutoff_one h).mono fun g => by rw [Sys.gal]; exact supported_lpLow g _
  shape := fun g => h.lp_dt hp ht g

end

/-! ## Paying stamps for the slot fields -/

section
omit [Freq]

lemma ink_nice (t : InkOp Pa sharp m T) (hu : NiceSeq u) : NiceSeq (T u) :=
  hu.map fun s => ⟨_, (t.ord.bd s).maps⟩

lemma ink_charge (t : InkOp Pa sharp m T) (h : OBall sharp (vsob m) u A) :
    OBall sharp 1 (T u) A := by
  simpa only [one_mul, vsob_zero] using (t.ord.bd_le (zero_add _).le).ap h

lemma ink_sq (t : InkOp Pa sharp m T) (hu : NiceSeq u) (h : OBall sharp (vsob m) u A) :
    Sq (vsynth (T u)) A := by
  have n := ink_nice t hu
  have w := (ink_charge t h).congr (n.vanalyze_vsynth.mono fun h => h.symm)
  simp_rw [← vsob_zero] at w
  unfold Sq
  simpa only [sob_zero] using w.tor_vanalyze n.vsynth.per n.vsynth.continuous

omit [QTAPI] [Fintype I]

lemma gain_high {k n : ℕ} (hk : k ≤ n) {q : Hy ℝ} (hq : Ev (0 < q))
    (h : OBall sharp (vsob n) u A)
    (supp : Ev (Supported (fball q)ᶜ u)) :
    OBall sharp (vsob k) u ((q^(n-k))⁻¹ * A) := by
  refine h.dom_mul fun i => Budget.Bound.of_le
    (.of_forall (mul_nonneg ((vsob k).nonneg _) (norm_nonneg _))) ?_
  exact filter_all _i => by
    by_cases lo : i ∈ fball q
    · rw [(¡supp) _ (not_not.mpr lo), norm_zero, mul_zero, mul_zero, mul_zero]
    have hi : q ≤ brk (freq i.1) := le_of_not_ge lo
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    change brk _ ^ (k:ℝ) ≤ _ * brk _ ^ (n:ℝ)
    rw [Real.rpow_natCast, Real.rpow_natCast, le_inv_mul_iff₀ (pow_pos ¡hq _)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (¡hq).le hi _)
      (pow_nonneg (brk_pos _).le _)).trans (by rw [← pow_add, Nat.sub_add_cancel hk])

lemma high {k n : ℕ} (hk : k ≤ n) {q : Hy ℝ} (hq : Ev (0 < q))
    (h : OBall sharp (vsob n) u A) :
    OBall sharp (vsob k) (u - lpLow q u) ((q^(n-k))⁻¹ * A) :=
  gain_high hk hq (h.sub (by simpa only [one_mul] using
    (RBd.of_ball (.of_forall (lpLow_bd q _))).ap h)) (hq.mono fun h _ hi =>
      sub_eq_zero.mpr (lpLow_eqOn h u (not_not.mp hi)).symm)

end

section
open scoped Extensions.Matrix

omit [Freq]

/-- LP-profile consequences through all scales, plus Sobolev energy
through a target number of derivatives, at Loom rates. -/
structure Warp (Pa : Paint) (s : Loom) (u : Hy (FSeq 3 I)) : Prop where
  supp : ∃ K : Hy ℝ, Ev (1 ≤ K) ∧ Ev (Supported (fball (3*K)) u)
  zero {J : Type} [Fintype J] {T : Hy (FOp 3 I J)} (t : InkOp Pa sharp 0 T)
      (x : Hy (V 3)) : ‖vsynth (T u) x‖ ≲[sharp] s.L
  approx {J : Type} [Fintype J] {j : ℕ} {T : Hy (FOp 3 I J)} (t : InkOp Pa sharp (j+1) T)
      {q : Hy ℝ} (hq : Ev (1 ≤ q)) (x : Hy (V 3)) :
      ‖vsynth (T (lpLow q u)) x‖ ≲[sharp] s.L * (q ^ j * s.N)
  paid (k : ℕ) : k ≤ s.n → OBall sharp (vsob k) u (s.N^k * s.X)

namespace Loom
omit [QTAPI]
variable (s : Loom)

lemma pos : Ev (0 < s.N) := s.oneN.mono (zero_lt_one.trans_le ·)

def cutoff : Hy (ℕ → ℝ) := fun j => s.N * (s.speed j * dy j)

lemma cutoff_one (j : Hy ℕ) : Ev (1 ≤ s.cutoff j) :=
  s.oneN.mono fun h => one_le_mul_of_one_le_of_one_le h (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_dy _)) (one_dy _))

lemma cutoff_large (K : Hy ℝ) : Ev (∃ J, ∀ j ≥ J, K ≤ s.cutoff j) :=
  s.oneN.mono fun h => by
    obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt K one_lt_two
    refine ⟨J, fun j hj => hJ.le.trans <| (pow_le_pow_right₀ one_le_two hj).trans ?_⟩
    rw [cutoff, ← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans (one_dy j))
      (one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (one_dy _)))

lemma low_price {k : ℕ} (hk : k ≤ s.w) (j : Hy ℕ) :
    (s.cutoff j)^k * s.N ≲[sharp] (s.N * s.speed j)^(k+1) := by
  simp only [cutoff, ← mul_assoc _ (s.speed _), mul_pow _ (dy _), pow_succ]
  simp_rw [mul_assoc _ (_ ^ k), mul_comm (dy _ ^ k)]
  exact Budget.Bound.rfl.mul (Budget.Bound.rfl.mul
    (higherPower (from_one (.of_forall (one_dy _))) hk))

lemma gap_price {k : ℕ} (hk : k < s.w) (j : Hy ℕ) :
    ((s.cutoff j)^(s.w-k))⁻¹ * (s.N^s.w * s.X)
      ≲[sharp] s.N^k / (s.speed j)^(s.w-k) * s.X / 2^j := by
  let a : Hy ℝ := s.N^k / (s.speed j)^(s.w-k) * s.X
  have h : ((dy j)^(s.w-k))⁻¹ ≲[sharp] (dy j)⁻¹ :=
    .of_le (.of_forall <| inv_nonneg.mpr <| pow_nonneg (zero_le_one.trans (one_dy _)) _)
      (.of_forall <| (inv_anti₀ (zero_lt_one.trans_le (one_dy j))
        (by simpa using pow_le_pow_right₀ (one_dy j) (show 1 ≤ s.w-k by omega))))
  simp only [div_eq_mul_inv _ ((2:ℝ) ^ (_:ℕ))]
  refine (by_eq ?_).trans ((Budget.Bound.refl a).mul h)
  exact s.pos.mono fun hp => by
    dsimp only [a, cutoff]
    rw [mul_pow, mul_pow, show s.N^s.w = s.N^(s.w-k) * s.N^k by
      rw [← pow_add, Nat.sub_add_cancel hk.le]]
    rw [mul_inv_rev, mul_inv_rev, mul_assoc _ (_ ^ _) s.X, mul_assoc]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]
    ring

end Loom

variable {s : Loom} {k : ℕ}

omit [QTAPI] [Pa.Law] in
lemma Warp.nice (h : Warp Pa s u) : NiceSeq u :=
  let ⟨_,_,y⟩ := h.supp
  fun _ => y.mono fun z => (z.finSupp (finite_fball _)).fits _

lemma Warp.stamp (h : Warp Pa s u) (t : InkOp Pa sharp k T) (hk : k ≤ s.n) :
    Stamp s k 1 (vsynth (T u)) := by
  have v := ink_sq t h.nice (h.paid k hk)
  obtain ⟨K,large,supp⟩ := h.supp
  rcases k with _|k
  · rw [Nat.cast_zero] at t
    exact stamp_zero (by simpa using v) (h.zero t)
  have hw : s.w = s.n := by unfold Loom.w; omega
  by_cases ha : s.w = k+1
  · rw [← ha] at v ⊢
    exact stamp_top v
  have hk' : k+1 < s.w := by omega
  refine stamp_high (lo := fun j => vsynth (T (lpLow (s.cutoff j) u))) hk'.le v ?_ ?_ ?_
  · intro j x
    rw [Nat.cast_add, Nat.cast_one] at t
    exact (h.approx t (s.cutoff_one j) x).trans (Budget.Bound.rfl.mul
      (s.low_price (by omega) j))
  · intro j
    simp_rw [← map_sub]
    exact ink_sq t
      (h.nice.sub (ink_nice (Pa := Pa) (.lpLow (from_one (s.cutoff_one j))) h.nice))
      ((high hk'.le ((s.cutoff_one j).mono (zero_lt_one.trans_le ·))
        (h.paid _ hw.le)).trans (s.gap_price hk' j))
  · exact filter_all _i => by
      obtain ⟨J,hJ⟩ := ¡(s.cutoff_large (3*K))
      refine ⟨J, fun j hj => ?_⟩
      rw [lpLow_eq (lt_of_lt_of_le (by linarith only [¡large]) (hJ j hj))
        ((¡supp).mono (fball_mono (hJ j hj)))]

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise
sb_fix_matrix

lemma lead_diffs [DecidableEq I] (l : List (Fin 3)) :
    Leading sharp l.length (vdiffsOp l : Hy (FOp 3 I I))
      (fun z => diffWord l z.2 • 1) := by
  induction l with
  | nil =>
    simp only [vdiffsOp_nil, List.length_nil, Nat.cast_zero]
    exact Leading.id.congr_sym (.of_forall (funext fun _ => by simp [diffWord]))
  | cons i l ih =>
    simp only [vdiffsOp_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (((Leading.diff i).comp ih).cong_order (add_comm ..)).congr_sym ?_
    exact .of_forall (funext fun _ => by rw [Matrix.smul_mul, one_mul, smul_smul, diffWord_cons])

lemma ink_diffs (l : List (Fin 3)) :
    InkOp Pa sharp l.length (vdiffsOp l : Hy (FOp 3 I I)) := by
  classical exact .of_std (lead_diffs l).std

lemma Warp.has (h : Warp Pa s u) (t : InkOp Pa sharp k T) :
    Stack s s.n k 1 (vsynth (T u)) where
  nice := (ink_nice t h.nice).vsynth
  stamp l hl :=
    (h.stamp (((ink_diffs l).comp t).cong_order (by rw [Nat.cast_add, add_comm])) hl).congr
      (((ink_nice t h.nice).pds_vsynth l).mono fun e => e.symm)

/-! ## Commuting through a principal row -/

lemma commute_diffs {a : Hy (MSym 3 I J)} (t : Lead Pa sharp m T a) (l : List (Fin 3)) :
    InkOp Pa sharp (m + l.length - 1) ((vdiffsOp l ∘ₗ T) - (T ∘ₗ vdiffsOp l)) := by
  classical exact t.comm (lead_diffs l) (lead_diffs l)

def applyMv : Matrix J I ℂ →L[ℝ] (I → ℂ) →L[ℝ] (J → ℂ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.mulVecBilin ℝ ℝ)

def productVec : (I → ℂ) →L[ℝ] (J → ℂ) →L[ℝ] (I × J → ℂ) :=
  (LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ outer)).bilinearRestrictScalars ℝ

variable {l : List (Fin 3)}

/-- An approximate differentiation identity: differentiating the first field
gives the second up to an error on the target budget. -/
def Shuttle (s : Loom) (l : List (Fin 3)) (a b : Hy (FSeq 3 I)) :=
  OBall sharp 1 (vdiffsOp l a - b) (s.N^s.n * (s.L*s.X))

section
omit [QTAPI] [Fintype I]
variable {a b c d : Hy (FSeq 3 I)}

lemma Shuttle.congr (h : Shuttle s l a b) (p : Ev (a = c)) (q : Ev (b = d)) :
    Shuttle s l c d :=
  RBall.congr h (filter_all _i => by
    change vdiffsOp l a - b = _
    rw [¡p, ¡q])

lemma Shuttle.add (h : Shuttle s l a b) (p : Shuttle s l c d) :
    Shuttle s l (a+c) (b+d) :=
  (RBall.add h p).congr (.of_forall <| by
    intro _
    change _ = vdiffsOp l (a+c) - (b+d)
    rw [map_add, add_sub_add_comm])

end

lemma Shuttle.lower (t : InkOp Pa sharp 0 T) (hl : l.length = s.n)
    (h : OBall sharp (vsob s.n) u (s.N^s.n * (s.L*s.X))) :
    Shuttle s l (T u) 0 := by
  simp only [Shuttle, sub_zero]
  have q := ink_charge (((ink_diffs l).comp t).cong_order (by rw [hl, add_zero])) h
  exact q

/-! For a principal row, the pointwise product before its output slot
is paid in the stack. Commuting through that product gives a pointwise
remainder still in the stack; thus in the array norm. -/

variable {Q : Type} [Fintype Q] {C : Hy (Fabric (Matrix Q J ℂ))}
variable {v : ℕ}

lemma Warp.product (h : Warp Pa s u) (t : InkOp Pa sharp k T) (c : Button s C) :
    Stack s s.n k 1 (fun x => C x *ᵥ vsynth (T u) x) := by
  have w := c.stack.bi (h.has t) applyMv
  rw [zero_add, zero_add] at w
  exact w

lemma Warp.short (h : Warp Pa s u) {a : Hy (MSym 3 I J)}
    (t : Lead Pa sharp k T a) (c : Button s C)
    (hv : k + v = 1) (hl : l.length = s.n) (hn : 1 ≤ s.n) :
    OBall sharp (vsob v) (vdiffsOp l (vanalyze (fun x => C x *ᵥ vsynth (T u) x)) -
      vmulOp C (T (vdiffsOp l u))) (s.N^s.n * (s.L*s.X)) := by
  let w : Hy (Fabric (J → ℂ)) := vsynth (T (vdiffsOp l u))
  let f : Hy (Fabric (J → ℂ)) := vsynth (T u)
  have r : Stack s s.n (k+l.length-1) 1 (pds l f - w) :=
    (h.has ((commute_diffs t l).cong_order
      (by rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]))).congr
      (((ink_nice t.ink h.nice).pds_vsynth l).mono fun e => by
        dsimp only [f, w]
        rw [e, LinearMap.sub_apply, map_sub]; rfl)
  have rc := c.stack.bi r applyMv
  rw [zero_add, zero_add] at rc
  have rest : Stack s s.n (k+l.length-1) 2
      (pds l (fun x => C x *ᵥ f x) - fun x => C x *ᵥ w x) :=
    ((c.commutator (h.has t.ink) applyMv l).add (rc.moment (by decide))).congr
      (.of_forall (funext fun x => by
        rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, map_sub, sub_add_sub_cancel]; rfl))
  have sm := ink_nice t.ink (h.nice.diffs l)
  refine (rest.array le_rfl v (by omega)).congr ?_
  have e := (h.product t.ink c).nice.vanalyze_pds l
  exact filter_all _i => by
    dsimp only [f, w]
    rw [map_sub, ¡e, vmulOp_eq_vanalyze (matLp ¡c.stack.nice.continuous _) ¡sm.summable]

lemma Warp.principal (h : Warp Pa s u) {a : Hy (MSym 3 I J)}
    (t : Lead Pa sharp k T a) (c : Button s C)
    {O : Hy (FOp 3 Q I)} {b : Hy (MSym 3 Q I)} (o : Lead Pa sharp v O b)
    (hv : k + v = 1) (hl : l.length = s.n) :
    Shuttle s l (O (vanalyze (fun x => C x *ᵥ vsynth (T u) x)))
      (O (vmulOp C (T (vdiffsOp l u)))) := by
  unfold Shuttle
  by_cases hn : 1 ≤ s.n
  · have low := ink_charge o.ink (h.short t c hv hl hn)
    have g := commute_diffs o l
    have eq : (v:ℝ) + l.length - 1 = ↑(v+l.length-1 : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have mid := ink_charge (g.cong_order eq)
      ((h.product t.ink c).array (by decide) _ (by omega))
    refine (mid.add low).congr (.of_forall ?_)
    intro _
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub, sub_add_sub_cancel]
  · have el : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [el, vdiffsOp_nil, LinearMap.id_apply]
    apply RBall.zero.congr
    exact filter_all _i => by
      rw [vmulOp_eq_vanalyze (matLp ¡c.stack.nice.continuous _) ¡((ink_nice t.ink h.nice).summable),
        sub_self]

lemma Warp.square (h : Warp Pa s u) (t : InkOp Pa sharp 0 T)
    {B : Hy (Fabric (Matrix Q (J × J) ℂ))} (b : Button s B)
    {O : Hy (FOp 3 Q I)} (o : InkOp Pa sharp 0 O) (hl : l.length = s.n) :
    Shuttle s l (O (vanalyze (fun x => B x *ᵥ outer (vsynth (T u) x) (vsynth (T u) x)))) 0 := by
  have z := h.has (k := 0) (t.cong_order Nat.cast_zero.symm)
  exact .lower o hl ((b.stack.bi (z.bi z productVec) applyMv).array (by decide) s.n (by simp))

/-! ## Tracing smooth coefficients -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

section
omit [QTAPI]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {z : Hy (Fabric P)} {f : Hy (P → F)}

/-- Global macroscopic coefficients and periodic compatibility with the
graph where we evaluate them. -/
structure Wrap (z : Hy (Fabric P)) (f : Hy (P → F)) : Prop where
  jet (a : Hy P) : AllJetAt sharp 1 f a
  periodic : Ev (∀ x (k : Λ 3), Function.Periodic f (z (x + grid k) - z x))

lemma Wrap.smooth (p : Wrap z f) (k : ℕ) : Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun a => (p.jet a k).cd

lemma Wrap.first (p : Wrap z f) : Wrap z (fderiv ℝ f) where
  jet a := (p.jet a).fderiv
  periodic := p.periodic.mono fun h x k a => by
    rw [← fderiv_comp_add_right]
    rw [funext (h x k)]

structure Hook (s : Loom) (z : Hy (Fabric P)) : Prop where
  smooth (k : ℕ) : Ev (ContDiff ℝ k z)
  on_grad (i : Fin 3) : Stack s s.n 0 1 (pd i z)

lemma Hook.nice (h : Hook s z) (p : Wrap z f) : NicePer (f ∘ z) where
  per := p.periodic.mono fun q x k => by
    simpa only [add_sub_cancel, Function.comp_apply] using q x k (z x)
  smooth k := filter_all _i => (¡(p.smooth k)).comp ¡(h.smooth k)

lemma Wrap.direct (s : Loom) (p : Wrap z f) : Stamp s 0 0 (f ∘ z) :=
  Often.all fun v => by simpa using (p.jet (z v.x)).val

lemma Hook.grad (h : Hook s z) (p : Wrap z f) {j : ℕ} (le : j ≤ s.n)
    (hd : Stack s j 0 0 (fderiv ℝ f ∘ z)) (i : Fin 3) :
    Stack s j 0 1 (pd i (f ∘ z)) :=
  (hd.bi ((h.on_grad i).through le) (ContinuousLinearMap.id ℝ _)).congr
    (filter_all _i => funext fun x => (pd_comp
      ((¡(p.smooth 1)).differentiable (by simp) _) ((¡(h.smooth 1)).differentiable (by simp) _)).symm)

lemma Hook.stack (h : Hook s z) (p : Wrap z f) (j : ℕ) (le : j ≤ s.n) :
    Stack s j 0 0 (f ∘ z) := by
  induction j generalizing F with
  | zero => exact Stack.via_step (h.nice p) (fun _ => p.direct s) (fun r => by omega)
  | succ j ih =>
    have hj : j ≤ s.n := by omega
    exact Stack.via_step (h.nice p) (fun _ => p.direct s)
      (fun _ i => (h.grad p hj (ih p.first hj) i).trade)

lemma Hook.button (h : Hook s z) (p : Wrap z f) : Button s (f ∘ z) where
  stack := h.stack p _ le_rfl
  grad := h.grad p le_rfl (h.stack p.first _ le_rfl)

lemma Hook.free (t : Hy ℝ) : Hook s (fun x => (t,x)) where
  smooth _ := .of_forall (contDiff_const.prodMk contDiff_id)
  on_grad i := ((Stack.const ((0 : ℝ), Pi.single i (1 : ℝ))).moment (by decide)).congr
    (.of_forall <| funext fun _ => by
      rw [pd_prodMk (differentiableAt_const _) differentiableAt_id, pd_const,
        show (fun x : V 3 => x) = id from rfl, pd_id])

lemma Hook.pair {y : Hy (Fabric F)} (h : Hook s z) (p : Hook s y) :
    Hook s (fun x => (z x, y x)) where
  smooth j := filter_all _i => (¡(h.smooth j)).prodMk ¡(p.smooth j)
  on_grad i := ((h.on_grad i).pair (p.on_grad i)).congr
    (filter_all _i => funext fun _ => (pd_prodMk
      ((¡(h.smooth 1)).differentiable (by simp) _) ((¡(p.smooth 1)).differentiable (by simp) _)).symm)

lemma Hook.map (h : Hook s z) (L : P →L[ℝ] F) : Hook s (L ∘ z) where
  smooth j := filter_all _i => L.contDiff.comp ¡(h.smooth j)
  on_grad i := ((h.on_grad i).map L).congr
    (filter_all _i => funext fun _ => (pd_clm_comp L
      ((¡(h.smooth 1)).differentiable (by simp) _)).symm)

lemma Hook.macroCoeff (h : Hook s z) (hz : Ev (TPer z))
    {a : Hy (ℝ → V 3 → P → F)} (p : MacroParam a) (t : Hy ℝ) :
    Button s (fun x => a t x (z x)) :=
  ((Hook.free t).pair h).button (f := fun w : (ℝ × V 3) × P => a w.1.1 w.1.2 w.2)
    { jet := p.jet
      periodic := filter_all _i => fun x k w => by
        simp only [Prod.fst_add, Prod.fst_sub, sub_self, add_zero, Prod.snd_add,
          Prod.snd_sub, add_sub_cancel_left, (¡hz) x k, (¡p.per) _ _ k] }

end

lemma Warp.hook (h : Warp Pa s u) (t : InkOp Pa sharp (-1) T) :
    Hook s (vsynth (T u)) where
  smooth := (ink_nice t h.nice).vsynth.smooth
  on_grad i := (h.has (((InkOp.diff (a := Pa) i).comp t).cong_order (by norm_num))).congr
    (((ink_nice t h.nice).pd_vsynth i).mono fun e => e.symm)

/-! ## Putting together the nonlinear residual -/

variable {X : Indices}

/-- The evolution's leading structure with the lower arguments prescribed by
the spatial graph z. Before cutoffs. -/
def principalPart (r : Sys I X) (t : ℝ) (z : Fabric X.Low) : FOp 3 I I :=
  (r.V₁.op t ∘ₗ vmulOp (fun x => r.c₀ t x (z x)) ∘ₗ r.U₀.op t) +
  (r.V₀.op t ∘ₗ vmulOp (fun x => r.c₁ t x (z x)) ∘ₗ r.U₁.op t)

/-- Cutoff model generator of the energy test. -/
def model (r : Sys I X) (K t : ℝ) (z : Fabric X.Low) : FOp 3 I I :=
  lpLow K ∘ₗ principalPart r t z ∘ₗ lpLow K

attribute [irreducible] principalPart model

def takeReal : (I → ℂ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

omit [QTAPI] [Fintype I] in
lemma per_b (r : Sys I X) (t : ℝ) (u : FSeq 3 I) : TPer (r.b t u) :=
  fun x k => congrArg takeReal (tper_vsynth (r.L.op t u) x k)

lemma inlet {S : Hy (Slot I J)} (h : SmoothSlot Pa m S) (p : Ev (1 ≤ K)) (t : Hy ℝ) :
    InkOp Pa sharp m (S.op t ∘ₗ lpLow K) :=
  ((h.ink t).comp (.lpLow (from_one p))).cong_order (add_zero _)

lemma Shuttle.src {d : Hy (ℝ → FSeq 3 I)} (h : SourceGood d) (hl : l.length = s.n)
    (p : Ev (1 ≤ K)) (t : Hy ℝ) :
    Shuttle s l (lpLow K (d t)) 0 :=
  .lower (Pa := .std) (.lpLow (from_one p)) hl
    ((DChain.head (h.smooth 0) t _).trans (from_one (filter_all _i =>
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ¡s.oneN)
        (one_le_mul_of_one_le_of_one_le ¡s.oneL ¡s.oneX))))

variable {r : Hy (Sys I X)}

/-- Rf8 residual estimate for arbitrary-order spatial differentiation. -/
lemma Warp.remainder (h : Warp Pa s u) (g : Core Pa r)
    (p : Ev (1 ≤ K)) (hl : l.length = s.n) (t : Hy ℝ) :
    Shuttle s l (r.gal K t u) (model r K t (r.b t (lpLow K u)) (vdiffsOp l u)) := by
  have z : Hook s (r.b t (lpLow K u)) := (h.hook (inlet g.L p t)).map takeReal
  have per : Ev (TPer (r.b t (lpLow K u))) := .of_forall (per_b _ _ _)
  classical
  have cap := Lead.of_leading (P := Pa) (Leading.lpLow (I := I) (from_one p))
  have v := cap.comp (g.leadV₀ t)
  obtain ⟨U, adj, lead⟩ := g.leadU₀ t
  have e₀ := h.principal (k := 0) (v := 1)
    ((lead.comp cap).cong_order (by simp)) (z.macroCoeff per g.c₀.toMacroParam t)
    ((cap.comp (g.leadV₁ t)).cong_order (by simp)) rfl hl
  have e₁ := h.principal (k := 1) (v := 0)
    (((g.leadU₁ t).comp cap).cong_order (by simp)) (z.macroCoeff per g.c₁.toMacroParam t)
    (v.cong_order (by simp)) rfl hl
  have e₂ := h.square (inlet g.U₀ p t)
    (z.macroCoeff per g.c₂.toMacroParam t) (v.ink.cong_order (zero_add _)) hl
  refine (((Shuttle.src g.d hl p t).add e₀).add (e₁.add e₂)).congr
    (adj.mono ?_) (adj.mono ?_)
  · intro _ h
    simp only [Sys.gal, Sys.F, LinearMap.comp_apply, ← map_add, h.mulVec]
    rfl
  · intro _ h
    simp only [model, principalPart, LinearMap.comp_apply, LinearMap.add_apply,
      map_add, zero_add, add_zero, h.vmul]

end

variable {l : List (Fin 3)} {X : Indices} {r : Hy (Sys I X)}

/-- Exact residual at LP-profile data, ready for TopMeter. -/
lemma sewn (g : Core Pa r)
    {T : Hy ℝ} {y : Hy (ℝ → FSeq 3 I)} (h : TopSetup r K T y)
    {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc 0 T))
    (n : ℕ) (hl : l.length = n) (ha : Ev (1 ≤ A))
    (paid : ∀ j : ℕ, j ≤ n → OBall sharp (vsob j) (y t) (N^j * A)) :
    OBall sharp 1 (vdiffsOp l (r.gal K t (y t)) -
      model r K t (r.b t (lpLow K (y t))) (vdiffsOp l (y t))) (N^n * (lace*A)) :=
  let w : Loom := ⟨n, N, A, lace, Freq.huge.one_lt.mono le_of_lt, ha, lace_one, lace_safe⟩
  have c := fibers h ht
  have z : Warp Pa w (y t) :=
    ⟨⟨K,c.large,c.supp⟩, c.zero, c.approx, paid⟩
  z.remainder g (cutoff_one h) hl t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Moser
