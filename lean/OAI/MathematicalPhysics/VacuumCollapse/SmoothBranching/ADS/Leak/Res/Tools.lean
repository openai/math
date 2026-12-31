module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyWindows

/-!
# Ingredients for regularization by resolvent

To obtain the bandwidth and rejection properties of ADS “Bandwidth” and
to construct high-pass operators as in the “Exterior frequency estimate”, we filter
using the resolvent of a joint quadratic form on all the generators. The strategy thus
resembles the positive square test of ysetup, but instead of mollifying along flows we
work with **powers of a bounded operator**, the resolvent. It already regularizes along
the generators. We use an ultrapower trick (saturation) later to make the effective
low-pass filter regularizing to *all* orders in the generators with complementary
high-pass filter rejecting narrower inputs to all orders.

Here we give several main ingredients in isolation:

* `Gal`: finding a resolvent via weak limits;
* `Alphabet`: a Lie-module smoothing algebra that turns an energy bound into
  high-order smoothing of powers;
* `FlatCut`, `Firm`: flat cutoff iteration preserving positivity;
* `LocalInverse`: key lemma for deep locality of the resolvent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Micro Ultra

/-! ## General weighted Galerkin resolvent

Given a matrix `A`, we construct `inverse A` by a compactness argument
applied to the inverses of finite sections. At **any** weight where A
is coercive (constant 1/2, say) the result has norm ≤ 2. In particular
if A has coercivity at a whole scale of weights the result preserves
the whole scale. If A has coercivity in ℓ² and has rows in ℓ² then the result
right-inverts A.
-/

namespace Gal

open Filter Topology

variable {I : Type} {A : MatOp I I} {w : Wt I} {s : Finset I}

/-- Weighted coercivity, tested on finite-support vectors. -/
def Strong (A : MatOp I I) (w : Wt I) : Prop :=
  ∀ x, FinSupp x → wnorm w x ^ 2 ≤ 2 * (wpair w x (A x)).re

/-! ### Invert the compression to a finite block -/

abbrev block (s : Finset I) := LinearMap.range (projOp (s : Set I))

theorem proj_block (x : block s) : projOp (s : Set I) x = x := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy, projOp_idem]

theorem block_finite (s : Finset I) : FiniteDimensional ℂ (block s) := by
  refine FiniteDimensional.of_injective
    (reindexOp (Subtype.val : s → I) ∘ₗ (block s).subtype) ?_
  intro x y hxy
  refine Subtype.ext ?_
  rw [← proj_block x, ← proj_block y]
  ext i
  by_cases hi : i ∈ (s : Set I)
  · rw [projOp_mem _ hi, projOp_mem _ hi]
    exact congrFun hxy ⟨i, hi⟩
  · rw [projOp_notMem _ hi, projOp_notMem _ hi]

def compress (A : MatOp I I) (s : Finset I) : Module.End ℂ (block s) :=
  (projOp (s : Set I)).rangeRestrict ∘ₗ A.run ∘ₗ (block s).subtype

theorem Strong.control (h : Strong A w) (x : block s) {r : ℝ}
    (hx : Ball w (compress A s x) r) : Ball w x (2*r) := by
  change Ball w (projOp (s : Set I) (A x)) r at hx
  have hf : FinSupp x.val := proj_block x ▸ FinSupp.proj_finset _ _
  have hy := (hf.fits w).self
  have hp := le_trans (Complex.re_le_norm _) (hy.wpair_le hx)
  rw [← wpair_proj, proj_block] at hp
  apply hy.mono
  by_contra! hlt
  have hpos := (mul_nonneg (by norm_num) hx.nonneg).trans_lt hlt
  linarith only [hp, h x hf, mul_lt_mul_of_pos_left hlt hpos]

theorem Strong.bijective (h : Strong A w) (s : Finset I) :
    Function.Bijective (compress A s) := by
  have := block_finite s
  suffices Function.Injective (compress A s) by exact ⟨this, LinearMap.surjective_of_injective this⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
  have hc := h.control x (r := 0) (by rw [hx]; exact Ball.zero)
  rw [mul_zero] at hc
  exact hc.eq_zero

open Classical in
def back (A : MatOp I I) (s : Finset I) : Module.End ℂ (block s) :=
  if h : Function.Bijective (compress A s)
  then (LinearEquiv.ofBijective _ h).symm.toLinearMap
  else 0

theorem Strong.cancel (h : Strong A w) (x : block s) :
    compress A s (back A s x) = x := by
  rw [back, dite_eq_left (h.bijective s)]
  exact (LinearEquiv.ofBijective _ (h.bijective s)).apply_symm_apply x

def approx (A : MatOp I I) (s : Finset I) : Op I I :=
  (block s).subtype ∘ₗ back A s ∘ₗ (projOp (s : Set I)).rangeRestrict

theorem Strong.approx_bd (h : Strong A w) (s : Finset I) :
    Bd w w (approx A s) 2 := by
  refine .of_unit_ball fun x hx => ?_
  rw [← mul_one (2:ℝ)]
  apply h.control (back A s ((projOp (s : Set I)).rangeRestrict x))
  rw [h.cancel]
  exact hx.proj _

theorem Strong.approx_eq (h : Strong A w) (s : Finset I) (x : Arr I) :
    projOp (s : Set I) (A (approx A s x)) = projOp (s : Set I) x :=
  congrArg Subtype.val (h.cancel ((projOp (s : Set I)).rangeRestrict x))

/-! ### Limit -/

def dir (I : Type) : Ultrafilter (Finset I) := Ultrafilter.of atTop

def inverse (A : MatOp I I) : MatOp I I where
  get j i := ((dir I) : Filter (Finset I)).limUnder (fun s => approx A s (unit i)) j

theorem Strong.tendsto (h : Strong A w) (i : I) :
    Tendsto (fun s => approx A s (unit i)) (dir I) (𝓝 ((inverse A).col i)) := by
  refine tendsto_nhds_limUnder (g := fun s => approx A s (unit i)) ?_
  have hu : ∀ᶠ s in ((dir I) : Filter (Finset I)), Ball w (approx A s (unit i)) (2 * w i) :=
    Eventually.of_forall fun s => (h.approx_bd s).ap (ball_unit w i)
  obtain ⟨x, -, hx⟩ := (isCompact_ball w (2 * w i)).ultrafilter_le_nhds'
    ((dir I).map (fun s => approx A s (unit i))) hu
  exact ⟨x, hx⟩

theorem Strong.inverse_bd (h : Strong A w) : MBd w w (inverse A) 2 := by
  refine Bd.of_tendsto (l := (dir I)) ?_ ?_ (Eventually.of_forall h.approx_bd)
  · rw [MatOp.run_eq]; exact byRows_liftK _
  · intro j i
    rw [MatOp.mat_run]
    exact tendsto_pi_nhds.mp (h.tendsto i) j

theorem Strong.inverse_cancel (h : Strong A 1)
    (hr : ∀ j, Fits 1 (A†.col j)) : A ⊚ inverse A = 1 := by
  classical
  ext j i
  rw [MatOp.mul_get, MatOp.one_get, MatOp.ap_eq]
  have hf : Fits 1⁻¹ (A†.col j) := by rw [inv_one]; exact hr j
  refine tendsto_nhds_unique (hf.tendsto_pair (h.tendsto i)
    (Eventually.of_forall fun s => (h.approx_bd s).ap (ball_unit _ i))) ?_
  refine tendsto_const_nhds.congr' ?_
  apply Ultrafilter.of_le atTop
  filter_upwards [eventually_ge_atTop ({j} : Finset I)] with s hs
  have hj : j ∈ (s : Set I) := hs (Finset.mem_singleton_self _)
  simpa only [projOp_mem _ hj, ← MatOp.ap_eq] using
    congrFun (h.approx_eq s (unit i)).symm j

end Gal

/-! ## The algebra of resolvent smoothing

Work in the ring of operators on test functions. With notation:
* `L` the **letters** — generators (normalized vector fields) and the identity,
* `M` smooth order-0 operators,
* `P` sums of M times letters ("anisotropic first-order"),
* `P2` second-order, i.e. sums of P times P,
* `B` all bounded operators (L²).

Suppose `A` second-order has inverse `R` such that L R L stays bounded.
We'll show that, if the letters preserve M, P by commutation,
then any n-letter word times R^n stays bounded.

Trick: introduce the smaller ring `core` generated by M and P R P.
By the rule for differentiating inverses, `core` inherits stability
under commutation with letters. Thus, modulo bounded errors, we can
commute letters through, one at a time, eating up powers of R.

Also quantitative: the *rescaled commutators* act on `core` as soon
as they act on M, P. This gives us commutator bounds on R.
-/

structure Alphabet (X : Type*) [Ring X] where
  L : Set X
  M : Subring X
  B : Subring X
  R : X
  one_mem_L : 1 ∈ L

namespace Alphabet

variable {X : Type*} [Ring X] (f : Alphabet X) {x y z : X}

def P : AddSubgroup X :=
  AddSubgroup.closure { v | ∃ a ∈ f.M, ∃ b ∈ f.L, a * b = v }

def P2 : AddSubgroup X :=
  AddSubgroup.closure { v | ∃ a ∈ f.P, ∃ b ∈ f.P, a * b = v }

def core : Subring X :=
  Subring.closure { v | v ∈ f.M ∨ ∃ a ∈ f.P, ∃ b ∈ f.P, a * f.R * b = v }

def ad (z : X) : X →+ X where
  toFun x := z * x - x * z
  map_zero' := by rw [mul_zero, zero_mul, sub_zero]
  map_add' := by intros; rw [mul_add, add_mul, add_sub_add_comm]

theorem ad_def (z x : X) : ad z x = z * x - x * z := rfl

theorem ad_mul (z x y : X) : ad z (x*y) = ad z x * y + x * ad z y := by
  simp only [ad_def, mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]

theorem ad_one (z : X) : ad z 1 = 0 := by rw [ad_def, mul_one, one_mul, sub_self]

theorem ad_inverse {a r : X} (har : a*r = 1) (hra : r*a = 1) (z : X) :
    ad z r = -(r * ad z a * r) := by
  rw [ad_def, ad_def, mul_sub, sub_mul, ← mul_assoc _ a z, hra, one_mul,
    mul_assoc, mul_assoc z a, har, mul_one, neg_sub]

structure Acts (z : X) : Prop where
  adM {x : X} : x ∈ f.M → ad z x ∈ f.M
  adL {x : X} : x ∈ f.L → ad z x ∈ f.P

structure Good : Prop where
  sub : f.M ≤ f.B
  energy {x y : X} : x ∈ f.L → y ∈ f.L → x * f.R * y ∈ f.B
  inverse : ∃ a ∈ f.P2, a * f.R = 1 ∧ f.R * a = 1
  acts {x : X} : x ∈ f.L → f.Acts x

/-! ### Basic inclusions -/

theorem ML (hx : x ∈ f.M) (hy : y ∈ f.L) : x * y ∈ f.P :=
  AddSubgroup.subset_closure (k := { v | ∃ a ∈ f.M, ∃ b ∈ f.L, a * b = v })
    ⟨_, hx, _, hy, rfl⟩

theorem of_L (hx : x ∈ f.L) : x ∈ f.P :=
  one_mul x ▸ f.ML f.M.one_mem hx

theorem of_M (hx : x ∈ f.M) : x ∈ f.P :=
  mul_one x ▸ f.ML hx f.one_mem_L

theorem one_P : 1 ∈ f.P := f.of_L f.one_mem_L

theorem MP (hx : x ∈ f.M) (hy : y ∈ f.P) : x * y ∈ f.P := by
  induction hy using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨a, ha, b, hb, rfl⟩ := h; rw [← mul_assoc]; exact f.ML (mul_mem hx ha) hb
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | neg _ _ h => rw [mul_neg]; exact neg_mem h

theorem PP (hx : x ∈ f.P) (hy : y ∈ f.P) : x * y ∈ f.P2 := by
  apply AddSubgroup.subset_closure
  exact ⟨_, hx, _, hy, rfl⟩

theorem coreM : f.M ≤ f.core := by
  intro x hx
  apply Subring.subset_closure
  exact .inl hx

theorem into_core (hx : x ∈ f.P) (hy : y ∈ f.P) : x * f.R * y ∈ f.core := by
  apply Subring.subset_closure
  exact .inr ⟨_, hx, _, hy, rfl⟩

theorem PR (hx : x ∈ f.P) : x * f.R ∈ f.core := mul_one (x*f.R) ▸ f.into_core hx f.one_P

theorem RP (hx : x ∈ f.P) : f.R * x ∈ f.core := by
  simpa only [one_mul] using f.into_core f.one_P hx

theorem coreR : f.R ∈ f.core := one_mul f.R ▸ f.PR f.one_P

variable {f}

/-! ### The core is bounded -/

theorem Good.LM (h : f.Good) (hx : x ∈ f.L) (hy : y ∈ f.M) : x * y ∈ f.P := by
  rw [← sub_add_cancel (x*y) (y*x), ← ad_def]
  exact add_mem (f.of_M ((h.acts hx).adM hy)) (f.ML hy hx)

theorem Good.PRL (h : f.Good) (hx : x ∈ f.P) (hy : y ∈ f.L) :
    x * f.R * y ∈ f.B := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ he =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    rw [mul_assoc a, mul_assoc a]
    exact mul_mem (h.sub ha) (h.energy hb hy)
  | zero => rw [zero_mul, zero_mul]; exact zero_mem _
  | add _ _ _ _ h k => rw [add_mul, add_mul]; exact add_mem h k
  | neg _ _ h => rw [neg_mul, neg_mul]; exact neg_mem h

theorem Good.PRP (h : f.Good) (hx : x ∈ f.P) (hy : y ∈ f.P) :
    x * f.R * y ∈ f.B := by
  have hx' : x * f.R ∈ f.B := mul_one (x*f.R) ▸ h.PRL hx f.one_mem_L
  induction hy using AddSubgroup.closure_induction with
  | mem _ he =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    have eq : a*b = b*a - ad b a := by rw [ad_def, sub_sub_cancel]
    rw [eq, mul_sub, ← mul_assoc _ b]
    exact sub_mem (mul_mem (h.PRL hx hb) (h.sub ha))
      (mul_mem hx' (h.sub ((h.acts hb).adM ha)))
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | neg _ _ h => rw [mul_neg]; exact neg_mem h

theorem Good.core_le (h : f.Good) : f.core ≤ f.B := by
  rw [core, Subring.closure_le]
  rintro x (hx|⟨a, ha, b, hb, rfl⟩)
  · exact h.sub hx
  · exact h.PRP ha hb

/-! ### Invariance under commutators -/

theorem Acts.adP (h : f.Acts z) (hx : x ∈ f.P) : ad z x ∈ f.P := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ he =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    rw [ad_mul]
    exact add_mem (f.ML (h.adM ha) hb) (f.MP ha (h.adL hb))
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | neg _ _ h => rw [map_neg]; exact neg_mem h

theorem Acts.adP2 (h : f.Acts z) (hx : x ∈ f.P2) : ad z x ∈ f.P2 := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ he =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    rw [ad_mul]
    exact add_mem (f.PP (h.adP ha) hb) (f.PP ha (h.adP hb))
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | neg _ _ h => rw [map_neg]; exact neg_mem h

theorem sandwich (hx : x ∈ f.P) (hy : y ∈ f.P) (hz : z ∈ f.P2) :
    x * (f.R * z * f.R) * y ∈ f.core := by
  induction hz using AddSubgroup.closure_induction with
  | mem _ he =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    simpa only [mul_assoc] using mul_mem (f.into_core hx ha) (f.into_core hb hy)
  | zero => rw [mul_zero, zero_mul, mul_zero, zero_mul]; exact zero_mem _
  | add _ _ _ _ h k => rw [mul_add, add_mul, mul_add, add_mul]; exact add_mem h k
  | neg _ _ h => rw [mul_neg, neg_mul, mul_neg, neg_mul]; exact neg_mem h

theorem Good.ad_core (h : f.Good) (hz : f.Acts z) (hx : x ∈ f.core) :
    ad z x ∈ f.core := by
  induction hx using Subring.closure_induction with
  | mem _ he =>
    rcases he with he|⟨a, ha, b, hb, rfl⟩
    · exact f.coreM (hz.adM he)
    rw [ad_mul, ad_mul, add_mul]
    refine add_mem (add_mem (f.into_core (hz.adP ha) hb) ?_) (f.into_core ha (hz.adP hb))
    obtain ⟨c, hc, hcr, hrc⟩ := h.inverse
    rw [ad_inverse hcr hrc, mul_neg, neg_mul]
    exact neg_mem (sandwich ha hb (hz.adP2 hc))
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [ad_one]; exact zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | neg _ _ h => rw [map_neg]; exact neg_mem h
  | mul _ _ ha hb h k => rw [ad_mul]; exact add_mem (mul_mem h hb) (mul_mem ha k)

theorem Good.adR (h : f.Good) (hz : f.Acts z) : ad z f.R ∈ f.B :=
  h.core_le (h.ad_core hz f.coreR)

/-! ### Gain one letter per resolvent -/

theorem Good.eat (h : f.Good) (ha : y ∈ f.L) (hx : x ∈ f.core) :
    y * x * f.R ∈ f.core := by
  rw [← sub_add_cancel (y*x) (x*y), ← ad_def, add_mul, mul_assoc x]
  exact add_mem (mul_mem (h.ad_core (h.acts ha) hx) f.coreR) (mul_mem hx (f.PR (f.of_L ha)))

theorem Good.eat_many (h : f.Good) (w : List X) (hw : ∀ z ∈ w, z ∈ f.L)
    (hx : x ∈ f.core) : w.prod * x * f.R ^ w.length ∈ f.core := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simpa only [List.prod_nil, one_mul, List.length_nil, pow_zero, mul_one]
  | append_singleton v a ih =>
    have hv : ∀ z ∈ v, z ∈ f.L := fun z hz => hw z (List.mem_append_left _ hz)
    have ha := hw a (List.mem_append_right _ List.mem_cons_self)
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton,
      pow_succ']
    simpa only [mul_assoc] using ih hv (h.eat ha hx)

theorem Good.gain (h : f.Good) (w : List X) (hw : ∀ z ∈ w, z ∈ f.L) :
    w.prod * f.R ^ w.length ∈ f.B := by
  apply h.core_le
  simpa only [mul_one] using h.eat_many w hw f.core.one_mem

end Alphabet

/-! ## Algebraic flat cutoffs

The scalar polynomial `step(x)=1−(1−x³)³` maps [0,1] into [0,1], fixes 0 and 1,
and has zero derivative at both endpoints; iterating n times accordingly
gives contact through order n with the constant functions 0 and 1 at 0 and 1.
This is used here instead of spectral theory to make flat cutoffs.

In a ring of bounded operators, the iterate `Y` at `R` thus admits factorizations
```
Y   = R ^ k * T
1-Y = T' * (1-R) ^ k
```
in the bounded ring for k≤n. Together with the preceding smoothing result
this will give `(word) Y` bounded for words of length k≤n.
-/

namespace FlatCut

variable {X : Type*} [Ring X]

def iterate (r : X) : ℕ → X
  | 0 => r
  | n+1 => 1 - (1 - iterate r n ^ 3) ^ 3

section Comm
variable {C : Type*} [CommRing C]

theorem dvd_cube {r y : C} {n : ℕ} (h : r ^ (n+1) ∣ y) : r ^ (n+2) ∣ y ^ 3 :=
  (pow_dvd_pow _ (by omega : n+2 ≤ (n+1)*3)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h 3)

theorem dvd_pair (r : C) (n : ℕ) :
    r ^ (n+1) ∣ iterate r n ∧ (1-r) ^ (n+1) ∣ 1 - iterate r n := by
  induction n with
  | zero => rw [iterate, pow_one, pow_one]; exact ⟨dvd_rfl, dvd_rfl⟩
  | succ n ih =>
    rw [iterate, sub_sub_cancel]
    constructor
    · exact (dvd_cube ih.1).trans (by
        have h := one_sub_dvd_one_sub_pow (1 - iterate r n ^ 3) 3
        rwa [sub_sub_cancel] at h)
    · exact dvd_cube (ih.2.trans (one_sub_dvd_one_sub_pow _ _))

end Comm

theorem map_iterate {T : Type*} [Ring T] (φ : X →+* T) (r : X) (n : ℕ) :
    φ (iterate r n) = iterate (φ r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, iterate]
    simp only [map_sub, map_one, map_pow, ih]

open scoped IsMulCommutative in
theorem factor (B : Subring X) {r : X} (hr : r ∈ B) {k n : ℕ} (hk : k ≤ n+1) :
    (∃ t ∈ B, iterate r n = r ^ k * t) ∧
    (∃ t ∈ B, 1 - iterate r n = t * (1-r) ^ k) := by
  let S := Subring.closure ({r} : Set X)
  have sub : S ≤ B := Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hr)
  have : IsMulCommutative S := Subring.isMulCommutative_closure (by rintro x rfl y rfl _; rfl)
  let z : S := ⟨r, Subring.subset_closure rfl⟩
  have pair := dvd_pair z n
  obtain ⟨t, ht⟩ := (pow_dvd_pow z hk).trans pair.1
  obtain ⟨u, hu⟩ := (pow_dvd_pow (1-z) hk).trans pair.2
  rw [mul_comm] at hu
  refine ⟨⟨_, sub t.property, ?_⟩, ⟨_, sub u.property, ?_⟩⟩
  · simpa only [map_iterate, map_mul, map_pow] using! congrArg S.subtype ht
  · simpa only [map_sub, map_one, map_iterate, map_mul, map_pow] using! congrArg S.subtype hu

theorem gain {f : Alphabet X} (h : f.Good) (w : List X)
    (hw : ∀ z ∈ w, z ∈ f.L) {n : ℕ} (hle : w.length ≤ n+1) :
    w.prod * iterate f.R n ∈ f.B := by
  obtain ⟨t, ht, he⟩ := (factor f.B (h.core_le f.coreR) hle).1
  rw [he, ← mul_assoc]
  exact mul_mem (h.gain w hw) ht

end FlatCut

/-! ## Hermitian positive contractions -/

section Firm

open Filter Topology

variable {I : Type}

structure Firm (T : MatOp I I) : Prop where
  adj : T† = T
  maps : MMaps 1 1 T
  positive (x : Arr I) : Fits 1 x → wnorm 1 (T x) ^ 2 ≤ (pair x (T x)).re

namespace Firm

variable {T : MatOp I I}

theorem of_test (ha : T† = T) (hm : MMaps 1 1 T)
    (hp : ∀ x, FinSupp x → wnorm 1 (T x) ^ 2 ≤ (pair x (T x)).re) : Firm T := by
  refine ⟨ha, hm, fun x hx => ?_⟩
  have hu := hx.tendsto_proj
  have hv := hu.map hm
  have hy := hm.ap hx
  obtain ⟨_, hb⟩ := hv.bound hy
  have hr := hu.wpair_weak hx hv.tendsto hb
  have hl := hv.wpair_weak hy hv.tendsto hb
  simp_rw [wpair_one] at hl hr
  rw [hy.pair_self] at hl
  have hr' := (Complex.continuous_re.tendsto _).comp hr
  have hl' := (Complex.continuous_re.tendsto _).comp hl
  rw [Complex.ofReal_re] at hl'
  refine le_of_tendsto_of_tendsto' hl' hr' fun s => ?_
  rw [Function.comp_apply, (hm.ap (hx.proj ↑s)).pair_self, Complex.ofReal_re]
  exact hp _ (FinSupp.proj_finset _ _)

theorem contract (h : Firm T) {x : Arr I} (hx : Fits 1 x) :
    wnorm 1 (T x) ≤ wnorm 1 x := by
  have hc := hx.self.wpair_le (h.maps.ap hx).self
  rw [wpair_one] at hc
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_right hn (hx.self.nonneg.trans_lt hn)
  linarith only [h.positive _ hx, (Complex.re_le_norm _).trans hc, hlt]

theorem bd (h : Firm T) : MBd 1 1 T 1 :=
  Bd.of_unit_ball fun _ hx =>
    (h.maps.ap hx.fits).self.mono ((h.contract hx.fits).trans hx.wnorm_le)

theorem complement (h : Firm T) : Firm (1 - T) where
  adj := by rw [MatOp.dag_sub, MatOp.dag_one, h.adj]
  maps := MMaps.one.sub h.maps
  positive x hx := by
    rw [MatOp.sub_ap, MatOp.one_ap, hx.wnorm_sub_sq (h.maps.ap hx),
      pair_sub_right, hx.pair_self, Complex.sub_re, Complex.ofReal_re, wpair_one,
      ← conj_pair x, Complex.conj_re]
    linarith only [h.positive _ hx]

theorem cube (h : Firm T) : Firm (T ⊚ T ⊚ T) where
  adj := by rw [MatOp.dag_mul, MatOp.dag_mul, h.adj, h.maps.mul_assoc h.maps h.maps]
  maps := h.maps.mul (h.maps.mul h.maps)
  positive x hx := by
    have hy := h.maps.ap hx
    have hz := h.maps.ap hy
    rw [h.maps.mul_ap (h.maps.mul h.maps) hx, h.maps.mul_ap h.maps hx]
    refine le_trans (pow_le_pow_left₀ (wnorm_nonneg ..) (h.contract hz) _) ?_
    have he := h.maps.law hx (by rwa [inv_one] : Fits 1⁻¹ (T (T x)))
    rw [h.adj] at he
    rw [← he]
    exact h.positive _ hy

end Firm
end Firm

/-! ## Locality of an inverse

A lemma abstracting the step we'll use to establish Deep for the resolvent.
Suppose A is deep and invertible with L²-bounded inverse R in the post-diagonal
regime where even the number of tiles is bounded up to faint losses. If
`R ∘ [A,φ]` is bounded and polynomially small for tile multipliers φ,
then R is itself deep.
-/

section Across

variable [Request] [Design] [Scene]
variable {I : Type}

theorem tile_sum_bound {x : Hy ℝ} (T : [UIdx] → Pane → COp I I)
    (hc : Nat.cast (Fintype.card Pane) ≲[faint] 1)
    (h : ∀ i : HPane, OMB faint 1 1 (T i) x) :
    OMB faint 1 1 (∑ i, T i) x := by
  obtain ⟨d, hd, _, k⟩ := (opGauge_evValid 1 1).uniform_const
    (fun _ => True) (fun i => (T i).run) x (fun i _ => h i)
  refine ⟨Nat.cast (Fintype.card Pane) * d, ?_, by simpa only [one_mul] using hc.mul hd⟩
  filter_upwards [k] with _ hk
  exact MBd.sum_const (fun i _ => hk i trivial)

/-- R[A,tile] = tile − R tile A. -/
def tileError [UIdx] (a r : COp I I) (i : Pane) : COp I I :=
  tile i - r ⊚ tile i ⊚ a

structure LocalInverse (a r : Hy (COp I I)) (δ : Hy ℝ) : Prop where
  card : Nat.cast (Fintype.card Pane) ≲[faint] 1
  speed : 1 ≲[coarse] δ
  a_ready : Ready Full Full a
  r_ready : Ready Full Full r
  tile_ready (i : HPane) : Ready Full Full (tile (I := I) i)
  tile_bound (i : HPane) : OMB faint 1 1 (tile (I := I) i) 1
  ar : Ev (a ⊚ r = 1)
  adeep : Deep a
  bound : OMB faint 1 1 r 1
  error (i : HPane) : OMB faint 1 1 (tileError a r i) δ

namespace LocalInverse

variable {a r : Hy (COp I I)} {δ : Hy ℝ} {i j : HPane}

theorem ready (h : LocalInverse a r δ) (i : HPane) : Ready Full Full (tileError a r i) :=
  (h.tile_ready i).sub (h.r_ready.mul ((h.tile_ready i).mul h.a_ready))

variable [Fintype I] [StarFacts.Partitions]

theorem disjoint (hij : Distant i j) : Ev (tile (I := I) i ⊚ tile j = 0) :=
  (hij.large (3/2)).mono fun h => tile_disjoint h.le

theorem peel (h : LocalInverse a r δ) (hij : Distant i j) :
    Ev (tile i ⊚ r ⊚ tile j = tileError a r i ⊚ r ⊚ tile j) := by
  have ti := h.tile_ready i
  have tj := h.tile_ready j
  have q := h.r_ready.mul tj
  filter_upwards [h.r_ready.mul_assoc (ti.mul h.a_ready) q, ti.mul_assoc h.a_ready q,
    h.a_ready.mul_assoc h.r_ready tj, h.ar, disjoint (I:=I) hij] with _ e f g ar d
  rw [tileError, MatOp.sub_mul, e, f, ← g, ar, MatOp.one_mul, d, MatOp.mul_zero, sub_zero]

omit [Fintype I] [StarFacts.Partitions] in
theorem offdiag (h : LocalInverse a r δ) (hij : Distant i j) (n : ℕ) :
    OMB faint 1 1 (tile i ⊚ a ⊚ tile j) (δ ^ n) := by
  have hs : 1 ≲[coarse] δ ^ n := by
    induction n with
    | zero => simp only [pow_zero]; exact .refl _
    | succ n ih => simpa only [pow_succ, one_mul] using ih.mul h.speed
  obtain ⟨c, hc, hl⟩ := (h.adeep i j hij).trans hs
  refine ⟨c, hc, Budget.of_bound _ ?_⟩
  rcases hl with hz | hp
  · refine .of_abs_le ?_
    filter_upwards [hz] with _ hz
    rw [hz, abs_zero]
    exact abs_nonneg _
  · exact hp.strict.bound

theorem error_distant (h : LocalInverse a r δ) (hij : Distant i j) (n : ℕ) :
    OMB faint 1 1 (tileError a r i ⊚ tile j) (δ ^ n) := by
  have hb := (h.bound.mul (h.offdiag hij n)).neg
  simp only [one_mul] at hb
  refine hb.congr ?_
  have ti := h.tile_ready i
  have tj := h.tile_ready j
  filter_upwards [h.r_ready.mul_assoc (ti.mul h.a_ready) tj, ti.mul_assoc h.a_ready tj,
    disjoint (I:=I) hij] with _ e f d
  rw [tileError, MatOp.sub_mul, d, zero_sub, e, f]

theorem gains (h : LocalInverse a r δ) (hij : Distant i j) (n : ℕ) :
    OMB faint 1 1 (tile i ⊚ r ⊚ tile j) (δ ^ n) := by
  have rj : OMB faint 1 1 (r ⊚ tile j) 1 := by
    simpa only [one_mul] using h.bound.mul (h.tile_bound j)
  induction n generalizing i with
  | zero => simpa only [pow_zero, one_mul] using (h.tile_bound i).mul rj
  | succ n ih =>
    refine (tile_sum_bound (fun k => tileError a r i ⊚ tile k ⊚ r ⊚ tile j) h.card ?_).congr ?_
    · intro k
      rcases hij.split k with hi|hj
      · have g := (h.error_distant hi (n+1)).mul rj
        simp only [mul_one] at g
        exact g.congr ((h.ready i).mul_assoc (h.tile_ready k) (h.r_ready.mul (h.tile_ready j)))
      · simpa only [pow_succ'] using (h.error i).mul (ih hj)
    · filter_upwards [h.peel hij] with _ e
      rw [← MatOp.mul_sum, ← MatOp.sum_mul, sum_tile, MatOp.one_mul, e]

end LocalInverse

end Across

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res
