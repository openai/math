module

import Mathlib.Data.Finsupp.Interval
import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.Field.Subfield.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Spire
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite Picard argument on the special fibre
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special

open Module
open scoped Classical

/-!
We give the concrete finite-Picard argument needed on a fibre over a finite
field k₀, working with spaces of sections after scalar extension to k (in
application, the absolute residue field). To say a divisor is rational over k₀,
we test linear subspaces for being defined over k₀.

We show an effective divisor R, of bounded degree and rational in this sense,
has only finitely many possibilities. We apply this to R a residual divisor on
requiring a section s to vanish deeply at a rational point. The characterization
of sections through R by multiplication and divisibility enables descent via
linear functionals. Matching R in two powers shows a high power of the degree-zero
bundle in question has a zero-free section (i.e., produces that section).
-/

variable {k : Type*} [Field k]

namespace Descent

variable {ι : Type*}

/-- Stability under k₀-linear projections (we allow all linear forms, not
necessarily restricting to identity). -/
def Stable (k₀ : Subfield k) (V : Submodule k (ι → k)) : Prop :=
  ∀ f : Dual k₀ k, ∀ t ∈ V, (fun i ↦ ↑(f (t i))) ∈ V

lemma witness [Fintype ι] {k₀ : Subfield k} {V W : Submodule k (ι → k)}
    (stable : Stable k₀ V) (sep : ¬ V ≤ W) :
    ∃ t ∈ V, t ∉ W ∧ ∀ i, t i ∈ k₀ := by
  by_contra! he
  apply sep
  intro s hs
  let b := Module.Free.chooseBasis k₀ k
  let B := Finset.univ.biUnion (fun i ↦ (b.repr (s i)).support)
  have eq : ∑ j ∈ B, b j • (fun i ↦ (b.coord j (s i) : k)) = s := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h := b.linearCombination_repr (s i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [Finset.sum_subset (show (b.repr (s i)).support ⊆ B from
      fun _ hj ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
      (by intro j _ hj; rw [Finsupp.notMem_support_iff.mp hj, zero_smul])] at h
    exact Eq.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm ..) h
  rw [← eq]
  refine W.sum_mem fun j _ ↦ W.smul_mem _ ?_
  by_contra hj
  obtain ⟨i,hi⟩ := he _ (stable (b.coord j) s hs) hj
  exact hi (b.coord j (s i)).prop

end Descent

namespace Spire

open Descent

variable {C : Type*} {I : ℕ → Type*} [∀ n, Fintype (I n)]
  (S : Spire k I C)
variable {n m : ℕ} {s : I n → k} {D E : C →₀ ℕ} {k₀ : Subfield k}

/-- Multiplication defined over k₀, in the form needed. -/
def Over (k₀ : Subfield k) : Prop :=
  ∀ ⦃n m⦄ (s : I n → k) (_ : ∀ i, s i ∈ k₀) (t : I m → k) (f : Dual k₀ k),
    S.mul s (fun i ↦ ↑(f (t i))) = fun i ↦ ↑(f (S.mul s t i))

def Rational (k₀ : Subfield k) (D : C →₀ ℕ) : Prop :=
  ∀ ⦃m⦄, 2*S.g ≤ m*S.d → Stable k₀ (S.thru m D)

lemma stable_hits (c : C) (stable : Stable k₀ (S.thru n D)) (hit : S.Hits n D c) :
    ∃ s : I n → k, s ≠ 0 ∧ D ≤ S.z s ∧ S.z s c = D c ∧ ∀ i, s i ∈ k₀ := by
  have sep : ¬ S.thru n D ≤ S.thru n (D + Finsupp.single c 1) :=
    fun h ↦ ((S.hits_iff ..).mp hit).not_ge (Submodule.finrank_mono h)
  obtain ⟨s,hs,he,hr⟩ := witness stable sep
  have ne : s ≠ 0 := by rintro rfl; exact he (Submodule.zero_mem _)
  exact ⟨s, ne, (S.mem_iff ne).mp hs,
    _root_.ENat.natCast_inj.mp ((S.order ne c).symm.trans ((S.fail hs c).mp he)), hr⟩

variable [Nonempty C]

/-- Descent of the residual by syzygies. -/
lemma residual (over : S.Over k₀) (stable : Stable k₀ (S.thru n D))
    (lo : wt D + 2*S.g ≤ n*S.d)
    (hs : s ≠ 0) (sr : ∀ i, s i ∈ k₀) (e : S.z s = D + E) :
    S.Rational k₀ E := by
  intro m hm f t ht
  let u := fun i ↦ (f (t i) : k)
  change u ∈ _
  by_cases hu : u = 0
  · rw [hu]; exact Submodule.zero_mem _
  apply (S.mem_iff hu).mpr
  intro c
  obtain ⟨a,ne,ha,he,ar⟩ := S.stable_hits c stable (S.hits lo c)
  let R := S.mulMap s m
  have mem : S.mul a t ∈ R.range := by
    rw [S.principal hs (by omega), e]
    exact S.thru_mul ((S.mem_iff ne).mpr ha) ht
  obtain ⟨y, hy : S.mul s _ = _⟩ := mem
  have lift : S.mul a u ∈ R.range := by
    refine ⟨(fun i ↦ ↑(f (y i))), ?_⟩
    exact (over s sr y f).trans (by rw [hy]; exact (over a ar t f).symm)
  rw [S.principal hs (by omega), S.mem_iff (S.mul_ne ne hu),
      e, S.z_mul ne hu] at lift
  have := lift c
  rwa [Finsupp.add_apply, Finsupp.add_apply, he, add_le_add_iff_left] at this

theorem finite_divisors (k₀ : Subfield k) [Finite k₀] (d : ℕ) :
    {D | S.Rational k₀ D ∧ wt D ≤ d}.Finite := by
  let n := d + 2*S.g
  refine (Set.finite_iUnion (fun t : I n → k₀ ↦ Set.finite_Iic
    (S.z (fun i ↦ ↑(t i))))).subset ?_
  rintro D ⟨stable,hd⟩
  obtain ⟨c⟩ := ‹Nonempty C›
  have lo : wt D + 2*S.g ≤ n*S.d :=
    (Nat.add_le_add_right hd _).trans (Nat.le_mul_of_pos_right _ S.pos)
  obtain ⟨s,-,he,-,sr⟩ := S.stable_hits c (stable (by omega)) (S.hits lo c)
  exact Set.mem_iUnion.mpr ⟨(fun i ↦ ⟨s i, sr i⟩), he⟩

open Filter

variable (c : C)

/-- Torsion in the finite-field situation: twisting off d⋅c gives a bundle
some high power of which has a zero-free section. Geometric form; rationality
of an extreme section up to rescaling follows by descent (see `order_descent`). -/
theorem extreme [Finite k₀] (over : S.Over k₀)
    (marked : ∀ j, S.Rational k₀ (Finsupp.single c j)) (L : ℕ) :
    ∃ n ≥ L, ∃ s : I n → k, s ≠ 0 ∧ S.z s = Finsupp.single c (n*S.d) := by
  let A (n : ℕ) := Finsupp.single c (n*S.d - 2*S.g)
  have h : ∃ᶠ n in atTop, ∃ R ∈ {D | S.Rational k₀ D ∧ wt D ≤ 2*S.g},
      ∃ s : I n → k, s ≠ 0 ∧ S.z s = A n + R := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (2*S.g)] with n hn
    have hk := hn.trans (Nat.le_mul_of_pos_right _ S.pos)
    have hw : wt (A n) + 2*S.g = n*S.d := by simp only [A, wt_single, Nat.sub_add_cancel hk]
    have st : Stable k₀ (S.thru n (A n)) := marked _ hk
    obtain ⟨s,hs,hz,-,sr⟩ := S.stable_hits c st (S.hits hw.le c)
    obtain ⟨R,hr⟩ := exists_add_of_le hz
    refine ⟨R, ⟨S.residual over st hw.le hs sr hr, ?_⟩, s, hs, hr⟩
    have := S.wt_z hs
    rw [hr, wt_add] at this; omega
  obtain ⟨R,-,hR⟩ := (S.finite_divisors k₀ (2*S.g)).frequently_exists.mp h
  obtain ⟨n,hn,s,hs,hs'⟩ := hR.forall_exists_of_atTop (2*S.g)
  obtain ⟨n',hn',u,hu,hu'⟩ := hR.forall_exists_of_atTop (n + 2*S.g + L)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ n' by omega)
  have hm : 2*S.g ≤ m*S.d :=
    (show 2*S.g ≤ m by omega).trans (Nat.le_mul_of_pos_right _ S.pos)
  have eq : S.z u = S.z s + Finsupp.single c (m*S.d) := by
    have := hn.trans (Nat.le_mul_of_pos_right _ S.pos)
    rw [hu', hs', add_right_comm (A n)]
    simp only [A, ← Finsupp.single_add, add_mul]
    rw [show n*S.d + m*S.d - 2*S.g = n*S.d - 2*S.g + m*S.d by omega]
  obtain ⟨t,ht,he⟩ := S.divide hs hu (by omega) (by rw [eq]; exact le_self_add)
  rw [← he, S.z_mul hs ht] at eq
  exact ⟨m, by omega, t, ht, add_left_cancel eq⟩

variable {j : ℕ}

section
omit [Nonempty C]


def orders (n : ℕ) : Finset ℕ :=
  (Finset.range (n*S.d+1)).filter fun j ↦ ∃ s : I n → k, s ≠ 0 ∧ S.z s c = j

lemma mem_orders :
    j ∈ S.orders c n ↔ ∃ s : I n → k, s ≠ 0 ∧ S.z s c = j := by
  rw [orders, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨s,hs,rfl⟩
  rw [← S.wt_z hs]
  exact Nat.lt_succ_of_le (le_wt ..)

lemma orders_hits :
    j ∈ S.orders c n ↔ S.Hits n (Finsupp.single c j) c := by
  rw [S.mem_orders]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s, (S.mem_iff hs).mpr (Finsupp.single_le_iff.mpr le_rfl), by simp [S.order hs]⟩
  · rintro ⟨s,-,h⟩
    have ne : s ≠ 0 := by rintro rfl; simp at h
    exact ⟨s, ne, by simpa [S.order ne] using h⟩

lemma orders_card (n : ℕ) : (S.orders c n).card = Fintype.card (I n) := by
  rw [← finrank_pi k]
  apply le_antisymm
  · refine FiberJets.many_orders (S.exp c) _ ?_
    intro _ h
    obtain ⟨s,hs,rfl⟩ := (S.mem_orders c).mp h
    exact ⟨s,S.order hs c⟩
  · exact FiberJets.bounded_orders (S.exp c) _
      (fun s hs ↦ ⟨_, (S.mem_orders c).mpr ⟨s,hs,rfl⟩, S.order hs c⟩)

lemma orders_le (hj : j ∈ S.orders c n) : j ≤ n*S.d :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

lemma order_descent (marked : ∀ i, S.Rational k₀ (Finsupp.single c i))
    (hn : 2*S.g ≤ n*S.d) (hj : j ∈ S.orders c n) :
    ∃ s : I n → k, s ≠ 0 ∧ S.z s c = j ∧ ∀ i, s i ∈ k₀ := by
  obtain ⟨s,hs,-,he,hr⟩ := S.stable_hits c (marked _ hn) ((S.orders_hits c).mp hj)
  exact ⟨s,hs,by simpa using he,hr⟩

end

lemma orders_low (hj : j + 2*S.g ≤ n*S.d) : j ∈ S.orders c n :=
  (S.orders_hits c).mpr (S.hits (by rwa [wt_single]) c)

lemma orders_strip (hn : 2*S.g ≤ n*S.d + 1)
    (h : m*S.d ∈ S.orders c m) (h' : m*S.d + j ∈ S.orders c (m+n)) :
    j ∈ S.orders c n := by
  obtain ⟨s,hs,e⟩ := (S.mem_orders c).mp h
  obtain ⟨u,hu,e'⟩ := (S.mem_orders c).mp h'
  have small : Finsupp.single c (m*S.d) = S.z s :=
    eq_of_wt (Finsupp.single_le_iff.mpr e.ge) (by rw [S.wt_z hs, wt_single])
  obtain ⟨t,ht,he⟩ := S.divide hs hu hn
    (by rw [← small, Finsupp.single_le_iff, e']; omega)
  rw [← he, S.z_mul hs ht, Finsupp.add_apply, e] at e'
  exact (S.mem_orders c).mpr ⟨t,ht,Nat.add_left_cancel e'⟩

lemma orders_top [Finite k₀] (over : S.Over k₀)
    (marked : ∀ i, S.Rational k₀ (Finsupp.single c i)) (L : ℕ) :
    ∃ n ≥ L, n*S.d ∈ S.orders c n := by
  obtain ⟨n,hn,s,hs,e⟩ := S.extreme c over marked L
  exact ⟨n, hn, (S.mem_orders c).mpr ⟨s,hs,by simp [e]⟩⟩

/-!
### Applying descent with expansions

We are given an expansion in a parameter at c, over the small field. Here the
expansion needn't a priori be the one in `exp`; only its centre and absence of
ramification have to be checked. In this form it can serve as the rational
parameter in descent, even if other expansions use auxiliary coordinate/frame
choices over k.
-/

open PowerSeries

structure Chart (k₀ : Subfield k) where
  expand {n : ℕ} : (I n → k) →ₗ[k] k⟦X⟧
  mul {n m : ℕ} (s : I n → k) (t : I m → k) :
    expand (S.mul s t) = expand s * expand t
  unit {n : ℕ} {s : I n → k} (hs : s ≠ 0) (h : S.z s c = 0) : (expand s).order = 0
  simple : ∃ n, ∃ s : I n → k, (expand s).order = 1
  small {n : ℕ} {s : I n → k} (h : ∀ i, s i ∈ k₀) (j : ℕ) : coeff j (expand s) ∈ k₀

namespace Chart

variable {S c} (B : S.Chart c k₀)

private lemma scaled {t : I S.very → k} (ht : t ≠ 0) (htc : S.z t c = 1)
    (hs : s ≠ 0) :
    (B.expand s).order = S.z s c • (B.expand t).order := by
  induction he : S.z s c generalizing n with
  | zero => rw [B.unit hs he, zero_smul]
  | succ j ih =>
    obtain ⟨D,e⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr htc.ge)
    have dc : D c = 0 := by rw [e] at htc; simpa using htc
    let b := wt D + 2*S.g
    have low : wt D + 2*S.g ≤ (S.very + b)*S.d :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_right _ S.pos)
    obtain ⟨f,hf,ex⟩ := S.hits low c
    have nf : f ≠ 0 := by rintro rfl; simp at ex
    have ef : S.z f c = 0 := by simpa [S.order nf, dc] using ex
    suffices aux : ∀ r, r = S.very + (n+b) → ∀ u : I r → k, u ≠ 0 →
        S.z t ≤ S.z u → S.z u c = j+1 →
        (B.expand u).order = (j+1) • (B.expand t).order by
      have z := S.z_mul hs nf
      have := aux _ (by omega : n + (S.very+b) = _) _ (S.mul_ne hs nf)
        (by rw [e,z]
            exact add_le_add
              (Finsupp.single_le_iff.mpr (by omega)) ((S.mem_iff nf).mp hf))
        (by rw [z, Finsupp.add_apply, ef, he, add_zero])
      rwa [B.mul, order_mul, B.unit nf ef, add_zero] at this
    rintro _ rfl u hu lo ec
    obtain ⟨w,nw,rfl⟩ := S.divide ht hu
      (by have := Nat.le_mul_of_pos_right (n+b) S.pos; unfold b at *; omega) lo
    rw [S.z_mul ht nw, Finsupp.add_apply, htc] at ec
    rw [B.mul, order_mul, ih nw (by omega), succ_nsmul, add_comm]

lemma order (hs : s ≠ 0) : (B.expand s).order = S.z s c := by
  obtain ⟨t,e⟩ := S.tangent c
  have ht : t ≠ 0 := by rintro rfl; simp at e
  rw [S.order ht, Nat.cast_eq_one] at e
  rw [B.scaled ht e hs]
  obtain ⟨m,w,ew⟩ := B.simple
  have nw : w ≠ 0 := by rintro rfl; simp at ew
  rw [B.scaled ht e nw, nsmul_eq_mul] at ew
  have lo : (1 : ℕ∞) ≤ ↑(S.z w c) := Order.one_le_iff_ne_zero.mpr (by
    intro h; simp [h] at ew)
  have lo' : 1 ≤ (B.expand t).order := Order.one_le_iff_ne_zero.mpr (by
    intro h; simp [h] at ew)
  rw [← lo'.antisymm ((le_mul_of_one_le_left' lo).trans ew.le), nsmul_eq_mul, mul_one]

lemma injective : Function.Injective (B.expand (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro s e
  by_contra ne
  have := B.order ne
  simp [e] at this

private lemma move_mul (f : k →ₗ[k₀] k) {a b : k} (ha : a ∈ k₀) :
    f (a*b) = a * f b :=
  f.map_smul (⟨a,ha⟩ : k₀) b

omit [Nonempty C] in
private lemma commute (f : k →ₗ[k₀] k) (s : I n → k) (j) :
    coeff j (B.expand (fun i ↦ f (s i))) = f (coeff j (B.expand s)) := by
  have eq (t : I n → k) : coeff j (B.expand t) =
      ∑ i, t i * coeff j (B.expand (Pi.single i 1)) := by
    have tan : ∑ i, t i • (Pi.single i 1 : I n → k) = t := by
      ext; simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; rw [← tan]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [eq, eq s, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have small : coeff j (B.expand (Pi.single i 1)) ∈ k₀ :=
    B.small (by intro i'; rw [Pi.single_apply]; split <;> simp) j
  rw [mul_comm (s i), move_mul f small, mul_comm]

include B

lemma over : S.Over k₀ := by
  intro n m s hs t f
  let g := (Algebra.linearMap k₀ k).comp f
  change S.mul s (fun i ↦ g (t i)) = fun i ↦ g (S.mul s t i)
  apply B.injective
  ext j
  rw [B.commute, B.mul, B.mul, coeff_mul, coeff_mul, map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [B.commute, move_mul g (B.small hs _)])

private lemma mem :
    s ∈ S.thru n (Finsupp.single c j) ↔ j ≤ (B.expand s).order := by
  by_cases hs : s = 0
  · simp [hs]
  rw [S.mem_iff hs, B.order hs, Finsupp.single_le_iff, Nat.cast_le]

lemma marked (q : ℕ) : S.Rational k₀ (Finsupp.single c q) := by
  intro n _ f s hs
  let g := (Algebra.linearMap k₀ k).comp f
  change (fun i ↦ g (s i)) ∈ _
  rw [B.mem] at hs ⊢
  exact nat_le_order _ _ (fun j hj ↦ by
    rw [B.commute, coeff_of_lt_order _ ((Nat.cast_lt.mpr hj).trans_le hs), map_zero])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Spire.Chart
