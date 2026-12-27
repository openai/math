module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Settlement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-! From calibrated scores to projected local lengths. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

namespace Branch
open Potential Germ Common

variable {p : Nat.Primes}

def mark (p : Nat.Primes) (z : ℂ) := (P p z)⁻¹

lemma leaf_zero (x z) : leaf p x z = 0 ↔ x = mark p z := by
  have h : P p z ≠ 0 := by rw [power]; exact Complex.exp_ne_zero _
  rw [leaf, sub_eq_zero, eq_comm, mark, ← one_div, eq_div_iff h]

lemma number_eq_ncard (p : Nat.Primes) (D x) :
    number p D x = (knots p D x).ncard := by
  rw [number, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private def flower (p : Nat.Primes) (m : Multiset ℂ) (z) :=
  (m.map (fun x => leaf p x z)).prod

private lemma flower_order (p : Nat.Primes) (m : Multiset ℂ) (z) :
    AnalyticAt ℂ (flower p m) z ∧ analyticOrderAt (flower p m) z = m.count (mark p z) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [show flower p 0 = fun _ => 1 by ext w; simp [flower], Multiset.count_zero, Nat.cast_zero]
    exact ⟨analyticAt_const, analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero⟩
  | @cons x m ih =>
    rw [show flower p (x ::ₘ m) = flower p m * leaf p x by
      ext w; rw [Pi.mul_apply,mul_comm]; simp [flower]]
    have ha := (diff p x).analyticAt z
    refine ⟨ih.1.mul ha, ?_⟩
    rw [analyticOrderAt_mul ih.1 ha, ih.2, Multiset.count_cons, Nat.cast_add]
    congr 1
    split
    · rename_i h
      rw [Nat.cast_one]
      have e := (leaf_zero x z).mpr h.symm
      exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e (simple p x z e)
    · rename_i h
      rw [Nat.cast_zero]
      exact ha.analyticOrderAt_eq_zero.mpr ((leaf_zero x z).not.mpr (Ne.symm h))

variable {E : Euler Nat.Primes}

lemma order (hm : (E p).Monic) (z) :
    analyticOrderAt (E.D p) z = (E p).roots.count (mark p z) := by
  rw [show E.D p = flower p (E p).roots by ext w; exact Euler.D_eq_prod hm w]
  exact (flower_order p _ z).2

lemma order_nat (hm : (E p).Monic) (z) :
    analyticOrderNatAt (E.D p) z = (E p).roots.count (mark p z) := by
  rw [analyticOrderNatAt, order hm, ENat.toNat_natCast]

def weight (E : Euler Nat.Primes) (p : Nat.Primes) (D : Disk) : ℝ :=
  ∑ᶠ z ∈ D.set, (analyticOrderNatAt (E.D p) z : ℝ)

def logD (E : Euler Nat.Primes) (p : Nat.Primes) (z : ℂ) := Real.log ‖E.D p z‖

lemma atomic_logD (E : Euler Nat.Primes) (p : Nat.Primes) :
    Atomic (logD E p) :=
  atomicOn_log_norm (fun z _ => (E.analyticAt_D p z).meromorphicAt)

lemma residue_logD (hm : (E p).Monic) (z) :
    residue (logD E p) z = analyticOrderNatAt (E.D p) z := by
  have ha := E.analyticAt_D p z
  unfold logD
  rw [residue_log_norm ha.meromorphicAt, ha.meromorphicOrderAt_eq, order hm, order_nat hm]
  simp

lemma measure (hm : (E p).Monic) :
    ∃ μ, HasCurvature (logD E p) μ ∧ ∀ D : Disk, μ.eval D.set = weight E p D := by
  have a := atomic_logD E p
  have c := a.hasCurvature isOpen_univ
  refine ⟨_, c, fun D => ?_⟩
  rw [c.eval_atomic a D.compact (Set.subset_univ _)]
  exact finsum_mem_congr rfl fun z _ => residue_logD hm z

lemma weight_nonneg (E : Euler Nat.Primes) (p : Nat.Primes) (D) :
    0 ≤ weight E p D := finsum_nonneg fun _ => finsum_nonneg fun _ => Nat.cast_nonneg _

lemma finite_order (hm : (E p).Monic) (D : Disk) :
    (D.set ∩ Function.support (fun z => (analyticOrderNatAt (E.D p) z : ℝ))).Finite := by
  rw [← funext (residue_logD hm)]
  exact (atomic_logD E p).finite_residues D.compact (Set.subset_univ _)

lemma weight_zero (hm : (E p).Monic) (D : Disk) :
    weight E p D = 0 ↔ ∀ z ∈ D.set, E.D p z ≠ 0 := by
  let h := finite_order hm D
  have b (z) : E.D p z ≠ 0 ↔ (analyticOrderNatAt (E.D p) z : ℝ) = 0 := by
    rw [← (E.analyticAt_D p z).analyticOrderAt_eq_zero, order hm, order_nat hm]
    simp
  rw [weight, finsum_mem_eq_sum _ h, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  simp_rw [b]
  exact ⟨fun hz z hD => by_contra fun hn => hn (hz z (h.mem_toFinset.mpr ⟨hD,hn⟩)),
    fun hz z hm => hz z (h.mem_toFinset.mp hm).1⟩

private lemma number_sum {D : Disk} {s : Finset ℂ} (hs : (s : Set ℂ) ⊆ D.set)
    (m : Multiset ℂ) (h : ∀ z ∈ D.set, mark p z ∈ m → z ∈ s) :
    (m.map (number p D)).sum = ∑ z ∈ s, m.count (mark p z) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons x m ih =>
    simp_rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
    rw [Finset.sum_add_distrib, ih (fun z hz hm => h z hz (by simp [hm])), add_comm, Finset.sum_boole]
    congr 1
    have e : knots p D x = (↑(s.filter (fun z => mark p z = x)) : Set ℂ) := by
      ext z
      simp only [knots, Slide.zeros, leaf_zero,
        Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun ⟨hz,he⟩ => ⟨h z hz (Multiset.mem_cons.mpr (.inl he.symm)), he.symm⟩,
        fun ⟨hz,he⟩ => ⟨hs hz, he.symm⟩⟩
    rw [number_eq_ncard, e, Set.ncard_coe_finset, Nat.cast_id]

lemma weight_eq_sum (hm : (E p).Monic) (D : Disk) :
    weight E p D = ((E p).roots.map (number p D)).sum := by
  let h := finite_order hm D
  rw [weight, finsum_mem_eq_sum _ h, number_sum (s := h.toFinset)
    (fun _ hz => (h.mem_toFinset.mp hz).1)]
  · simp_rw [order_nat hm, Nat.cast_sum]
  · intro z hz hmark
    refine h.mem_toFinset.mpr ⟨hz,?_⟩
    change (analyticOrderNatAt _ z : ℝ) ≠ 0
    rw [order_nat hm]
    exact_mod_cast (Multiset.count_pos.mpr hmark).ne'

end Branch

open Delta P4 P4.Invariant Basket
open scoped TensorProduct

attribute [-simp] End.one_def End.mul_def

variable {Y : Primary} {p : Nat.Primes} {s : Setting}
variable {N : Mask} {J : Type*} [Ring J]

open Limits SharedCat Common Germ

namespace Tallies

variable {b : ℂ ⊗[ℤ] J} {E : Euler Nat.Primes}

private lemma fixed [Algebra ℚ_[s.p] ℂ] {r : J →+* End s.Y.obj} (d : Datum s.B)
    (h : Tallies s.Y s.p r b E) (t : N.Fits s.Y s.p) (i : Precision.Index) (D : Disk) :
    erk (diskMap i D (weft (localPair d s.S s.hs s.p s.hp) s.hy r b).coeHom 2) =
      ENNReal.ofReal (2 * d.degree * Branch.weight E s.p D) := by
  obtain ⟨u,hu,m⟩ := local_slot s
  refine (u.listens _ _ _ _ (hu d) t b).trans (congrArg _ ?_)
  rw [Branch.weight_eq_sum h.monic, h.mult t, N.sum_mult, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scale h t m, smul_eq_mul,Nat.cast_mul,mul_comm,← mul_assoc]

variable {B : Basin} {S : Finset Nat.Primes} [Algebra ℚ_[p] ℂ] {r : J →+* End Y.obj}
variable (d : Datum B) (hs : Guarded S) (hp : p ∉ S) (hy : Entry S Y)

/-- Local length in degree two, projected. -/
lemma mass (h : Tallies Y p r b E) (t : N.Fits Y p) (i : Precision.Index) (D : Disk) :
    erk (diskMap i D (weft (localPair d S hs p hp) hy r b).coeHom 2) =
      ENNReal.ofReal (2 * d.degree * Branch.weight E p D) := by
  let s : Setting := ⟨B,S,hs,p,hp,Y,hy,B.spare,B.spare_live,B.spare_fresh⟩
  let : Algebra ℚ_[s.p] ℂ := inferInstanceAs (Algebra ℚ_[p] ℂ)
  exact fixed (s := s) d h t i D

lemma length (h : Tallies Y p r 1 E) (t : N.Fits Y p) (i : Precision.Index) (D : Disk) :
    elen (diskObj i D ((localPair d S hs p hp).obj ⟨_,hy⟩) 2) =
      ENNReal.ofReal (2 * d.degree * Branch.weight E p D) := by
  rw [← h.mass d hs hp hy t i D,map_one, End.coeHom_one,diskMap,(coho ..).map_id,erk_id]

lemma vanish (h : Tallies Y p r 1 E) (t : N.Fits Y p) (i : Precision.Index) (D : Disk) :
    IsZero (diskObj i D ((localPair d S hs p hp).obj ⟨_,hy⟩) 2) ↔
      d.degree = 0 ∨ ∀ z ∈ D.set, E.D p z ≠ 0 := by
  have q {x : ℝ} (h : 0 ≤ x) : x ≤ 0 ↔ x = 0 := ⟨fun l => le_antisymm l h, fun h => h.le⟩
  rw [← elen_eq_zero, h.length _ _ _ _ t, ENNReal.ofReal_eq_zero, q
      (mul_nonneg (mul_nonneg (by norm_num) d.degree_nonneg) (Branch.weight_nonneg ..)),
      mul_eq_zero, mul_eq_zero, Branch.weight_zero h.monic]
  simp

end Tallies
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
