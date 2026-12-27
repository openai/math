module

public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Polynomial spectral projectors, via elementary CRT. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open Polynomial

/-- An annihilator with nonzero constant coefficient. -/
structure Mask where
  P : ℂ[X]
  safe : P.eval 0 ≠ 0

namespace Mask

variable (M : Mask)

lemma ne : M.P ≠ 0 := fun h => M.safe (by simp [h])

def roots := M.P.roots.toFinset

variable {A : Type*} [Ring A] [Algebra ℂ A]

def Kills (F : A) := aeval F M.P = 0

def k (i : M.roots) : ℕ := rootMultiplicity i.val M.P
def block (i : M.roots) : ℂ[X] := (X - C i.val) ^ M.k i

lemma mem {x} : x ∈ M.roots ↔ M.P.eval x = 0 := by
  simp [roots, mem_roots M.ne, IsRoot]

lemma nz (i : M.roots) : i.val ≠ 0 :=
  fun h => M.safe (h ▸ M.mem.mp i.prop)

lemma pos (i : M.roots) : 0 < M.k i :=
  (rootMultiplicity_pos M.ne).mpr (M.mem.mp i.prop)

lemma dvd (i : M.roots) : M.block i ∣ M.P :=
  (le_rootMultiplicity_iff M.ne).mp le_rfl

lemma cop {i j : M.roots} (h : i ≠ j) : IsCoprime (M.block i) (M.block j) := by
  apply IsCoprime.pow
  rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot,
    IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero]
  exact fun e => h (Subtype.ext e)

lemma exists_peel (i : M.roots) :
    ∃ R : ℂ[X], M.P ∣ M.block i * R ∧ M.block i ∣ 1 - R := by
  obtain ⟨q,e,h⟩ := M.P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.ne i.val
  change _ = M.block i * q at e
  obtain ⟨a,b,t⟩ : IsCoprime (M.block i) q :=
    ((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr h).pow_left
  exact ⟨b*q, ⟨b, by rw [e]; ring⟩,
    by rw [← t, add_sub_cancel_right]; exact dvd_mul_left _ _⟩

def peel (i : M.roots) := (M.exists_peel i).choose
lemma spectral (i) : M.P ∣ M.block i * M.peel i := (M.exists_peel i).choose_spec.1
lemma self (i) : M.block i ∣ 1 - M.peel i := (M.exists_peel i).choose_spec.2

lemma other {i j} (h : i ≠ j) : M.block i ∣ M.peel j :=
  (M.cop h).dvd_of_dvd_mul_left ((M.dvd i).trans (M.spectral j))

lemma total_poly : M.P ∣ 1 - ∑ i, M.peel i := by
  by_cases hn : 1 - ∑ i, M.peel i = 0
  · rw [hn]; exact dvd_zero _
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots M.ne
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ M.P.roots
  · let i : M.roots := ⟨x,Multiset.mem_toFinset.mpr hx⟩
    rw [count_roots,count_roots,le_rootMultiplicity_iff hn,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),← sub_sub]
    change M.block i ∣ _
    exact dvd_sub (M.self i)
      (Finset.dvd_sum fun j hj => M.other (i := i) (j := j) (Finset.mem_erase.mp hj).1.symm)
  · simp [hx]

/-- Spectral projector. -/
def e (F : A) (i : M.roots) := aeval F (M.peel i)

lemma commute_poly {F b : A} (h : Commute b F) (R : ℂ[X]) :
    Commute b (aeval F R) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact Commute.mul_right (Algebra.commutes c b).symm (h.pow_right n)

variable {F : A}

lemma commute {b : A} (h : Commute b F) (i : M.roots) : Commute b (M.e F i) :=
  commute_poly h _

lemma e_map {B : Type*} [Ring B] [Algebra ℂ B] (g : A →ₐ[ℂ] B) (F : A) (i) :
    M.e (g F) i = g (M.e F i) := aeval_algHom_apply g _ _

namespace Kills
variable {M} (h : M.Kills F)
include h

lemma map {B : Type*} [Ring B] [Algebra ℂ B] (g : A →ₐ[ℂ] B) :
    M.Kills (g F) := by rw [Kills, aeval_algHom_apply, h, map_zero]

lemma kill {R : ℂ[X]} (hd : M.P ∣ R) : aeval F R = 0 := by
  obtain ⟨q,rfl⟩ := hd
  rw [map_mul,h,zero_mul]

lemma total : ∑ i, M.e F i = 1 := by
  have t := h.kill M.total_poly
  rw [map_sub,map_sum,map_one,sub_eq_zero] at t
  exact t.symm

lemma block_left (i : M.roots) : aeval F (M.block i) * M.e F i = 0 := by
  rw [e,← map_mul]
  exact h.kill (M.spectral i)

lemma kill_at {i} {R} (hd : M.block i ∣ R) : aeval F R * M.e F i = 0 := by
  obtain ⟨q,rfl⟩ := hd
  rw [mul_comm,map_mul,mul_assoc,h.block_left,mul_zero]

lemma off {i j} (hne : i ≠ j) : M.e F i * M.e F j = 0 := h.kill_at (M.other hne.symm)

lemma idem (i : M.roots) : IsIdempotentElem (M.e F i) := by
  have t := h.kill_at (M.self i)
  rw [map_sub,map_one,sub_mul,one_mul,sub_eq_zero] at t
  exact t.symm

lemma power (i : M.roots) :
    (F - algebraMap ℂ A i.val) ^ M.k i * M.e F i = 0 := by
  simpa [block] using h.block_left i

lemma nil (i : M.roots) :
    IsNilpotent ((F - algebraMap ℂ A i.val) * M.e F i) := by
  refine ⟨M.k i, ?_⟩
  rw [(M.commute (.refl F) i).sub_left (show Commute (algebraMap ℂ A i.val) _ from Algebra.commutes i.val _)
    |>.mul_pow, (h.idem i).pow_eq (M.pos i).ne', h.power]

lemma eigen (sep : M.P.Separable) (i : M.roots) :
    F * M.e F i = i.val • M.e F i := by
  have k : M.k i = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable sep _) (M.pos i)
  have t := h.power i
  rwa [k,pow_one,sub_mul,← Algebra.smul_def,sub_eq_zero] at t

end Kills

section Strip
variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- Remove a possible root zero. -/
lemma strip {x : R} {P : K[X]} (hx : IsLeftRegular x) (hp : P ≠ 0)
    (h : aeval x P = 0) :
    ∃ Q : K[X], Q ∣ P ∧ Q.eval 0 ≠ 0 ∧ aeval x Q = 0 := by
  obtain ⟨Q,e,hn⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [dvd_iff_isRoot] at hn
  rw [e,map_mul,map_pow,map_zero,sub_zero,aeval_X] at h
  refine ⟨Q,e ▸ dvd_mul_left _ _,hn,hx.pow _ (h.trans (mul_zero _).symm)⟩

end Strip

lemma exists_mask (hx : IsLeftRegular F) (h : IsAlgebraic ℂ F) :
    ∃ m : Mask, m.Kills F := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨Q,_,hn,hq⟩ := strip hx hp he
  exact ⟨⟨Q,hn⟩,hq⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_proj {K : Type*} [Field K] {e : Matrix ι ι K} (h : IsIdempotentElem e) :
    e.trace = e.rank := by
  have p : IsIdempotentElem e.toLin' := by
    change _ ∘ₗ _ = _
    rw [← Matrix.toLin'_mul,h.eq]
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ p).trace

namespace Kills
variable {M} {F b : Matrix ι ι ℂ} (h : M.Kills F)
include h

lemma trace_power (hc : Commute b F) (hb : IsIdempotentElem b) (i : M.roots) (n : ℕ) :
    (b * F ^ n * M.e F i).trace = (b * M.e F i).rank * i.val ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,pow_zero,mul_one]
    exact trace_proj (IsIdempotentElem.mul_of_commute (M.commute hc i) hb (h.idem i))
  | succ n ih =>
    rw [pow_succ' i.val,mul_left_comm _ i.val,← ih,← smul_eq_mul i.val,← Matrix.trace_smul,
      pow_succ,← sub_eq_zero,← Matrix.trace_sub,← mul_assoc b,mul_assoc,
      ← mul_smul_comm,← mul_sub,Algebra.smul_def,← sub_mul]
    apply IsNilpotent.eq_zero
    apply Matrix.isNilpotent_trace_of_isNilpotent
    have c : Commute (b * F^n) F := hc.mul_left ((Commute.refl F).pow_left _)
    exact ((c.sub_right (Commute.symm (Algebra.commutes _ _))).mul_right
      (M.commute c i)).isNilpotent_mul_left (h.nil i)

end Kills

/-- List of eigenvalues with given multiplicities. -/
def mult (r : M.roots → ℕ) : Multiset ℂ :=
  ∑ i, Multiset.replicate (r i) i.val

lemma sum_mult {T : Type*} [AddCommMonoid T] (r f) :
    ((M.mult r).map f).sum = ∑ i, r i • (f i.val : T) := by
  unfold mult
  generalize (Finset.univ : Finset (↥M.roots)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih => rw [Finset.sum_insert ni, Multiset.map_add,
      Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, ih, Finset.sum_insert ni]

lemma prod_mult {T : Type*} [CommMonoid T] (r f) :
    ((M.mult r).map f).prod = ∏ i, (f i.val : T) ^ r i := by
  unfold mult
  generalize (Finset.univ : Finset (↥M.roots)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih => rw [Finset.sum_insert ni, Multiset.map_add,
      Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, ih, Finset.prod_insert ni]

lemma count_mult (r x) :
    (M.mult r).count x = if h : x ∈ M.roots then r ⟨x,h⟩ else 0 := by
  have g : (M.mult r).count x = ∑ i, (Multiset.replicate (r i) i.val).count x :=
    map_sum (Multiset.countAddMonoidHom x) _ _
  rw [g]
  simp_rw [Multiset.count_replicate]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem (⟨x,h⟩ : M.roots) (Finset.mem_univ _), _root_.ite_eq_left rfl]
    exact fun _ _ n => _root_.ite_eq_right (fun e => n (Subtype.ext e))
  · rename_i h
    exact Finset.sum_eq_zero fun i _ => _root_.ite_eq_right (fun e : i.val = x => h (e ▸ i.prop))

lemma Kills.traces {M : Mask} {F b : Matrix ι ι ℂ} (h : M.Kills F)
    (hc : Commute b F) (hb : IsIdempotentElem b)
    {s : Multiset ℂ} (hm : ∀ n : ℕ, (s.map (· ^ n)).sum = (b * F ^ n).trace) :
    s = M.mult (fun i => (b * M.e F i).rank) := by
  apply Common.eq_of_power_sums
  intro n
  rw [hm,sum_mult,← mul_one (b * _),← h.total,Finset.mul_sum,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (h.trace_power hc hb i n).trans (nsmul_eq_mul _ _).symm

end Mask
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
