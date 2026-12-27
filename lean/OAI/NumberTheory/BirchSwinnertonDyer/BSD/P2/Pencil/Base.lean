module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Landscape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues

/-!
# Tools for good reduction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Pencil

open Real Filter
open scoped Classical

variable (P : Pencil) (v : AbsPlace)

abbrev At (k : ℕ) (s : P.USec) := s.Pure (fun _ ↦ k)

/-- Normalize the coordinate vector using the larger of x0,y0,
preferring y0. When using y0 this is 1; when y0 vanishes, x0=1.
-/
def normalizer (x : P.Point) : Qbar :=
  if 1 < v.abs (P.x0 x) then P.x0 x else 1

lemma abs_normalizer (x : P.Point) :
    v.abs (P.normalizer v x) = max 1 (v.abs (P.x0 x)) := by
  unfold normalizer
  split
  · exact (max_eq_right (le_of_lt ‹_›)).symm
  · rw [map_one,max_eq_left (not_lt.mp ‹_›)]

lemma normalizer_ne (x : P.Point) : P.normalizer v x ≠ 0 := by
  intro h
  have hn := P.abs_normalizer v x
  rw [h,map_zero] at hn
  exact (lt_irrefl 0) ((lt_of_lt_of_le zero_lt_one (le_max_left ..)).trans_le hn.ge)

/-- Normalized evaluation on sections of weight k. -/
def nVal (k : ℕ) (x : P.Point) : P.USec →ₗ[Qbar] Qbar :=
  (P.normalizer v x ^ k)⁻¹ • (P.uVal x).toLinearMap

lemma nVal_eq (k : ℕ) (x : P.Point) (s : P.USec) :
    P.nVal v k x s = (P.normalizer v x ^ k)⁻¹ * P.uVal x s := rfl

lemma nVal_eq_zero (k : ℕ) (x : P.Point) (s : P.USec) :
    P.nVal v k x s = 0 ↔ P.uVal x s = 0 := by
  simp [nVal_eq, pow_ne_zero k (P.normalizer_ne v x)]

lemma nVal_mul (m n : ℕ) (x : P.Point) (s t : P.USec) :
    P.nVal v (m+n) x (s*t) = P.nVal v m x s * P.nVal v n x t := by
  simp only [nVal_eq,pow_add,map_mul,mul_inv_rev]
  ring

def chord (x y : P.Point) : ℝ :=
  if x = y then 0 else exp (-P.contact v x y)

@[simp] lemma chord_self (x : P.Point) : P.chord v x x = 0 := _root_.ite_eq_left rfl

lemma chord_nonneg (x y : P.Point) : 0 ≤ P.chord v x y := by
  unfold chord; split <;> positivity

lemma chord_pos {x y : P.Point} (h : x ≠ y) : 0 < P.chord v x y := by
  rw [chord,_root_.ite_eq_right h]; positivity

lemma chord_le_one (x y : P.Point) : P.chord v x y ≤ 1 := by
  unfold chord; split
  · exact zero_le_one
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (P.contact_nonneg ..))


structure MetricLaws : Prop where
  nonarch : ¬ v.IsArch
  symm (x y : P.Point) : P.contact v x y = P.contact v y x
  ultra (x y z : P.Point) : P.chord v x z ≤ max (P.chord v x y) (P.chord v y z)
  whole {k : ℕ} {s : P.USec} (h : P.At k s) (hs : P.WholeAt v s)
    (x : P.Point) : v.abs (P.nVal v k x s) ≤ 1
  lip {k : ℕ} {s : P.USec} (h : P.At k s) (hs : P.WholeAt v s)
    (x y : P.Point) : v.abs (P.nVal v k x s - P.nVal v k y s) ≤ P.chord v x y
  separate (x y : P.Point) :
    ∃ s : P.USec, P.At P.very s ∧ P.WholeAt v s ∧ P.uVal x s = 0 ∧
      v.abs (P.nVal v P.very y s) = P.chord v x y
  pad (x : P.Point) (k : ℕ) :
    ∃ s : P.USec, P.At k s ∧ P.WholeAt v s ∧ P.nVal v k x s = 1


def ProdLaw : Prop :=
  ∀ ⦃n m : ℕ⦄ ⦃s t : P.USec⦄, P.Primitive v n s → P.Primitive v m t →
    P.Primitive v (n + m) (s * t)

def rootProd (s : P.USec) (y : P.Point) : ℝ :=
  s.zeros.prod fun x j ↦ P.chord v x y ^ j

/-- Value at y on model formula. -/
def Endpoint : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃s : P.USec⦄, P.Primitive v n s → ∀ y : P.Point,
    v.abs (P.nVal v n y s) = P.rootProd v s y

/-! Elementary integrality API -/

lemma whole_zero : P.WholeAt v 0 := by intro; simp

lemma whole_one : P.WholeAt v 1 := by
  intro m; rw [Sec.uni_one,Finsupp.single_apply]
  split <;> simp

lemma whole_uMon (m : P.Mon) : P.WholeAt v (P.uMon m) := by
  intro i; rw [Sec.uni_uMon,Finsupp.single_apply]
  split <;> simp

variable {P v} {s t : P.USec}

lemma WholeAt.add (hn : ¬ v.IsArch) (h : P.WholeAt v s) (k : P.WholeAt v t) :
    P.WholeAt v (s+t) := by
  intro m
  rw [Sec.uni_add, Finsupp.add_apply]
  exact (AbsPlace.nonarch hn ..).trans (max_le (h m) (k m))

lemma WholeAt.neg (h : P.WholeAt v s) : P.WholeAt v (-s) := by
  intro m
  rw [Sec.uni_neg,Finsupp.neg_apply,AbsoluteValue.map_neg]
  exact h m

lemma WholeAt.sub (hn : ¬ v.IsArch) (h : P.WholeAt v s) (k : P.WholeAt v t) :
    P.WholeAt v (s-t) := by
  rw [sub_eq_add_neg]; exact h.add hn k.neg

lemma WholeAt.smul (h : P.WholeAt v s) {a : Qbar} (ha : v.abs a ≤ 1) :
    P.WholeAt v (a • s) := by
  intro m; rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) ha) (h m)

lemma whole_sum (hn : ¬ v.IsArch) {J : Type*} {z : Finset J} {f : J → P.USec}
    (h : ∀ i ∈ z, P.WholeAt v (f i)) : P.WholeAt v (∑ i ∈ z, f i) :=
  Finset.sum_induction f _ (fun _ _ ↦ WholeAt.add hn) (P.whole_zero v) h

lemma WholeAt.mul (hn : ¬ v.IsArch) (h : P.WholeAt v s) (k : P.WholeAt v t) :
    P.WholeAt v (s*t) := by
  rw [← Sec.sum_uMon s, ← Sec.sum_uMon t, Finset.sum_mul]
  refine whole_sum hn fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine whole_sum hn fun u _ ↦ ?_
  rw [smul_mul_assoc,mul_smul_comm]
  refine WholeAt.smul (WholeAt.smul ?_ (k u)) (h m)
  intro i; rw [Sec.uni_uMon_mul_uMon]
  exact AbsPlace.abs_le_one hn (P.integral_times ..)

lemma whole_prod (hn : ¬ v.IsArch) {J : Type*} {z : Finset J} {f : J → P.USec}
    (h : ∀ i ∈ z, P.WholeAt v (f i)) : P.WholeAt v (∏ i ∈ z, f i) :=
  Finset.prod_induction f _ (fun _ _ ↦ WholeAt.mul hn) (P.whole_one v) h


lemma WholeAt.pow (hn : ¬ v.IsArch) (h : P.WholeAt v s) (k : ℕ) : P.WholeAt v (s^k) := by
  induction k with
  | zero => rw [pow_zero]; exact P.whole_one v
  | succ k ih => rw [pow_succ]; exact ih.mul hn h

variable {n : ℕ}

lemma primitive_of_coeff (h : P.At n s) (hw : P.WholeAt v s)
    (m : P.Mon) (hm : v.abs (s.uni m) = 1) :
    P.Primitive v n s := by
  have hs : s ≠ 0 := by rintro rfl; simp at hm
  refine ⟨h, hs, le_antisymm ?_ ((P.root_nonneg_iff v hs).mpr hw)⟩
  apply neg_nonneg.mp
  apply Real.one_le_exp_iff.mp
  rw [← hm]
  exact P.root_bound v s m

lemma factor_primitive (v : AbsPlace) (h : P.At n s) (hne : s ≠ 0) :
    ∃ (m : P.Mon) (u : P.USec), P.Primitive v n u ∧
      u.uni m = 1 ∧ s.uni m ≠ 0 ∧ s = s.uni m • u := by
  have : s.uni.support.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using hne
  obtain ⟨m,hm,hmx⟩ := Finset.exists_max_image _ (fun i ↦ v.abs (s.uni i)) this
  have ne := Finsupp.mem_support_iff.mp hm
  let u := (s.uni m)⁻¹ • s
  have eq : u.uni m = 1 := by
    rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,inv_mul_cancel₀ ne]
  have w : P.WholeAt v u := by
    intro i
    rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,map_inv₀,
      inv_mul_le_iff₀ (v.abs.pos ne), mul_one]
    by_cases hi : s.uni i = 0
    · rw [hi,map_zero]; exact v.abs.nonneg _
    exact hmx i (Finsupp.mem_support_iff.mpr hi)
  exact ⟨m,u,primitive_of_coeff (h.smul _) w m (by rw [eq,map_one]),
    eq,ne,(smul_inv_smul₀ ne s).symm⟩

lemma Primitive.root_scalar (h : P.Primitive v n s) {a : Qbar} (ha : a ≠ 0) :
    P.root v (a • s) = -log (v.abs a) := by
  rw [P.root_smul v h.ne ha,h.root_eq,zero_sub]

lemma Primitive.coeff (h : P.Primitive v n s) : ∃ m : P.Mon, v.abs (s.uni m) = 1 := by
  obtain ⟨m,u,hu,_,ne,eq⟩ := factor_primitive v h.pure h.ne
  have e := h.root_eq
  rw [eq,hu.root_scalar ne, neg_eq_zero] at e
  exact ⟨m, by rw [← Real.exp_log (v.abs.pos ne),e,Real.exp_zero]⟩

lemma Primitive.whole_scalar_iff (h : P.Primitive v n s) (a : Qbar) :
    P.WholeAt v (a • s) ↔ v.abs a ≤ 1 := by
  refine ⟨fun hw ↦ ?_, h.wholeAt.smul⟩
  obtain ⟨m,hm⟩ := h.coeff
  have r := hw m
  rwa [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,hm,mul_one] at r


lemma Primitive.scalar_iff (h : P.Primitive v n s) (a : Qbar) :
    P.Primitive v n (a • s) ↔ v.abs a = 1 := by
  constructor
  · intro g
    have ne : a ≠ 0 := by rintro rfl; simpa using g.ne
    have e := g.root_eq
    rw [h.root_scalar ne, neg_eq_zero] at e
    rw [← Real.exp_log (v.abs.pos ne),e,Real.exp_zero]
  · intro e
    obtain ⟨m,hm⟩ := h.coeff
    refine primitive_of_coeff (h.pure.smul a) (h.wholeAt.smul e.le) m ?_
    rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,e,hm,mul_one]

lemma ProdLaw.cancel_whole (h : P.ProdLaw v) (hs : P.Primitive v n s) {m} (ht : P.At m t)
    (w : P.WholeAt v (s * t)) : P.WholeAt v t := by
  by_cases he : t = 0
  · rw [he]; exact P.whole_zero v
  obtain ⟨i,u,hu,_,_,eq⟩ := factor_primitive v ht he
  rw [eq,hu.whole_scalar_iff]
  rwa [eq,mul_smul_comm,(h hs hu).whole_scalar_iff] at w

lemma MetricLaws.chord_comm (h : P.MetricLaws v) (x y : P.Point) :
    P.chord v x y = P.chord v y x := by rw [chord,chord,eq_comm (a := x),h.symm x y]

lemma MetricLaws.primitive_val (h : P.MetricLaws v)
    (hs : P.At n s) (hw : P.WholeAt v s)
    (x : P.Point) (he : v.abs (P.nVal v n x s) = 1) :
    P.Primitive v n s := by
  obtain ⟨i,u,hu,_,_,eq⟩ := factor_primitive v hs (by rintro rfl; simp at he)
  rw [eq, map_smul, smul_eq_mul,map_mul] at he
  rw [eq, hu.scalar_iff]
  apply le_antisymm (hw i)
  have hle := mul_le_of_le_one_right (v.abs.nonneg (s.uni i)) (h.whole hu.pure hu.wholeAt x)
  rwa [he] at hle

lemma very_pos (P : Pencil) : 0 < P.very := by unfold very; positivity


/-! A section leaving a bounded number of residual zeros -/

variable (P)

def supplyCost := (∑ g, P.start g)

lemma supply (D : P.Point →₀ ℕ) :
    ∃ (n : ℕ) (s : P.USec),
      n * P.deg ≤ D.sum (fun _ i ↦ i) + P.supplyCost ∧
      P.At n s ∧ s ≠ 0 ∧ D ≤ s.zeros := by
  have hdp : 0 < P.deg := Fintype.card_pos_iff.mpr ⟨P.unit⟩
  let d := D.sum fun _ i ↦ i
  let g := ∑ i, P.start i
  let n := (d + g) / P.deg
  have hc : d < Fintype.card (P.HMon n) := by
    have h : d + g < (n + 1) * P.deg := (Nat.div_lt_iff_lt_mul hdp).mp (Nat.lt_succ_self n)
    exact Nat.lt_of_add_lt_add_right (h.trans_le (P.card_hMon_lower _))
  let I := (x : D.support) × Fin (D x)
  have e : Fintype.card I = d := by
    simp [I,d,Fintype.card_sigma, Finsupp.sum, Finset.sum_attach]
  let f : (P.HMon n → Qbar) →ₗ[Qbar] (I → Qbar) :=
    LinearMap.pi fun i ↦ (LinearMap.proj i.2).comp (P.taylor i.1 n _).mulVecLin
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa [Module.finrank_pi, e] using hc))
  let s := P.uEquiv.symm (P.inflate n z)
  have eq : s.uni = P.inflate n z := P.uEquiv.apply_symm_apply _
  have hs : P.At n s := by
    apply (s.pure_uni_iff n).mp; rw [eq]; exact P.pure_inflate n z
  have sn : s ≠ 0 := by
    intro he; apply hne; apply P.inflate_injective n
    rw [← eq, he, Sec.uni_zero, map_zero]
  refine ⟨n,s,Nat.div_mul_le_self ..,hs,sn,?_⟩
  intro x
  by_cases hx : D x = 0
  · rw [hx]; exact Nat.zero_le _
  have hk : (P.taylor x n (D x)).mulVec z = 0 :=
    funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨⟨x,Finsupp.mem_support_iff.mpr hx⟩,i⟩
  have hh := (P.taylor_mulVec_eq_zero_iff ..).mp hk
  rw [← eq, ← P.uExpansion_apply, ← P.order_unit, ← hs.zeros_eq sn] at hh
  exact_mod_cast hh

end BSD.P2.Pencil

namespace BSD.P2.Pencil.Reduce

open scoped Classical

abbrev pt {α : Type} (x : α) := Finsupp.single x (1 : ℕ)

@[elab_as_elim]
lemma divisor_induction {α : Type} {motive : (α →₀ ℕ) → Prop} (D : α →₀ ℕ)
    (zero : motive 0) (step : ∀ x D, motive D → motive (pt x + D)) : motive D := by
  induction D using Finsupp.induction with
  | zero => exact zero
  | single_add x n D _ hn ih =>
    clear hn
    induction n with
    | zero => simpa
    | succ n ih' =>
      rw [add_comm n,Finsupp.single_add,add_assoc]
      exact step _ _ ih'

lemma pt_le_iff {α : Type} (x : α) (D : α →₀ ℕ) :
    pt x ≤ D ↔ x ∈ D.support := by
  rw [Finsupp.single_le_iff,Nat.one_le_iff_ne_zero,Finsupp.mem_support_iff]

end BSD.P2.Pencil.Reduce

end OAI.NumberTheory.BirchSwinnertonDyer
