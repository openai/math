module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Fiber


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Filter Function
open scoped Classical
variable {K : Type}
variable {v : AbsPlace}

abbrev Param (K : Type) := K → Qbar
abbrev Fn (K : Type) := Param K → Qbar

inductive Regular : Fn K → Prop where
| const (c) : Regular (fun _ => c)
| coord (i) : Regular (fun z => z i)
| add {f g} : Regular f → Regular g → Regular (fun z => f z + g z)
| mul {f g} : Regular f → Regular g → Regular (fun z => f z * g z)

@[expose] def ball (v : AbsPlace) (z : Param K) : Prop := ∀ i, v.abs (z i) ≤ 1

@[expose] def large := comap (fun (v : AbsPlace) => v.base) cofinite

theorem large_finite : ∀ᶠ v in large, ¬ v.IsArch :=
  eventually_comap.mpr ((eventually_cofinite_ne _).mono (fun _ hp _ e h => hp (e.symm.trans h)))


theorem large_unit {c : Qbar} (hc : c ≠ 0) :
    ∀ᶠ v in large, v.abs c = 1 := by
  apply eventually_comap.mpr
  filter_upwards [(Pole.growth c).finite_baseSupport.eventually_cofinite_notMem]
  rintro _ h v rfl
  have k : Pole.growth c (.inl v) = 0 := by_contra fun hn => h (Pole.mem_baseSupport hn)
  rw [Pole.growth_inl] at k
  rw [← Real.exp_log (v.abs.pos_iff.mpr hc),k,Real.exp_zero]

namespace Regular

variable {f : Fn K} {I : Type}

theorem pow (h : Regular f) (n : ℕ) : Regular (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using (const (K := K) 1)
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem sum (s : Finset I) {p : I → Fn K} (h : ∀ i, Regular (p i)) :
    Regular (fun z => ∑ i ∈ s, p i z) := by
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod (s : Finset I) {p : I → Fn K} (h : ∀ i, Regular (p i)) :
    Regular (fun z => ∏ i ∈ s, p i z) := by
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

section
variable [Fintype I] [DecidableEq I]
    {p : Param K → Matrix I I Qbar} (hp : ∀ i j, Regular (fun z => p z i j))
include hp

theorem det : Regular (fun z => (p z).det) := by
  simp only [Matrix.det_apply']
  exact sum _ (fun _ => mul (const _) (prod _ (fun _ => hp _ _)))

theorem adj (i j) : Regular (fun z => (p z).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro a b
  rcases eq_or_ne a j with rfl|ne
  · simp; exact const _
  · simp only [Matrix.updateRow_ne ne]; exact hp a b

end


theorem integral (hf : Regular f) :
    ∀ᶠ v in large, ∀ z, ball v z → v.abs (f z) ≤ 1 := by
  induction hf with
  | const c =>
    by_cases hc : c = 0
    · simp [hc]
    filter_upwards [large_unit hc] with v h z _ using h.le
  | coord i => exact Eventually.of_forall (fun _ _ h => h i)
  | add _ _ a b =>
    filter_upwards [large_finite,a,b] with v hv a b z hz using
      (AbsPlace.nonarch hv _ _).trans (max_le (a z hz) (b z hz))
  | mul _ _ a b =>
    filter_upwards [a,b] with v a b z hz
    rw [map_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (a z hz)) (b z hz)

theorem bound (hf : Regular f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v z, ball v z → v.abs (f z) ≤ B := by
  induction hf with
  | const c =>
    obtain ⟨B,h⟩ := (AbsPlace.finite_range_abs c).bddAbove
    exact ⟨max 0 B,le_max_left ..,fun v _ _ => le_max_of_le_right (h (Set.mem_range_self v))⟩
  | coord i => exact ⟨1,zero_le_one,fun _ _ h => h i⟩
  | add _ _ a b =>
    obtain ⟨s,hs,a⟩ := a
    obtain ⟨t,ht,b⟩ := b
    exact ⟨_,add_nonneg hs ht,fun v z h =>
      (v.abs.add_le ..).trans (add_le_add (a v z h) (b v z h))⟩
  | mul _ _ a b =>
    obtain ⟨s,hs,a⟩ := a
    obtain ⟨t,ht,b⟩ := b
    exact ⟨_,mul_nonneg hs ht,fun v z h =>
      (map_mul ..).trans_le (mul_le_mul (a v z h) (b v z h) (v.abs.nonneg _) hs)⟩

end Regular

variable [Fintype K] {P : K → Pencil}

theorem regular_vector (s : Sec P) (g) : Regular (fun z => vector z s g) := by
  simp only [vector]
  induction s using Sec.induction_on with
  | zero => simp; exact .const _
  | add _ _ a b => simp only [map_add]; exact a.add b
  | smul _ _ a => simp only [map_smul,smul_eq_mul]; exact .mul (.const _) a
  | mon m =>
    simp only [entry,diskData,see_ofMon,disks,Pi.zero_apply,disk_zero,poly_mon]
    apply Regular.prod
    intro i
    split
    · simp; exact .pow (.coord i) _
    · simp; exact .const _


private theorem regular_mult (s : Sec P) (g h) : Regular (fun z => mult z s g h) :=
  regular_vector ..

variable [DecidableEq K]

private theorem regular_gram (g h) : Regular (fun z => gram P z g h) :=
  Regular.sum _ fun _ => regular_mult _ _ _

omit [DecidableEq K] in
private theorem dirt (full : ∀ i, (P i).IsFull) :
    ∃ d : Fn K, Regular d ∧ ∀ z, d z ≠ 0 ↔ Clean P z := by
  let T i := (finite_dirty (full i)).toFinset
  refine ⟨fun z => ∏ i, ∏ a ∈ T i, (z i - a),
    .prod _ (fun i => .prod _ (fun a => by
      simp only [sub_eq_add_neg]; exact (Regular.coord i).add (.const (-a)))),?_⟩
  intro z
  simp only [prod_ne_zero_iff,mem_univ,true_implies,T,Set.Finite.mem_toFinset,
    _root_.Set.mem_ofPred_eq,sub_ne_zero,Clean]
  exact ⟨fun h => ⟨full,fun i => by_contra fun hn => h i _ hn rfl⟩,
    fun h i _ k e => k (e ▸ h.2 i)⟩

/-- Q clears denominators of an inverse. -/
structure Clears (Q : Fn K) (M : Param K → Square P) : Prop where
  unit (z) : Q z ≠ 0 → IsUnit (M z).det
  num (i j) : ∃ f, Regular f ∧ ∀ z, Q z ≠ 0 → Q z * ((M z)⁻¹ i j) = f z

private theorem clears {Q d : Fn K} {M : Param K → Square P}
    (hd : Regular d) (hm : ∀ i j, Regular (fun z => M z i j))
    (eq : ∀ z, Q z = d z * (M z).det) :
    Clears Q M := by
  have h z (ne : Q z ≠ 0) : IsUnit (M z).det :=
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (eq z ▸ ne))
  refine ⟨h,fun i j => ⟨_,hd.mul (Regular.adj hm i j),fun z ne => ?_⟩⟩
  rw [eq,mul_assoc]

  rw [Matrix.inv_def, Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul,
    mul_inv_cancel_left₀ (h z ne).ne_zero]

structure Guard (x : Sec P) (Q : Fn K) : Prop where
  regular : Regular Q
  witness : ∃ z, (∀ i, circle (z i)) ∧ Q z ≠ 0
  clean (z) : Q z ≠ 0 → Clean P z
  gram : Clears Q (gram P)
  mult : Clears Q (fun z => mult z x)

variable {x : Sec P}

theorem guard_exists {w} (full : ∀ i, (P i).IsFull) (hx : x.Pure w) (ne : x ≠ 0) :
    ∃ Q, Guard x Q := by
  obtain ⟨d,hd,e⟩ := dirt full
  have hg := Regular.det (regular_gram (P := P))
  have hm := Regular.det (regular_mult x)
  refine ⟨_, (hd.mul hg).mul hm, ?_, fun z k =>
    (e z).mp (left_ne_zero_of_mul (left_ne_zero_of_mul k)),
    clears (hd.mul hm) regular_gram (fun z => mul_right_comm ..),
    clears (hd.mul hg) (regular_mult x) (fun _ => rfl)⟩
  obtain ⟨z,hz,u⟩ := witness full hx ne
  have c : Clean P z := ⟨full,fun i => (hz i).2⟩
  refine ⟨z,fun i => (hz i).1,mul_ne_zero (mul_ne_zero ((e z).mpr c) c.gram_unit.ne_zero) ?_⟩
  rw [c.mult_det]
  exact prod_ne_zero_iff.mpr fun i _ => u _ (c.enumPeers i).2


variable {Q : Fn K} {M : Param K → Square P}

theorem Clears.integral (h : Clears Q M) :
    ∀ᶠ v in large, ∀ i j z, ball v z → 1 ≤ v.abs (Q z) → v.abs ((M z)⁻¹ i j) ≤ 1 := by
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  obtain ⟨f,hf,e⟩ := h.num i j
  filter_upwards [hf.integral] with v hv z hz l
  apply (le_mul_of_one_le_left (v.abs.nonneg _) l).trans
  rw [← map_mul, e z (v.abs.pos_iff.mp (zero_lt_one.trans_le l))]
  exact hv z hz

theorem Clears.bound (h : Clears Q M) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v z, ball v z → r ≤ v.abs (Q z) → ∀ i j, v.abs ((M z)⁻¹ i j) ≤ B := by
  choose f hf e using h.num
  choose C _ b using fun i j => (hf i j).bound
  obtain ⟨c,hc⟩ := (Set.finite_range (uncurry C)).bddAbove
  refine ⟨max 0 (c/r),le_max_left ..,fun v z hz l i j => le_max_of_le_right ?_⟩
  rw [le_div_iff₀ hr,mul_comm]
  apply (mul_le_mul_of_nonneg_right l (v.abs.nonneg _)).trans
  rw [← map_mul,e i j z (v.abs.pos_iff.mp (hr.trans_le l))]
  exact (b i j v z hz).trans (hc (Set.mem_range_self (i,j)))


private theorem bounded_generators (P : K → Pencil) :
    ∃ B, 0 ≤ B ∧ ∀ (v : AbsPlace) p, (∀ i, p i ∈ Low (P i)) →
      ∀ g : Gens P, v.abs (ptEval p (axisGen g)) ≤ B := by
  choose C hC h using fun i => generator_bound (P i)
  refine ⟨∏ i, C i,prod_nonneg (fun i _ => zero_le_one.trans (hC i)),fun v p hp g => ?_⟩
  rw [axisGen, ptEval_ofMon, map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => v.abs.nonneg _) (fun i _ => ?_)
  simpa [tip,PencilData.term,Pencil.g0] using (h i _ (hp i) v (g i)).trans
    (show _ ≤ C i from by split <;> [exact le_rfl; exact hC i])


private theorem badge_column {z} (hz : Clean P z) {A}
    (M : Square P) (h : hz.basis * M = 1)
    (cheap : ∀ j, ∑ i, v.abs (M i j) * cap P ≤ Real.exp A) :
    Badge v (peers P z) A := by
  intro p hp
  obtain ⟨j,e⟩ := hz.enumPeers.surjective ⟨p,hp⟩
  let t := ∑ i, M i j • axisGen i
  have read i : ptEval (hz.enumPeers i) t = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply,← h,Matrix.mul_apply]
    unfold t
    rw [map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  refine ⟨t,?_,by simpa [e] using read j,fun q hq ne => ?_⟩
  · apply le_trans _ (cheap j)
    exact (norm_sum ..).trans (sum_le_sum fun _ _ =>
      (norm_smul ..).trans (mul_le_mul_of_nonneg_left (norm_ofMon ..) (v.abs.nonneg _)))
  obtain ⟨i,d⟩ := hz.enumPeers.surjective ⟨q,hq⟩
  have : i ≠ j := by rintro rfl; exact ne (congrArg Subtype.val (d.symm.trans e))
  simpa [d,this] using read i

private theorem mat_abs {I : Type} [Fintype I] {A B : Matrix I I Qbar} {a b}
    (la : 0 ≤ a)
    (ha : ∀ i j, v.abs (A i j) ≤ a)
    (hb : ∀ i j, v.abs (B i j) ≤ b)
    (i j) : v.abs ((A*B) i j) ≤ Fintype.card I * (a*b) := by
  rw [Matrix.mul_apply,← nsmul_eq_mul,← card_univ]
  apply (v.abs.sum_le ..).trans (sum_le_card_nsmul _ _ _ ?_)
  intro k _
  rw [map_mul]
  exact mul_le_mul (ha i k) (hb k j) (v.abs.nonneg _) la


theorem Guard.protect (g : Guard x Q) {r : ℝ} (hr : 0 < r) (A₀ : ℝ) :
    ∃ A : ℝ, A₀ ≤ A ∧ ∀ v z, ball v z → (∀ i, small (z i)) →
      r ≤ v.abs (Q z) →
      Badge v (peers P z) A ∧ ∀ p ∈ peers P z, Real.exp (-A) ≤ v.abs (ptEval p x) := by
  obtain ⟨a,la,ha⟩ := bounded_generators P
  obtain ⟨b,lb,hb⟩ := g.gram.bound hr
  obtain ⟨c,-,hc⟩ := g.mult.bound hr
  let d : ℝ := Fintype.card (Gens P)
  obtain ⟨A,lA,mask,live⟩ := (show ∃ A : ℝ, A₀ ≤ A ∧ d * ((d*(b*a))*cap P) ≤ Real.exp A ∧
      d * (a*c) ≤ Real.exp A from
    ((eventually_ge_atTop A₀).and ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)))).exists)
  refine ⟨A,lA,fun v z hz hs l => ?_⟩
  have ne := v.abs.pos_iff.mp (hr.trans_le l)
  have h := g.clean z ne
  have basis i j : v.abs (h.basis i j) ≤ a :=
    ha v _ (peer_low hs (h.enumPeers i).2) _
  constructor
  · refine badge_column h _ h.left_inverse (fun j => ?_)
    refine (sum_le_card_nsmul _ _ (d*(b*a)*cap P) (fun i _ =>
      mul_le_mul_of_nonneg_right
        (mat_abs (B := h.basis.transpose) lb (hb v z hz l) (fun i j => basis j i) i j)
        (zero_le_one.trans (one_le_cap _)))).trans ?_
    rw [card_univ,nsmul_eq_mul]
    exact mask
  intro p hp
  let j : Gens P := fun i => (P i).unit
  obtain ⟨i,e⟩ := h.enumPeers.surjective ⟨p,hp⟩
  have u : h.basis i j = 1 := by
    have e : axisGen j = 1 := rfl
    rw [Clean.basis,Matrix.of_apply,Clean.values,e,map_one]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mat_abs la basis (hc v z hz l) i j).trans live) (v.abs.nonneg _))
  have ei : ptEval p x = h.values x i := by simp [Clean.values,e]
  rw [← map_mul,ei,← Matrix.diagonal_mul,← mul_assoc,← h.intertwine,
    mul_assoc,Matrix.mul_nonsing_inv _ (g.mult.unit z ne),mul_one,u,map_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
