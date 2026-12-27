module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Rest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Divisor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Function
variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}

abbrev Row (Q : Pencil) := Q.USec →ₗ[Qbar] Qbar
abbrev Rows (P : K → Pencil) := ∀ i, Row (P i)

def see (r : Rows P) : Sec P →ₗ[Qbar] Qbar :=
  Sec.eval P fun i a => r i ((P i).uMon a)

omit [DecidableEq K] in
theorem see_ofMon (r : Rows P) (m) :
    see r (Sec.ofMon P m) = ∏ i, r i ((P i).uMon (m i)) :=
  Sec.eval_ofMon ..

def coeffRow (Q : Pencil) (m : Q.Mon) : Row Q := (Finsupp.lapply m).comp Q.uEquiv.toLinearMap

@[simp] theorem coeffRow_apply (Q : Pencil) (m s) : coeffRow Q m s = s.uni m := by rfl

omit [DecidableEq K] in
theorem see_coeff (s : Sec P) (m : MMon P) :
    see (fun i => coeffRow (P i) (m i)) s = s.coeff m := by
  classical
  induction s using Sec.induction_on with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | mon n => simp [see_ofMon,Finsupp.single_apply,prod_boole,funext_iff]

omit [DecidableEq K] in
theorem see_tensor (r : Rows P) (v : ∀ i, (P i).USec) :
    see r (Sec.tensor P fun i => (v i).uni) = ∏ i, r i (v i) := by
  rw [see, Sec.eval_tensor]
  apply prod_congr rfl
  intro i _
  conv_rhs => rw [← (v i).sum_uMon]
  simp [Finsupp.linearCombination_apply,Finsupp.sum]

def axis (r : Rows P) (i : K) : Sec P →ₗ[Qbar] (P i).USec :=
  (Finsupp.linearCombination Qbar fun m : MMon P =>
    (∏ j ∈ univ.erase i, r j ((P j).uMon (m j))) • (P i).uMon (m i)).comp
      (Sec.coeffEquiv P).toLinearMap

theorem axis_ofMon (r : Rows P) (i : K) (m) :
    axis r i (Sec.ofMon P m) =
      (∏ j ∈ univ.erase i, r j ((P j).uMon (m j))) • (P i).uMon (m i) := by simp [axis]

theorem axis_pure {s : Sec P} {d} (hs : s.Pure d) (r : Rows P) (i : K) :
    (axis r i s).Pure (fun _ => d i) := by
  rw [← s.sum_ofMon,map_sum]
  apply Sec.pure_sum
  intro m hm
  rw [map_smul, axis_ofMon, ← hs m ((s.mem_support m).mp hm)]
  exact (((P i).pure_uMon _).smul _).smul _

theorem see_one_axis {r t : Rows P} {i : K} (h : ∀ j ≠ i, t j = r j) (s : Sec P) :
    see t s = t i (axis r i s) := by
  induction s using Sec.induction_on with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | smul _ _ a => simp [a]
  | mon m =>
    rw [see_ofMon, ← prod_erase_mul _ _ (mem_univ i), axis_ofMon, map_smul, smul_eq_mul]
    congr 1
    exact prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]

theorem see_axis (r : Rows P) (i : K) (s : Sec P) :
    see r s = r i (axis r i s) :=
  see_one_axis (by simp) _

theorem see_update (r : Rows P) (i : K) (z : Row (P i)) (s : Sec P) :
    see (update r i z) s = z (axis r i s) := by
  rw [see_one_axis (i := i) (r := r) (by simp +contextual), update_self]

theorem axis_tensor (r : Rows P) (i) (v : ∀ i, (P i).USec) :
    axis r i (Sec.tensor P fun i => (v i).uni) =
      (∏ j ∈ univ.erase i, r j (v j)) • v i := by
  apply Sec.uni_injective
  ext m
  rw [← coeffRow_apply, ← coeffRow_apply, ← see_update, see_tensor,
    ← prod_erase_mul _ _ (mem_univ i), update_self, map_smul, smul_eq_mul]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem axis_mul (r : Rows P) (i) (v : (P i).USec) (s : Sec P) :
    axis r i (Sec.incl P i v * s) = v * axis r i s := by
  induction v using Sec.induction_on with
  | zero => simp
  | add _ _ a b => simp [a,b,add_mul]
  | smul _ _ a => simp [a]
  | mon n =>
    rw [(P i).ofMon_unit, Sec.incl_uMon]
    induction s using Sec.induction_on with
    | zero => simp
    | add _ _ a b => simp [a,b,mul_add]
    | smul _ _ a => simp [a]
    | mon m =>
      rw [Sec.ofMon_mul_ofMon]
      simp only [← Sec.uni_uMon_mul_uMon]
      rw [axis_tensor, axis_ofMon, mul_smul_comm, MMon.solo_apply_self]
      congr 1
      exact prod_congr rfl fun j hj => by
        rw [MMon.solo_apply_of_ne _ (mem_erase.mp hj).1]
        rw [show (P j).uMon (P j).mOne = 1 from rfl, one_mul]

section Transfer
variable {I : K → Type}

/-- Propagate tests axis by axis. -/
theorem change_rows {s : Sec P} {d} (hs : s.Pure d)
    (r : Rows P) (t : ∀ i, I i → Row (P i))
    (ok : Finset K → Qbar → Prop)
    (base : ∀ x : ∀ i, I i, ok ∅ (see (fun i => t i (x i)) s))
    (step : ∀ i S, i ∉ S → ∀ v : (P i).USec, v.Pure (fun _ => d i) →
      (∀ a, ok S (t i a v)) → ok (insert i S) (r i v)) :
    ok univ (see r s) := by
  suffices ∀ S (z : Rows P), (∀ i ∈ S, z i = r i) → (∀ i ∉ S, z i ∈ Set.range (t i)) →
      ok S (see z s) from this _ _ (by simp) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z _ h
    choose x hx using fun i => h i (notMem_empty i)
    rw [← funext hx]
    exact base x
  | insert i S hi ih =>
    intro z hz ht
    rw [see_axis z i, hz i (mem_insert_self ..)]
    apply step _ _ hi _ (axis_pure hs z i)
    intro a
    rw [← see_update]
    apply ih
    · intro j hj
      rw [update_of_ne (ne_of_mem_of_not_mem hj hi), hz j (mem_insert_of_mem hj)]
    · intro j hj
      by_cases h : j = i
      · subst j; rw [update_self]; exact ⟨a,rfl⟩
      · rw [update_of_ne h]; exact ht j (by simp [h,hj])

theorem vanish_rows {s : Sec P} {d} (hs : s.Pure d)
    (r : Rows P) (t : ∀ i, I i → Row (P i))
    (base : ∀ x : ∀ i, I i, see (fun i => t i (x i)) s = 0)
    (step : ∀ i (v : (P i).USec), v.Pure (fun _ => d i) →
      (∀ a, t i a v = 0) → r i v = 0) :
    see r s = 0 :=
  change_rows hs r t (fun _ a => a = 0) base (fun i _ _ => step i)

theorem detect_rows {s : Sec P} {d} (hs : s.Pure d)
    (t : ∀ i, I i → Row (P i))
    (base : ∀ x : ∀ i, I i, see (fun i => t i (x i)) s = 0)
    (step : ∀ i (v : (P i).USec), v.Pure (fun _ => d i) →
      (∀ a, t i a v = 0) → v = 0) : s = 0 := by
  ext m
  rw [Sec.coeff_zero,Finsupp.zero_apply, ← see_coeff]
  exact vanish_rows hs _ t base fun i v hv h => by rw [step i v hv h, map_zero]

end Transfer

section Interpolate


private theorem information_set {I : Type} [Finite I] {Q : Pencil} (r : I → Row Q) (d : ℕ) :
    ∃ S : Finset I,
      (∀ f : I → Qbar, ∃ v : Q.USec, v.Pure (fun _ => d) ∧ ∀ i ∈ S, r i v = f i) ∧
      ∀ v : Q.USec, v.Pure (fun _ => d) → (∀ i ∈ S, r i v = 0) → ∀ i, r i v = 0 := by
  classical
  let g := {S : Finset I |
    ∀ f : I → Qbar, ∃ v : Q.USec, v.Pure (fun _ => d) ∧ ∀ i ∈ S, r i v = f i}
  obtain ⟨S,hS,hmax⟩ := g.toFinite.exists_maximal
    ⟨∅,fun _ => ⟨0,Sec.pure_zero _ _,by simp⟩⟩
  refine ⟨S,hS,fun v hv h i => ?_⟩
  by_contra ne
  apply ne
  apply h
  refine (@hmax (insert i S) ?_ (subset_insert _ _)) (mem_insert_self ..)
  intro f
  obtain ⟨u,hu,hf⟩ := hS f
  refine ⟨u + ((f i - r i u) / r i v) • v, hu.add (hv.smul _), fun a ha => ?_⟩
  rw [map_add,map_smul,smul_eq_mul]
  rcases mem_insert.mp ha with rfl | ha
  · rw [div_mul_cancel₀ _ ne]; abel
  · rw [h a ha, mul_zero, add_zero, hf a ha]

/-- Cartesian product interpolation. -/
theorem interpolate {I : K → Type} [∀ i, Finite (I i)]
    (r : ∀ i, I i → Row (P i)) (d : K → ℕ) (f : (∀ i, I i) → Qbar)
    (h : ∀ i x, ∃ v : (P i).USec, v.Pure (fun _ => d i) ∧
      ∀ a, r i a v = f (update x i a)) :
    ∃ s : Sec P, s.Pure d ∧ ∀ x : ∀ i, I i, see (fun i => r i (x i)) s = f x := by
  classical
  choose S interp detect using fun i => information_set (r i) (d i)
  choose c hc delta using fun i a => interp i (fun b => if a = b then 1 else 0)
  let s := ∑ x ∈ Fintype.piFinset S, f x • Sec.tensor P fun i => (c i (x i)).uni
  have hs : s.Pure d := Sec.pure_sum fun x _ => Sec.Pure.smul
    (Sec.pure_tensor fun i => (Sec.pure_uni_iff ..).mpr (hc i (x i))) _
  let z (x : ∀ i, I i) : Rows P := fun i => r i (x i)
  suffices ∀ (T : Finset K) x, (∀ i ∉ T, x i ∈ S i) → see (z x) s = f x from
    ⟨s,hs,fun x => this univ x (by simp)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro x hx
    simp at hx
    simp [s,z,see_tensor, fun i a => delta i a (x i) (hx i),prod_boole,← funext_iff,hx]
  | insert i T hi ih =>
    intro x hx
    obtain ⟨v,hv,ev⟩ := h i x
    have e (a) : see (z (update x i a)) s = r i a (axis (z x) i s) := by
      rw [see_one_axis (r := z x) (i := i) (by simp +contextual [z])]
      simp [z]
    rw [← update_eq_self i x, e, ← ev, ← sub_eq_zero, ← map_sub]
    apply detect i _ ((axis_pure hs _ _).sub hv)
    intro a ha
    rw [map_sub, ← e, ev, sub_eq_zero]
    apply ih
    intro j hj
    by_cases he : j = i
    · subst j; rwa [update_self]
    · rw [update_of_ne he]
      exact hx j (by simp [he,hj])

end Interpolate

theorem point_incl (x : Pt P) (i) (s) :
    ptEval x (Sec.incl P i s) = (P i).uVal (x i) s := by
  induction s using Sec.induction_on with
  | zero => simp
  | smul _ _ h => simp [h]
  | add _ _ a b => simp [a,b]
  | mon m =>
    rw [(P i).ofMon_unit,Sec.incl_uMon,ptEval_ofMon,prod_eq_single_of_mem i (mem_univ _)]
    · simp [Pencil.uVal,tip]
    · intro j _ hj; simp [hj]

section Taylor

@[expose] def trow (Q : Pencil) (p : Q.Point) (n : ℕ) : Row Q :=
  (PowerSeries.coeff n).comp (Q.uExpansion p).toLinearMap

theorem trow_uMon (Q : Pencil) (p : Q.Point) (n : ℕ) (a) :
    trow Q p n (Q.uMon a) = PowerSeries.coeff n (Q.term p a) := by simp [trow]

theorem le_order_trow {Q : Pencil} {p : Q.Point} {l : ℕ} {s : Q.USec} :
    (l : ℕ∞) ≤ s.order () p ↔ ∀ j < l, trow Q p j s = 0 := by
  rw [Q.order_unit]
  exact ⟨fun h j hj => PowerSeries.coeff_of_lt_order j
    ((show (j : ℕ∞) < l by exact_mod_cast hj).trans_le h),
    fun h => PowerSeries.le_order _ _ (fun j hj => h j (by exact_mod_cast hj))⟩

@[expose] def trows (p : Pt P) (n : K → ℕ) : Rows P := fun i => trow (P i) (p i) (n i)

theorem trow_zero (Q : Pencil) (p v) :
    trow Q p 0 v = Q.uVal p v := by simp [trow,Pencil.uVal]

theorem see_zero (p : Pt P) (s : Sec P) :
    see (trows p 0) s = ptEval p s := by
  induction s using Sec.induction_on with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | smul _ _ a => simp [a]
  | mon m => simp [ptEval_ofMon,see_ofMon,trows,trow_uMon,tip]

theorem see_convolution (p : Pt P) (n) (s t : Sec P) :
    see (trows p n) (s*t) =
      ∑ a ∈ Fintype.piFinset (fun i => antidiagonal (n i)),
        see (trows p fun i => (a i).1) s * see (trows p fun i => (a i).2) t := by
  induction s using Sec.induction_on with
  | zero => simp
  | add _ _ h k => simp [add_mul,h,k,sum_add_distrib]
  | smul _ _ h => simp [h,mul_sum,mul_assoc]
  | mon m =>
    induction t using Sec.induction_on with
    | zero => simp
    | add _ _ h k => simp [mul_add,h,k,sum_add_distrib]
    | smul _ _ h =>
      rw [mul_smul_comm,map_smul,h,smul_sum]
      simp only [map_smul,mul_smul_comm]
    | mon l =>
      rw [Sec.ofMon_mul_ofMon]
      simp only [← Sec.uni_uMon_mul_uMon]
      rw [see_tensor]
      simp [see_ofMon,trows,trow,PowerSeries.coeff_mul,← prod_mul_distrib,prod_univ_sum]

@[expose] def high (p : Pt P) (b : K → ℕ) (s : Sec P) (w : ℕ) : Prop :=
  ∀ n, (∑ j, b j * n j) < w → see (trows p n) s = 0

private def flat (p : Pt P) (l : K → ℕ) (s : Sec P) : Prop :=
  ∀ n, (∀ i, n i < l i) → see (trows p n) s = 0

variable {p : Pt P} {l : K → ℕ} {s t : Sec P}

private theorem axis_order (h : flat p l s) (r : Rows P) (i)
    (hr : ∀ j ≠ i, ∃ n < l j, r j = trow (P j) (p j) n) :
    (l i : ℕ∞) ≤ (axis r i s).order () (p i) := by
  apply le_order_trow.mpr
  intro n hn
  choose! m hm he using hr
  have ht := h (update m i n) (by
    intro j
    by_cases e : j = i
    · subst j; simpa
    · rw [update_of_ne e]; exact hm j e)
  rw [see_one_axis (r := r) (i := i) (fun j hj => by simp [trows,hj,he j hj])] at ht
  simpa [trows] using ht

private theorem mul_flat (h : flat p l s) (t : Sec P) : flat p l (t * s) := by
  intro n hn
  rw [see_convolution]
  refine sum_eq_zero fun a ha => mul_eq_zero_of_right _ (h _ fun i => ?_)
  have := mem_antidiagonal.mp (Fintype.mem_piFinset.mp ha i)
  exact (Nat.le_add_left _ _).trans_lt (this.trans_lt (hn i))

def boxIdeal (p : Pt P) (l : K → ℕ) : Ideal (Sec P) where
  carrier := {s | flat p l s}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun h h' n hn => by rw [map_add,h n hn,h' n hn,add_zero]
  smul_mem' := fun t _ h => mul_flat h t

/-- Truncated multijet, modeled by a quotient so only actual image elements are needed. -/
def box (p : Pt P) (l : K → ℕ) : Sec P →ₐ[Qbar] Sec P ⧸ boxIdeal p l :=
  Ideal.Quotient.mkₐ _ _

private theorem box_zero : box p l s = 0 ↔ flat p l s :=
  Ideal.Quotient.eq_zero_iff_mem

theorem box_eq :
    box p l s = box p l t ↔
    ∀ n, (∀ i, n i < l i) → see (trows p n) s = see (trows p n) t := by
  rw [← sub_eq_zero, ← map_sub, box_zero]
  simp [flat,sub_eq_zero]

theorem box_axis (h : box p l s = 0) (r : Rows P) (i)
    (hr : ∀ j ≠ i, ∃ n < l j, r j = trow (P j) (p j) n) :
    (l i : ℕ∞) ≤ (axis r i s).order () (p i) :=
  axis_order (box_zero.mp h) _ _ hr

theorem see_jet (p : Pt P) (n) (s : Sec P) (i) :
    see (trows p (update n i 0)) (PowerSeries.coeff (n i) (Sec.jet P i (p i) s))
    = see (trows p n) s := by
  induction s using Sec.induction_on with
  | zero => simp
  | smul _ _ h => simp [h]
  | add _ _ a b => simp [a,b]
  | mon m =>
    rw [Sec.coeff_jet_ofMon, Sec.single_eq_smul,map_smul,smul_eq_mul]
    simp only [see_ofMon,trows,trow_uMon,
      ← Finset.mul_prod_erase _ _ (mem_univ i),update_self,MMon.put_apply_self,
      Pencil.term_mOne]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff,map_one,one_mul]
    congr 1
    exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem box_order (i) (h : (l i : ℕ∞) ≤ s.order i (p i)) :
    box p l s = 0 := by
  apply box_zero.mpr
  intro n hn
  rw [← Sec.order_jet] at h
  have hi : (n i : ℕ∞) < l i := by exact_mod_cast hn i
  rw [← see_jet p n s i, PowerSeries.coeff_of_lt_order _ (hi.trans_le h), map_zero]

@[expose] def affine (p : Pt P) : Prop := ∀ i, (P i).y0 (p i) = 1

theorem box_pad (hp : affine p) (l d : K → ℕ) (T : Finset K) :
    box p l (pad P d T) = 1 := by
  have h (i) : box p l (Sec.Y P i) = 1 := by
    rw [← map_one (box p l), ← sub_eq_zero, ← map_sub]
    apply box_order i
    rw [← Sec.order_jet]
    simp [Sec.Y,Sec.jet_solo,Pencil.tY_of_y0 _ (hp i)]
  simp [pad,h]

theorem box_fill (hp : affine p) (s : Sec P) (d : K → ℕ)
    {L N : ℕ} (hN : Fintype.card K * L < N) (T : Finset K) :
    (box p (fun _ => L) (s - fill s d T p)) ^ N = 0 := by
  replace hN : T.card * L < N := (Nat.mul_le_mul_right _ T.card_le_univ).trans_lt hN
  induction T using Finset.induction_on generalizing N with
  | empty =>
    simp at hN
    simp [hN.ne']
  | insert i T hi ih =>
    rw [← sub_add_sub_cancel s (fill s d T p), map_add]
    rw [card_insert_of_notMem hi, add_mul, one_mul] at hN
    apply (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
        (n := L) (ih (Nat.lt_succ_self _)) _ (by omega)
    rw [← map_pow]
    apply box_order i
    rw [Sec.order_pow]
    simpa using nsmul_le_nsmul_right (fill_order_insert s d hi (hp i)) L


@[expose] def deep (p : Pt P) (s : Sec P) (N : ℕ) : Prop :=
  ∀ n, (∑ i, n i) < N → see (trows p n) s = 0

omit [DecidableEq K] in
theorem deep.zero : deep p s 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem deep_one (h : ptEval p s = 0) : deep p s 1 := by
  intro n hn
  have : n = 0 := funext fun i => Nat.eq_zero_of_le_zero
    ((single_le_sum (fun i _ => Nat.zero_le (n i)) (mem_univ i)).trans (Nat.le_of_lt_succ hn))
  rw [this,see_zero,h]

theorem deep.mul {m n} (hs : deep p s m) (ht : deep p t n) : deep p (s*t) (m+n) := by
  intro j hj
  rw [see_convolution]
  apply sum_eq_zero
  intro a ha
  rcases lt_or_ge (∑ i, (a i).1) m with h|h
  · rw [hs _ h,zero_mul]
  · refine mul_eq_zero_of_right _ (ht _ (lt_of_not_ge fun k => hj.not_ge ?_))
    apply (Nat.add_le_add h k).trans
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun i _ => mem_antidiagonal.mp (Fintype.mem_piFinset.mp ha i)).le

theorem deep.power (hs : deep p s 1) (n) : deep p (s^n) n := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem deep.box {m} (hs : deep p s m) (h : (∑ i, l i) < m) :
    box p (fun i => l i+1) s = 0 :=
  box_zero.mpr fun _ hn => hs _ ((sum_le_sum fun i _ => Nat.le_of_lt_succ (hn i)).trans_lt h)

end Taylor


section Product

abbrev Patch (P : K → Pencil) := ∀ i, Finset (P i).Point

@[expose] def atRow (G : Patch P) (L : K → ℕ) (i : K) (a : G i × Fin (L i)) :=
  trow (P i) a.1.val a.2.val


@[expose] def onPatch (G : Patch P) (p : Pt P) : Prop := ∀ i, p i ∈ G i

omit [Fintype K] [DecidableEq K] in
theorem vanish_degree {Q : Pencil} {v : Q.USec} {d L : ℕ} (hv : v.Pure (fun _ => d))
    (G : Finset Q.Point) (big : d * Q.deg < G.card * L)
    (h : ∀ p ∈ G, (L : ℕ∞) ≤ v.order () p) : v = 0 := by
  classical
  by_contra ne
  obtain ⟨D,hD,hd⟩ := Q.good.divisor _ _ ((Sec.pure_uni_iff ..).mpr hv) (by simpa)
  apply big.not_ge
  rw [← hd, D.sum_of_support_subset (subset_union_right (s₁ := G)) _ (by simp)]
  apply le_trans _ (sum_le_sum_of_subset subset_union_left)
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  have a := h p hp
  rw [Q.order_unit,Q.uExpansion_apply,hD] at a
  exact_mod_cast a

theorem patch_ext {s t : Sec P} {d} (hs : s.Pure d) (ht : t.Pure d)
    (G : Patch P) (L : ℕ) (big : ∀ i, d i * (P i).deg < (G i).card * L)
    (h : ∀ p, onPatch G p → box p (fun _ => L) s = box p (fun _ => L) t) :
    s = t := by
  rw [← sub_eq_zero]
  apply detect_rows (hs.sub ht) (atRow G (fun _ => L))
  · intro x
    rw [map_sub, sub_eq_zero]
    exact box_eq.mp (h _ (fun i => (x i).1.property)) _ (fun i => (x i).2.isLt)
  intro i v hv hz
  exact vanish_degree hv (G i) (big i) fun p hp =>
    le_order_trow.mpr fun n hn => hz (⟨_,hp⟩,⟨_,hn⟩)

end Product

section Stencil
variable {R : Type*} [CommRing R] (x y : R)

/-- Truncated homogeneous inversion. -/
def stencil : ℕ → ℕ → R
| 0, n => y ^ n
| _+1, 0 => 1
| d+1, n+1 => stencil d (n+1) + (y-x) * stencil (d+1) n

theorem stencil_zero_left (n) : stencil x y 0 n = y ^ n := by rw [stencil]

theorem stencil_zero_right (d) : stencil x y d 0 = 1 := by cases d <;> simp [stencil]

theorem stencil_succ (d n) :
    stencil x y (d+1) (n+1) = stencil x y d (n+1) + (y-x) * stencil x y (d+1) n := by
  rw [stencil]

theorem stencil_induction {motive : ℕ → ℕ → Prop}
    (left : ∀ n, motive 0 n) (right : ∀ d, motive d 0)
    (step : ∀ d n, motive d (n+1) → motive (d+1) n → motive (d+1) (n+1)) (d n) :
    motive d n :=
  stencil.induct motive left (fun d => right (d+1)) step d n

theorem stencil_identity (d n) :
    (x-y)^n ∣ x^d * stencil x y d n - y^(d+n) := by
  induction d,n using stencil_induction with
  | left n => simp [stencil_zero_left]
  | right d => simp
  | step d n h k =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := k
    refine ⟨x*u-v, ?_⟩
    rw [stencil_succ]
    linear_combination x * hu + (y-x) * hv

end Stencil

omit [DecidableEq K] in
theorem stencil_pure {x y : Sec P} {w} (hx : x.Pure w) (hy : y.Pure w) (d n) :
    (stencil x y d n).Pure (n • w) := by
  induction d,n using stencil_induction with
  | left n => rw [stencil_zero_left]; exact hy.pow _
  | right d => rw [stencil_zero_right,zero_smul]; exact Sec.pure_one _
  | step d n h k =>
    rw [stencil_succ]
    apply h.add
    rw [succ_nsmul']
    exact (hy.sub hx).mul k

variable {x : Sec P} {p : Pt P} {w : K → ℕ} {L N : ℕ}

abbrev snap (p : Pt P) (L : ℕ) := box p (fun _ => L)

theorem stencil_fill (hp : affine p) (hN : Fintype.card K * L < N)
    (x : Sec P) (w) (T : Finset K) (d) :
    snap p L (x^d * stencil x (fill x w T p) d N) = snap p L (rest T p x ^ (d+N)) := by
  have h := map_dvd (snap p L) (stencil_identity x (fill x w T p) d N)
  rw [map_pow, box_fill hp _ _ hN, zero_dvd_iff, map_sub, sub_eq_zero] at h
  rw [h,fill,map_pow,map_pow,map_mul,box_pad hp, mul_one]

omit [DecidableEq K] in
theorem order_incl (i : K) (y : (P i).USec) (z) :
    y.order () z = (Sec.incl P i y).order i z := by
  let f := PowerSeries.mapAlgHom (Algebra.ofId Qbar (Sec P))
  have h : Sec.jet P i z (Sec.incl P i y) = f ((P i).uExpansion z y) := by
    induction y using Sec.induction_on with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | smul _ _ h => simp [h]
    | mon m =>
      rw [(P i).ofMon_unit,Sec.incl_uMon,Sec.jet_solo,(P i).uExpansion_uMon]
      rfl
  rw [(P i).order_unit, ← Sec.order_jet,h]
  change _ = (PowerSeries.map (algebraMap Qbar (Sec P)) _).order
  refine le_antisymm (PowerSeries.le_order_map _) (PowerSeries.le_order _ _ ?_)
  intro n hn
  have := PowerSeries.coeff_of_lt_order n hn
  rw [PowerSeries.coeff_map] at this
  exact (map_eq_zero _).mp this

omit [DecidableEq K] in
theorem order_le_incl (i : K) (y : (P i).USec) (z) :
    y.order () z ≤ (Sec.incl P i y).order i z :=
  (order_incl i y z).le

theorem incl_axis (p : Pt P) (i : K) (x : Sec P) :
    Sec.incl P i (axis (trows p 0) i x) = rest (univ.erase i) p x := by
  induction x using Sec.induction_on with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | smul _ _ h => simp [h]
  | mon m =>
    have e : clear m (univ.erase i) = MMon.solo P i (m i) := by
      funext j
      by_cases h : j = i
      · subst j; simp [clear]
      · simp [clear,h]
    simp [axis_ofMon,rest_ofMon,trows,trow_uMon,tip,e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
