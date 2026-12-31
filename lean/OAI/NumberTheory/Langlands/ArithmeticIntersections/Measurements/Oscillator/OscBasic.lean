module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

namespace Port

variable {r : Port} {t : ℝ}

lemma lo_le_hi : r.lo ≤ r.hi :=
  (min_le_left ..).trans (le_max_left ..)

lemma Good.lo_lt_hi (h : r.Good) : r.lo < r.hi :=
  h.active.1.trans h.active.2

lemma Good.ne (h : r.Good) : r.row ≠ r.power := by
  intro he
  simpa [lo, hi, he] using h.lo_lt_hi

set_option backward.isDefEq.respectTransparency.types false in
lemma lo_eq : r.lo = if r.rowFirst then r.row else r.power := by
  simp [lo, rowFirst, min_def]

set_option backward.isDefEq.respectTransparency.types false in
lemma hi_eq : r.hi = if r.rowFirst then r.power else r.row := by
  simp [hi, rowFirst, max_def]

lemma shifted_cut (b : Bool) : r.shifted r.cut b = (b == r.rowFirst) := by
  simp [shifted]

lemma shifted_lt (ht : t < r.cut) (b : Bool) : r.shifted t b = !r.rowFirst := by
  simp [shifted, ht.asymm, ht.ne']

lemma shifted_gt (ht : r.cut < t) (b : Bool) : r.shifted t b = r.rowFirst := by
  simp [shifted, ht]

lemma shifted_eq (ht : t ≠ r.cut) (b b' : Bool) :
    r.shifted t b = r.shifted t b' := by
  simp [shifted, Ne.symm ht]

lemma Good.shifted_lo (h : r.Good) (b : Bool) :
    r.shifted r.lo b = !r.rowFirst :=
  shifted_lt h.active.1 _

lemma Good.shifted_hi (h : r.Good) (b : Bool) :
    r.shifted r.hi b = r.rowFirst :=
  shifted_gt h.active.2 _

lemma Good.shifted_row (h : r.Good) (b : Bool) :
    r.shifted r.row b = false := by
  cases he : r.rowFirst
  · simpa [hi_eq, he] using h.shifted_hi b
  · simpa [lo_eq, he] using h.shifted_lo b

lemma Good.shifted_power (h : r.Good) (b : Bool) :
    r.shifted r.power b = true := by
  cases he : r.rowFirst
  · simpa [lo_eq, he] using h.shifted_lo b
  · simpa [hi_eq, he] using h.shifted_hi b

variable (r t) (u : ℝ)

@[simp] lemma shift_row : (r.shift t).row = r.row + t := rfl

@[simp] lemma shift_power : (r.shift t).power = r.power + t := rfl

@[simp] lemma shift_cut : (r.shift t).cut = r.cut + t := rfl

@[simp] lemma shift_bRow : (r.shift t).bRow = r.bRow := rfl

@[simp] lemma shift_bPower : (r.shift t).bPower = r.bPower := rfl

@[simp] lemma shift_base : (r.shift t).base = r.base := rfl

@[simp] lemma shift_level : (r.shift t).level = r.level := rfl

@[simp] lemma shift_zero : r.shift 0 = r := by simp [shift]

lemma shift_add : r.shift (t+u) = (r.shift t).shift u := by simp [shift, add_assoc]

@[simp] lemma shift_lo : (r.shift t).lo = r.lo + t := by simp [lo, min_add_add_right]

@[simp] lemma shift_hi : (r.shift t).hi = r.hi + t := by simp [hi, max_add_add_right]

@[simp] lemma shift_rowFirst : (r.shift t).rowFirst = r.rowFirst := by simp [rowFirst]

@[simp] lemma shift_shifted (b : Bool) : (r.shift t).shifted (u+t) b = r.shifted u b := by
  simp [shifted]

@[simp] lemma shift_active : (r.shift t).Active (u+t) ↔ r.Active u := by simp [Active]

variable {r} in
lemma Good.shift (h : r.Good) : (r.shift t).Good :=
  ⟨by simpa using h.active, h.row, h.power⟩

end Port

namespace Osc

variable {p : ℕ} [Fact p.Prime] {L L' L'' : Type} {o a : Var}
variable {M N O : Osc p L}

lemma port_outside (h : o ∉ M.dom) : M.port o = .blank := (M.outside o h).1

lemma delta_outside (h : o ∉ M.dom) : M.delta o = 0 := (M.outside o h).2

lemma ext_dom (hd : M.dom = N.dom)
    (h : ∀ o ∈ M.dom, M.port o = N.port o ∧ M.delta o = N.delta o) : M = N := by
  have h' : ∀ o, M.port o = N.port o ∧ M.delta o = N.delta o := by
    intro o
    by_cases ho : o ∈ M.dom
    · exact h o ho
    rw [port_outside ho, delta_outside ho]
    rw [hd] at ho
    rw [port_outside ho, delta_outside ho]
    exact ⟨rfl,rfl⟩
  exact Osc.ext hd (funext fun o ↦ (h' o).1) (funext fun o ↦ (h' o).2)

@[refl] lemma Sub.refl (M : Osc p L) : M.Sub M :=
  ⟨fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma Sub.trans (h : M.Sub N) (h' : N.Sub O) : M.Sub O :=
  ⟨h.dom.trans h'.dom,
    fun o ho ↦ (h'.port _ (h.dom ho)).trans (h.port o ho),
    fun o ho ↦ (h'.delta _ (h.dom ho)).trans (h.delta o ho)⟩

lemma Sub.eq (h : M.Sub N) (h' : N.dom ⊆ M.dom) : M = N :=
  ext_dom (h.dom.antisymm h') fun o ho ↦ ⟨(h.port o ho).symm, (h.delta o ho).symm⟩

lemma Sub.antisymm (h : M.Sub N) (h' : N.Sub M) : M = N := h.eq h'.dom

lemma Sub.compat_of (h : M.Sub O) (h' : N.Sub O) : M.Compat N :=
  fun o hm hn ↦ ⟨(h.port o hm).symm.trans (h'.port o hn),
    (h.delta o hm).symm.trans (h'.delta o hn)⟩

lemma Sub.compat (h : M.Sub N) : M.Compat N := h.compat_of (.refl _)

lemma Compat.sub (h : M.Compat N) (h' : M.dom ⊆ N.dom) : M.Sub N :=
  ⟨h', fun o ho ↦ (h o ho (h' ho)).1.symm, fun o ho ↦ (h o ho (h' ho)).2.symm⟩

@[refl] lemma Compat.refl (M : Osc p L) : M.Compat M := (Sub.refl M).compat

@[symm] lemma Compat.symm (h : M.Compat N) : N.Compat M :=
  fun o hn hm ↦ ⟨(h o hm hn).1.symm, (h o hm hn).2.symm⟩

lemma compat_of_disjoint (h : Disjoint M.dom N.dom) : M.Compat N :=
  fun _ hm hn ↦ False.elim (Finset.disjoint_left.mp h hm hn)

lemma Compat.mono_left (h : M.Compat N) (h' : O.Sub M) : O.Compat N := by
  intro o ho hn
  rw [← h'.port o ho, ← h'.delta o ho]
  exact h o (h'.dom ho) hn

@[simp] lemma empty_dom : (empty : Osc p L).dom = ∅ := rfl

@[simp] lemma empty_sub : empty.Sub M :=
  ⟨by simp, by simp, by simp⟩

@[simp] lemma union_dom : (M.union N).dom = M.dom ∪ N.dom := rfl

lemma port_union : (M.union N).port o = if o ∈ M.dom then M.port o else N.port o := rfl

lemma delta_union : (M.union N).delta o = if o ∈ M.dom then M.delta o else N.delta o := rfl

@[simp] lemma sub_union_left : M.Sub (M.union N) :=
  ⟨Finset.subset_union_left, fun _ ho ↦ ite_eq_left ho, fun _ ho ↦ ite_eq_left ho⟩

lemma Compat.sub_union_right (h : M.Compat N) : N.Sub (M.union N) := by
  refine Compat.sub ?_ Finset.subset_union_right
  intro o ho _
  rw [port_union, delta_union]
  split
  · exact h.symm o ho ‹_›
  · exact ⟨rfl,rfl⟩

lemma Compat.union_left (h : M.Compat O) (h' : N.Compat O) : (M.union N).Compat O := by
  intro o ho hO
  rw [port_union, delta_union]
  split
  · exact h o ‹_› hO
  · exact h' o ((Finset.mem_union.mp ho).resolve_left ‹_›) hO

lemma Compat.union_right (h : M.Compat N) (h' : M.Compat O) : M.Compat (N.union O) :=
  (h.symm.union_left h'.symm).symm

lemma Sub.union (h : M.Sub O) (h' : N.Sub O) : (M.union N).Sub O :=
  (h.compat.union_left h'.compat).sub (Finset.union_subset h.dom h'.dom)

set_option backward.isDefEq.respectTransparency.types false in
lemma union_assoc : (M.union N).union O = M.union (N.union O) := by
  refine ext_dom (Finset.union_assoc ..) ?_
  intro o _
  by_cases hm : o ∈ M.dom <;> simp [port_union, delta_union, hm]

lemma Compat.union_comm (h : M.Compat N) : M.union N = N.union M :=
  (h.symm.sub_union_right.union sub_union_left).antisymm (h.sub_union_right.union sub_union_left)

lemma union_of_dom (h : N.dom ⊆ M.dom) : M.union N = M :=
  (sub_union_left.eq (Finset.union_subset (fun _ h ↦ h) h)).symm

lemma Sub.union_left (h : M.Sub N) : M.union N = N :=
  (h.union (.refl _)).eq Finset.subset_union_right

@[simp] lemma union_self : M.union M = M := union_of_dom (fun _ h ↦ h)

@[simp] lemma empty_union : empty.union M = M := empty_sub.union_left

@[simp] lemma union_empty : M.union empty = M := union_of_dom (by simp)

variable {r : Port} {z : L → Poly p Var}

@[simp] lemma single_dom : (single o r z).dom = {o} := rfl

@[simp] lemma single_port : (single o r z).port o = r := ite_eq_left (Finset.mem_singleton_self _)

@[simp] lemma single_delta : (single o r z).delta o = z := ite_eq_left (Finset.mem_singleton_self _)

@[simp] lemma insert_dom : (M.insert o r z).dom = Insert.insert o M.dom := by
  rw [insert, union_dom, single_dom, Finset.union_comm, Finset.singleton_union]

@[simp] lemma sub_insert : M.Sub (M.insert o r z) := sub_union_left

lemma insert_port (ho : o ∉ M.dom) : (M.insert o r z).port o = r := by
  simp [insert, port_union, ho]

lemma insert_delta (ho : o ∉ M.dom) : (M.insert o r z).delta o = z := by
  simp [insert, delta_union, ho]

variable (f : L' → L) (g : L'' → L') (e e' : Equiv.Perm Var) (t u : ℝ)

@[simp] lemma pull_dom : (M.pull f).dom = M.dom := rfl

@[simp] lemma pull_port : (M.pull f).port = M.port := rfl

@[simp] lemma pull_delta : (M.pull f).delta o = M.delta o ∘ f := rfl

@[simp] lemma pull_id : M.pull id = M := rfl

lemma pull_comp : M.pull (f ∘ g) = (M.pull f).pull g := rfl

@[simp] lemma pull_empty : (empty : Osc p L).pull f = empty := rfl

lemma Compat.pull (h : M.Compat N) : (M.pull f).Compat (N.pull f) := by
  intro o hm hn
  obtain ⟨hp,hd⟩ := h o hm hn
  simp [hp, hd]

lemma Sub.pull (h : M.Sub N) : (M.pull f).Sub (N.pull f) :=
  (h.compat.pull f).sub h.dom

lemma pull_union : (M.union N).pull f = (M.pull f).union (N.pull f) :=
  ext_dom rfl fun o _ ↦ by
    by_cases h : o ∈ M.dom <;> simp [port_union,delta_union,h]

lemma pull_single : (single o r z).pull f = single o r (z ∘ f) :=
  ext_dom rfl (by simp)

lemma pull_insert : (M.insert o r z).pull f = (M.pull f).insert o r (z ∘ f) := by
  rw [insert, pull_union, pull_single, insert]

lemma rename_dom : (M.rename e).dom = M.dom.map e.toEmbedding := rfl

@[simp] lemma mem_rename_dom :
    o ∈ (M.rename e).dom ↔ e.symm o ∈ M.dom := by
  rw [rename_dom, Finset.mem_map]
  change (∃ a ∈ M.dom, e a = o) ↔ _
  simp [← e.eq_symm_apply]

@[simp] lemma rename_port : (M.rename e).port o = M.port (e.symm o) := rfl

@[simp] lemma rename_delta :
    (M.rename e).delta o = fun l ↦ MvPolynomial.rename e (M.delta (e.symm o) l) := rfl

@[simp] lemma rename_refl : M.rename (.refl _) = M := by
  refine ext_dom (by ext; simp) ?_
  intro o _
  simp

@[simp] lemma rename_one : M.rename 1 = M := rename_refl

lemma rename_trans :
    M.rename (e.trans e') = (M.rename e).rename e' := by
  refine ext_dom (by ext; simp) ?_
  intro o _
  refine ⟨rfl, ?_⟩
  funext l
  simp only [rename_delta, MvPolynomial.rename_rename]
  rfl

lemma rename_mul : M.rename (e * e') = (M.rename e').rename e :=
  rename_trans ..

@[simp] lemma rename_symm : (M.rename e).rename e.symm = M := by
  rw [← rename_trans]
  simp

@[simp] lemma rename_symm' : (M.rename e.symm).rename e = M :=
  rename_symm e.symm

@[simp] lemma rename_empty : (empty : Osc p L).rename e = empty :=
  empty_sub.eq (by simp [rename_dom]) |>.symm

lemma rename_pull : (M.pull f).rename e = (M.rename e).pull f := rfl

lemma Compat.rename (h : M.Compat N) : (M.rename e).Compat (N.rename e) := by
  intro o hm hn
  rw [mem_rename_dom] at hm hn
  obtain ⟨hp,hd⟩ := h _ hm hn
  simp [hp, hd]

lemma Sub.rename (h : M.Sub N) : (M.rename e).Sub (N.rename e) :=
  (h.compat.rename e).sub (Finset.map_subset_map.mpr h.dom)

lemma rename_union : (M.union N).rename e = (M.rename e).union (N.rename e) :=
  ext_dom (by ext; simp) fun o _ ↦ by
    by_cases h : e.symm o ∈ M.dom <;> simp [port_union,delta_union,h]

lemma rename_single :
    (single o r z).rename e = single (e o) r (fun l ↦ MvPolynomial.rename e (z l)) := by
  have hd : ((single o r z).rename e).dom = {e o} := by simp [rename_dom]
  exact ext_dom hd (by rw [hd]; simp)

lemma rename_insert : (M.insert o r z).rename e =
    (M.rename e).insert (e o) r (fun l ↦ MvPolynomial.rename e (z l)) := by
  rw [insert, rename_union, rename_single, insert]

@[simp] lemma shift_dom : (M.shift t).dom = M.dom := rfl

lemma shift_port (h : o ∈ M.dom) : (M.shift t).port o = (M.port o).shift t := ite_eq_left h

@[simp] lemma shift_delta : (M.shift t).delta = M.delta := rfl

@[simp] lemma shift_zero : M.shift 0 = M :=
  ext_dom rfl fun _ ho ↦ ⟨(shift_port (M := M) 0 ho).trans (Port.shift_zero _), rfl⟩

lemma shift_add : M.shift (t+u) = (M.shift t).shift u :=
  ext_dom rfl fun _ ho ↦ ⟨by
    change _ ∈ M.dom at ho
    rw [shift_port _ ho, Port.shift_add, shift_port u (by exact ho), shift_port _ ho], rfl⟩

@[simp] lemma shift_empty : (empty : Osc p L).shift t = empty :=
  (empty_sub.eq (by simp)).symm

lemma shift_pull : (M.pull f).shift t = (M.shift t).pull f := rfl

lemma shift_rename : (M.rename e).shift t = (M.shift t).rename e :=
  ext_dom rfl fun o ho ↦ ⟨by
    have ho' : o ∈ (M.rename e).dom := ho
    rw [shift_port t ho', rename_port, rename_port, shift_port t ((mem_rename_dom e).mp ho')],
    rfl⟩

lemma Compat.shift (h : M.Compat N) : (M.shift t).Compat (N.shift t) := by
  intro o hm hn
  obtain ⟨hp,hd⟩ := h _ hm hn
  exact ⟨(shift_port _ (show o ∈ M.dom from hm)).trans (by
    rw [hp, shift_port _ (show o ∈ N.dom from hn)]), hd⟩

lemma Sub.shift (h : M.Sub N) : (M.shift t).Sub (N.shift t) :=
  (h.compat.shift t).sub h.dom

lemma shift_union : (M.union N).shift t = (M.shift t).union (N.shift t) :=
  ext_dom rfl fun o ho ↦ ⟨by
    change o ∈ (M.union N).dom at ho
    rw [shift_port _ ho, port_union, port_union, shift_dom]
    split
    · exact (shift_port _ ‹_›).symm
    · exact (shift_port _ ((Finset.mem_union.mp ho).resolve_left ‹_›)).symm, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma shift_single : (single o r z).shift t = single o (r.shift t) z :=
  ext_dom rfl (by simp [shift_port])

lemma shift_insert : (M.insert o r z).shift t = (M.shift t).insert o (r.shift t) z := by
  rw [insert, shift_union, shift_single, insert]

end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
