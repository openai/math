module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

/-!
# Indices of the low pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

variable {n : ℕ} {E : Type} (d : Lists n E)

/-- Low pairs, in order. -/
abbrev LowPair := Fin d.outbounds.length

/-- Outward positions. -/
abbrev Out := Σ p : d.LowPair, Fin (d.outbounds.get p).length

/-- Letter of an outward step. -/
def outLetter (i : d.Out) : Letter E := (d.outbounds.get i.1).get i.2

/-- Positions in an outward word. -/
def outOrder (p : d.LowPair) : List d.Out :=
  List.ofFn fun i => ⟨p, i⟩

/-- Positions in the low list, left = outward, right = return. -/
def lowOrder : List (d.Out ⊕ d.Out) :=
  (List.ofFn fun p =>
    (d.outOrder p).map Sum.inl ++ (d.outOrder p).reverse.map Sum.inr).flatten

/-- Letter of a low step. -/
def lowLetter : d.Out ⊕ d.Out → Letter E :=
  Sum.elim d.outLetter (Letter.rev ∘ d.outLetter)

@[simp] lemma lowLetter_inl (i : d.Out) :
    d.lowLetter (.inl i) = d.outLetter i := rfl

@[simp] lemma lowLetter_inr (i : d.Out) :
    d.lowLetter (.inr i) = (d.outLetter i).rev := rfl

lemma outOrder_nodup (p : d.LowPair) : (d.outOrder p).Nodup := by
  rw [outOrder, List.Nodup, List.pairwise_ofFn]
  intro i j h hij
  simp only [Sigma.mk.injEq, heq_eq_eq] at hij
  exact h.ne hij.2

@[simp] lemma mem_outOrder {i : d.Out} {p : d.LowPair} :
    i ∈ d.outOrder p ↔ i.1 = p := by
  rw [outOrder, List.mem_ofFn]
  exact ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨i.2, rfl⟩⟩

@[simp] lemma mem_lowOrder (i : d.Out ⊕ d.Out) : i ∈ d.lowOrder := by
  cases i <;> simp [lowOrder]

@[simp] lemma outOrder_map_outLetter (p : d.LowPair) :
    (d.outOrder p).map d.outLetter = d.outbounds.get p := by
  rw [outOrder, List.map_ofFn]
  exact List.ofFn_get _

@[simp] lemma lowOrder_map_lowLetter :
    d.lowOrder.map d.lowLetter = d.low := by
  simp only [lowOrder, List.map_flatten, List.map_ofFn, Function.comp_def,
    List.map_append, List.map_map, List.map_reverse, lowLetter_inl, lowLetter_inr,
    outOrder_map_outLetter]
  have e (p : d.LowPair) :
      d.outbounds.get p ++ ((d.outOrder p).map (fun i => (d.outLetter i).rev)).reverse =
      Letter.pair (d.outbounds.get p) := by
    rw [Letter.pair, ← outOrder_map_outLetter, List.map_reverse, List.map_map]
    rfl
  simp only [e]
  rw [List.ofFn_comp', List.ofFn_get, low, List.flatMap_def]

lemma lowOrder_nodup : d.lowOrder.Nodup := by
  rw [lowOrder, List.Nodup, List.pairwise_flatten, List.pairwise_ofFn]
  constructor
  · intro l h
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp h
    rw [List.pairwise_append]
    refine ⟨(d.outOrder_nodup p).map Sum.inl_injective,
      (List.nodup_reverse.mpr (d.outOrder_nodup p)).map Sum.inr_injective, ?_⟩
    intro x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp
  · intro p q hp x hx y hy e
    subst y
    cases x <;> simp at hx hy <;> exact hp.ne (hx.symm.trans hy)

lemma length_lowOrder : d.lowOrder.length = d.low.length := by
  rw [← lowOrder_map_lowLetter, List.length_map]

/-- Identify low indices with outward and return positions. -/
def lowPos : d.Out ⊕ d.Out ≃ d.Low :=
  (Equiv.ofBijective d.lowOrder.get ⟨d.lowOrder_nodup.injective_get,
    fun i => List.mem_iff_get.mp (d.mem_lowOrder i)⟩).symm.trans
    (finCongr d.length_lowOrder)

lemma ofFn_lowPos : List.ofFn d.lowPos.symm = d.lowOrder := by
  apply List.ext_getElem (by rw [List.length_ofFn, length_lowOrder])
  intro i h k
  rw [List.getElem_ofFn]
  rfl

lemma lowOrder_map_lowPos :
    d.lowOrder.map d.lowPos = List.ofFn (id : d.Low → d.Low) := by
  rw [← ofFn_lowPos, List.map_ofFn]
  congr 1
  funext i
  exact d.lowPos.apply_symm_apply i

@[simp] lemma get_lowPos (i : d.Out ⊕ d.Out) :
    d.low.get (d.lowPos i) = d.lowLetter i := by
  have h := d.lowOrder_map_lowLetter
  rw [← ofFn_lowPos, List.map_ofFn] at h
  have e := congrFun (List.ofFn_inj.mp (h.trans (List.ofFn_get d.low).symm)) (d.lowPos i)
  rwa [Function.comp_apply, Equiv.symm_apply_apply, eq_comm] at e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
