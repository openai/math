module
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Buy

/-!
# Rational network displays with restricted value palette
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {D : Type} [Fintype D]

/-- Place stock word on pins at both endpoints of each edge. -/
def showPins {q : D → ℕ} (y : Stock q) : Pins q := fun i _ => y i

lemma sum_show {q : D → ℕ} (f : Pins q → ℚ) :
    (∑ y, f (showPins y)) = ∑ x, ask x * f x :=
  Fintype.sum_of_injective showPins
    (fun _ _ h => funext fun i => congrFun (congrFun h i) false) _ _
    (fun x hx => by
      rw [ask, ite_eq_right, zero_mul]
      exact fun h => hx ⟨fun i => x i false,
        funext fun i => funext (fun | false => rfl | true => h i)⟩)
    (by simp [ask, showPins])

/-- Display by a local rational network. Each location may output a
label in `P`. Scalar also allowed globally. -/
def Display (M : Market) (q : M.A → ℕ) (P : Set ℚ) (r : Raw ℚ M.S) : Prop :=
  ∃ (c : ℚ) (f : M.S → r.X → Stock q → ℚ),
    (∀ s x y, f s x y ∈ P) ∧
    (∀ s x x' y y', r.lay.rel s x x' → M.Sees s y y' → f s x y = f s x' y') ∧
    ∀ x, r.val x = c * ∑ y, ∏ s, f s x y

namespace Display

variable {M : Market} {q q' : M.A → ℕ} {P P' : Set ℚ} {r t : Raw ℚ M.S}

lemma exists_of_res (h : (bundle M.edge q).Res r.obj) :
    ∃ P, P.Finite ∧ Display M q P r := by
  rw [← kit_obj, Obj.res_obj] at h
  change (rim M.edge q).Res ask r.lay r.val at h
  rw [Layout.res_iff] at h
  obtain ⟨g, ⟨u, c, h, hc, eh⟩, eg⟩ := h
  let f s x y := if s ∈ u then h s (showPins y, x) else 1
  refine ⟨Set.range (fun p : M.S × r.X × Stock q => f p.1 p.2.1 p.2.2),
    Set.finite_range _, c, f, fun s x y => ⟨(s, x, y), rfl⟩, ?_, ?_⟩
  · intro s x x' y y' hx hy
    dsimp only [f]
    split
    · exact hc _ _ _ ⟨fun a t e => hy a ⟨t, e.symm⟩, hx⟩
    · rfl
  · intro x
    rw [eg, ← sum_show (fun z => g (z, x)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp [eh, f, Finset.prod_ite_mem]

lemma mono (h : Display M q P r) (le : P ⊆ P') : Display M q P' r :=
  let ⟨c, f, m, g, e⟩ := h
  ⟨c, f, fun _ _ _ => le (m ..), g, e⟩

lemma iso (h : Display M q P r) (g : t.Iso r) : Display M q P t :=
  let ⟨s, a, b⟩ := g
  let ⟨c, f, m, i, e⟩ := h
  ⟨c, fun p x => f p (s x), fun _ _ _ => m ..,
   fun _ _ _ _ _ k => i _ _ _ _ _ (a _ k), fun x => (b x).trans (e _)⟩

open scoped Pointwise

lemma one : Display M 0 1 (Raw.one ℚ M.S) := by
  have : Unique (Stock (0 : M.A → ℕ)) :=
    Fintype.card_eq_one_iff_nonempty_unique.mp (by rw [stock_card, qty_zero, pow_zero]) |>.some
  exact ⟨1, fun _ _ _ => 1, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ => by change (1 : ℚ) = _; simp⟩

lemma mul (h : Display M q P r) (j : Display M q' P' t) :
    Display M (q + q') (P * P') (r.prod t) := by
  let a i : Bits ((q + q') i) ≃ Bits (q i) × Bits (q' i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, bits_card, bits_card, bits_card,
      Pi.add_apply, pow_add])
  let s : Stock (q + q') ≃ Stock q × Stock q' :=
    (Equiv.piCongrRight a).trans (Equiv.arrowProdEquivProdArrow ..)
  obtain ⟨c, f, m, h, e⟩ := h
  obtain ⟨c', f', m', h', e'⟩ := j
  refine ⟨c * c', fun p x y => f p x.1 (s y).1 * f' p x.2 (s y).2,
    fun _ _ _ => Set.mul_mem_mul (m ..) (m' ..),
    fun p x x' y y' hx hy =>
      congrArg₂ (· * ·)
        (h _ _ _ _ _ hx.1 (fun i k => congrArg (fun z => (a i z).1) (hy i k)))
        (h' _ _ _ _ _ hx.2 (fun i k => congrArg (fun z => (a i z).2) (hy i k))), ?_⟩
  rintro ⟨x, x'⟩
  change r.val x * t.val x' = _
  rw [e, e', mul_mul_mul_comm, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine congrArg _ (Fintype.sum_equiv s _ _ ?_).symm
  simp [Finset.prod_mul_distrib]

end Display

/-- A packet with capacity and palette. -/
def CaseOK (M : Market) (k z : ℕ) (u : ℝ) (P : Set ℚ) (a : Obj ℚ M.S) : Prop :=
  ∃ (q : M.A → ℕ) (r : Raw ℚ M.S), r.obj = a ∧ M.Allow k z u q ∧ Display M q P r

namespace CaseOK
variable {M : Market} {k z n : ℕ} {u : ℝ}

lemma seed {a} (h : (n, a) ∈ Packets (M.tray k z u)) :
    ∃ P, P.Finite ∧ CaseOK M (n * k) (n * z) (n * u) P a := by
  obtain ⟨r, rfl⟩ := a.exists_rep
  obtain ⟨b, t, g⟩ := h
  obtain ⟨q, hq, rfl⟩ := Market.tray_pow t
  obtain ⟨P, hP, h⟩ := Display.exists_of_res g
  exact ⟨P, hP, q, r, rfl, hq, h⟩

open scoped Pointwise

lemma palette {A : Alpha ℚ M.S} (hA : A.Finite)
    (h : A ⊆ Packets (M.tray k z u)) :
    ∃ P : Set ℚ, P.Finite ∧ ∀ n, ∀ a ∈ Words A n,
      CaseOK M (n * k) (n * z) (n * u) (P ^ n) a := by
  choose f hf g using fun i : A =>
    seed (n := i.val.1) (a := i.val.2) (h i.prop)
  let P := insert 1 (⋃ i, f i)
  have : Finite A := hA
  refine ⟨P, (Set.finite_iUnion hf).insert _, fun n a ha => ?_⟩
  refine word_induction ha ?_ ?_ ?_
  · rw [zero_mul, zero_mul, Nat.cast_zero, zero_mul, pow_zero]
    exact ⟨0, _, rfl, Market.Allow_zero le_rfl, Display.one⟩
  · intro m a hm ha
    let i : A := ⟨(m, a), ha⟩
    obtain ⟨q, r, e, b, d⟩ := g i
    have le : f i ⊆ P := (Set.subset_iUnion _ i).trans (Set.subset_insert ..)
    have le' := Set.pow_subset_pow_right (show 1 ∈ P from Set.mem_insert ..) hm
    rw [pow_one] at le'
    exact ⟨q, r, e, b, d.mono (le.trans le')⟩
  · intro m x n y hx hy
    rw [add_mul, add_mul, Nat.cast_add, add_mul, pow_add]
    obtain ⟨p, r, rfl, g, h⟩ := hx
    obtain ⟨q, t, rfl, v, j⟩ := hy
    exact ⟨_, _, rfl, g.add v, h.mul j⟩

end CaseOK

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
