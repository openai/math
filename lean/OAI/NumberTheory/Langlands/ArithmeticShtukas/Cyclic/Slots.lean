module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Creator
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Chart.Indexing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TurnConfig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Slots in the two lists

Basis charts for configuring the legs, and the matrix performing simultaneous
operations at each leg. Also basic lemmas on the creator's expansion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n : ℕ} {E : Type}

section OfList

variable {ι α : Type}

/-- Chart with given order. -/
def Chart.ofList {A : Word n E} (l : List ι) (nd : l.Nodup) (all : ∀ i, i ∈ l)
    (s : ι → Step n E) (point : ∀ i, α ≃ (s i).Idx) (h : l.map s = A) :
    Chart A ι α where
  pos := (Equiv.ofBijective l.get
    ⟨nd.injective_get, fun i => List.mem_iff_get.mp (all i)⟩).symm.trans
      (finCongr (by rw [← h, List.length_map]))
  step := s
  get i := by
    subst A
    let e := Equiv.ofBijective l.get
      ⟨nd.injective_get, fun i => List.mem_iff_get.mp (all i)⟩
    rw [List.get_eq_getElem, List.getElem_map]
    exact congrArg s (e.apply_symm_apply i)
  point := point

lemma Chart.order_ofList {A : Word n E} (l : List ι) (nd : l.Nodup) (all : ∀ i, i ∈ l)
    (s : ι → Step n E) (point : ∀ i, α ≃ (s i).Idx) (h : l.map s = A) :
    (Chart.ofList l nd all s point h).order = l := by
  rw [Chart.order]
  apply List.ext_getElem
  · subst A; simp
  · intro i hi k
    rw [List.getElem_ofFn]
    rfl

end OfList

variable {d : Lists n E} {θ : Equiv.Perm E}

section Config

variable [NeZero n] {L : List (Letter E)} (t : TurnConfig d θ L)

/-- Chart given by the placement. -/
def cfgChart : Chart (steps n L) d.Leg (Fin n) :=
  Chart.ofList t.order (t.perm.nodup_iff.mpr d.nodup_order)
    (fun i => t.perm.mem_iff.mpr (d.mem_order i))
    (Letter.toStep n ∘ d.turned θ t.turn)
    (fun _ => singlePick) (by rw [steps, ← List.map_map, t.word])

/-- Basis positions at a placement. -/
def atConfig : Colors d ≃ Idxs (steps n L) := (cfgChart t).index

lemma coords_atConfig (c) :
    Idxs.coords (atConfig t c) = t.order.map (fun i => {c i}) := by
  erw [atConfig, Chart.coords, cfgChart, Chart.order_ofList]
  rfl

/-- Basis positions in the initial word. -/
def home (d : Lists n E) : Colors d ≃ Idxs (initialWord d) :=
  atConfig (d.initial 1)

lemma coords_home (d : Lists n E) (c) :
    Idxs.coords (home d c) = d.order.map (fun i => {c i}) :=
  coords_atConfig ..

end Config

variable {R S : Type} [CommRing R] [CommRing S]

section Slots

variable {A B C : Word n E}
variable (a : Colors d ≃ Idxs A) (b : Colors d ≃ Idxs B) (c : Colors d ≃ Idxs C)

/-- Slotwise operation while reordering via basis positions. -/
def slots (M : d.Leg → Sq n R) : Mat A B R :=
  Matrix.of fun i j => ∏ l, M l (b.symm i l) (a.symm j l)

lemma slots_apply (M : d.Leg → Sq n R) (x y) :
    slots a b M (b x) (a y) = ∏ l, M l (x l) (y l) := by simp [slots]

set_option backward.isDefEq.respectTransparency.types false in
lemma slots_one_entry (x y) :
    slots (R := R) a b 1 (b x) (a y) = if x = y then 1 else 0 := by
  simp only [slots_apply, Pi.one_apply, Matrix.one_apply, pi_delta]

lemma slots_one : slots (R := R) a a 1 = 1 := by
  ext i j
  obtain ⟨x, rfl⟩ := a.surjective i
  obtain ⟨y, rfl⟩ := a.surjective j
  simp [slots_one_entry, Matrix.one_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma slots_mul (M N : d.Leg → Sq n R) :
    slots b c M * slots a b N = slots a c (M * N) := by
  ext i j
  obtain ⟨x, rfl⟩ := c.surjective i
  obtain ⟨y, rfl⟩ := a.surjective j
  rw [Matrix.mul_apply, ← b.sum_comp]
  simp only [slots_apply, Pi.mul_apply, Matrix.mul_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

set_option backward.isDefEq.respectTransparency.types false in
lemma map_slots (f : R →+* S) (M : d.Leg → Sq n R) :
    (slots a b M).map f = slots a b (fun l => (M l).map f) := by
  ext i j
  simp [slots]

end Slots

scoped notation:max "slots[" d "]" => slots (home d) (home d)

lemma rho_slots [NeZero n] (d : Lists n E) (g : D n E R) :
    rho (initialWord d) g =
      slots[d] (fun l => leg (d.letter l).down (g (d.letter l).factor)) := by
  ext i j
  obtain ⟨x, rfl⟩ := (home d).surjective i
  obtain ⟨y, rfl⟩ := (home d).surjective j
  rw [slots_apply, home, atConfig, Chart.rho_index]
  apply Finset.prod_congr rfl
  intro l _
  have e : d.turned 1 (d.initial 1).turn l = d.letter l := by
    rw [Lists.turned, one_zpow]
    rfl
  change compound 1 (leg (d.turned 1 (d.initial 1).turn l).down
    (g (d.turned 1 (d.initial 1).turn l).factor)) (singlePick (x l)) (singlePick (y l)) = _
  rw [e, compound_single]

variable (d)

/-- A low outgoing leg. -/
abbrev out (i : d.Out) : d.Leg := .inl (d.lowPos (.inl i))

/-- The corresponding return leg. -/
abbrev back (i : d.Out) : d.Leg := .inl (d.lowPos (.inr i))

/-- A high leg. -/
abbrev high (b : d.Block) (j : Fin n) : d.Leg := .inr (d.pos (b, j))

lemma high_eq (b b') (j j') :
    high d b j = high d b' j' ↔ b = b' ∧ j = j' := by simp [high]

lemma prod_legs {M : Type} [CommMonoid M] (f : d.Leg → M) :
    ∏ l, f l =
      (∏ i, f (out d i) * f (back d i)) * ∏ b, ∏ j, f (high d b j) := by
  rw [Fintype.prod_sum_type, ← d.lowPos.prod_comp, ← d.pos.prod_comp,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Finset.prod_mul_distrib]

lemma letter_out (i) : d.letter (out d i) = d.outLetter i :=
  d.get_lowPos (.inl i)

lemma letter_back (i) : d.letter (back d i) = (d.outLetter i).rev :=
  d.get_lowPos (.inr i)

lemma letter_high (b j) : d.letter (high d b j) = d.blocks.get b := by simp [high]

lemma colors_out (c i) : colors d c (out d i) = c.1 i := by simp [colors, out]

lemma colors_back (c i) : colors d c (back d i) = c.1 i := by simp [colors, back]

lemma colors_high (c b j) : colors d c (high d b j) = c.2 b j := by simp [colors, high]

lemma colors_injective : Function.Injective (colors d) := by
  intro a b h
  apply Prod.ext
  · funext i
    rw [← colors_out, h, colors_out]
  · funext i
    ext j : 1
    rw [← colors_high, h, colors_high]

variable [NeZero n]

lemma mass_pos : 0 < mass d := Fintype.card_pos

lemma creator_entry (i j) :
    creator d R i j =
      ∑ c, if i = home d (colors d c) then ((parity d c : ℤ) : R) else 0 := by
  rw [creator, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [← coords_home, Idxs.coords_injective.eq_iff]

lemma creator_color (c j) :
    creator d R (home d (colors d c)) j = (parity d c : ℤ) := by
  rw [creator_entry]
  simp [(colors_injective d).eq_iff]

lemma mul_creator {A : Word n E} (f : Mat (initialWord d) A R) (i j) :
    (f * creator d R) i j =
      ∑ c, f i (home d (colors d c)) * (parity d c : ℤ) := by
  simp only [Matrix.mul_apply, creator_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma map_creator (φ : R →+* S) : (creator d R).map φ = creator d S := by
  ext
  simp only [Matrix.map_apply, creator_entry, map_sum, apply_ite φ, map_intCast, map_zero]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
