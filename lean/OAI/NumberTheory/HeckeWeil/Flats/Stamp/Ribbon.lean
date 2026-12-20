module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Market
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Scan

/-!
# Splitting ribbons statically and dynamically
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Ribbon

variable {n m p w : ℕ}

/-- Reset length by padding with false bits (or truncating). -/
def padTo (w : ℕ) (x : Bits n) : Bits w :=
  fun i => if h : i.val < n then x ⟨_, h⟩ else false

/-- First m. -/
@[wire_rule] def take (h : m ≤ n) (x : Bits n) : Bits m :=
  fun i => x ⟨_, i.isLt.trans_le h⟩

/-- Drop first m (with padding). -/
def drop (m : ℕ) (x : Bits n) : Bits n :=
  fun i => if h : m + i.val < n then x ⟨_, h⟩ else false

@[wire_rule] lemma drop_wire : Gates (@drop n m) 0 := by
  unfold drop; wire; oom

/-- Last p. -/
def tail (e : m + p = n) (x : Bits n) : Bits p :=
  fun i => x ⟨m + i.val, by omega⟩

/-- Prefix-suffix split. -/
def split (e : m + p = n) : Bits n ≃ Bits m × Bits p :=
  Equiv.ofBijective (fun x => (take (by omega) x, tail e x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [Fintype.card_prod, bits_card, bits_card, bits_card, ← pow_add, e]⟩
    intro x y eq
    funext i
    obtain ⟨a, b⟩ := Prod.mk.inj eq
    by_cases h : i.val < m
    · exact congrFun a ⟨_, h⟩
    have g := congrFun b ⟨i.val - m, by omega⟩
    unfold tail at g
    simpa only [Nat.add_sub_of_le (by omega : m ≤ i.val)] using g)

lemma take_pad (e : m + p = n) (h : m ≤ w) (x : Bits n) :
    take h (padTo w x) = (split e x).1 := by
  funext i
  simp only [take, padTo, dite_eq_left (by omega : i.val < n)]
  rfl

lemma drop_pad (e : m + p = n) (h : n ≤ w) (x : Bits n) :
    drop m (padTo w x) = padTo w (split e x).2 := by
  change _ = padTo w (tail e x)
  funext i
  by_cases hp : i.val < p
  · simp [drop, padTo, tail, hp, show m + i.val < w by omega, show m + i.val < n by omega]
  · simp [drop, padTo, hp, show ¬m + i.val < n by omega]

variable {I : Type} [Fintype I] {s : ℕ}

/-- Repartition via any injection of the disjoint pieces into slots
of matching cardinality. -/
def slices {d : I → ℕ} (e : ∑ i, d i = n)
    (j : (Σ i, Fin (d i)) ↪ Fin n) :
    Bits n ≃ ∀ i, Bits (d i) :=
  ((Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨j.injective, by simpa [Fintype.card_sigma]⟩)).symm.arrowCongr
    (Equiv.refl Bool)).trans (Equiv.piCurry (fun i (_ : Fin (d i)) => Bool))

/-- Some fixed placement. -/
def slots {d : I → ℕ} (e : ∑ i, d i = n) :
    (Σ i, Fin (d i)) ↪ Fin n :=
  (Fintype.equivOfCardEq (by simpa [Fintype.card_sigma])).toEmbedding

/-- Static partition of ribbon. -/
def static {d : I → ℕ} (e : ∑ i, d i = n) :=
  slices e (slots e)

lemma static_wire {d : I → ℕ} (e : ∑ i, d i = n) : Gates (static e) 0 := by
  change Gates (fun x : Bits n => fun i (k : Fin (d i)) => x (slots e ⟨i, k⟩)) 0
  wire; oom

variable (d : I → Fin (s + 1))

/-- Dynamic offsets for slicing. -/
def starts := Seg.offset (fun i => (false, d i))

lemma room (i) : (starts d i).val + (d i).val ≤ ∑ i, (d i).val := by
  simpa [starts] using Seg.offset_end (fun i => (false, d i)) i

/-- Place at offsets. -/
def positions (e : ∑ i, (d i).val = n) :
    (Σ i, Fin (d i).val) ↪ Fin n where
  toFun p := ⟨(starts d p.1).val + p.2.val,
    (Nat.add_lt_add_left p.2.isLt _).trans_le ((room d p.1).trans e.le)⟩
  inj' := by
    rintro ⟨i, k⟩ ⟨j, l⟩ eq
    obtain ⟨rfl, eq⟩ := Seg.offset_inj (i := i) (j := j) (fun i => (false, d i))
      rfl k.isLt l.isLt (congrArg Fin.val eq)
    rw [Fin.ext eq]

/-- Split at computed offsets. -/
def dynamic (e : ∑ i, (d i).val = n) :=
  slices e (positions d e)

/-- Clamp index from above. -/
@[wire_rule] def clamp (w k : ℕ) : Fin (w + 1) :=
  ⟨min k w, Nat.lt_succ_of_le (min_le_right ..)⟩

/-- Gather at dynamic offsets. Only prefix of desired length meaningful. -/
def gather (x : Bits w) : I → Bits s :=
  let h := starts d
  let b := batch (padTo (w + 1) x)
    (fun p : I × Fin s => clamp w ((h p.1).val + p.2.val))
  fun i k => b (i, k)

lemma gather_pad (e : ∑ i, (d i).val = n) (h : n ≤ w) (x : Bits n) (i) :
    take (d i).is_le (gather d (padTo w x) i) = dynamic d e x i := by
  funext k
  let j := positions d e ⟨i, k⟩
  change padTo (w + 1) (padTo w x) (clamp w j.val) = x j
  have hw := j.isLt.trans_le h
  simp [padTo, clamp, min_eq_left hw.le, hw]

/-- Gate allowance. -/
@[oom_hint] def gatherFee (x y : ℕ) :=
  x * y ^ 10

lemma gather_wire {x y : ℕ} (ypos : y ≥ 2 ^ shield 500)
    (hw : w ≤ x) (hi : Nat.card I ≤ x) (hs : s ≤ y) (hc : Nat.clog 2 x ≤ y) (yx : x ≥ y) :
    Gates (fun p : (I → Fin (s + 1)) × Bits w => gather p.1 p.2)
      (gatherFee x y) := by
  unfold gather starts padTo
  wire
  -- Dummy instances make the local hints one-way.
  oom -hyps [
    fun [Nonempty Unit] => hw,
    fun [Nonempty Unit] => hi,
    fun [Nonempty Unit] => hs,
    fun [Nonempty Unit] => hc,
    fun [Nonempty Unit] => ypos,
    fun [Nonempty Unit] => yx]

end Ribbon

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
