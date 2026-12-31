module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.Desk
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Geometry.Langlands.EF.Rewire.Repack

/-!
# EF Shrink: symbol columns

A symbol column means each word-sized observable has a numeric column
representation. Thus pointwise maps are automatic; pairing and data-dependent
reads use sum-by-key.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion.Desk

variable {I J α β : Type} [Finite I] [Finite J]
variable [Fees] {γ : Type} {D : Desk γ} {i j k : ℕ}

structure Symbol (D : Desk γ) (i : ℕ) (f : γ → I → α) : Prop where
  observe (φ : α → ℕ) : (∀ x, φ x < 2^D.g.w) → D.Count i (fun a x => φ (f a x))

variable {f : γ → I → α}

namespace Symbol

theorem rows (hf : D.Symbol i f) : D.Rows I :=
  (hf.observe (fun _ => 0) (fun _ => Nat.two_pow_pos _)).rows

theorem congr (hf : D.Symbol i f) {g : γ → I → α} (e : ∀ a x, f a x = g a x) :
    D.Symbol i g := (funext fun a => funext (e a)) ▸ hf

theorem map (hf : D.Symbol i f) (g : α → β) :
    D.Symbol i (fun a x => g (f a x)) :=
  ⟨fun φ h => hf.observe (fun y => φ (g y)) (fun _ => h _)⟩

end Symbol

section Rank

omit [Fees]

variable [Finite α]

def numberOf (x : α) : ℕ := (Finite.equivFin α x).val

theorem numberOf_lt (x : α) : numberOf x < Nat.card α := (Finite.equivFin α x).isLt

theorem numberOf_inj : Function.Injective (@numberOf α _) :=
  fun _ _ h => (Finite.equivFin α).injective (Fin.ext h)

theorem numberOf_fits (h : D.Rows α) (x : α) :
    numberOf x < 2^D.g.w :=
  (numberOf_lt x).trans (lt_of_le_of_lt h D.g.fits)

end Rank

theorem Symbol.indices [Finite α] (hf : D.Symbol i f) (rows : D.Rows α) :
    D.Count i (fun a x => numberOf (f a x)) :=
  hf.observe _ (numberOf_fits rows)

variable [Fees.Laws]

theorem symbols (D : Desk γ) (f : I → α) (rows : D.Rows I) :
    D.Symbol 0 (fun _ => f) :=
  ⟨fun _ h => D.number _ rows (fun _ => h _)⟩

theorem Symbol.mono (hf : D.Symbol i f) (h : i ≤ j) : D.Symbol j f :=
  ⟨fun _ u => (hf.observe _ u).mono h⟩

theorem Symbol.reindex (hf : D.Symbol i f) (p : J → I) (rows : D.Rows J) :
    D.Symbol i (fun a x => f a (p x)) :=
  ⟨fun _ h => (hf.observe _ h).reindex p rows⟩

/-- Read a column using an injective key. -/
theorem keyed {idx : γ → I → J} (key : J → ℕ) (inj : Function.Injective key)
    (fit : ∀ y, key y < 2^D.g.w)
    (hi : D.Count i (fun a x => key (idx a x))) {f : γ → J → ℕ} (hf : D.Count j f) :
    D.Count (i+j+1) (fun a x => f a (idx a x)) := by
  classical
  let := Fintype.ofFinite J
  refine (hi.sumEq (D.number _ hf.rows fit) hf).congr (fun a x => ?_)
  simp [inj.eq_iff]

theorem Symbol.readCount {idx : γ → I → J} (hi : D.Symbol i idx)
    {f : γ → J → ℕ} (hf : D.Count j f) :
    D.Count (i+j+1) (fun a x => f a (idx a x)) :=
  keyed _ numberOf_inj (numberOf_fits hf.rows) (hi.indices hf.rows) hf

theorem Symbol.read {idx : γ → I → J} (hi : D.Symbol i idx)
    {f : γ → J → α} (hf : D.Symbol j f) :
    D.Symbol (i+j+1) (fun a x => f a (idx a x)) :=
  ⟨fun _ h => hi.readCount (hf.observe _ h)⟩

theorem fromKey [Finite α] (rows : D.Rows α)
    (key : α → ℕ) (inj : Function.Injective key)
    (fit : ∀ y, key y < 2^D.g.w)
    (hf : D.Count i (fun a x => key (f a x))) :
    D.Symbol (i+1) f :=
  ⟨fun _ h => keyed key inj fit hf (D.number _ rows h)⟩

/-- Pair two symbolic columns when the product alphabet fits.
Use the sum of their contributions to a mixed-radix key. -/
theorem Symbol.zip [Finite α] [Finite β] (hf : D.Symbol i f)
    {g : γ → I → β} (hg : D.Symbol j g) (rows : D.Rows (α × β)) :
    D.Symbol (i+j+2) (fun a x => (f a x, g a x)) := by
  cases isEmpty_or_nonempty α
  · exact ((hf.map (fun y => isEmptyElim y : α → α × β)).congr
      (fun a x => isEmptyElim (f a x))).mono (by omega)
  cases isEmpty_or_nonempty β
  · exact ((hg.map (fun y => isEmptyElim y : β → α × β)).congr
      (fun a x => isEmptyElim (g a x))).mono (by omega)
  let e := ((Equiv.prodComm α β).trans
    ((Finite.equivFin β).prodCongr (Finite.equivFin α))).trans finProdFinEquiv
  let P := (numberOf : α → ℕ)
  let Q (y : β) := Nat.card α * numberOf y
  have fit (y : α × β) : P y.1 + Q y.2 < 2^D.g.w := by
    refine (e y).isLt.trans (lt_of_le_of_lt ?_ D.g.fits)
    rw [mul_comm, ← Nat.card_prod]
    exact rows
  have hp (x : α) : P x < 2^D.g.w :=
    lt_of_le_of_lt (Nat.le_add_right ..) (fit (x, Classical.ofNonempty))
  have hq (y : β) : Q y < 2^D.g.w :=
    lt_of_le_of_lt (Nat.le_add_left ..) (fit (Classical.ofNonempty, y))
  exact fromKey rows _ (fun _ _ h => e.injective (Fin.ext h)) fit
    ((hf.observe P hp).add (hg.observe Q hq))

/-- Reassembly along a fixed case split on the row index. -/
theorem casesColumn {K : Type} [Finite K] (p : I → J ⊕ K) (rows : D.Rows I)
    {g : γ → J → α} (hg : D.Symbol i g) {h : γ → K → α} (hh : D.Symbol j h)
    (left : ∀ a x y, p x = .inl y → g a y = f a x)
    (right : ∀ a x y, p x = .inr y → h a y = f a x) :
    D.Symbol (i+j+2) f := by
  refine ⟨fun φ fit => ?_⟩
  let Word := BitVec D.g.w
  let z (t : (J → Word) × (K → Word)) (x : I) :=
    (p x).elim t.1 t.2
  have hz : Rewire z := Rewire.pi fun x => by
    unfold z
    cases p x with
    | inl y => exact (Rewire.eval y).comp .fst
    | inr y => exact (Rewire.eval y).comp .snd
  have zv := ((((hg.observe φ fit).vector _).pair ((hh.observe φ fit).vector _)).rewire hz)
  refine (zv.nat rows le_rfl).congr (fun a x => ?_)
  have red (v : α) : (BitVec.ofNat D.g.w (φ v)).toNat = φ v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fit v)]
  unfold z
  cases e : p x with
  | inl y => exact (red _).trans (congrArg φ (left a x y e))
  | inr y => exact (red _).trans (congrArg φ (right a x y e))

/-! ## Tests -/

variable {p q : γ → I → Bool} {u v : γ → I → ℕ}

theorem Count.compare (hu : D.Count i u) (hv : D.Count j v) :
    D.Symbol (i+j+1) (fun a x => decide (u a x ≤ v a x)) := by
  refine ⟨fun φ fit => ?_⟩
  have c (b : Bool) : D.Count 0 (fun _ (_ : I) => φ b) :=
    D.number _ hu.rows (fun _ => fit _)
  refine (hu.iteLE hv (c true) (c false)).congr (fun a x => ?_)
  split <;> rename_i h <;> simp [h]

omit [Fees.Laws] in
theorem Symbol.toNat (hp : D.Symbol i p) :
    D.Count i (fun a x => (p a x).toNat) :=
  hp.observe _ (by
    have hw := D.g.large
    have h : 2 ≤ 2^D.g.w := (pow_one (2 : ℕ)) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    intro b
    exact lt_of_lt_of_le (by cases b <;> decide) h)

theorem Symbol.chooseCount (hp : D.Symbol i p)
    (hu : D.Count j u) (hv : D.Count k v) :
    D.Count (i+j+k+1) (fun a x => if p a x then u a x else v a x) := by
  have neg := (hp.map (!·)).toNat
  refine (neg.iteLE (D.zeros hp.rows) hu hv).congr (fun a x => ?_)
  cases p a x <;> rfl

theorem Symbol.choose (hp : D.Symbol i p)
    (hf : D.Symbol j f) {g : γ → I → α} (hg : D.Symbol k g) :
    D.Symbol (i+j+k+1) (fun a x => if p a x then f a x else g a x) := by
  refine ⟨fun φ fit => ?_⟩
  refine (hp.chooseCount (hf.observe φ fit) (hg.observe φ fit)).congr (fun a x => ?_)
  cases p a x <;> rfl

theorem Symbol.and (hp : D.Symbol i p) (hq : D.Symbol j q) :
    D.Symbol (i+j+1) (fun a x => p a x && q a x) := by
  refine (hp.choose hq (D.symbols (fun _ => false) hp.rows)).congr (fun a x => ?_)
  cases p a x <;> rfl

open Fees in
/-- Even with an arbitrary fixed threshold; out-of-range tests are constant. -/
theorem Count.geConst (hu : D.Count i u) (n : ℕ) :
    D.Symbol (i+i+1) (fun a x => decide (n ≤ u a x)) := by
  by_cases h : n < 2^(D.g.w * fee i)
  · exact (D.numberAt i (fun _ => n) hu.rows (fun _ => h)).compare hu
  refine ((D.symbols (fun _ => false) hu.rows).congr (fun a x => ?_)).mono (Nat.zero_le _)
  have ne : ¬ n ≤ u a x := fun e => h (lt_of_le_of_lt e (hu.bound a x))
  simp [ne]

theorem Count.leConst (hu : D.Count i u) (n : ℕ) :
    D.Symbol (i+i+1) (fun a x => decide (u a x ≤ n)) := by
  refine ((hu.geConst (n+1)).map (!·)).congr (fun a x => ?_)
  simp [← decide_not]

/-! ## Symbols on the wire -/

theorem Symbol.send [Bits α] (hf : D.Symbol i f) (hw : width α ≤ D.g.w) :
    D.WireRep i f := by
  have e : width α = width (BitVec (width α)) := (width_bitVec _).symm
  obtain ⟨pack, _, unpack⟩ := Rewire.exists_equiv e
  have fit (a) : (pack a).toNat < 2^D.g.w :=
    (pack a).isLt.trans_le (Nat.pow_le_pow_right (by decide) hw)
  refine (((hf.observe _ fit).vector _).post unpack).congr ?_
  intro a
  funext x
  simp

theorem receive [Finite α] [Bits β] (rows : D.Rows I) (size : D.Rows α)
    (enc : α → β) (inj : Function.Injective enc) (hw : width β ≤ D.g.w)
    (hf : D.WireRep i (fun a x => enc (f a x))) :
    D.Symbol (i+2) f := by
  have e : width β = width (BitVec (width β)) := (width_bitVec _).symm
  obtain ⟨pack, wire, _⟩ := Rewire.exists_equiv e
  refine fromKey size (fun y => (pack (enc y)).toNat) ?_ ?_ ((hf.post wire).nat rows hw)
  · exact fun _ _ h => inj (pack.injective (BitVec.eq_of_toNat_eq h))
  · exact fun _ => BitVec.isLt _ |>.trans_le (Nat.pow_le_pow_right (by decide) hw)

theorem WireRep.symbol [Bits α] (hf : D.WireRep i f)
    (rows : D.Rows I) (size : D.Rows α) (hw : width α ≤ D.g.w) :
    D.Symbol (i+2) f :=
  receive rows size id Function.injective_id hw hf

/-- Pack many tiny symbols, using their indicator arrays in parallel and
the word bridge on the resulting array of indicators. -/
theorem Symbol.pack [Finite α] {f : γ → I × J → α} (hf : D.Symbol i f)
    (rows : D.Rows I) (size : D.Rows (J → α))
    (short : Nat.card α ≤ D.g.w) (short' : Nat.card J * Nat.card α ≤ D.g.w) :
    D.Symbol (i+2) (fun a x y => f a (x, y)) := by
  classical
  let hot (y z : α) := decide (y = z)
  have w : width (α → Bool) = Nat.card α := by simp
  refine receive rows size (fun g y => hot (g y)) ?_ ?_
    (((hf.map hot).send (w.le.trans short)).curry)
  · intro g g' e
    funext y
    simpa [hot] using congrFun (congrFun e y) (g' y)
  · rw [width_fun, w]
    exact short'

end Motion.Desk

end OAI.Geometry.Langlands.EF.Shrink
