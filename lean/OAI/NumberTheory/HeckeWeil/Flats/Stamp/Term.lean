module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Public

/-!
# A ternary network on a given stock
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {S D : Type}

/-- The layout with wire endpoints' pins at sites prescribed by e. -/
def rim (e : D → Bool → S) (q : D → ℕ) : Layout S (Pins q) :=
  Layout.pi fun i => Layout.pi fun t => Layout.atom (e i t) _

/-- Demand layout. -/
def Request.layout (r : Request S D) := rim r.edge r.width

lemma Request.rel (r : Request S D) (s : S) (x y : Pins r.width) :
    r.layout.rel s x y ↔ ∀ i t, r.edge i t = s → x i t = y i t := by
  simp [layout, rim, eq_comm]

/-- Local signs contracting stock against demand pins. -/
structure Term (M : Market) (r : Request M.S D) where
  width : M.A → ℕ
  sign : M.S → Pins r.width → Stock width → SignType
  local_sign (s) {x x' y y'} : r.layout.rel s x x' → M.Sees s y y' →
    sign s x y = sign s x' y'

namespace Term

variable {M : Market} {r : Request M.S D} (T : Term M r)

/-- Entry, unscaled. -/
def core (x : Pins r.width) : ℚ := ∑ y, ∏ s, (T.sign s x y : ℚ)

lemma core_coeff (x) : Coeff (qty T.width) (T.core x) :=
  Coeff.sum (fun _ => Coeff.prod_zero (fun _ => Coeff.sign _)) (by
    rw [Nat.card_eq_fintype_card, stock_card, add_zero, Nat.clog_pow]; decide)

/-- Scale all entries. -/
def mul (a : SignType) : Term M r where
  width := T.width
  sign s x y := M.here a s * T.sign s x y
  local_sign s _ _ _ _ h g := congrArg _ (T.local_sign s h g)

lemma core_mul (a : SignType) (x) : (T.mul a).core x = (a : ℚ) * T.core x := by
  simp [core, mul, Finset.prod_mul_distrib, M.here_cast, Finset.mul_sum]
  rfl

open Market

variable [Fintype D]

/-- Index the demand pins by a bitstring. -/
def index (r : Request S D) : Bits (2 * qty r.width) ≃ Pins r.width :=
  Fintype.equivOfCardEq (by rw [bits_card, pins_card])

/-- An arbitrary ternary digit table broadcast on live wires. -/
def fallback (M : Market) (r : Request M.S D) (f : Pins r.width → SignType) : Term M r where
  width := M.publicLen (2 * qty r.width)
  sign s x y :=
    keep (audible s y)
      (let z := index r (hear s y); keep (r.layout.rel s x z) (M.here (f z) s))
  local_sign s _ _ _ _ h g := by
    rw [g.audible_eq, g.hear_eq]
    congr 1
    dsimp only
    congr 1
    exact propext ⟨fun j => r.layout.trans (r.layout.symm h) j,
      fun j => r.layout.trans h j⟩

lemma core_fallback (f : Pins r.width → SignType) (x) :
    (fallback M r f).core x = (f x : ℚ) := by
  let F s z := keep (r.layout.rel s x z) (M.here (f z) s)
  refine (sum_broadcast (fun s b => F s (index r b))).trans ?_
  rw [Equiv.sum_comp (index r) (fun z => ∏ s, (F s z : ℚ)), Fintype.sum_eq_single x]
  · simp [F, keep, M.here_cast]
  · intro z ne
    obtain ⟨s, h⟩ := not_forall.mp (mt r.layout.separate (Ne.symm ne))
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [F, keep, h])

end Term

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
