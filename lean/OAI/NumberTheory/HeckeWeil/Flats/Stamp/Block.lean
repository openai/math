module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Term

/-!
# A balanced block
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open Filter
open scoped Classical

variable {D : Type}

/-- One term with metadata. -/
structure Leaf (M : Market) (r : Request M.S D) extends Term M r where
  exponent : ℤ
  lo : ℕ
  hi : ℕ

/-- Ticket contribution. -/
def Leaf.ticket {M : Market} {r : Request M.S D} (l : Leaf M r) (x : Pins r.width) : ℚ :=
  2 ^ l.exponent * l.core x

/-- Block. Reserve is a base charge allowance. -/
structure Block (M : Market) (r : Request M.S D) where
  J : Type
  [finite : Fintype J]
  leaf : J → Leaf M r
  reserve : ℝ

attribute [instance] Block.finite

namespace Block

variable {M : Market} {r : Request M.S D}

/-- Header length. -/
def len (B : Block M r) := Nat.clog 2 (Fintype.card B.J)

/-- Stock including header to broadcast the choice. -/
def packed (B : Block M r) (j : B.J) :=
  (B.leaf j).width + M.publicLen B.len

variable [Fintype D]

/-- All size parameters bounded. -/
structure Fits (B : Block M r) (s : ℕ) : Prop where
  mass : r.mass ≤ s
  card : Fintype.card B.J ≤ s
  width (j) : qty (B.leaf j).width ≤ s
  exponent (j) : (B.leaf j).exponent.natAbs ≤ s
  lo (j) : (B.leaf j).lo ≤ s
  hi (j) : (B.leaf j).hi ≤ s

/-- Budgets and accounting, as in Sound. No size or circuit bound yet. -/
structure Good (B : Block M r) (N L H : ℕ) : Prop where
  pos : 0 < r.mass
  total (x) : ∑ j, (B.leaf j).ticket x = ask x
  balance (x) : Balance L H (N * r.mass)
    (fun j => (B.leaf j).lo) (fun j => (B.leaf j).hi) (fun j => (B.leaf j).ticket x)
  width (j) : qty (B.packed j) ≤ N * r.mass
  mark (j) : M.markHom (B.packed j) ≤ r.mark
  charge (j) : M.charge (B.packed j) ≤ B.reserve + N * ((B.leaf j).lo + ((B.leaf j).hi : ℝ))

variable {B : Block M r} {s s' N N' L H : ℕ}

lemma Fits.mono (h : B.Fits s) (le : s ≤ s') : B.Fits s' :=
  ⟨h.mass.trans le, h.card.trans le, fun j => (h.width j).trans le,
    fun j => (h.exponent j).trans le, fun j => (h.lo j).trans le, fun j => (h.hi j).trans le⟩

lemma Good.mono (h : B.Good N L H) (le : N ≤ N') : B.Good N' L H where
  pos := h.pos
  total := h.total
  balance x := (h.balance x).mono (by gcongr)
  width j := (h.width j).trans (by gcongr)
  mark := h.mark
  charge j := (h.charge j).trans (by gcongr)

lemma fits (B : Block M r) : ∀ᶠ s in atTop, B.Fits s := by
  have h (j : B.J) : ∀ᶠ s in atTop, qty (B.leaf j).width ≤ s ∧
      (B.leaf j).exponent.natAbs ≤ s ∧ (B.leaf j).lo ≤ s ∧ (B.leaf j).hi ≤ s :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  filter_upwards [eventually_all.mpr h, eventually_ge_atTop r.mass,
    eventually_ge_atTop (Fintype.card B.J)] with _ h m c
  exact ⟨m, c, fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2.1, fun j => (h j).2.2.2⟩

end Block

variable {M : Market} {r : Request M.S D}

/-- Demand as sign. -/
def requestSign {q : D → ℕ} (x : Pins q) : SignType :=
  if ask x = 0 then 0 else 1

lemma rs (x : Pins r.width) : (requestSign x : ℚ) = ask x := by
  unfold requestSign ask
  split <;> split <;> simp_all

lemma rs_coeff {q : D → ℕ} (x : Pins q) : Coeff 0 (ask x) := by
  unfold ask; split
  · exact Coeff.one
  · exact Coeff.zero

variable [Fintype D]

/-- Serve perfectly by broadcasting the demand. -/
def serve (M : Market) (r : Request M.S D) : Block M r where
  J := Unit
  leaf _ := ⟨Term.fallback M r requestSign, 0, 0, 0⟩
  reserve := 2 * r.mass * M.overhead

lemma serve_total (x : Pins r.width) (j : (serve M r).J) :
    ((serve M r).leaf j).ticket x = ask x := by
  simp [serve, Leaf.ticket, Term.core_fallback, rs]

lemma serve_good {L H} (hr : 0 < r.mass) : (serve M r).Good (2 * M.overhead) L H := by
  let : Unique (serve M r).J := inferInstanceAs (Unique Unit)
  have len : (serve M r).len = 0 := by simp [Block.len]
  have e j : (serve M r).packed j = M.publicLen (2 * qty r.width) := by
    rw [Block.packed, len, M.public_zero, add_zero]; rfl
  exact {
    pos := hr
    total := fun x => by rw [Fintype.sum_unique, serve_total]
    balance := fun x => by
      simp only [serve_total]
      exact (Balance.unit (rs_coeff x).bound
        (by simpa using Ent.whole (rs_coeff x).whole)).mono (Nat.zero_le _)
    width := fun j => by
      rw [e, mul_right_comm]
      exact (M.public_qty _).trans (by gcongr; exact r.qty_le)
    mark := fun j => by rw [e, M.mark_public]; exact Nat.zero_le _
    charge := fun j => by
      rw [e]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact (M.public_charge _).trans (by
        simp only [serve, Nat.cast_mul, Nat.cast_ofNat]
        gcongr; exact r.qty_le)
  }

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
