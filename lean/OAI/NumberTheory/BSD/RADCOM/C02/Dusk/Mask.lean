module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Tap
public import OAI.NumberTheory.RankCircuits.Bose.Flat
import OAI.NumberTheory.RankCircuits.Aero.Rent

/-! # Mask primitive -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology
open scoped Classical

variable {S : Scene} {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]


open Polynomial

/-- Binary mask shape: expose one piece at upper book, remaining piece at low.
Degenerate case (low = upper row) also allowed. -/
structure Shape (S : Type) where
  upper : Book S
  low : Pair S
  good : low.score < upper.row.score ∨ low = upper.row

namespace State

variable (i : State S p) (s : Shape S.Site)

/-- Cost of this mask on zero input without normalization. -/
def rent : ℝ :=
  thermal i.price id i.t s.upper.row (s.upper.pairs ∪ {s.low})

lemma rent_eq :
    model i.price (i.warm s.upper.row) (i.web s.upper ∪ {i.warm s.low}) =
      i.rent s := by
  have h : Good s.upper.row (s.upper.pairs ∪ {s.low}) := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact Aero.Inner.cozy s.upper q h
    · rw [Finset.mem_singleton.mp h]; exact s.good
  rw [rent, coe_thermal _ h _ i.t_pos, Finset.image_union, Finset.image_singleton]
  rfl

def close (r : Aero.Asset i.market A[X]) :=
  i.row s.upper.row r + Aero.coin (- i.rent s)

def expose (x : A) : Aero.Asset i.market A[X] :=
  i.bank s.upper X + i.port s.low (C x + X)

def mask (x : A) := i.close s (i.expose s x)


lemma mask_eq (x : A) :
    i.mask s x =
    Aero.mint _ (Device.mask (i.warm s.upper.row) (i.web s.upper) {i.warm s.low} x) +
      Aero.coin (-i.rent s) := by
  rw [mask, close, expose, bank, port, ← Aero.bank_singleton, Aero.bank, Aero.bank,
    ← Aero.mint_prod, row_mint]

lemma mask_nn (x : A) : 0 ≤ i.mask s x := by
  rw [mask_eq, ← Aero.coin_move, zero_add,
    ← Aero.model_coin _ _ (i.rent_eq s)]
  exact Aero.via (Device.mask_high ..)

lemma mask_le (x y : A) :
    i.mask s (x + y) ≤ i.bank s.upper x + i.port s.low y := by
  rw [mask_eq, Aero.coin_move, neg_neg, bank, port, ← Aero.bank_singleton,
    Aero.bank, Aero.bank, ← Aero.mint_prod]
  refine Aero.via_fee fun R => ?_
  have h := Device.mask_bill_free i.price (i.warm s.upper.row) (i.web s.upper) {i.warm s.low} R x y
  rwa [Finset.insert_eq_of_mem (show i.warm _ ∈ i.web s.upper from
    Finset.mem_image_of_mem _ (Aero.Inner.row_mem s.upper)), rent_eq] at h

end State

abbrev Tool (S : Type) := ℕ → Shape S

namespace Tool
variable (t : Tool S.Site)

def upper : Web S.Site := fun n => (t n).upper
def high : Line S.Site := fun n => (t n).upper.row
def low : Line S.Site := fun n => (t n).low

end Tool

variable (t : Tool S.Site)

/-- Close row with normalization. -/
def close : Asset S p A[X] →o Asset S p A where
  toFun r := row t.high r + pack (fun i => Aero.coin (-i.rent (t i.n)))
  monotone' _ _ h := add_le_add_left ((row t.high).monotone h) _

lemma close_pack (r) :
    close t (p:=p) (A:=A) (pack r) = pack (fun i => i.close (t i.n) (r i)) := by
  simp only [close, OrderHom.coe_mk, row_pack, ← pack_add]
  rfl

lemma close_issue_add (r : Asset S p A) (s : Asset S p A[X]) :
    close t (issue CAlgHom r + s) = r + close t s := by
  simp [close, row_issue_add, add_assoc]

lemma close_add_issue (s : Asset S p A[X]) (r : Asset S p A) :
    close t (s + issue CAlgHom r) = close t s + r := by
  rw [add_comm, close_issue_add, add_comm]

lemma issue_close (φ : A →ₐ[Cp p] B) (s : Asset S p A[X]) :
    issue φ (close t s) = close t (issue (mapAlgHom φ) s) := by
  simp [close, issue_row]

variable (p' : Nat.Primes)

/-- Mask witness price with left and right pieces. -/
def pieces {A : Type} [CommRing A] [Algebra (Cp p') A] (t : Tool S.Site) (x y : A) :=
  bank p' t.upper x + tap p' t.low y

instance (x y : A) : Token (pieces p t x y) := by unfold pieces; infer_instance

@[simp] lemma issue_pieces (φ : A →ₐ[Cp p] B) (x y : A) :
    issue φ (pieces p t x y) = pieces p t (φ x) (φ y) := by simp [pieces]

lemma pieces_add (x y u v : A) :
    pieces p t (x+u) (y+v) ≤ pieces p t x y + pieces p t u v :=
  (add_le_add (bank_add ..) (tap_add ..)).trans_eq (add_add_add_comm ..)

/-- Exposed asset after opening mask: witnesses -X and C x + X. -/
def expose {A : Type} [CommRing A] [Algebra (Cp p') A] (t : Tool S.Site) (x : A) :=
  pieces p' t (-X) (C x + X)

instance (x : A) : Token (expose p t x) := by unfold expose; infer_instance

lemma expose_pack (x : A) :
    expose p t x = pack (fun i => i.expose (t i.n) x) := by
  rw [expose, pieces, bank_neg, tap_pack, bank, ← pack_add]
  rfl

@[simp] lemma issue_expose (φ : A →ₐ[Cp p] B) (x : A) :
    issue (mapAlgHom φ) (expose p t x) = expose p t (φ x) := by simp [expose]

/-- Closed mask. -/
def mask {A : Type} [CommRing A] [Algebra (Cp p') A] (t : Tool S.Site) (x : A) :=
  close t (expose p' t x)

lemma mask_pack (x : A) :
    mask p t x = pack (fun i => i.mask (t i.n) x) := by
  rw [mask, expose_pack, close_pack]; rfl

@[simp] lemma issue_mask (φ : A →ₐ[Cp p] B) (x : A) :
    issue φ (mask p t x) = mask p t (φ x) := by simp [mask, issue_close]


lemma mask_nn (x : A) : 0 ≤ mask p t x := by
  rw [mask_pack, ← pack_zero]
  exact pack_mono (.of_forall fun i => i.mask_nn ..)

lemma mask_le (x y : A) : mask p t (x + y) ≤ pieces p t x y := by
  rw [mask_pack, pieces, bank, tap_pack, ← pack_add]
  exact pack_mono (.of_forall fun i => i.mask_le ..)

lemma mask_left (x : A) : mask p t x ≤ bank p t.upper x := by
  simpa [pieces] using mask_le (p:=p) t x 0

lemma mask_right (x : A) : mask p t x ≤ tap p t.low x := by
  simpa [pieces] using mask_le (p:=p) t 0 x

@[simp] lemma mask_zero : mask p t (0:A) = 0 :=
  le_antisymm (by simpa using mask_left (p:=p) t (0:A)) (mask_nn ..)

lemma mask_expose (x : A) : issue CAlgHom (mask p t x) ≤ expose p t x := by
  rw [issue_mask]
  change mask p t (C x) ≤ _
  conv_lhs => rw [show C x = -X + (C x + X) by abel]
  exact mask_le ..

instance (x : A) : Token (mask p t x) where
  nonneg := mask_nn t x
  idem := by
    refine le_antisymm ?_ (le_add_of_nonneg_right (mask_nn ..))
    exact (close_add_issue t (expose p t x) _).symm.le.trans
      ((close t).monotone (free_iff.mpr (mask_expose ..)))

lemma mask_open (x : A) {r : Asset S p A} [Token r] {s : Asset S p A}
    (h : issue CAlgHom s ≤ expose p t x + issue CAlgHom r) :
    s ≤ mask p t x + r := by
  refine (le_add_of_nonneg_left (mask_nn t x)).trans ?_
  rw [mask, ← close_add_issue, ← close_add_issue]
  exact (close t).monotone (add_le_token (le_add_of_nonneg_right (token_nn _)) h)

lemma mask_add_pieces (z x y : A) :
    mask p t (z + (x + y)) ≤ mask p t z + pieces p t x y := by
  refine mask_open t z ?_
  rw [issue_mask, issue_pieces, map_add, map_add, expose]
  change mask p t (C z + (C x + C y)) ≤ _
  rw [show C z + (C x + C y) = (-X + C x) + (C z + X + C y) by abel]
  exact (mask_le ..).trans (pieces_add ..)

lemma mask_add (x y : A) :
    mask p t (x + y) ≤ mask p t x + mask p t y := by
  rw [add_comm (mask p t x)]
  refine mask_open t y ?_
  rw [issue_mask, issue_mask, map_add, add_comm (expose ..)]
  change mask p t (C x + C y) ≤ _
  conv_lhs => rw [show C y = -X + (C y + X) by abel]
  exact mask_add_pieces ..
