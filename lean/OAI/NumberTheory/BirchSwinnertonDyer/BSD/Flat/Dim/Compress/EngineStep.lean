module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Workshop.Merge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Parts

/-!
# Contraction rewrite

Applies the merging lemma after template substitution. A job gives a
sum over bids with correction charges within the budgets, and over
digit choices at all new cells. Terms are a power of two times the
contraction of the new device.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

variable {q : ℕ} {S : Shape q} {m : Motif} {P Z : Type}
variable {f : Frame m S} {a : ISA S.Slot Z} {k : Book m}
namespace Bid
variable (b : Bid f P a k)

/-! ## Column reformatting -/

abbrev SupplyWords :=
  (o : f.Occ) → Words (b.piece o).width

/-- Put cut (incidence and bypass) messages and supply words on
the workshop columns. -/
def fill (x : b.toJob.Cut) (y : b.SupplyWords) : Pack b.shop.width where
  get := Sum.elim x.1.get (Sum.elim x.2.get fun s => ⟨_,y s.2 s.1⟩)
  len := by
    rintro (i|e|s)
    · exact x.1.len i
    · exact x.2.len e
    · rfl

def toCut (u : Pack b.shop.width) : b.toJob.Cut :=
  (⟨fun i => u.get (.inl i), fun _ => u.len _⟩,
   ⟨fun e => u.get (.inr (.inl e)), fun _ => u.len _⟩)

def toWords (u : Pack b.shop.width) : b.SupplyWords :=
  fun o e => bitsAt _ (u.get (.inr (.inr (e,o))))

def assembly : b.toJob.Cut × b.SupplyWords ≃ Pack b.shop.width where
  toFun p := b.fill p.1 p.2
  invFun u := (b.toCut u,b.toWords u)
  left_inv _ := Prod.ext rfl (funext fun _ => funext fun _ => bitsAt_pair _)
  right_inv u := by
    apply Pack.ext
    rintro (i|e|s)
    · rfl
    · rfl
    · exact bitsAt_ok (u.len (.inr (.inr s)))

variable (pins : P × Binary q → Msg)

/-! ## Factor matching -/

theorem load_old (v : S.Cell) :
    b.shop.load b.dock pins (.inl v) = b.n.ports pins v := by
  funext z
  change raster b.dock.map blank pins (b.carry (z,v)) = raster b.n.dock blank pins (z,v)
  by_cases h : ∃ i, b.n.dock i = (z,v)
  · obtain ⟨i,hi⟩ := h
    rw [← hi]
    exact (raster_apply b.dock.inj _ _ i).trans (raster_apply b.n.dock_inj _ _ i).symm
  · have hd : ∀ i, b.dock.map i ≠ b.carry (z,v) :=
      fun i e => h ⟨i,b.carry_inj e⟩
    rw [raster_else hd, raster_else (not_exists.mp h)]

theorem factor_old (x : b.toJob.Cut) (y : b.SupplyWords) (v : S.Cell) :
    b.shop.factor b.dock pins (b.fill x y) (.inl v) = b.n.score pins x.1.get v := by
  rw [Workshop.factor,load_old]
  rfl

theorem factor_role (x : b.toJob.Cut) (y : b.SupplyWords) (p : m.P) (o : f.Occ) :
    b.shop.factor b.dock pins (b.fill x y) (.inr (p,o)) =
      (b.piece o).move.ker p (b.payload x o) (y o).ends := by
  change (b.piece o).roleGate p (b.shop.ports _ _) = _
  apply (b.piece o).move.loc
  · intro d c hd
    unfold Book.Piece.inputsD Workshop.ports
    rw [show b.shop.read = b.l.reads from rfl, Layout.reads, _root_.ite_eq_left hd]
    cases c <;> rfl
  · intro e c he
    unfold Book.Piece.inputsE Workshop.ports
    rw [show b.shop.read = b.l.reads from rfl, Layout.reads, _root_.ite_eq_left he]
    exact bitsAt_pair _

theorem val_columns :
    b.val pins = ∑ u, ∏ x, b.shop.factor b.dock pins u x := by
  rw [← b.assembly.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold Move.eval
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type_right
    (α₁ := m.P) (α₂ := f.Occ)]
  rw [show b.assembly (x,y) = b.fill x y from rfl]
  simp_rw [factor_old, factor_role]
  rfl

def CanMerge (h : ℕ) : Prop := ∀ v, b.shop.volume (.inl v) ≤ h

theorem val_merge (h : ℕ) (hb : b.CanMerge h) :
    b.val pins = ∑ i, 2 ^ (∑ v, (i v).val) * (b.next h i).eval pins := by
  rw [val_columns]
  exact b.shop.merge b.dock pins h hb

/-- Power increment for this choice. -/
def raise {h} (i : f.dst.Cell → Fin (h+1)) : ℤ := b.power + (∑ v, (i v).val : ℕ)

def term (h : ℕ) :=
  ∑ i, 2 ^ b.raise i * (b.next h i).eval pins

theorem term_eq (h : ℕ) (hb : b.CanMerge h) :
    b.term pins h = 2 ^ b.power * b.val pins := by
  rw [val_merge _ _ _ hb, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [raise, zpow_add₀ (by decide), zpow_natCast, mul_assoc]

end Bid

namespace Job
variable (j : Job f P a) (pins : P × Binary q → Msg)

def expansion (k : Book m) (h B X : ℕ) : ℚ :=
  ∑ t, if (j.bid (k:=k) t).Kept B X then (j.bid t).term pins h else 0

/-- One-step rewrite. -/
theorem rewrite (h : ℕ) {B X A r R : ℕ} (rate : Expansion.rate A r B ≤ R)
    (valid : k.Valid R) (hm : j.mass k ≤ A * X)
    (ok : ∀ t, (j.bid (k:=k) t).Kept B X → (j.bid t).CanMerge h) :
    Through ((r:ℤ)*X - (3*j.n.volume : ℕ)) (j.n.eval pins) (j.expansion pins k h B X) := by
  refine (j.batch pins rate valid hm).congr ?_
  unfold expansion
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun t _ => ?_)
  split
  · rename_i ht; exact Bid.term_eq _ _ _ (ok t ht)
  · rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Job
