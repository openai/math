module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Exchange

/-! Path reindexing by outgoing pin labels. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

namespace Exchange

variable (x : Exchange g k D D' B Y J)

/-- All assignments to internal bundles. -/
def loops := page fun z => (x.batch z).width false none

/-- Bundle data (emitted × internal). -/
abbrev Ride (g : Shape) (D' B Y : Type) :=
  (Cable D' (CellBase g B) Y → ℕ) × (Cell g B Y → ℕ)

/-- New cable assignments plus internal bundle assignments. -/
def rides : Finset (Ride g D' B Y) := x.raw.input ×ˢ x.loops

/-- Unpacked value at an address; consistent along shift by `table_move`. -/
def sock (r : Ride g D' B Y) (t : Bool) (v : At g D' B Y) : ℕ :=
  (x.batch v.1).unpack (x.raw.graph.feed r.1 v.1) (r.2 v.1) t v.2

lemma sock_move (r : Ride g D' B Y) (v) :
    x.sock r true (shift x.raw.graph false v) = x.sock r false v := by
  rcases v with ⟨z, _ | d, tag⟩ <;> dsimp [shift, sock, Batch.unpack, Frame.feed]
  · exact congrArg (fun w => read w (r.2 z) tag)
      (funext fun i => (x.table_move false (z, none, i)).symm)
  · have h : x.raw.graph.send (d, true) (x.raw.graph.send (d, false) z) = z :=
      x.raw_good.1 (d, false) z
    rw [h]
    exact congrArg (fun w => read w (r.1 (z, d)) tag)
      (funext fun i => (x.table_move false (z, some d, i)).symm)

/-- Rides in bijection with assignments at outgoing addresses. -/
lemma reAt : Reindex x.rides (page (x.table false)) (fun r => x.sock r false) where
  maps r _ := by
    refine mem_page.mpr ?_
    rintro ⟨z, d, t⟩
    exact mem_page.mp (read_ok (fun i => (x.batch z).table false (d, i)) _) t
  inj r hr s hs e := by
    apply Prod.ext
    · ext ⟨z, d⟩
      exact read_inj (w := fun i => (x.batch z).table false (some d, i))
        (mem_page.mp (mem_product.mp hr).1 (z, d))
        (mem_page.mp (mem_product.mp hs).1 (z, d))
        (funext fun t => congrFun e (z, some d, t))
    · exact funext fun z => read_inj (w := fun i => (x.batch z).table false (none, i))
        (mem_page.mp (mem_product.mp hr).2 z)
        (mem_page.mp (mem_product.mp hs).2 z)
        (funext fun t => congrFun e (z, none, t))
  card := by
    rw [rides, card_product, Row.card_input, loops, card_page, ← pow_add, card_page]
    congr 1
    unfold Fabric.W
    conv => rhs; rw [Fintype.sum_prod_type]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_option, add_comm]
    rfl

/-- Decode old cables. -/
def rideOld (r : Ride g D' B Y) (i : Cable D B (Y × Vec k)) :=
  x.sock r false (x.oldAt i.1 (i.2, false))

/-- Decode supplies. -/
def rideSale (r : Ride g D' B Y) (b : Box g B Y) (a) :=
  x.sock r false (x.saleAt b a false)

/-- Old cable assignments plus supply assignments. -/
def pairs := x.row.input ×ˢ (grid fun b => page (x.fee b).width)

/-- Rides in bijection with pairs: unpack and read values at actual sources (addresses not
such sources have width zero). -/
lemma reRide : Reindex x.rides x.pairs (fun r => (x.rideOld r, x.rideSale r)) := by
  let w := Sum.elim x.row.width (fun v : Box g B Y × g.A => (x.fee v.1).width v.2)
  have h₁ := x.reAt.trans (restrict_reindex (x.table false) w x.hosted.inject (by
    intro f
    rw [bill, Fintype.sum_sum_type]
    congr 1 <;> symm <;> rw [Fintype.sum_prod_type] <;> rfl))
  have h₂ : Reindex (page w) x.pairs
      (fun u => (fun i => u (.inl i), fun b a => u (.inr (b, a)))) := by
    constructor
    · exact fun u hu => mem_product.mpr
        ⟨mem_page.mpr fun i => mem_page.mp hu (.inl i),
         mem_grid.mpr fun b => mem_page.mpr fun a => mem_page.mp hu (.inr (b, a))⟩
    · intro u _ v _ e
      funext i; cases i with
      | inl i => exact congrFun (congrArg Prod.fst e) i
      | inr i => exact congrFun (congrFun (congrArg Prod.snd e) i.1) i.2
    · rw [card_page, Fintype.sum_sum_type, pairs, card_product, card_grid]
      simp_rw [Row.input, card_page]
      rw [prod_pow_eq_pow_sum, ← pow_add]
      congr 2
      rw [Fintype.sum_prod_type]; rfl
  exact h₁.trans h₂

lemma rideOld_feed (r) (z d) :
    x.row.graph.feed (x.rideOld r) z d = x.sock r d.2 (x.oldAt z d) := by
  rcases d with ⟨d, _ | _⟩
  · rfl
  · rw [x.incoming_old]
    exact (x.sock_move r _).symm

lemma rideSale_feed (r) (b a t) : x.rideSale r b a = x.sock r t (x.saleAt b a t) := by
  cases t
  · rfl
  · have h : x.saleAt b a true = shift x.raw.graph false (x.saleAt b a false) :=
      x.hosted.supply b a
    rw [h, x.sock_move]; rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Exchange
