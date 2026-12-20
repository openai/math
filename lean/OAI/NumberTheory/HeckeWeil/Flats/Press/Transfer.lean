module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Routes

/-! Contract transaction as next raw row. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

/-- Transport exterior coordinates to their new padded slots. -/
def Pattern.advance [AddCommGroup Y] (p : Pattern g k D D' B Y) (m : Bool)
    (e : B × Y × Vec k → J → ℕ) (z : Cell g B Y) (a : More g k J) : ℕ :=
  let t := (p.plan m).pullNode (z, a.1)
  let l := p.layout t.1.1
  if l.active a.2.1 ∧ l.body a.2.1 = t.2 then e (coord t.1 a.2.1) a.2.2 else 0

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

namespace Exchange

variable (x : Exchange g k D D' B Y J)

/-- Node bounds and locality in every box. -/
def OK : Prop := ∀ b, Sheet.OK (x.net.tile x.row b) (x.sheet b)

variable (e : B × Y × Vec k → J → ℕ)

/-- Socket data after assembly. -/
def nextExt := x.net.advance x.mode e

/-- Cell value with bundle assignments. -/
def onCell (r : Ride g D' B Y) (z : Cell g B Y) :=
  (x.batch z).product (x.nextExt e z) (x.raw.graph.feed r.1 z) (r.2 z)

lemma eval_rides : x.raw.eval (x.nextExt e) = ∑ r ∈ x.rides, ∏ z, x.onCell e r z := by
  rw [rides, sum_product]
  refine sum_congr rfl fun w _ => ?_
  have hs := prod_sum_grid (fun z => range (2 ^ (x.batch z).width false none))
    (fun z => (x.batch z).product (x.nextExt e z) (x.raw.graph.feed w z))
  exact hs

/-- Node value with old cable and supply assignments. -/
def onSite (w) (y : Box g B Y → g.A → ℕ) (b) (a) :=
  (x.sheet b).node a (exts e b) (x.row.cables w b) (fun d => y b d.1)

/-- Assembly identity: raw new row evaluates to contraction with sheets. Expand both sides
(over rides, resp. pairs, see `Routes`), reindex and invoke node locality. -/
lemma exchange (ok : x.OK) : x.raw.eval (x.nextExt e) = x.row.contract x.sheet e := by
  rw [eval_rides]
  have he : x.row.contract x.sheet e =
      ∑ p ∈ x.pairs, ∏ b, ∏ a, x.onSite e p.1 p.2 b a := by
    rw [pairs, sum_product]
    refine sum_congr rfl fun w _ => ?_
    have hs := prod_sum_grid (fun b => page (x.fee b).width) (fun b v => ∏ a,
      (x.sheet b).node a (exts e b) (x.row.cables w b) (fun d => v d.1))
    exact hs
  rw [he]
  refine x.reRide.sum (fun r _ => ?_)
  let left (z : Cell g B Y) (c) := ((x.batch z).node c).sign
    (fun i j => x.nextExt e z (c, i, j)) (fun t v => x.sock r t (z, v))
  let right := x.onSite e (x.rideOld r) (x.rideSale r)
  change (∏ z, ∏ c, left z c) = ∏ b, ∏ a, right b a
  have key : (∏ u : Cell g B Y × g.C, left u.1 u.2)
      = ∏ v : Box g B Y × g.S, right v.1 v.2 := by
    refine Fintype.prod_equiv (Equiv.ofBijective x.plan.pullNode (x.valid.bij x.mode)) _ _ ?_
    rintro ⟨z, c⟩
    let b := (x.plan.pullNode (z, c)).1
    let a := (x.plan.pullNode (z, c)).2
    have home : x.host b a = z := x.hosted.place (z, c)
    change left z c = right b a
    change (x.sheet b).node a (fun i j => x.nextExt e z (c, i, j))
      (fun i d => x.sock r d.2 (z, (x.plan.routes b.1).old i d))
      (fun p => x.sock r p.2 (z, (x.plan.routes b.1).supply p.1))
      = (x.sheet b).node a (exts e b) (x.row.cables (x.rideOld r) b)
        (fun p => x.rideSale r b p.1)
    apply (ok b).loc
    · intro i hi hl
      funext j
      change (if (x.net.tile x.row b).layout.active i ∧
        (x.net.tile x.row b).layout.body i = a then e (coord b i) j else 0) = _
      exact ite_eq_left (And.intro hi hl)
    · intro i d hi hl
      have loc : x.oldAt (coord b i) d = (z, (x.plan.routes b.1).old i d) := by
        rw [oldAt, Pattern.oldAt, x.net.box_coord x.valid b i hi]
        change (x.host b ((x.net.tile x.row b).layout.exit i d), _) = _
        rw [hl, home]; rfl
      exact (congrArg (x.sock r d.2) loc.symm).trans (x.rideOld_feed ..).symm
    · intro i t hl
      have loc : x.saleAt b i t = (z, (x.plan.routes b.1).supply i) := by
        rw [saleAt, Pattern.supplyAt, hl, home]; rfl
      exact (congrArg (x.sock r t) loc.symm).trans (x.rideSale_feed ..).symm
  conv at key => rhs; rw [Fintype.prod_prod_type]
  rw [Fintype.prod_prod_type] at key; exact key

end OAI.NumberTheory.HeckeWeil.Flats.Press.Exchange
