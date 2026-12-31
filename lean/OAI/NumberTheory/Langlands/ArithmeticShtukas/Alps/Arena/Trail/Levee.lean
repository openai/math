module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Mall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Voucher

/-!
# The levee

Epic receipts interpreted on cash rows. A row is good if it bears
both clearance squares and the coins are held in seed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail
open Filter LatticeModifications Place Supply PIT Cart Emporium
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}
variable (k : a.Trail)

abbrev buoy (i : I) : (k.foam i).Buoy (a.j.level i) :=
  ⟨a.j.τ m.toPodium i,a.j.factor i,a.j.pos i⟩

variable (r : Request a.hedge)

abbrev bankFee (i : I) : (k.foam i).DFee (deg (r.y.w i) - deg (r.x.w i)) :=
  r.f.shoot.val i

abbrev quay (i : I) : (k.foam i).I → (k.foam i).a.S.Region :=
  fun _ => m.seed

private lemma ink [VelocityKit.{0}] (h : a.Ground) :
    ∀ᶠ i in U.f, ((k.foam i).ink (a.j.level i)).Legal (k.bankFee r i) :=
  r.f.legal.accepts.mono fun i ok => t.ink_res _ _ _ (h.paper i) _ ok

private lemma funds :
    ∀ᶠ i in U.f,
      (k.foam i).D.B.s.Supports ((k.foam i).U.cls (k.quay i)) (k.bankFee r i).arr :=
  r.f.legal.supports

private lemma bank (rent : m.toPodium.Rent) (i : I) :
    (k.foam i).d.S.Bank ((k.foam i).U.cls (k.quay i)) :=
  (t.root_rent (x.dBand i) x.cabin rent).seeds

def RowGood (i : I) (l : Lot) (c : r.Row k.engine l i) :=
  let q := k.foam i
  let x := r.x.w i
  let y := r.y.w i
  let x' := deg (l.lift x)
  let y' := deg (l.lift y)
  let z := deg l.Z
  let f := k.bankFee r i
  let w := a.j.level i
  (∀ᶠ j in q.U.f, (c j).Held (k.saleHedge.region ⟨i,j⟩)) ∧
    ∃ (a : l.Ready x) (b : l.Ready y),
      let g := f.regrade (degree_same a b)
      q.Post w (deg x) (deg y) x' y' f (fun j => (c j).right) (fun j => (c j).left) g ∧
      q.Post w z z x' y' (q.dot z) (fun j => (c j).top) (fun j => (c j).via) g

lemma rows_paid {l} (c : r.Rows k.engine l)
    (h : ∀ᶠ i in U.f, k.RowGood r i (l i) (c i)) :
    c.contract.Paid k.saleHedge k.passer := by
  refine ⟨?_, (k.crossing_cleared _).mpr ?_, (k.crossing_cleared _).mpr ?_⟩
  · exact h.mono fun _ e => e.1
  · filter_upwards [h] with i e
    obtain ⟨a,b,p,-⟩ := e.2
    rw [show (r.shot l).mx.val i () = (fun _ _ => (r.shot l).val i) from rfl, r.shot_val _ _ a b]
    exact p
  · filter_upwards [h] with i e
    obtain ⟨a,b,-,p⟩ := e.2
    rw [show (r.shot l).mx.val i () = (fun _ _ => (r.shot l).val i) from rfl, r.shot_val _ _ a b]
    exact p

abbrev Exchange := ∀ i, (k.foam i).Trades (a.j.level i)

abbrev asks (X Y : I → Tokens) (i : I) :=
  (k.buoy i).ask (deg (X i)) (deg (Y i))

def Cheap {X : I → Tokens} (u : Coins k.engine (X ∘ Sigma.fst)) (d : I → ℝ) :=
  ∀ᶠ i in U.f,
    (k.buoy i).affords (g := deg (X i)) (fun j => u ⟨i,j⟩) (d i)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma step {v : Lot} {X} (h : v.Ready X) :
    deg v.T = deg (v.lift X) - deg X ∧
    deg (v.W X) = deg (v.lift X) - deg v.Z :=
  ⟨by rw [Lot.lift, deg_union h.disjT, add_sub_cancel_left],
   by rw [v.lift_eq, deg_union h.disjW, add_sub_cancel_left]⟩

lemma cheap [VelocityKit.{0}]
    (g : a.Ground) (rent : m.toPodium.Rent) (trade : k.Exchange)
    (lamp : ∀ j, Furnished (k.office.lamp j))
    {p l} (h : r.Trial p l) :
    ∃ c : r.Rows k.engine l,
      (∀ᶠ i in U.f, k.RowGood r i (l i) (c i)) ∧
      k.Cheap (X := Emporium.Request.stub l) c.contract.ticket 0 ∧
      k.Cheap (X := r.buy l) c.contract.buyer (k.asks (r.buy l) (r.sell l)) := by
  let Good := fun i (c : r.Row k.engine (l i) i) =>
    k.RowGood r i (l i) c ∧
      (k.buoy i).affords (g := deg (l i).T) (fun j => (c j).ticket) 0 ∧
      (k.buoy i).affords (g := deg (r.buy l i)) (fun j => (c j).buyer)
        (k.asks (r.buy l) (r.sell l) i)
  have choose : ∀ᶠ i in U.f, ∃ c, Good i c := by
    filter_upwards [h.sized.x.ready, h.sized.y.ready, k.ink r g, k.funds r]
      with i a b ink funds
    obtain ⟨j⟩ := (k.foam i).U.nonempty
    obtain ⟨e,u,v,low,tiny,held,dir,via⟩ := Yard.Fleet.receipt
      (degree_same a b) (step a).1 (step b).1 (step a).2 (step b).2
      (trade i) (k.buoy i) (lamp ⟨i,j⟩) (k.bank rent i) ink funds
    exact ⟨fun j => ⟨e j,u j,v j⟩,
      ⟨held.mono (fun _ s => ⟨s.1,s.2.1,s.2.2⟩), a,b,dir,via⟩, low,tiny⟩
  let c := fun i => @Classical.epsilon _ ⟨fun _ => 0⟩ (Good i)
  have ok : ∀ᶠ i in U.f, Good i (c i) := choose.mono fun _ => Classical.epsilon_spec
  exact ⟨c, ok.mono fun _ b => b.1, ok.mono fun _ b => b.2.1, ok.mono fun _ b => b.2.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail
