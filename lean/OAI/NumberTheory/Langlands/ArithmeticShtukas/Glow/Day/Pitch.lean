module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Offer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Compare
import OAI.NumberTheory.Langlands.LatticeModifications.Afterimage

/-!
# Bidding on a spare vessel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

abbrev slides (d : Day S x) (p) : d.Seed p ⥤ (d.C p).Obj :=
  cpx.ι _ ⋙ (d.matrix p).h

@[instance_reducible]
def stock (d : Day S x) (p) : (d.net p).Rep (d.C p).Obj :=
  netting (d.slides p)

namespace Vessel

variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw} (v : d.Vessel p q n w a)

@[instance_reducible]
def move : Move (Vtx n) (d.net p) (d.C q) where
  act s := {
    obj y := (d.stock q).obj (v.ride s y)
    map f := (d.stock q).map (v.across s f) }
  run l y := (d.stock q).map (v.along (Cube.le l) y)

variable {X Y E F : Type} [SmallCategory X] [SmallCategory Y]
  [SmallCategory E] [SmallCategory F]

private theorem change_rep {u : Pan n X Y} {g h : (d.net p).Rep X}
    {f k : (d.net q).Rep Y}
    (b : v.Reads u f g) (i : g ≅ h) (j : k ≅ f) :
    Nonempty (v.Reads u k h) := by
  refine ⟨⟨fun s y => Graph.Rep.isoAt j _ ≪≫ b.i s y ≪≫
      (u.view s).mapIso (Graph.Rep.isoAt i (v.trim y)), ?_, ?_⟩⟩
  · intro y z s l
    change k.map _ ≫ j.hom.app _ ≫ _ ≫ (u.view s).map (i.hom.app _) =
      (j.hom.app _ ≫ _ ≫ (u.view s).map (i.hom.app _)) ≫ _
    rw [j.hom.naturality_assoc, ← Category.assoc (f.map _), b.natural, Category.assoc,
      Category.assoc, Category.assoc, ← (u.view s).map_comp,← (u.view s).map_comp,
      i.hom.naturality]
  · intro s t l y
    change k.map _ ≫ j.hom.app _ ≫ _ ≫ (u.view t).map (i.hom.app _) =
      (j.hom.app _ ≫ _ ≫ (u.view s).map (i.hom.app _)) ≫ _
    rw [j.hom.naturality_assoc, ← Category.assoc (f.map _), b.run, Category.assoc,
      Category.assoc, Category.assoc, (u.run l).naturality]

private theorem relay {u : Pan n X Y} {g : (d.net p).Rep X} {f : (d.net q).Rep Y}
    {u' : Pan n E F} {i : X ⥤ E} {j : Y ⥤ F}
    (b : v.Reads u f g) (k : Relay u u' i j) :
    Nonempty (v.Reads u' (f.post j) (g.post i)) := by
  refine ⟨⟨fun s y => j.mapIso (b.i s y) ≪≫ k.e s _, ?_,?_⟩⟩
  · intro y z s l
    change j.map _ ≫ j.map _ ≫ _ = (j.map _ ≫ _) ≫ _
    rw [← Category.assoc, ← j.map_comp, b.natural,j.map_comp,Category.assoc,k.natural,
      Category.assoc]
  · intro s t l y
    change j.map _ ≫ j.map _ ≫ _ = (j.map _ ≫ _) ≫ _
    rw [← Category.assoc, ← j.map_comp, b.run,j.map_comp,Category.assoc,k.step,
      Category.assoc]

private theorem untrim {u : Pan n X Y} {L : (d.C p).Obj ⥤ X} {R : (d.C q).Obj ⥤ Y}
    (b : v.Reads u ((d.stock q).post R) ((d.stock p).post L)) :
    Nonempty (Offer (d.stock p) v.move u L R) := by
  let e y : L.obj ((d.stock p).obj (v.trim y)) ≅ L.obj ((d.stock p).obj y) :=
    (d.slides p ⋙ L).mapIso (v.cast y).symm
  have ex {y z} (f : d.Air p y z) :
      ((d.stock p).post L).map (v.replace f) ≫ (e z).hom =
        (e y).hom ≫ L.map ((d.stock p).map f) := by
    have h := v.comm f
    have j := congrArg (fun g => (v.cast y).inv ≫ g ≫ (v.cast z).inv) h.symm
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id] at j
    simpa only [CategoryTheory.Functor.map_comp] using!
      congrArg (d.slides p ⋙ L).map j
  refine ⟨⟨fun s y => b.i s y ≪≫ (u.view s).mapIso (e y), ?_,?_⟩⟩
  · intro s y z f
    change ((d.stock q).post R).map _ ≫ _ ≫ (u.view s).map (e z).hom =
      (_ ≫ (u.view s).map (e y).hom) ≫ _
    rw [← Category.assoc,b.natural,Category.assoc,← (u.view s).map_comp,ex,
      (u.view s).map_comp,Category.assoc]
  · intro s t l y
    change ((d.stock q).post R).map _ ≫ _ ≫ (u.view t).map (e y).hom =
      (_ ≫ (u.view s).map (e y).hom) ≫ _
    rw [← Category.assoc,b.run,Category.assoc, ← (u.run l).naturality,
      Category.assoc]

theorem offer {u : Pan n X Y} {g : (d.net p).Rep X} {f : (d.net q).Rep Y}
    {u' : Pan n E F} {i : X ⥤ E} {j : Y ⥤ F}
    {L : (d.C p).Obj ⥤ E} {R : (d.C q).Obj ⥤ F}
    (b : v.Reads u f g) (k : Relay u u' i j)
    (x : (d.stock p).post L ≅ g.post i)
    (y : (d.stock q).post R ≅ f.post j) :
    Nonempty (Offer (d.stock p) v.move u' L R) := by
  obtain ⟨r⟩ := v.relay b k
  obtain ⟨z⟩ := v.change_rep r x.symm y
  exact v.untrim z

end Vessel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Annotated receipt
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

variable {b : Bourse (d.active p) d.y d.heart K} {c j : ℚ}
    {a : d.feasible p} {L : d.C p ⟶ (d.face p a).C} {u : d.arrow p K}

structure Invoice (b : Bourse (d.active p) d.y d.heart K)
    (c j : ℚ) (u : d.arrow p K) (L : d.C p ⟶ (d.face p a).C) where
  ticket : d.Ticket p a L
  t : d.role p K
  bill : Cleaver.Bill b c j d.static t
  receipt : (u.pre (d.matrix p)).post L.rep ≅ t.post (d.showRep p a).rep

theorem Paid.invoice (h : d.Paid p b c j u) :
    ∃ (a : d.feasible p) (L : d.C p ⟶ (d.face p a).C), Nonempty (Invoice b c j u L) := by
  obtain ⟨a,L,t,w,⟨i⟩,⟨e⟩⟩ := h
  exact ⟨a,L,⟨⟨w,t,i,e⟩⟩⟩

theorem Ready.gift [Shuttle.TicketLaw] (h : d.Ready p) :
    ∃ s, p.years.Gift d.U d.F d.m s := by
  obtain ⟨-,_,_,g⟩ := h
  exact ⟨_,g.age.choose_spec.gift⟩

set_option backward.isDefEq.lazyProjDelta false

private theorem caught_row {Z : Type} [SmallCategory Z] {u : d.Seed p ⥤ Z}
    {x : (d.scene p).seed.Rep Z}
    (h : Nonempty ((Shuttle.caught (d.hedge p) (d.kiosk p).viewer).post u ≅
      x.row (0 : Idle))) :
    Nonempty (netting u ≅ x.pre (d.front p)) := by
  let k : (d.net p).Map (d.hedge p).grove.graph := ⟨Shuttle.index, fun f => f⟩
  exact ⟨Graph.Rep.isoPre h.some k⟩

theorem Ready.front [Shuttle.TicketLaw] (h : d.Ready p) :
    Nonempty (d.stock p ≅ ((d.scene p).gen .direct).pre (d.front p)) := by
  obtain ⟨_,g⟩ := h.gift
  exact caught_row (u := d.slides p) g.read

theorem ticket_stock [Shuttle.TicketLaw] (h : d.Ready p) (w : d.Ticket p a L) :
    Nonempty ((d.stock p).post L.h ≅ (d.unary p).post (d.showRep p a).h) :=
  ⟨Graph.Rep.isoPost h.front.some _ ≪≫ Graph.Rep.isoPre w.gen.some (d.front p)⟩

namespace Invoice

variable (z : Invoice b c j u L)

private def clips (d : Day S x) (p) := netting (d := d) (p := p) (cpx.ι (d.Seed p))

private lemma plays (t : d.role p K) :
    (clips d p).post t.plays = actor t := rfl

theorem flashes :
    Nonempty ((d.stock p).post (u.post L.rep).plays ≅
      (actor z.t).post (Row.mapF (d.showRep p a).h)) := by
  obtain ⟨i⟩ := Letter.read z.receipt
  rw [← plays]
  exact ⟨(clips d p).postIso i⟩

theorem passage [RoofLaw] [CoinLaw] [MintLaw] : Nonempty (PassageBill d.mint b j c (tell z.t)) := by
  rw [← tells]
  have : d.mint.up.Faithful := d.heart.master.toGood.escrows_up
  exact receipts z.bill

end Invoice
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# A solid bid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

abbrev viewPan (d : Day S x) (p q) (n : ℕ) :=
  Pan n (d.paid p).Obj (d.paid q).Obj

abbrev span {n : ℕ} {a : d.feasible p} {b : d.feasible q}
    (u : d.viewPan p q n)
    (h : Vtx n ⥤ Enh (d.face p a).C (d.face q b).C) :=
  Relay u (stills h) (d.showRep p a).h (d.showRep q b).h

namespace Vessel

variable [Shuttle.TicketLaw] [CastLaw] [RoofLaw] [CoinLaw] [MintLaw] [Teller.DepositLaw]
    {n : ℕ} {a : d.feasible p} {b : d.feasible q}
    {L : d.C p ⟶ (d.face p a).C} {R : d.C q ⟶ (d.face q b).C}
    {α : d.arrow p K} {β : d.arrow q K}
    {B : Bourse (d.active q) d.y d.heart K} {c j : ℚ}
    {w : Col → ℚ} {m : d.Q.Yaw} (v : d.Vessel p q n w m)
    {k : Spar (d.ed q)} {e : ℚ} {p₀ : 0 ≤ e}
    {u : d.viewPan p q n}
    {h : Vtx n ⥤ Enh (d.face p a).C (d.face q b).C}

set_option backward.isDefEq.lazyProjDelta false

theorem bid
    (pmt : Invoice (rebase p B) c j α L)
    (qmt : Invoice B c j β R)
    {ok} (s : Account B j ok)
    (full : ∀ y X, d.positive q c y X → ok (d.lot q y X))
    (pr : v.Screen k u p₀)
    (r : span u h)
    (l : k.fee e = m) :
    Nonempty (Bid (d.stock p) v.move h L.rep R.rep α β) := by
  obtain ⟨b⟩ := v.compare k pr l
  obtain ⟨x⟩ := v.offer b r (ticket_stock v.twin.lhs pmt.ticket).some
    (ticket_stock v.twin.rhs qmt.ticket).some
  obtain ⟨z⟩ := v.plays k pr l qmt.passage.some pmt.passage.some s full
  obtain ⟨y⟩ := v.offer z (r.row K).some pmt.flashes.some qmt.flashes.some
  exact ⟨⟨x,y⟩⟩

end Vessel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
