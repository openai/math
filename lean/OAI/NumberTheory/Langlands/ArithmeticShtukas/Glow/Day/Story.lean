module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Portrait

/-!
# Packet reading from the Rees bill
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open LatticeModifications Wall Peak PIT Emission Cache Cleaver Rees Shuttle Supply _root_.CategoryTheory

variable {K : Type}

section
variable {C D : Type} [Category.{0} C] [Category.{0} D]

/-- Observe a diagram of rows pointwise. -/
@[instance_reducible]
def pinwheel : Row K (C ⥤ D) ⥤ (C ⥤ Row K D) where
  obj := Row.play
  map f := { app := f.app, naturality := fun _ _ g => f.naturality g }

@[instance_reducible] def stage {S : Type} [Category.{0} S] (V : C ⥤ S ⥤ D) (t : Row K C) :=
  (t.map V).play

private def watch (x : Row K (C ⥤ D)) := x.play

@[instance_reducible] def panels {S : Type} [Category.{0} S] (K : Type) (V : C ⥤ S ⥤ D) :=
  (Row.mapF (M := K) V ⋙ pinwheel)

private def across (t : Row K C) (V : C ⥤ D) := t.map V

private theorem across_eq (t : Row K C) (V : C ⥤ D) : t.map V = across t V := rfl

end

variable {H : Heart} {B : Mint H}
  {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p : Pass x}

abbrev Rep (d : Day S x) (p : Pass x) (B : Mint H) := (d.tester p).Rep B.metal.C

abbrev view (d : Day S x) (p : Pass x) (B : Mint H) :=
  (d.tester p).curtain.view B.metal.C

abbrev showRow (d : Day S x) (p : Pass x) (K : Type) (B : Mint H) :
    Row K (d.Rep p B).Obj ⥤ d.Pack p ⥤ Fare K B :=
  panels K (d.view p B)

variable {b : Bourse (d.active p) d.y H K} {c j : ℚ}

abbrev bet (d : Day S x) (p : Pass x) (K : Type) (B : Mint H) :=
  Bets (d.kiosk p) (d.active p) K B

abbrev ask (t : d.bet p K B) : d.Seed p ⥤ Row K (d.Rep p B).Obj :=
  stage (atGens _) t

abbrev reading (t : d.bet p K B) : d.Reading p (Fare K B) :=
  ask t ⋙ d.showRow p K B

private lemma tape {a z : Gate (d.kiosk p) (d.active p) c} {u : a ⟶ z} {g}
    (h : Turn u.s u.x g) : TapeFor d.static u (g.wr d.freight) := by
  obtain ⟨k,l,e,v,rfl⟩ := h
  refine ⟨k,l,?_,v.go,v.arrow.symm,product_id ..⟩
  rw [← e]
  exact (yearCatch (a := a.s) (b := z.s) k).mono fun _ h => congrArg Car.arr h

omit [Serre.Available] in
private theorem rendered {S X C D E : Type} [SmallCategory S] [SmallCategory X]
    [SmallCategory C] [SmallCategory D] [SmallCategory E] (d : S → X → Prop)
    (T : E ⥤ S ⥤ D) (V : D ⥤ X ⥤ C) (t : Row K E) :
    Pad.asPad d (𝟭 _) (stage T t ⋙ panels K V) =
      watch (across t (T ⋙ Pad.render d V)) := rfl

private structure AtGate (b : Bourse (d.active p) d.y H K) (j : ℚ)
    (F : Gate (d.kiosk p) (d.active p) c ⥤ Fare K B) where
  i a : Readout b j (tag d.static a) (F.obj a)
  pays {a z} {u : a ⟶ z} {m} : TapeFor d.static u m →
    Recorded (i a) (i z) (F.map u) m

private lemma gate_receipt [B.up.Faithful] {t : d.bet p K B} (w : Bill b c j d.static t) :
    Nonempty (AtGate b j (watch (gate c t))) := by
  refine ⟨⟨fun a => Row.isoMk (w.src.iso a) (w.tgt.iso a) (fun k => w.match_beta k a), ?_⟩⟩
  intro a z u m l
  exact Recorded.of _ _ (w.pays _ _ l) (w.src.square _ _ l) (w.tgt.square _ _ l)

private lemma of_gate {F : d.Reading p (Fare K B)}
    (g : AtGate b j (c := c) (Pad.asPad _ (𝟭 _) F)) :
    Nonempty (PassageBill B b j c F) := by
  refine ⟨⟨fun y X hx => g.i ⟨y,X,hx⟩, ?_⟩⟩
  intro y z X Y u f r h hx hy
  exact g.pays (a := ⟨_,_,hx⟩) (z := ⟨_,_,hy⟩) (u := ⟨u,f⟩) (tape h)

omit [Serre.Available] in
private lemma right_stage {M : Machine I} {w : Kiosk M} {x : Pod S M}
    (t : Bets w x K B) :
    gate c t = across t (atGens _ ⋙ Pad.render _ (x.test.curtain.view _)) := by
  unfold gate
  rw [across_eq]

lemma receipts [B.up.Faithful] {t : d.bet p K B} (w : Bill b c j d.static t) :
    Nonempty (PassageBill B b j c (reading t)) := by
  -- `stage`, `panels`, `watch` and `across` for definally-comparing speed:
  -- wrappers around row play/map (which are abbreviations).
  have e : Pad.asPad _ (𝟭 _) (reading t) = (watch (gate c t)) := by
    refine Eq.trans ?_ (congrArg watch (right_stage t).symm)
    exact rendered ((d.kiosk p).cx (d.active p) c) (atGens (d.Rep p B)) (d.view p B) t
  exact of_gate <| Eq.mp (congrArg (AtGate b j) e.symm) (gate_receipt w).some

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Storyboard
Extension from a positive portrait. Simultaneous for rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Cache

variable {T C A : Type} [Category.{0} T] [Category.{0} C] [Category.{0} A]
    {P : Portrait T C A} {K : Type}

lemma restore (c : P.Clean)
    {p : T → Prop} (hp : ∀ᶠ t in P.high, p t) {X Y}
    (x : ∀ t, p t → P.ok ((P.view.obj X).obj t))
    (f : ∀ t, p t → ((P.view.obj X).obj t ≅ (P.view.obj Y).obj t))
    (nat : ∀ {t u} (k : t ⟶ u) (ht : p t) (hu : p u),
      (P.view.obj X).map k ≫ (f u hu).hom = (f t ht).hom ≫ (P.view.obj Y).map k) :
    ∃ g : X ≅ Y, P.Lit Y ∧ ∀ t (ht : p t), (P.view.map g.hom).app t = (f t ht).hom := by
  have y t (h : p t) := c.ok (f t h).symm (x t h)
  obtain ⟨g,r⟩ := c.full p hp x y _ nat
  obtain ⟨h,s⟩ := c.full p hp y x (fun t ht => (f t ht).inv) (by
    intro t u k ht hu
    rw [← cancel_epi (f t ht).hom, Iso.hom_inv_id_assoc, ← Category.assoc,← nat k ht hu,
      Category.assoc,Iso.hom_inv_id,Category.comp_id])
  have u : P.Lit X := hp.mono x
  have v : P.Lit Y := hp.mono y
  refine ⟨⟨g,h,c.faithful u u _ _ (hp.mono ?_),c.faithful v v _ _ (hp.mono ?_)⟩,v,r⟩
  · exact fun t ht => by rw [P.view.map_comp,NatTrans.comp_app,r t ht,s t ht]; simp
  · exact fun t ht => by rw [P.view.map_comp,NatTrans.comp_app,r t ht,s t ht]; simp

@[instance_reducible]
def series (K : Type) (P : Portrait T C A) :
    Portrait T (Row K C) (Row K A) where
  high := P.high
  view := panels K P.view
  ok := Row.Both P.ok

theorem serial (K : Type) (c : P.Clean) : (series K P).Clean where
  ok e h := ⟨c.ok (Row.srcIso e) h.1, c.ok (Row.tgtIso e) h.2⟩
  faithful x y f g h := Row.hom_ext _ _
    (c.faithful (x.mono fun _ => And.left) (y.mono fun _ => And.left) _ _
      (h.mono fun _ e => congrArg (·.src) e))
    (c.faithful (x.mono fun _ => And.right) (y.mono fun _ => And.right) _ _
      (h.mono fun _ e => congrArg (·.tgt) e))
  full p hp X Y x y f nat := by
    have xs t ht : P.ok ((P.view.obj X.src).obj t) := (x t ht).1
    have yt t ht : P.ok ((P.view.obj Y.tgt).obj t) := (y t ht).2
    obtain ⟨g,r⟩ := c.full p hp xs (Y := Y.src) (fun t h => (y t h).1) (fun t h => (f t h).src)
      (fun k ht hu => congrArg (·.src) (nat k ht hu))
    obtain ⟨h,s⟩ := c.full p hp (X := X.tgt) (fun t h => (x t h).2) yt (fun t h => (f t h).tgt)
      (fun k ht hu => congrArg (·.tgt) (nat k ht hu))
    refine ⟨⟨g,h,fun a => ?_⟩,fun t ht => Row.hom_ext _ _ (r t ht) (s t ht)⟩
    apply c.faithful (hp.mono xs) (hp.mono yt)
    refine hp.mono fun t ht => ?_
    rw [P.view.map_comp,P.view.map_comp,NatTrans.comp_app,NatTrans.comp_app,r t ht,s t ht]
    exact (f t ht).comm a

open Cube

/-- Motion between categories, with cubical transitions.
Do not require the transition identities here. -/
structure Pan (n : ℕ) (C D : Type) [Category.{0} C] [Category.{0} D] where
  view : Vtx n → C ⥤ D
  run {s t} : (s ⟶ t) → (view s ⟶ view t)

variable {n : ℕ} {D S : Type} [Category.{0} D] [Category.{0} S]

@[instance_reducible]
def Pan.row (u : Pan n C D) (K : Type) : Pan n (Row K C) (Row K D) where
  view s := Row.mapF (u.view s)
  run f := {
    app r := r.move (u.run f)
    naturality _ _ g := Row.hom_ext _ _ ((u.run f).naturality g.src) ((u.run f).naturality g.tgt)
  }

/-- Evaluation of a pan, via precomposition by a pan. -/
structure Project (u : Pan n D C) (v : Pan n T S)
    (b : D ⥤ S ⥤ A) (a : C ⥤ T ⥤ A) where
  i s X : v.view s ⋙ b.obj X ≅ a.obj ((u.view s).obj X)
  natural s {X Y} (f : X ⟶ Y) t :
    (b.map f).app ((v.view s).obj t) ≫ (i s Y).hom.app t =
    (i s X).hom.app t ≫ (a.map ((u.view s).map f)).app t
  run {s z} (l : s ⟶ z) X t :
    (b.obj X).map ((v.run l).app t) ≫ (i z X).hom.app t =
    (i s X).hom.app t ≫ (a.map ((u.run l).app X)).app t

theorem Project.row {u : Pan n D C} {v : Pan n T S}
    {b : D ⥤ S ⥤ A} {a : C ⥤ T ⥤ A} (p : Project u v b a) (K : Type) :
    Nonempty (Project (u.row K) v (panels K b) (panels K a)) := by
  let i s X :
      v.view s ⋙ (panels K b).obj X ≅ (panels K a).obj (((u.row K).view s).obj X) :=
    NatIso.ofComponents (fun t => Row.isoMk ((p.i s X.src).app t) ((p.i s X.tgt).app t)
      (fun k => p.natural s (X.cash k) t))
      (fun f => Row.hom_ext _ _ ((p.i _ _).hom.naturality f) ((p.i _ _).hom.naturality f))
  exact ⟨⟨i,
    fun s _ _ f t => Row.hom_ext _ _ (p.natural s f.src t) (p.natural s f.tgt t),
    fun l X t => Row.hom_ext _ _ (p.run l X.src t) (p.run l X.tgt t)⟩⟩

namespace Project

variable {u : Pan n D C} {v : Pan n T S}
    {b : D ⥤ S ⥤ A} (p : Project u v b P.view)

/-- Partial positive display of movement at a single vertex. -/
structure Cell (p : Project u v b P.view) (s : Vtx n) (X : C) (Y : D) where
  high : T → Prop
  tail : ∀ᶠ t in P.high, high t
  ok t : high t → P.ok ((P.view.obj X).obj t)
  i t : high t → ((P.view.obj X).obj t ≅ (b.obj Y).obj ((v.view s).obj t))
  nat {t z} (f : t ⟶ z) (ht : high t) (hz : high z) :
    (P.view.obj X).map f ≫ (i z hz).hom =
      (i t ht).hom ≫ (b.obj Y).map ((v.view s).map f)

namespace Cell
variable {p} {s z : Vtx n} {X X' : C} {Y Y' : D}

def Completes (c : p.Cell s X Y) (e : X ≅ (u.view s).obj Y) :=
  P.Lit ((u.view s).obj Y) ∧
    ∀ t (h : c.high t), (P.view.map e.hom).app t = (c.i t h).hom ≫ (p.i s Y).hom.app t

theorem restore (k : P.Clean) (c : p.Cell s X Y) :
    ∃ e, c.Completes e := by
  exact Day.restore k c.tail c.ok (fun t h => c.i t h ≪≫ (p.i s Y).app t)
    (fun f h g => by
      rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,c.nat f h g,
        Category.assoc]
      erw [(p.i s Y).hom.naturality f,Category.assoc]
      rfl)

variable {c : p.Cell s X Y} {e : X ≅ (u.view s).obj Y}

theorem Completes.natural (k : P.Clean)
    {c' : p.Cell s X' Y'} {e'} (a : c.Completes e) (d : c'.Completes e')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ t (ht : c.high t) (ht' : c'.high t),
      (P.view.map f).app t ≫ (c'.i t ht').hom =
        (c.i t ht).hom ≫ (b.map g).app ((v.view s).obj t)) :
    f ≫ e'.hom = e.hom ≫ (u.view s).map g := by
  apply k.faithful (c.tail.mono c.ok) d.1
  filter_upwards [c.tail,c'.tail] with t ht ht'
  rw [P.view.map_comp,P.view.map_comp,NatTrans.comp_app,NatTrans.comp_app,
    a.2 t ht,d.2 t ht',← Category.assoc,h t ht ht',Category.assoc,p.natural,Category.assoc]

theorem Completes.run (k : P.Clean)
    {c' : p.Cell z X' Y} {e'} (a : c.Completes e) (d : c'.Completes e')
    (f : X ⟶ X') (l : s ⟶ z)
    (h : ∀ t (ht : c.high t) (ht' : c'.high t),
      (P.view.map f).app t ≫ (c'.i t ht').hom =
        (c.i t ht).hom ≫ (b.obj Y).map ((v.run l).app t)) :
    f ≫ e'.hom = e.hom ≫ (u.run l).app Y := by
  apply k.faithful (c.tail.mono c.ok) d.1
  filter_upwards [c.tail,c'.tail] with t ht ht'
  rw [P.view.map_comp,P.view.map_comp,NatTrans.comp_app,NatTrans.comp_app,
    a.2 t ht,d.2 t ht',← Category.assoc,h t ht ht',Category.assoc,p.run,Category.assoc]

end Cell
end Project
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
