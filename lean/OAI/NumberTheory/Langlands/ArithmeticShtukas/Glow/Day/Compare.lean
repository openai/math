module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Negative
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Story

/-!
# Paying unary bills
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Cube PIT Wall Emission Supply DG

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

def front (d : Day S x) (p) : (d.net p).Map (d.scene p).seed where
  obj y := (⟨y.grain,y.grown⟩,0)
  map f := by refine .horizontal ?_ _; exact f

abbrev bill (d : Day S x) (p) := (d.deposit p).paint.bill

@[instance_reducible]
def back (d : Day S x) (p) : (d.net p).Map (d.bill p).seeds where
  obj y := (⟨y.grain,y.grown⟩,0)
  map f := by refine .horizontal ?_ _; exact f

variable {b : ℕ}

abbrev screen (d : Day S x) (p) := ((d.bill p).roll.post d.mint.up)

abbrev Modes (d : Day S x) (p) :=
  (d.bill p).seeds.Rep (d.Pack p ⥤ d.mint.metal.C.Obj)

variable {FF : Modes d p} [CastLaw]

private lemma develop (s : (d.bill p).Stocked b) (a : (d.screen p).Frame FF) :
    Nonempty (Negative (d := d) (p := p) (FF.pre (d.back p))) := by
  obtain ⟨l,t,r⟩ := s.verified.via
  have v := t.toAdmits
  refine ⟨⟨l,r, ?_,fun y X h => (a.vertex ((d.back p).obj y)).iso X h,
    fun {y} => s.lit (x := (d.back p).obj y),?_⟩⟩
  · intro u w f gu gw e
    apply v.growth _ _ _ gu gw
    · rw [e]; exact .of_forall (fun _ => le_rfl)
    · rw [e,Heading.relax,sub_self]
      exact s.basic.heading.zero
    · exact .of_forall fun _ _ _ _ => trivial
  intro y z X Y u g q hx hy
  cases q with
  | seed f X =>
    exact ⟨s.cast.pass v ((d.back p).map f) X hx hy, a.naturality ((d.back p).map f) X hx hy⟩
  | @packet X Y y f g h =>
    refine ⟨s.toSetup.pass_packet v (x := (d.back p).obj y) hx hy h.go, ?_⟩
    refine ((a.vertex ((d.back p).obj y)).naturality f hx hy).trans ?_
    apply congrArg (_ ≫ ·)
    apply congrArg d.mint.up.map
    rw [h.arrow]
    exact s.cast.map _ h.go hx hy

omit [CastLaw] in
theorem Ready.stock [Teller.DepositLaw] (h : d.Ready p) :
    ∃ b, (d.bill p).Stocked b := by
  obtain ⟨-,_,_,g⟩ := h
  exact ⟨_,g.served.polished.toStocked⟩

abbrev unary (d : Day S x) (p) :
    (d.net p).Rep ((d.tester p).Rep d.mint.metal.C).Obj :=
  (d.deposit p).berth.seed.pre (d.back p)

abbrev polar (d : Day S x) (p) : d.Iris p d.mint.metal.C.Obj :=
  (d.unary p).post ((d.tester p).observe _)

omit [CastLaw] in
theorem unary_log (a : d.feasible p) :
    (d.slipbook p a).seed.pre (d.front p) = d.unary p := rfl

theorem Ready.polar [RoofLaw] [CoinLaw] [MintLaw] [Teller.DepositLaw]
    (h : d.Ready p) :
    Nonempty (Negative (d.polar p)) := by
  obtain ⟨_,s⟩ := h.stock
  exact develop s (s.correct.shadow d.heart.master.toGood).some

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Comparing the two readings after moving a cube
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Cube PIT Wall Emission Supply DG

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

variable {K : Type}

abbrev paid (d : Day S x) (p) := d.Rep p d.mint

abbrev portrait (d : Day S x) (p) := (d.tester p).portrait d.mint.metal

abbrev role (d : Day S x) (p) (K : Type) := d.bet p K d.mint

abbrev actor (t : d.role p K) := netting (ask t)

abbrev tell (t : d.role p K) := ask t ⋙ panels K (d.portrait p).view

lemma tells (t : d.role p K) : reading t = tell t :=
  congrArg (fun b => ask t ⋙ panels K b) ((d.tester p).curtain_view _)

namespace Vessel

variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}
    (v : d.Vessel p q n w a) (k : Spar (d.ed q)) {e : ℚ}

@[instance_reducible]
def pan (h : 0 ≤ e) : Pan n (d.Pack q) (d.Pack p) :=
  ⟨v.tack k e,v.step k h⟩

section
variable {C D B : Type} [Category.{0} C] [Category.{0} D] [Category.{0} B]

structure Reads (u : Pan n C D) (F : (d.net q).Rep D) (G : (d.net p).Rep C) where
  i s y : F.obj (v.ride s y) ≅ (u.view s).obj (G.obj (v.trim y))
  natural {y z} s (f : d.Air p y z) :
    F.map (v.across s f) ≫ (i s z).hom = (i s y).hom ≫ (u.view s).map (G.map (v.replace f))
  run {s t} (l : s ⟶ t) y :
    F.map (v.along (Cube.le l) y) ≫ (i t y).hom = (i s y).hom ≫ (u.run l).app _

lemma reads {P : Portrait (d.Pack q) D B} {u : Pan n C D}
    {F : (d.net q).Rep D} {G : (d.net p).Rep C}
    {g : C ⥤ d.Pack p ⥤ B} {h : 0 ≤ e} (pr : Project u (v.pan k h) g P.view)
    (c : P.Clean) (l : k.fee e = a)
    {R} (lens : Lens (F.post P.view) (G.post g) R)
    (tail : ∀ y, ∀ᶠ X in P.high, R y X)
    (ok : ∀ y X, R y X → P.ok ((P.view.obj (F.obj y)).obj X)) :
    Nonempty (v.Reads u F G) := by
  let test y X := ∀ s, R (v.ride s y) X
  obtain ⟨f⟩ := v.focus k h l lens (test := test) (fun s _ _ hx => hx s)
  let b s y : pr.Cell (P := P) s (F.obj (v.ride s y)) (G.obj (v.trim y)) :=
    ⟨test y, Filter.eventually_all.mpr (fun _ => tail _), fun _ hx => ok _ _ (hx s),
      f.i s y, f.packet s y⟩
  choose i w using fun s y => (b s y).restore c
  refine ⟨⟨i,?_,?_⟩⟩
  · exact fun s r => (w s _).natural c (w s _) _ _ (fun _ => f.seed s r)
  · exact fun l y => (w _ y).run c (w _ y) _ _ (fun _ hx _ => f.cube l y hx)
end

variable [CastLaw] [RoofLaw] [CoinLaw] [MintLaw] [Teller.DepositLaw]

variable {u : Pan n (d.paid p).Obj (d.paid q).Obj} {h : 0 ≤ e}

abbrev Screen (u : Pan n (d.paid p).Obj (d.paid q).Obj) (h : 0 ≤ e) :=
  Project u (v.pan k h) (d.portrait p).view (d.portrait q).view

theorem compare (pr : v.Screen k u h) (l : k.fee e = a) :
    Nonempty (v.Reads u (d.unary q) (d.unary p)) := by
  obtain ⟨_,s⟩ := v.twin.rhs.stock
  obtain ⟨n⟩ := v.twin.rhs.polar
  obtain ⟨m⟩ := v.twin.lhs.polar
  obtain ⟨i⟩ := n.lens m
  exact v.reads k (P := d.portrait q) pr (Test.clean s.rich.resolves) l i
    (fun y => s.correct.tail ((d.back q).obj y))
    (fun y X hx => Metal.ok.iso (d.mint.lift _).2 (n.i y X hx))

open Rees Cache Peak

variable {c j : ℚ} {b : Bourse (d.active q) d.y d.heart K}
    {f : d.role q K} {g : d.role p K}

omit [CastLaw] [CoinLaw] [MintLaw] in
theorem plays (pr : v.Screen k u h) (l : k.fee e = a)
    (w : PassageBill d.mint b j c (tell f))
    (z : PassageBill d.mint (rebase p b) j c (tell g))
    {ok} (s : Account b j ok)
    (full : ∀ y X, d.positive q c y X → ok (d.lot q y X)) :
    Nonempty (v.Reads (u.row K) (actor f) (actor g)) := by
  obtain ⟨_,b⟩ := v.twin.rhs.stock
  obtain ⟨c⟩ := billed w z s full
  obtain ⟨i⟩ := c.lens
  obtain ⟨e⟩ := pr.row K
  refine v.reads k (P := series K (d.portrait q)) e
    (serial K (Test.clean b.rich.resolves)) l i (v.twin.rhs.tail _) ?_
  intro y X hx
  exact ⟨Metal.ok.iso (d.mint.lift _).2 (Row.srcIso (w.i y X hx)),
    Metal.ok.iso (d.mint.lift _).2 (Row.tgtIso (w.i y X hx))⟩

end Vessel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
