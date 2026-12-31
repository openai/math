module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lobby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Trip.Arcade
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein.Route
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Royal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cache.Aurora
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cache.Lute

/-!
# Epic trip syntax for a Lute

Compare the two pricing sleeves along a D→Actual Epic crossing.
We parameterize by a Trip (with prescribed Post on the Estate),
using the sparse seeds in D and the full-burst Epic seeds.
The pricing trajectories are fixed to use the Lute's Books.
Compare Edge-pairs (peg and numerator) from the launch signals on
both sides. The sparse vertices encountered by the D signal have,
definitionally, the Actual-signal vertices for their images.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac
section
open PIT DG _root_.CategoryTheory Cart

variable {I J D ι : Type} {M : Machine I} {N : Machine J}

def Coda {B : Bridge M N} {S : Desk M D ι} {T : Desk N D ι}
    (c : Post B S T) {p q p' q'}
    (hp : Joint B S T p p') (hq : Joint B S T q q') (f g h i) :=
  Interlocks (c.iso hp).hom (c.iso hq).hom
    (c.L.map (S.read.map p p f)) (c.L.map (S.read.map p q g))
    (c.R.map (T.read.map p' p' h)) (c.R.map (T.read.map p' q' i))

variable [AddCommGroup D] {G H : Graph} {T : Type} [SmallCategory T]
variable {P : Playbill M D ι} {Q : Playbill N D ι}

lemma last_bar
    {B : Bridge M N} {v : G.Obj → H.Obj}
    {a : Cart.Leg P G T} {b : Cart.Leg Q H T}
    (r : Trip B v a b) {x y} {f : G.edge x x} {g : G.edge x y}
    {h : H.edge (v x) (v x)} {i : H.edge (v x) (v y)} {t}
    (w : ∀ hx hy, Coda r.post (r.joint (x := x) hx) (r.joint (x := y) hy)
      (a.stroke f t) (a.stroke g t) (b.stroke h t) (b.stroke i t)) :
    r.rein.Concord f g h i t :=
  fun hx hy => w hx hy
end

open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}
namespace Cache.Lute

variable [Horizon]
variable {z : Cache k n T} {f : Face} (l : z.Lute f c)

abbrev X := (z.raw c).platform x.valid V f (x.rise c).W₀ l.way

abbrev Y := l.trail.platform

abbrev xd : Cart.Leg l.X.full l.X.short.seeds l.b.line :=
  ⟨l.X.widen, l.h.d.count, z.consent f c⟩

abbrev ya : Cart.Leg l.Y.full l.Y.full.seeds l.b.line :=
  ⟨.id _, l.y.count, l.trail.aLease⟩

abbrev Honors := Cart.Honors Sigma.fst l.X.hedge l.Y.hedge

abbrev index (a : l.Honors) (i : l.X.short.seeds.Obj) : l.Y.full.seeds.Obj :=
  (a.vertex i.1, i.2)

abbrev Trip (a) := Cart.Trip l.trail.passer (l.index a) l.xd l.ya

abbrev post : Cart.Post l.trail.passer l.xd.desk l.ya.desk :=
  l.ep.route.post l.ep.porcelain l.ep.shop (fun _ _ g => g.1) (fun _ _ g => g)

-- Pin post by fiat; later we'll supply a Trip with this post
-- (and thus also a Route already using this post).
abbrev fixed {a} (t : l.Trip a) : l.Trip a :=
  {t with post := l.post}

abbrev pin (i : x.Guest f) : Cart.Sparse l.X.hedge :=
  ⟨x.onwards i,l.m.grown c i⟩

abbrev entry (i : x.Guest f) (k : Idle) : l.X.short.seeds.Obj :=
  (l.pin i,k)

variable (u : Window k f l.e) (b : Wick.Bleach (x.finish l.e) f)
variable {i j : x.Guest f}
variable (g : Index i j) (p : (l.m.pigeon c).paths g)

theorem pulse (a) (k : Idle) :
    u.pulse b c i k = l.index a (l.entry i k) := rfl

abbrev ld (k) : l.X.short.seeds.edge (l.entry i k) (l.entry i k) :=
  @DG.Graph.BoxEdge.horizontal l.X.short.grove.graph (mapKey f)
    (l.pin i) (l.pin i)
    ((l.m.pigeon c).den g p) k

abbrev ln (k) : l.X.short.seeds.edge (l.entry i k) (l.entry j k) :=
  @DG.Graph.BoxEdge.horizontal l.X.short.grove.graph (mapKey f)
    (l.pin i) (l.pin j)
    ((l.m.pigeon c).num g p) k

abbrev rd (a k) :
    l.Y.full.seeds.edge (l.index a (l.entry i k)) (l.index a (l.entry i k)) :=
  u.tollDen b c g k

abbrev rn (a k) :
    l.Y.full.seeds.edge (l.index a (l.entry i k)) (l.index a (l.entry j k)) :=
  u.tollNum b c g k

variable {a : l.Honors}
variable (t : l.Trip a)
variable {s : Idle} {v : l.b.line}
variable (gr : Verdant n f c)

abbrev glow (i : x.Guest f) (s v) := l.xd.roll.live (l.entry i s) v

include t

omit t in
theorem exportSold {p q}
    (h : Cart.Joint l.trail.passer l.xd.desk l.ya.desk p q) :
    l.trail.Sold p q :=
  Arena.Trail.Route.sell (c := l.trail) (μ := l.xd.desk.mark)
    (ν := l.ya.desk.mark) (d := l.xd.allow) (e := l.ya.allow)
    l.ep.porcelain h

omit t in
/-- A different presentation of the coda through the room-level pair. -/
def Braid {p p' q q'}
    (hp : l.trail.Sold p p') (hq : l.trail.Sold q q') (f' g' h' i') :=
  Interlocks
    (l.ep.route.check l.ep.porcelain l.ep.shop hp).hom
    (l.ep.route.check l.ep.porcelain l.ep.shop hq).hom
    (l.ep.route.payD.map (l.xd.desk.read.map p p f'))
    (l.ep.route.payD.map (l.xd.desk.read.map p q g'))
    ((l.ep.route.payA l.ep.shop).map (l.ya.desk.read.map p' p' h'))
    ((l.ep.route.payA l.ep.shop).map (l.ya.desk.read.map p' q' i'))

omit t in
theorem transfer {p q p' q'}
    (hp : Cart.Joint l.trail.passer l.xd.desk l.ya.desk p p')
    (hq : Cart.Joint l.trail.passer l.xd.desk l.ya.desk q q')
    {f' g' h' i'}
    (e : l.Braid (l.exportSold hp) (l.exportSold hq) f' g' h' i') :
    Coda l.post hp hq f' g' h' i' := e

theorem sold (hi : l.glow i s v) :
    l.Sold u b i s v :=
  let h := ((l.fixed t).joint hi)
  let w := l.exportSold h
  w

theorem lit (hi : l.glow i s v) :
    Atlas.lit n f c (l.D i s v) :=
  let w := t.safeL.ready _ _ hi
  ⟨⟨_,w.marked⟩,w.live⟩

include gr in
theorem costL (e : l.X.short.seeds.edge (l.entry i s) (l.entry j s))
    (hi : l.glow i s v) (hj : l.glow j s v) :
    l.costD i j s v (l.xd.stroke e v) :=
  lic gr (l.lit t hi) (l.lit t hj) (t.safeL.stroke e v hi hj)

theorem costR
    (e : l.Y.full.seeds.edge (l.index a (l.entry i s)) (l.index a (l.entry j s)))
    (hi : l.glow i s v) (hj : l.glow j s v) :
    l.costA u b i j s v (l.ya.stroke e v) :=
  t.safeR.stroke e v (t.live.mp hi) (t.live.mp hj)

include gr

theorem braid (h : l.Sound)
    (hi : l.glow i s v) (hj : l.glow j s v) :
    l.Braid (l.sold u b t hi) (l.sold u b t hj)
      (l.denD g p s v) (l.numD g p s v)
      (l.denA u b g s v) (l.numA u b g s v) :=
  chord (l.sold u b t hi) (l.sold u b t hj) g p h
    (whole gr (l.lit t hi))
    (whole gr (l.lit t hj))
    (l.costL t gr (l.ld g p s) hi hi)
    (l.costL t gr (l.ln g p s) hi hj)
    (l.costR u b t (l.rd u b g a s) hi hi)
    (l.costR u b t (l.rn u b g a s) hi hj)

theorem concord (h : l.Sound) :
    (l.fixed t).rein.Concord (l.ld g p s) (l.ln g p s)
      (l.rd u b g a s) (l.rn u b g a s) v := by
  apply last_bar
  intro hi hj
  exact l.transfer _ _ (l.braid u b g p t gr h hi hj)

end Cache.Lute
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
