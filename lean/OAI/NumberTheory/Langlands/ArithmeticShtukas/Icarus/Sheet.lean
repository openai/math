module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Vault
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Finite
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Zip
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Hearth

/-!
# Raw D booth and ZIP certificate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply Place Display Alps Coat

section

variable {I : Type} {U : UFrame I} {H L : I → Heart} {m : Air U H} {n : Air U L}
  [Serre.Available.{0}]
variable {D : Type} {M : Machine I} {e : ∀ i, (M.bench i).Eye (H i)}
  {p : Paper M.R} {k : Kiosk D e m p}
  (v : Reel e m p n)
  {x y : Sheet M.N D} {f : MX M x.box y.box}

lemma booth_sq (w : k.License x y f) {h}
    (ha : ∃ a : ∀ i, Mor ((v.film i).v ((k.sleeve x).base i).wire)
        ((v.film i).v ((k.sleeve y).base i).wire),
      n.plan.map (v.ambient (k.strip x)) (v.ambient (k.strip y)) a = h ∧
      ∀ᶠ i in U.f, ∃ c, (p.ink i).ok c ∧ (v.film i).sp c = a i ∧
        ((k.sleeve x).base i).Fits ((k.sleeve y).base i) c (k.cell x y f i)) :
    (v.q (k.strip x)).Square (v.q (k.strip y))
      h ((k.turnsIncl v).map ((k.turns v).map x y f)) := by
  obtain ⟨_,rfl,a⟩ := ha
  exact w.play v _ a

end

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}

abbrev mug (n : x.Fleet) (f : Face) (c : Cabin) :=
  (x.rise c).mug x.s (n c) V f

abbrev SheetD (n : x.Fleet) (c : Cabin) :=
  Sheet (ferryD n c).N Idle

namespace Cache
variable (z : Cache k n T) (f : Face) (w : x.ways c)

abbrev booth (c : Cabin) := (mug n f c).kiosk (z.raw c) x.valid
abbrev guest := (z.booth f c).turns (z.reel w)
abbrev incl := (z.booth f c).turnsIncl (z.reel w)

abbrev sleeve (p : SheetD n c) := (z.booth f c).sleeve p

abbrev bond (p : SheetD n c) :
    Sq (z.vault w p.box) (z.incl f w ((z.guest f w).obj p)) :=
  (z.reel w).q (z.sleeve f p).strip

def Whole (p : SheetD n c) :=
  (z.sleeve f p).window.hi = ⊤ ∧ (z.sleeve f p).window.lo = ⊥

variable {z f}
variable {p q : SheetD n c}

lemma Whole.hi (h : z.Whole f p) :
    (z.bond f w p).hi = z.high w p.box := by
  have g := (z.sleeve f p).rim_from (z.reel w) false (fun _ => ⊤)
    (by rw [ULPlan.sub_top]; exact h.1)
  simp only [Sq.pull_top] at g
  exact g

lemma Whole.lo (h : z.Whole f p) :
    (z.bond f w p).lo = z.low w p.box := by
  have g := (z.sleeve f p).rim_from (z.reel w) true (fun _ => ⊥)
    (by rw [ULPlan.sub_bot]; exact h.2)
  simp only [Sq.pull_bot] at g
  exact g

variable {w}

lemma ReadsD.square {m : MX (ferryD n c) p.box q.box} {h}
    (a : z.ReadsD w m h) (l : (z.booth f c).License p q m) :
    (z.bond f w p).Square (z.bond f w q) h ((z.incl f w).map ((z.guest f w).map p q m)) := by
  exact booth_sq (k := z.booth f c) (x := p) (y := q) (f := m) (h := h) (z.reel w) l a

end Cache

structure Marked (n : x.Fleet) (c : Cabin) where
  p : Slate n c
  a : Aglet I
  tin : Entry I Idle
  tout : Entry J Idle

namespace Marked

variable (m : Marked n c)

abbrev left : Sheet x.ferryO.N Idle := ⟨m.p.o m.a,m.tin⟩
abbrev right : SheetD n c := ⟨m.p.d m.a,m.tout⟩

abbrev old (m' : Marked n c) := m.p.Old m'.p m.a m'.a
abbrev stamp (m' : Marked n c) := m.p.New m'.p m.a m'.a

end Marked

namespace Cache
variable (z : Cache k n T) (f : Face) (w : x.ways c)
variable {m m' : Marked n c}

abbrev Open (m : Marked n c) := z.Whole f m.right
abbrev store (m : Marked n c) := z.bond f w m.right
abbrev ink (d : m.stamp m') := (z.guest f w).map m.right m'.right d
abbrev price (d : m.stamp m') := (z.incl f w).map (z.ink f w d)
abbrev license (d : m.stamp m') := (z.booth f c).License m.right m'.right d

variable {z f w} in
lemma score {d : m.stamp m'} (l : z.license f d) {g} (h : z.ReadsD w d g) :
    (z.store f w m).Square (z.store f w m') g (z.price f w d) :=
  ReadsD.square (p := m.right) (q := m'.right) h l

namespace Receipt

variable {z f w} (r : z.Receipt w)
abbrev under (m : Marked n c) := r.q m.p m.a

lemma zip (a : z.Open f m) :
    Zip (r.under m) (z.store f w m) := by
  intro b
  cases b
  · exact (r.hi _ _).trans (a.hi w).symm
  · exact (r.lo _ _).trans (a.lo w).symm

abbrev dollar (a : z.Open f m) := (r.zip a).iso

variable (a : z.Open f m) (a' : z.Open f m') (o : m.old m')
variable {r} {d : m.stamp m'}

lemma coins
    (l : z.license f d)
    (h : ∃ g, z.ReadsD w d g ∧
        (r.under m).Square (r.under m') g (r.α.map (mapO o))) :
    r.α.map (mapO o) ≫ₐ (r.dollar a').hom = (r.dollar a).hom ≫ₐ z.price f w d := by
  obtain ⟨_,t,u⟩ := h
  exact (r.zip a).nat (r.zip a') u (score l t)

def Prize (r : z.Receipt w) {m m' : Marked n c} (o : m.old m')
    (p : m.stamp m) (d : m.stamp m') :=
  ∃ (i : IsoA (z.vault w m.right.box) (z.vault w m.right.box)), ∃ g,
    z.ReadsD w p i.hom ∧ z.ReadsD w d (i.hom ≫ₐ g) ∧
    (r.under m).Square (r.under m') g (r.α.map (mapO o))

variable {p : m.stamp m}

lemma peg_money
    (ip : z.license f p) (l : z.license f d) (h : r.Prize o p d) :
    (z.price f w p).IsIso ∧
    z.price f w p ≫ₐ (r.dollar a).inv ≫ₐ r.α.map (mapO o) ≫ₐ (r.dollar a').hom =
      z.price f w d := by
  obtain ⟨i,_,t,t',u⟩ := h
  have sq := score ip t
  exact ⟨end_sq (x.air w) sq i.hom_monic, (r.zip a).frac (r.zip a') u sq (score l t')⟩

end Receipt
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
