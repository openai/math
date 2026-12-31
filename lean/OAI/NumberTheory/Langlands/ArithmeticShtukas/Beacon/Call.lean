module

public import OAI.NumberTheory.Langlands.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Circus
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Twins
import OAI.NumberTheory.Langlands.PriceCuts

/-! # Auditing the twin beacons -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver

variable {r : Roster} {S : Wall.Shape r} {ι : Type} {B : Machine ι} {x y : Pod S B}
  {w : Kiosk B} {H : Heart} {A : Mint H} {K : Type} {b : Bourse x y H K}

/-- A call fixes the chamber, receivers, tickets and the mint, through
all apertures. -/
structure Call (w : Kiosk B) (A : Mint H) (b : Bourse x y H K) where
  X : Dial
  Y : Dial
  d : ℕ
  j : Enh (cpx w.Seed) X.C
  q : Award x y
  C : ℚ
  sat : ℚ
  fx : x.test.Feasible A.metal.C
  fy : y.test.Feasible A.metal.C
  θx : X.C ⟶ (q.left.face A.metal fx).C
  θy : Y.C ⟶ (q.right.face A.metal fy).C

namespace Call

variable (L : Call w A b)

abbrev Rx := receiver L.q.left x.H A.metal L.fx
abbrev Ry := receiver L.q.right y.H A.metal L.fy
abbrev billx := L.q.left.bill A.metal L.fx
abbrev billy := L.q.right.bill A.metal L.fy
abbrev showx := L.q.left.showRep A.metal L.fx
abbrev showy := L.q.right.showRep A.metal L.fy

def amount (a : ℚ) := L.q.amount * (a:ℝ)^L.q.K.d
def turn (z : ℚ) : ℝ := z + (L.sat : ℝ)
def cost (h : ℚ) := (L.C + 1)*h

/-- A script and score paying out on *every* aperture. -/
structure Scored (v : L.X.C.Obj) (Z : Diag DG.seq (cpx w.Seed)) (s : Score) : Prop where
  arrives : Arrives (L.X.price I) (L.j.comp Z) v
  ok : s.OK L.q.K (fares L.X v) L.q.η
  pay : ∀ {h i} {d : Deck (passive x y i)}, d.Good →
    ∀ {a}, 0 < a → a ≤ h → ∀ {t : w.Source A b.base (L.cost h) i d}, Pays b t →
      ∀ u : Oxygen A b a t, Graded A.metal a u.pack L.q L.sat (fares L.X v) Z s

/-- Soundness conditions used on all apertures. -/
structure Clear : Prop where
  left : L.q.left.Plumb x.H
  right : L.q.right.Plumb y.H
  key : L.q.K.OK
  amount : 0 < L.q.amount
  full : A.metal.price.Complete
  spin : L.X.Spins L.d
  ticketx : L.X.Shows L.Rx L.θx 1
  tickety : L.Y.Shows L.Ry L.θy 1
  fill (v Z) : Arrives (L.X.price I) (L.j.comp Z) v → ∃ s, L.Scored v Z s

variable {L}

theorem clear_of_payroll {v : Arena S B} {p : Duo x y v}
    {chime : Hear (cpx w.Seed)}
    (good : A.Good 1) (cost : L.C = p.C)
    (pay : w.Payroll p b L.q L.sat chime)
    (spin : L.X.Spins L.d)
    (tx : L.X.Shows L.Rx L.θx 1)
    (ty : L.Y.Shows L.Ry L.θy 1)
    (val : ∀ (z : ℍ) u, chime z u = (L.X.price z).fare (L.j.ob u)) :
    L.Clear := by
  have full := good.metal.complete
  refine ⟨pay.1.left, pay.1.right, pay.1.ok, pay.1.pos, full, spin, tx, ty, ?_⟩
  intro u Z arr
  have paid : w.Paid L.C A b L.q L.sat (fares L.X u) Z := by
    rw [cost]
    refine pay.2 A good _ _ (arr.realizes spin val fun z =>
      ⟨{ C := L.Rx.C, price := L.Rx.price z }, L.θx,
        pay.1.left.complete _ full L.fx z z.im_pos, tx z⟩)
  obtain ⟨s, ok, pay⟩ := paid
  exact ⟨s, arr, ok, fun {h i d} g {a} ha le {t} => pay h i d g ⟨a, ha, le⟩ t⟩

namespace Clear

variable (c : L.Clear)
include c

theorem pos {a} (ha : 0 < a) : 0 < L.amount a :=
  mul_pos c.amount (pow_pos (Rat.cast_pos.mpr ha) _)

theorem fullx : (L.Rx.price I).Complete :=
  c.left.complete _ c.full L.fx _ I.im_pos

theorem fully : (L.Ry.price I).Complete :=
  c.right.complete _ c.full L.fy _ I.im_pos

omit c in
private theorem bill_iso {σ τ : Type} {S : Test σ} {T : Lab τ} {F : Branch S T} {h}
    (p : F.Plumb h) {M : Metal} (full : M.price.Complete)
    {f} {u w : (F.face M f).C.Obj} (e : u ≅ w) :
    F.bill M f u = F.bill M f w := by
  obtain ⟨_, t⟩ := p.tied
  exact (t.good _ full f).capped.charge.iso e

theorem congx {u v} (e : u ≅ v) : L.billx u = L.billx v :=
  bill_iso c.left c.full e

theorem congy {u v} (e : u ≅ v) : L.billy u = L.billy v :=
  bill_iso c.right c.full e

end Clear

variable {v : L.X.C.Obj} {Z : Diag DG.seq (cpx w.Seed)} {s : Score}
  {h a : ℚ} {px : Deck x} {py : Deck y}

def playY (L : Call w A b) (t : Twins w A b (L.cost h) a px py) (m : px.Line) :
    Enh (cpx w.Seed) L.Ry.C :=
  L.showy.rep.comp (Kiosk.sectionAt (w := w) (x := x) (y := y)
    (c := L.cost h) (i := .Y) A.metal.C t.lox.pack m)

def playX (L : Call w A b) (t : Twins w A b (L.cost h) a px py) (m : py.Line) :
    Enh (cpx w.Seed) L.Rx.C :=
  L.showx.rep.comp (Kiosk.sectionAt (w := w) (x := x) (y := y)
    (c := L.cost h) (i := .X) A.metal.C t.rox.pack m)

variable (t : Twins w A b (L.cost h) a px py)

theorem Scored.hearY (pay : L.Scored v Z s)
    (ha : 0 < a) (le : a ≤ h) (g : px.Good)
    {m z} (one : px.One m z) :
    Heard L.q.K (fares L.X v) s .Y a (L.turn z) (L.amount a)
      L.Ry L.billy ((L.playY t m).comp Z) := by
  erw [playY, DGCat.Obj.comp_assoc]
  exact heard (pay.pay (i := .Y) g ha le t.lpays t.lox m z one) L.fy

theorem Scored.hearX (pay : L.Scored v Z s)
    (ha : 0 < a) (le : a ≤ h) (g : py.Good)
    {m z} (one : py.One m z) :
    Heard L.q.K (fares L.X v) s .X a (L.turn z) (L.amount a)
      L.Rx L.billx ((L.playX t m).comp Z) := by
  erw [playX, DGCat.Obj.comp_assoc]
  exact heard (pay.pay (i := .X) g ha le t.rpays t.rox m z one) L.fx

end Call

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
