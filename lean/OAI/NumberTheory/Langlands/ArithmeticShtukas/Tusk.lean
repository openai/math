module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cuff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Workspace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Address
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

/-! Syntax for a joint slot. T is billed X / static Y.
S is billed Y / static X. Both use a dynamic tick to obtain
a sensor comparison through the same joint tester. -/

@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bow.inside {W : Layout S}
    (v : z.Cell F W) : Grain z.M.N :=
  z.grain v.y v.X

structure Tusk (z : Bow x) (r : S.Routes) (F G : Face) (d : σ → ℕ) (d' : τ → ℕ) where
  split : Disjoint F.slots G.slots
  X : Aperture z F d
  Y : Aperture z G d'

omit [Serre.Available] in
lemma boost_under (r : S.Routes) :
    S.act (boost r) ⊤ ≤ seed r :=
  (boost_top r).le.trans (hold_seed r)


@[instance_reducible] def mains (r : S.Routes) : Wind (small r) (big r) :=
  Wind.byMove (boost r) Layout.sub₁ ((S.act_mono _ le_top).trans (boost_under r))

namespace Address

@[instance_reducible]
def tWinch (u : Address z F G (joint r)) : Winch z F (small r) (big r) :=
  match u.left with
  | none => .boost (mains r)
  | some v => .insert (mains r) ⟨Layout.R₂, Layout.disjoint₁₂, Layout.sub₂, v.y⟩ v.X

variable (u : Address z F G (joint r))

@[instance_reducible] def baseT (e : z.Cell F (small r)) : z.Cell F (big r) :=
  ⟨u.tWinch.word e.y, u.tWinch.wire e.X⟩

@[instance_reducible] def baseS : z.Cell G (big r) :=
  ⟨u.right.enlarge Layout.sub₂, u.V⟩

end Address

namespace Tusk

variable (a : Tusk z r F G d d') (u : Address z F G (joint r))
  (e : z.Cell F (small r)) (t : Line ℚ d) (s : Line ℚ d')

/-! Static packet. -/

@[instance_reducible]
def XS : Aperture z F d := { u.tWinch.inlet a.X with stamp := a.X.stamp }

lemma XS_inlet : a.XS u = u.tWinch.inlet a.X := by
  rcases u with ⟨_ | _, _⟩ <;> rfl

def billS := (a.XS u).box e.y e.X t

def billT := a.Y.box u.baseS.y (tUnit _) s

abbrev ShortS := x.Short (z.M.value (a.billS u e t))

abbrev ShortT := x.Short (z.M.value (a.billT u s))


/-! Loaded cells. -/

@[instance_reducible]
def slotS (h : a.ShortS u e t) : z.Cell G (big r) :=
  ballast u.baseS h

@[instance_reducible]
def slotT (h : a.ShortT u s) : z.Cell F (big r) :=
  ballast (u.baseT e) h

/-- Input-arrow in T. -/
@[instance_reducible]
def payT {e e'} (f : z.Arrow F (small r) e e') (h : a.ShortT u s) :
    z.Arrow F (big r) (a.slotT u e s h) (a.slotT u e' s h) :=
  Wind.lay _ (u.tWinch.turn f)

/-! Loaded packet at dynamic meter; no shortness needed. -/

abbrev filmS :=
  Cache.Freight.stack a.Y.stamp
    (Cache.Freight.load (a.billS u e t) (Bow.inside u.baseS)).box
    (a.Y.reel.packet s)

abbrev filmT :=
  Cache.Freight.stack a.X.stamp
    (Cache.Freight.load (a.billT u s) (Bow.inside (u.baseT e))).box
    (a.X.reel.packet t)

/-! Joint packet. -/

def test : Batch z.M.N :=
  ((Bow.inside e).box.mul (a.X.reel.packet t)).mul (a.Y.reel.packet s)

def stamp : Batch z.M.N := a.X.stamp.mul a.Y.stamp

abbrev stamped := a.stamp.mul (Bow.inside (u.cell a.split)).box

def film : Batch z.M.N := (a.stamped u).mul (a.test e t s)

def billTape {e e'} (f : z.Arrow F (small r) e e') (t) :
    Tape z.M (a.billS u e t) (a.billS u e' t) :=
  (a.XS u).trawl (boost r) f t

def tickTape {t t'} (k : t ⟶ t') :
    Tape z.M (a.billS u e t) (a.billS u e t') :=
  (a.XS u).bob e k

def testTape {e e'} (f : z.Arrow F (small r) e e') (t s) :
    Tape z.M (a.test e t s) (a.test e' t s) :=
  ((f.drift (boost r)).tape.wr _).wr _

def testTick {t t'} (k : t ⟶ t') (s) :
    Tape z.M (a.test e t s) (a.test e t' s) :=
  (((a.X.reel.map k).tape (fun _ => ())).wl _).wr _

def curlTape {u u' : Address z F G (joint r)}
    (f : z.Arrow _ (joint r) (u.cell a.split) (u'.cell a.split)) :
    Tape z.M (a.film u e t s) (a.film u' e t s) :=
  (f.shoot.tape.wl _).wr _


/-! Storage bounds. -/

private theorem passiveShift {c : Aperture z F d}
    (h : c.Passive) {m} (v : z.Lad F m) : (c.shift v).Passive := by
  intro t t' k
  refine (h k).mono fun i p => ?_
  let f := (c.reel.map k).val i ()
  have e : (Bench.Zone.passive (x.B i)).Has f f := p
  exact e.wl ((z.grain v (tUnit _)).box i)

theorem passive (h : a.X.Passive) : (a.XS u).Passive := by
  rcases u with ⟨_ | c, v⟩
  · exact h
  · exact passiveShift h c.y

theorem bill_lim {e e'} (f : z.Arrow F (small r) e e') (t) :
    LimitAt (seed r) (a.billTape u f t).fire := by
  refine .of_forall fun i => ?_
  let mf := (a.billTape u f t).val i
  change (Bench.Zone.placed (x.B i) (seed r)).hit _ (z.M.fire i mf)
  refine Bench.Zone.Has.fire (M := z.M) (i := i) (z := Bench.Zone.placed _ _) ?_
  refine Bench.Zone.Has.wr (.wl (fun _ _ => ?_) _) _
  exact ((x.B i).s.supports_move (boost r) (f.atYear i).arr).mono (boost_under r)

theorem tick_lim (h : a.X.Passive) {t t'} (k : t ⟶ t') :
    LimitAt (seed r) (a.tickTape u e k).fire :=
  ((a.XS u).bobs (a.passive u h) (boost r) e k).limit (boost_under r)


theorem testTape_uses {e e'} (f : z.Arrow F (small r) e e') (t s) :
    (a.testTape f t s).Uses U (fun _ => (joint r).regionTest) := by
  refine Tape.Uses.wr (.wr ?_ _) _
  exact .of_forall fun i _ _ => ((x.B i).s.supports_move _ _).mono (boost_top r).le

theorem testTick_uses (h : a.X.Passive) {t t'} (k : t ⟶ t') (s) :
    (a.testTick e k s).Uses U (fun _ => (joint r).regionTest) := by
  refine Tape.Uses.wr (.wl ?_ _) _
  refine (h k).mono fun i p j l => ?_
  obtain ⟨f, e⟩ := p j l
  exact e ▸ (x.B i).s.supports_passive _ f

/-- Input-arrow in S. -/
@[instance_reducible]
def payS {e e'} (f : z.Arrow F (small r) e e')
    (h : a.ShortS u e t) (h' : a.ShortS u e' t) :
    z.Arrow G (big r) (a.slotS u e t h) (a.slotS u e' t h') :=
  fare u.baseS h h' (a.bill_lim u f t)

/-- Tick-arrow in S. -/
@[instance_reducible]
def tickS (p : a.X.Passive) {t t'} (k : t ⟶ t')
    (h : a.ShortS u e t) (h' : a.ShortS u e t') :
    z.Arrow G (big r) (a.slotS u e t h) (a.slotS u e t' h') :=
  fare u.baseS h h' (a.tick_lim u e p k)

end Tusk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
