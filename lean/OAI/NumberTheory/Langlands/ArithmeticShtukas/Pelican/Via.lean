module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk.PrawnLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Wound
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeUncorks
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

open Lanyard
open Cache
open Freight (dock Pilots)

omit [Serre.Available] in
private theorem unshuffle {M : Machine I} {p q r s : Batch M.N}
    (f : Tape M p q) (b : Rib q r) (g : Tape M q s) :
    (f.seq b.band).seq (b.rewind.seq g) = f.seq g := by
  rw [Tape.assoc, Rib.band_rewind_seq]

omit [Serre.Available] in
private theorem light {M : Machine I} {p q r s : Batch M.N}
    {f : Tape M p q} {g : Tape M r s} {l h}
    (e : Lineup U f g l h) :
    ∀ᶠ i in U.f, l.fire i ≫ₐ g.fire i = f.fire i ≫ₐ h.fire i := by
  simpa only [Tape.fire_seq] using Tape.Same.fire e

omit [Serre.Available] in
private theorem trim {M : Machine I} {p q : Batch M.N} {v w : Grain M.N}
    {d : Bool} {f : Tape M (Freight.joint d p v.box) (Freight.joint d q w.box)}
    {g} (e : Pilots d U f g) :
    Lineup U (dock d p v) (dock d q w) g.tape f :=
  Tape.Same.symm e


namespace Tusk

variable (a : Tusk z r F G d d') (u : Address z F G (joint r))
  (e : z.Cell F (small r)) (t : Line ℚ d) (s : Line ℚ d')

abbrev dockS := dock false (a.billS u e t) (Bow.inside u.baseS)
abbrev dockT := dock true (a.billT u s) (Bow.inside (u.baseT e))

theorem slipS : a.viaS u e t s =
    (((a.dockS u e t).wl _).wr _).seq (a.rudderS u e t s).hom :=
  unshuffle ..

theorem slipT : a.viaT u e t s =
    (((a.dockT u e s).wl _).wr _).seq (a.rudderT u e t s).hom :=
  unshuffle ..

variable {u e t s} {u' : Address z F G (joint r)} {e' : z.Cell F (small r)}
  {t' : Line ℚ d} {s' : Line ℚ d'}

theorem trimS
    (j : Tape z.M (a.film u e t s) (a.film u' e' t' s))
    {h : a.ShortS u e t} {h' : a.ShortS u' e' t'}
    (f : z.Arrow G (big r) (a.slotS u e t h) (a.slotS u' e' t' h'))
    {l} (pilot : Pilots (p := a.billS u e t) (q := a.billS u' e' t')
      (v := Bow.inside u.baseS) (w := Bow.inside u'.baseS) false U l f.shoot)
    (k : Turn U (a.rudderS u e t s) (a.rudderS u' e' t' s)
      ((l.wl _).wr _) j) :
    a.VoicesS j f := by
  have step := light ((((trim pilot).wl _).wr _).trans k.hom)
  refine step.mono fun i z => ?_
  rw [a.slipS, a.slipS, a.Y.feed_one]
  exact z

theorem trimT
    (j : Tape z.M (a.film u e t s) (a.film u' e' t s'))
    {h : a.ShortT u s} {h' : a.ShortT u' s'}
    (f : z.Arrow F (big r) (a.slotT u e s h) (a.slotT u' e' s' h'))
    {l} (pilot : Pilots (p := a.billT u s) (q := a.billT u' s')
      (v := Bow.inside (u.baseT e)) (w := Bow.inside (u'.baseT e')) true U l f.shoot)
    (k : Turn U (a.rudderT u e t s) (a.rudderT u' e' t s')
      ((l.wl _).wr _) j) :
    a.VoicesT j f := by
  have step := light ((((trim pilot).wl _).wr _).trans k.hom)
  refine step.mono fun i z => ?_
  rw [a.slipT, a.slipT, a.X.feed_one]
  exact z

omit [Serre.Available] in
private theorem pilots_toll {M : Machine I} {p q : Batch M.N}
    (f : Tape M p q) (v) :
    Pilots false U (Freight.static false f v.box) (Freight.toll f v) := by
  rw [Pilots, Freight.dock_toll]

omit [Serre.Available] in
private theorem pilots_haul {M : Machine I} (p : Batch M.N) {v w}
    (f : Shoot M v w) :
    Pilots true U (Freight.dyn true p f.tape) (Freight.haul p f) := by
  rw [Pilots, Freight.dock_haul]


theorem paysS (u : Address z F G (joint r)) {e e'} (j : z.Arrow F (small r) e e') (t s h h') :
    a.VoicesS ((a.testTape j t s).wl (a.stamped u)) (a.payS u t j h h') :=
  a.trimS _ _ (pilots_toll (a.billTape u j t) (Bow.inside u.baseS)) (a.rudderS_pay ..)

theorem paysT (u : Address z F G (joint r)) {e e'} (j : z.Arrow F (small r) e e') (t s h) :
    a.VoicesT ((a.testTape j t s).wl (a.stamped u)) (a.payT u s j h) :=
  a.trimT _ _ (pilots_haul (a.billT u s) (u.tWinch.turn j).shoot) (a.rudderT_pay ..)

theorem ticksS (u : Address z F G (joint r)) (e) (p : a.X.Passive)
    {t t'} (k : t ⟶ t') (s h h') :
    a.VoicesS ((a.testTick e k s).wl (a.stamped u)) (a.tickS u e p k h h') :=
  a.trimS _ _ (pilots_toll (a.tickTape u e k) (Bow.inside u.baseS)) (a.rudderS_tick ..)

variable (e)

theorem curlsS (t)
    (j : z.Arrow _ _ (u.cell a.split) (u'.cell a.split))
    (h : a.ShortS u e t) (h' : a.ShortS u' e t)
    (b : Freight.Ready U G.slots (a.billS u e t))
    (b' : Freight.Ready U G.slots (a.billS u' e t)) :
    ∃ f : z.Arrow _ _ (a.slotS u e t h) (a.slotS u' e t h'),
      ∀ s, a.VoicesS (a.curlTape e t s j) f := by
  obtain ⟨g, p, legal⟩ := Freight.exists_pilots false (fun _ => ()) b b'
    (inner_stays u.baseS) (inner_stays u'.baseS) (a.tailS e t j)
  let f : z.Arrow _ _ (a.slotS u e t h) (a.slotS u' e t h') := {
    shoot := g
    legal := {
      width := (u.ahead a.split u' j).mono fun _ h => h.2
      supports := Eventually.mono (legal _ (a.tailS_uses e t j)) fun _ h => h () ()
      accepts := .of_forall fun _ => trivial } }
  exact ⟨f, fun _ => a.trimS _ f p (a.rudderS_curl ..)⟩


theorem curlsT (s)
    (j : z.Arrow _ _ (u.cell a.split) (u'.cell a.split))
    (h : a.ShortT u s) (h' : a.ShortT u' s)
    (b : Freight.Ready U F.slots (a.billT u s))
    (b' : Freight.Ready U F.slots (a.billT u' s)) :
    ∃ f : z.Arrow _ _ (a.slotT u e s h) (a.slotT u' e s h'),
      ∀ t, a.VoicesT (a.curlTape e t s j) f := by
  obtain ⟨g, p, legal⟩ := Freight.exists_pilots true (fun _ => ()) b b'
    (inner_stays (u.baseT e)) (inner_stays (u'.baseT e)) (a.tailT e s j)
  let f : z.Arrow _ _ (a.slotT u e s h) (a.slotT u' e s h') := {
    shoot := g
    legal := {
      width := u.baseT_moves e u' a.split j
      supports := Eventually.mono (legal _ (a.tailT_uses e s j)) fun _ h => h () ()
      accepts := .of_forall fun _ => trivial } }
  exact ⟨f, fun _ => a.trimT _ f p (a.rudderT_curl ..)⟩


/-- Cube release and cube Iso on separate slots: grouped here as the
only two freight facts still needed for Sound. -/
structure Engines (U : UFrame I) (M : Machine I) : Prop where
  ready {A B : Finset ℕ} {p : Batch M.N} :
    Disjoint A B → p.Stays U A → Freight.Ready U B p
  iso {A B : Finset ℕ} {p s r : Batch M.N} {v : Grain M.N} (d : Bool) :
    Disjoint A B → p.Stays U A → (Freight.stack s v.box r).Stays U B →
      ∀ᶠ i in U.f, ((Freight.cube d p s v r).fire i).IsIso

omit [Serre.Available] in
private theorem fit {M : Machine I} {p q r : Batch M.N}
    {f : Tape M p q} {b : Latch M q r} (h : b.Inverts U)
    (e : ∀ᶠ i in U.f, (f.fire i).IsIso) :
    ∀ᶠ i in U.f, ((f.seq b.hom).fire i).IsIso := by
  filter_upwards [h.hom_inv.fire, h.inv_hom.fire, e] with i l r ef
  rw [Tape.fire_seq, Tape.fire_id] at l r
  rw [Tape.fire_seq]
  exact ef.seq ⟨_, l, r⟩


variable [Finite σ] [Finite τ] {a}

theorem engine (h : a.Ready) (b : Engines U z.M) : a.Sound where
  bendS := a.bendS_inv
  bendT := a.bendT_inv
  isoS u e t s := fit (a.bendS_inv u e t s)
    (b.iso false a.split (h.billS_stays ..)
      ((h.y.stamp.mul (inner_stays u.baseS)).mul (h.y.still _)))
  isoT u e t s := fit (a.bendT_inv u e t s)
    (b.iso true a.split.symm (h.billT_stays ..)
      ((h.x.stamp.mul (inner_stays (u.baseT e))).mul (h.x.still _)))
  curlS e t j k k' := a.curlsS e t j k k'
    (b.ready a.split (h.billS_stays ..)) (b.ready a.split (h.billS_stays ..))
  curlT e s j k k' := a.curlsT e s j k k'
    (b.ready a.split.symm (h.billT_stays ..)) (b.ready a.split.symm (h.billT_stays ..))
  paysS := a.paysS
  paysT := a.paysT
  ticksS := a.ticksS

end Tusk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
