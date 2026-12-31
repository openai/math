module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Par
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Address
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
import OAI.NumberTheory.Langlands.Low.Door.DoorCivil

/-!
# Engraving issued clips
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

open Lander Place Cabinet Supply

abbrev span (e : ℝ) : ℝ := (Cloud.normalize e).val
lemma span_pos (e) : 0 < span e := (Cloud.normalize e).property

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H) (v : t.Valid)

abbrev eastLocker (e : ℝ) := w.plate.win.locker e
abbrev eastStamp (e : ℝ) := m.stamp w.polished.back w.tuned (span_pos e)

variable (t) (x : Host l y)

abbrev locker (e : ℝ) := ((t.here x).window (t.hereBack x)).locker e
omit [QLinear B.N] in
include w in
lemma root_tuned : (t.here x).Tuned g :=
  (t.charter x w.charter).tuned
abbrev stamp (e : ℝ) := (t.here x).stamp (t.hereBack x) (root_tuned t w x) (span_pos e)

open scoped WindowOp

include w in
lemma d_civil : ((t.here x).window (t.hereBack x)).Civil := by
  let := (t.here x).minusQ
  exact ((t.here x).gate (t.hereBack x)).window_civil (t.charter x w.charter).rent.armor_supply

omit [Serre.Available] [Brew] [Blend] in
lemma east_civil : w.plate.win.Civil := by
  let := m.minusQ
  exact (m.gate w.polished.back).window_civil w.rent.armor_supply

abbrev eastGift (e : ℝ) (u : Sigils) :=
  Gift (eastLocker w e).gear (m.wire (g.lib.v u))
abbrev eastCoin (e : ℝ) (u : Sigils) :=
  m.R.Cut (span e) (m.emb (B.wire S u))

omit [Serre.Available] [Brew] [Blend] in
lemma par_east (e : ℝ) (u : Sigils) (c : eastCoin (m := m) (S := S) e u) :
    ∃ a : eastGift w e u,
      a.clip = (eastStamp w e u).sp c ∧ Par (eastLocker w e).shelf a := by
  obtain ⟨k,h⟩ := par_stock ((east_civil w).stock e) ((eastStamp w e u).sp c)
    (w.polished.back.full w.polished.full _ _)
  exact ⟨⟨k,_⟩,rfl,h⟩

omit [Serre.Available] [Brew] [Blend] in
include w in
lemma dirigibles : Balloons m.A.op := by
  let := m.minusQ
  intro F r
  obtain ⟨D,u,n⟩ := ((m.gate w.polished.back).locker_floats (Cloud.normalize 1)
    (E := cell F) r).absorb
  rw [Low.Door.locker_rank] at u
  exact ⟨D,u,n⟩

variable (e : ℝ) (u : Sigils)
abbrev parcel := ((t.here x).emb).op (g.lib.v u)

abbrev dGift (g : Foundry B S) :=
  Vouch (t.back x.1.a) (span_pos e) (parcel (g := g) t x u)
abbrev dCoin := (t.here x).R.Cut (span e) ((t.here x).emb (B.wire S u))
abbrev Shows (c : dCoin t x e u) :=
  (t.here x).R.door.On (span_pos e) c

variable {t}

abbrev Sees (z : x.1.a.Ends x.2.J) (c : dCoin t x e u)
    (cs : x.2.J → eastCoin (m := m) (S := S) e u) :=
  t.Address v x.1.a x.2 z (span_pos e) c cs

variable {x e u}
omit [VelocityKit] [QLinear B.N] in
lemma Shows.sees {c : dCoin t x e u} (h : Shows t x e u c)
    (z : x.1.a.Ends x.2.J) : ∃ cs, Sees v x e u z c cs := by
  obtain ⟨cs, eq⟩ := (t.scene x.1.a x.2).single.onto
    ((t.lap v x.1.a x.2 z).wash (span_pos e) c)
  exact ⟨cs,h,eq.symm⟩

lemma Sees.matches_stamp {z} {c : dCoin t x e u} {cs}
    (h : Sees v x e u z c cs) :
    (t.post v x.1.a x.2 z).Matches (span_pos e)
      (X := parcel (g := g) t x u) ((stamp t w x e u).sp c)
      (fun j => (eastStamp w e u).sp (cs j)) :=
  Timbral.Address.stamp (root_tuned t w x) w.tuned u h

include v in
lemma Shows.on_stamp {c : dCoin t x e u} (h : Shows t x e u c) :
    (station (t.back x.1.a) x.2.V).door.On (span_pos e)
      (X := parcel (g := g) t x u) ((stamp t w x e u).sp c) := by
  obtain ⟨pt, hp⟩ := x.1.a.ae.exists
  obtain ⟨cs, hcs⟩ := h.sees v (fun _ => ⟨pt,hp⟩)
  exact (Sees.matches_stamp w v hcs).on

/-- Static echo of an engraving at all year-endpoints `z`. -/
structure Etched (c : dCoin t x e u) (a : dGift t x e u g)
    (cs : x.1.a.Ends x.2.J → x.2.J → eastCoin (m := m) (S := S) e u)
    (as' : x.1.a.Ends x.2.J → x.2.J → eastGift w e u) : Prop where
  charter : Charter (v.valid _) a
  secured : Secured (v.valid _) a
  clip : a.clip = (stamp t w x e u).sp c
  sees (z) : Sees v x e u z c (cs z)
  shines (z) : Shines (v.valid _) (.id x.2.V) z a (as' z)
  near (z) : NearPar x.2.V (fun _ => (eastLocker w e).shelf) (as' z)
  imprint (z j) : (as' z j).clip = (eastStamp w e u).sp (cs z j)

lemma etch (sep : Display.Separable x.1.a t.pod)
    {c : dCoin t x e u} (h : Shows t x e u c) :
    ∃ a cs as', Etched w v c a cs as' := by
  choose cs sees using h.sees v
  obtain ⟨a,ch,clip⟩ := charter (v.valid _) sep (dirigibles w) w.rent.supply
    (h.on_stamp w v)
  choose ys impr shines near using fun z =>
    ch.offer (z := z) (r := .id x.2.V)
      (w.polished.back.full w.polished.full)
      (ps := fun j => (eastStamp w e u).sp (cs z j))
      (by rw [clip]; exact (sees z).matches_stamp w v)
  exact ⟨a,cs,ys,ch,ch.toSecured,clip,sees,shines,near,impr⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
