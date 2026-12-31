module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Mast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Focus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Vote

/-!
# Reading and volume on a stencil mast

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair
open PIT Cuisine Tide Supply Anchor
open UV Origin

variable {d : ℕ}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
variable {l : S.Scope q} {a : S.QuakeShape} {o : Origin l a} {B : Blueprint l}
variable {t : Stereo.Twin} {σ : Strait t} {Ω : Plaque S}

open Illum Emission

variable {p : Plate d 0}
variable {f : Starlight} {I : Type} {U : UFrame I}
variable [Serre.Available.{0}] [DG.Db.Law]
variable {e : Spool f U} {z : f.records I} {c : Seal.Mode}

local notation "M" => Years.machine (f.years I) z
local notation "L" => Years.lamp (f.years I) z

set_option backward.isDefEq.lazyProjDelta false

namespace Mast

variable {D : Supply.Face}
local notation "O" => f.bare U D z c

abbrev tray (x : Mast e z D c p) (i : p.Point) := box (x.eye i)

structure Plump (x : Mast e z D c p) (w : p.Point → Qty) : Prop where
  atWidth : x.At w
  swell (i) : UnitSwell M (z.station U D) (w i) (x.tray i)

abbrev cast (x : Mast e z D c p) (i : p.Point) :
    Shade (x.hall.wire (x.eye i)) (meal U L (x.tray i)) :=
  shade e.shared.scale (rice x.finder (x.eye i))

lemma Plump.len {x : Mast e z D c p} {w} (h : x.Plump w) {vol}
    (v : Worthy (z.station U D) L vol)
    (i) : len (f.A U) (x.hall.wire (x.eye i)) = vol (w i) := by
  obtain ⟨_,_,sw⟩ := h.swell i
  exact (x.cast i).len.trans ((v.price sw).trans (one_mul _))

open _root_.CategoryTheory

/-- The pose arrows on this mast read their quotient at each test point. -/
def Clear (x : Mast e z D c p) (w : p.Point → Qty)
    (o : Origin l a) (r : Fleet l U L)
    {J : Pose l → (O).C.ac} (u : ∀ k, Mor (O).seed (J k)) : Prop :=
  let g := x.finder.focus.gauge
  ∀ (i : p.Point) (k : Pose l), o.Valid k →
    let h := x.eye i
    let Z := cut r (w i) (x.tray i) k
    ∃ j : (g.atEye h.p).obj (J k) ≅ g.ink.up.obj Z.quot,
      (g.atEye h.p).map (u k) ≫ j.hom =
        (x.finder.ready.step _ _ h.live).hom ≫ g.ink.up.map Z.proj

lemma Clear.sees {x : Mast e z D c p} {w} {r : Fleet l U L}
    {J : Pose l → (O).C.ac} {u : ∀ k, Mor (O).seed (J k)}
    (h : x.Clear w o r u) {i} (v : Vote o (w i) r (x.cast i))
    {k} (hk : o.Valid k) :
    (x.hall.atom (x.eye i)).Sees (feed x.setup (u k)) (v.sub k) :=
  Aero.sees x.setup (reading x.finder _ (shade_eq.mp (v.valid hk)) (h i k hk))

end Mast

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
