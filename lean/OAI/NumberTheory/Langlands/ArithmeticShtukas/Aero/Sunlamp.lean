module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Network
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic

/-!
# Unit swells and clear readings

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

variable {D : Face} {x : Mast e z D c p} {w : p.Point → Qty}

theorem At.plump (h : x.At w)
    (s : Hold.Staffed (f.years I) U z D) (wh : ∀ i, D.White (w i)) :
    x.Plump w := by
  refine ⟨h,fun i => ?_⟩
  rw [← h i]
  exact ⟨_,_,x.finder.focus.wave s (x.eye i) (by rw [h i]; exact wh i)⟩

local notation "O" => f.bare U D z c

/-- The bears needed from the horizontal sensor. -/
def Catches (o : Origin l a) (wide : Qty → Prop) (r : Fleet l U L)
    {J : Pose l → (O).C.ac} (u : ∀ k, Mor (O).seed (J k)) :=
  ∀ k, o.Valid k →
    Bear.Bears (f.years I) U c D z wide (r k) Set.univ (O).root (u k)

theorem At.clear (h : x.At w)
    {wide : Qty → Prop} (wh : ∀ i, wide (w i)) {r : Fleet l U L}
    {J : Pose l → (O).C.ac} {u : ∀ k, Mor (O).seed (J k)}
    (bears : Catches o wide r u) :
    x.Clear w o r u := by
  have good : x.finder.focus.gauge.ink.Good 1 :=
    x.finder.ready.tails.toGood.withView (AF.scales_id _)
  intro i k valid
  have wd := ((O).width_plate (x.eye i).p).trans (h i)
  rw [← wd]
  exact bears k valid good x.finder.ready.chart _ (x.eye i).live
    ((congrArg wide wd).mpr (wh i))

end Mast

theorem full {x : Mast e z t.fx c p} {y : Mast e z t.fy c p} {s : Spectrum p}
    (E : Hold.Estate (f.years I) U z t.fx t.fy t.face)
    (w : s.Wide σ) (wx : x.At s.x) (wy : y.At s.y) :
    Full (t := t) x y s := by
  refine ⟨wx.plump E.left (fun i => (w.x i).1), wy.plump E.right (fun i => (w.y i).1),
    fun i j => ?_⟩
  rw [← wx i,← wy j]
  exact ⟨_,_,x.finder.focus.mul_wave y.finder.focus E (x.eye i) (y.eye j)
    (by rw [wx i]; exact (w.x i).1)
    (by rw [wy j]; exact (w.y j).1)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
