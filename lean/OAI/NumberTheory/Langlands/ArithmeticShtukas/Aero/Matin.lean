module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Network
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction

/-!
# Synchronizing an annual auction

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


open scoped Ac

/-- Tape-invariant meal subobjects on a slate are passive. -/
def Clips (a : Slate f U z) : Prop :=
  ∀ V, Untorn V → ∃ D, (f.see U).sub D = a.solo.hom.pull V

/-- Binary precision of an annual pair. -/
structure Frames (a b : Slate f U z) : Prop where
  iso : (a.fuse b).IsIso
  crop (V) : Untorn V → (f.see U).sub (a.crop b V) = (a.fuse b).pull V
  rect (D E P Q) :
    (f.see U).sub D = a.solo.hom.pull (ballot U L a.box P) →
    (f.see U).sub E = b.solo.hom.pull (ballot U L b.box Q) →
    (f.see U).sub (rectKer D E) = (a.fuse b).pull
      (ballot U L _ (rect L a.box b.box P Q))

structure Exposure (t : Stereo.Twin) (U : UFrame I) (z : f.records I) : Prop where
  clip {G : Face} {w} (a : Slate f U z) :
    G = t.fx ∨ G = t.fy →
    UnitSwell (Years.machine (f.years I) z) (z.station U G) w a.box → Clips a
  frames {x y} (a b : Slate f U z) :
    UnitSwell (Years.machine (f.years I) z) (z.station U t.fx) x a.box →
    UnitSwell (Years.machine (f.years I) z) (z.station U t.fy) y b.box →
    UnitSwell (Years.machine (f.years I) z) (z.station U t.face) (x+y) (a.box.mul b.box) →
    Frames a b

namespace Mast

abbrev slate {G : Face} (x : Mast e z G c p) (i : p.Point) : Slate f U z :=
  x.finder.focus.rootSlate (x.eye i)

abbrev sale {G H : Face} (x : Mast e z G c p) (y : Mast e z H c p)
    (r : Recipe U L (Plaque S)) (fee : Qty → Plaque S → ℝ) :
    Deal x.hall y.hall (Plaque S) :=
  auction r (fun w _ _ => fee w) x.mount x.lens x.open_ y.mount y.lens y.open_

variable {x : Mast e z t.fx c p} {y : Mast e z t.fy c p}

lemma sale_ker (r : Recipe U L (Plaque S)) (fee) (i j b) :
    (x.sale y r fee).ker (x.eye i) (y.eye j) b =
      (x.slate i).crop (y.slate j) (r.k ((x.eye i).w + (y.eye j).w) _ b) := by
  change (aid _ ⊗ₐ aid _).pull _ = _
  rw [tMap_aid,Mor.aid_pull]

end Mast

lemma Full.joint_wide {s : Spectrum p} {x : Mast e z t.fx c p} {y : Mast e z t.fy c p}
    (full : Full (t := t) x y s)
    (w : s.Wide σ) (i j) :
    σ.Wide (s.x i + s.y j) := by
  obtain ⟨_,_,g⟩ := full.joint i j
  let nx := (w.x i).1.nonneg
  let ny := (w.y j).1.nonneg
  exact ⟨g.white,
    (w.x i).2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_right (ny _))),
    (w.y j).2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_left (nx _)))⟩

theorem sync {s : Spectrum p} {x : Mast e z t.fx c p} {y : Mast e z t.fy c p}
    {m : Odometer S} {r : Recipe U L (Plaque S)}
    (sun : Exposure t U z)
    (full : Full (t := t) x y s)
    (wide : s.Wide σ)
    (good : Recipe.Good (z.station U t.face) r σ.Wide m.fee) :
    Synced (t := t) x y s m (x.sale y r m.fee) r where
  mass i j := congrArg m.fee (congrArg₂ (· + ·) (full.left.atWidth i) (full.right.atWidth j))
  add i j := by
    obtain ⟨_,_,g⟩ := full.joint i j
    have h := (good.earns (full.joint_wide wide i j) g).mass
    simpa only [one_mul] using h
  left i V hv :=
    (sun.clip (x.slate i) (.inl rfl) (full.left.swell i) V hv).imp fun _ h => shade_eq.mpr h
  right j V hv :=
    (sun.clip (y.slate j) (.inr rfl) (full.right.swell j) V hv).imp fun _ h => shade_eq.mpr h
  joint i j := by
    have f := sun.frames (x.slate i) (y.slate j)
      (full.left.swell i) (full.right.swell j) (full.joint i j)
    refine ⟨shade e.shared.scale f.iso.iso, ?_, ?_⟩
    · exact fun D E P Q hp hq =>
        shade_eq.mpr (f.rect D E P Q (shade_eq.mp hp) (shade_eq.mp hq))
    · intro b
      rw [Mast.sale_ker,full.left.atWidth i,full.right.atWidth j]
      refine shade_eq.mpr (f.crop _ ?_)
      obtain ⟨_,_,g⟩ := full.joint i j
      have w := full.joint_wide wide i j
      exact fun k => good.sends w g w g le_rfl (Filter.Eventually.of_forall fun _ => le_rfl) k b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
