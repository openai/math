module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.ScreenRide

/-!
# Epic linkage through tiles

Pair an Actual lobby ride and a D ride with common tempos and
names at source and target. The EP linkage persists, thanks to
synchronous tiling, epic compatibility at inclusions, and
cancellation on cofinal inclusions (on the repeated year burst).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

open Travel Travel.Plot

namespace Tyrol

open Alps Alps.Rise

variable {M : Model t hp s l y}
variable {T : Rail M f} {n : ℕ} {x : Rise l y I}

def Joined (M : Model t hp s l y) (x : Rise l y I) (U : UFrame I) (f : Face)
    (e : Bool) (σ : x.Orbit) (r : x.Forms t) (u : x.Disk m) {A : DGCat.{0}}
    (F : A ⟶ ((M.pod U x f r).v (x.ep e σ)).C)
    (G : A ⟶ (x.booth hp s U f u).C) : Prop :=
  F ≫ M.epic U x f r e σ (x.leafPage u) = G ≫ x.echo hp s U f u

variable {e : Bool} {σ : x.Orbit}

abbrev Model.arm (M : Model t hp s l y) (x : Rise l y I) (U : UFrame I) (f : Face)
    (e : Bool) (σ : x.Orbit) (r : x.Forms t) (u : x.Disk m) :=
  M.epic U x f r e σ (x.leafPage u)

abbrev liftIncl (hp : m.Polished) (s : g.Shop) (x : Rise l y I) (U : UFrame I)
    (f : Face) (u v : x.Disk m) :=
  (depot B).incl U (x.years hp s) f u v

namespace Expedition

variable [BareLaw] (h : Expedition T n)
variable {A : DGCat.{0}}

include h

/-- Advance both arms at incl, also reflecting joined if cofinal. -/
lemma joined_step {d d' : Deck U} {r r' : x.Forms t} {u v : x.Disk m}
    (inc : x.Incl t f d r d' r') (k : (x.lobby f U m e).Inc d u d' v)
    (F : A ⟶ ((M.pod U x f r).v (x.ep e σ)).C)
    (G : A ⟶ (x.booth hp s U f u).C) :
    let p := Joined M x U f e σ r u F G
    let q := Joined M x U f e σ r' v (F ≫ T.hop U x r r' _) (G ≫ liftIncl hp s x U f u v)
    (p → q) ∧ (Cofinal d d' → q → p) := by
  have g := inc.src.snow.climate
  have a := g.backstage k.src
  have b := g.backstage k.tgt
  have ag := a.agree_leaf k.agree
  have sub := x.deck_mono inc.sub
  have i := a.incl h.oxygen b inc.sub k.agree
  have j := a.echoed.incl h.oxygen b.echoed sub ag
  let z := (depot B).incl (x.burst U) (x.burstYears hp s) f (x.leafPage u) (x.leafPage v)
  have eq₁ :
      (F ≫ T.hop U x r r' _) ≫ M.arm x U f e σ r' v =
        (F ≫ M.arm x U f e σ r u) ≫ z :=
    (Category.assoc ..).trans ((congrArg (F ≫ ·)
      (h.rail.epic.step inc a.page b.page ag)).trans (Category.assoc ..).symm)
  have law := bareLaw B.N.op .direct
  have eq₂ :
      (G ≫ liftIncl hp s x U f u v) ≫ x.echo hp s U f v =
        (G ≫ x.echo hp s U f u) ≫ z :=
    (Category.assoc ..).trans ((congrArg (G ≫ ·)
      (law.replay.incl (f := x.cabin.fstBurst U) i j).w).trans (Category.assoc ..).symm)
  refine ⟨fun p => eq₁.trans ((congrArg (· ≫ z) p).trans eq₂.symm),?_⟩
  intro co q
  have : IsIso z :=
    law.base.incl_iso j (a.echoed.age h.oxygen) (b.echoed.age h.oxygen)
      sub (x.deck_cofinal co)
  exact (cancel_mono z).mp (eq₁.symm.trans (q.trans eq₂))

variable [Theme.GrowLaw]

/-- Align the Seat with a given Camp. -/
abbrev chair (a : x.Camp U t) (u : x.Disk m) : x.Seat m U :=
  ⟨a.tempo,a.name,u⟩

variable {a b : x.Camp U t} {u v : x.Disk m}
variable {F : A ⟶ ((M.pod U x f a.data).v (x.ep e σ)).C}
variable {G : A ⟶ (x.booth hp s U f u).C}

private lemma joined_tile (g : x.Climate U f)
    {r o} (p : (x.chart U t f).Tile a b r)
    (q : (x.lobby f U m e).Tile (chair a u) (chair b v) o)
    (j : Joined M x U f e σ a.data u F G) :
    Joined M x U f e σ b.data v
      (F ≫ T.ride a b (x.ep e σ))
      (G ≫ x.roll hp s f e (chair a u) (chair b v)) := by
  refine (h.joined_step (g.incl p.inc₂) q.inc₂ _ _).2 ?_ ?_
  · refine ⟨_,Finset.mem_singleton_self (b.card f),fun c hc => ?_⟩
    classical
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact p.step.1
    · exact (Finset.mem_singleton.mp hc) ▸ le_rfl
  · rw [Category.assoc,h.tile g p, Category.assoc,liftIncl,g.tile h.oxygen q]
    exact (h.joined_step (g.incl p.inc₁) q.inc₁ F G).1 j


lemma joined (ha : Dock f a) (hb : Dock f b)
    (hu : x.Backstage m f e {a.card f} u)
    (hv : x.Backstage m f e {b.card f} v)
    (t : a.tempo ≤ b.tempo)
    (j : Joined M x U f e σ a.data u F G) :
    Joined M x U f e σ b.data v
      (F ≫ T.ride a b (x.ep e σ))
      (G ≫ x.roll hp s f e (chair a u) (chair b v)) := by
  have g := ha.snow.climate
  obtain ⟨k,hk,hk'⟩ : ∃ k, a.name ≠ k ∧ k ≠ b.name :=
    ⟨a.name + b.name + 1, by omega, by omega⟩
  obtain ⟨r,_,_,p,p'⟩ := (h.valid g).via_hybrid ha.apt hb.apt t hk hk'
  obtain ⟨w,_,_,q,q'⟩ :=
    (g.lobby h.oxygen e).via_hybrid (x := chair a u) (y := chair b v)
      hu.seat hv.seat t hk hk'
  rw [← h.ride_comp ha (g.dock p.tgt) hb p.step.1 p'.step.1,
    ← g.comp h.oxygen q.src q.tgt q'.tgt q.step.1 q'.step.1,
    ← Category.assoc, ← Category.assoc]
  exact h.joined_tile g p' q' (h.joined_tile g p q j)

end Expedition
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
