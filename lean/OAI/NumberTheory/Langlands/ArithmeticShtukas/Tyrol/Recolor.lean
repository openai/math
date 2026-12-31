module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TyrolExcursion

/-! # Recoloring a ride -/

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

variable {k : Cabin}

abbrev Model.draw (M : Model t hp s l y) (ρ : k.Reindex x.cabin) (a : x.Camp U t) :
    (x.recore k).Camp U t :=
  ⟨a.tempo,a.name,M.paint x ρ a.data⟩

abbrev Model.swing (M : Model t hp s l y) (U : UFrame I)
    (x : Rise l y I) (f : Face) (ρ : k.Reindex x.cabin) (r : x.Forms t)
    (α : x.Reads) (β : (x.recore k).Reads) :=
  M.recore U x f ρ r (M.paint x ρ r) α β

namespace Expedition
variable (h : Expedition T n) {ρ : k.Reindex x.cabin} {a b : x.Camp U t}
include h

lemma draw (ρ : k.Reindex x.cabin) (p : Dock f a) : Dock f (M.draw ρ a) :=
  h.paint.port p ρ

lemma draw_tile (ρ : k.Reindex x.cabin) (g : x.Climate U f)
    {r} (p : (x.chart U t f).Tile a b r) :
    ((x.recore k).chart U t f).Tile (M.draw ρ a) (M.draw ρ b) (M.paint x ρ r) :=
  let i := h.paint.incl (g.incl p.inc₁) ρ
  let j := h.paint.incl (g.incl p.inc₂) ρ
  ⟨⟨i.src.station,j.src.station,p.step,p.ne⟩,
    i.tgt.station,i.agree,j.agree⟩


variable [Theme.GrowLaw]
variable {α : x.Reads} {β : (x.recore k).Reads} (swing : Policy.Recore ρ α β)
include swing

private lemma tile_swing (g : x.Climate U f)
    {r} (p : (x.chart U t f).Tile a b r) :
    T.ride a b α ≫ M.swing U x f ρ b.data α β =
      M.swing U x f ρ a.data α β ≫ T.ride (M.draw ρ a) (M.draw ρ b) β :=
  let i := g.incl p.inc₁
  let j := g.incl p.inc₂
  ((h.track g α).square (h.track (g.recore k) β) p (h.draw_tile ρ g p)
    (M.swing U x f ρ r α β)
    ⟨h.rail.recore.step i (h.paint.incl i ρ) rfl rfl swing⟩
    ⟨h.rail.recore.step j (h.paint.incl j ρ) rfl rfl swing⟩).w

lemma ride_swing (ha : Dock f a) (hb : Dock f b)
    (t : a.tempo ≤ b.tempo) :
    T.ride a b α ≫ M.swing U x f ρ b.data α β =
      M.swing U x f ρ a.data α β ≫ T.ride (M.draw ρ a) (M.draw ρ b) β := by
  have g := ha.snow.climate
  obtain ⟨c,_,_,p,q⟩ := (h.valid g).via ha.apt hb.apt t
  have hc := g.dock p.tgt
  rw [← h.ride_comp ha hc hb p.step.1 q.step.1, Category.assoc,
    h.tile_swing swing g q, ← Category.assoc,h.tile_swing swing g p,
    Category.assoc,h.ride_comp (h.draw ρ ha) (h.draw ρ hc) (h.draw ρ hb) p.step.1 q.step.1]

end Expedition
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
