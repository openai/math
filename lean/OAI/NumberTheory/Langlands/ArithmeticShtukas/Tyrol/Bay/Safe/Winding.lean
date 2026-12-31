module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TyrolExcursion
public import OAI.NumberTheory.Langlands.Credit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Through the tiles

On a steady island, roll through one whole ride. For our heights
we dip down at the start to a height low enough for both tiles.
Then rise for the exact height at destination. All this will be used
for a wage comparison through the composite movement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}

open Travel Travel.Plot

namespace Bay.Safe

variable {z : Island l y} {c : Cabin}
variable {Y : Bay M Q z} {μ : Mist l y t}
variable {i j k : (steady z c I).Camp U t}
variable (a : Y.Safe μ T n)

include a

open scoped Classical in
private lemma dip {r r' P R}
    (x : ((steady z c I).chart U t f).Tile i k r)
    (y : ((steady z c I).chart U t f).Tile k j r')
    (u : (steady z c I).TallPort μ f {i.card f} i.data P)
    (v : (steady z c I).TallPort μ f {j.card f} j.data R) :
    ∃ H, H ≤ P ∧ H ≤ R ∧
      (steady z c I).TallPort μ f {i.card f} i.data H ∧
      (steady z c I).TallPort μ f {i.card f,k.card f} r H ∧
      (steady z c I).TallPort μ f {k.card f} k.data H ∧
      (steady z c I).TallPort μ f {k.card f,j.card f} r' H ∧
      (steady z c I).TallPort μ f {j.card f} j.data H := by
  let d : Deck U := {i.card f,k.card f}
  let e : Deck U := {k.card f,j.card f}
  have g := a.climate c U
  have kd := g.incl x.inc₂
  have je := g.incl y.inc₂

  -- Make three nested choices below both endpoints' heights.
  have limit : Tendsto (fun i => min (P i) (R i)) U.f atTop :=
    tendsto_atTop.2 fun z =>
      ((tendsto_atTop.1 u.high.deep z).and (tendsto_atTop.1 v.high.deep z)).mono
        fun _ h => le_min h.1 h.2
  obtain ⟨K,s,-,kpr⟩ := Calm.below_gust a.oxygen a.calm kd.src limit
    (fun i => le_min (u.high.tall i) (v.high.tall i))
  obtain ⟨E,t,-,ek⟩ := Calm.below_gust a.oxygen a.calm je.tgt s.high.deep s.high.tall
  obtain ⟨H,w,-,he⟩ := Calm.below_gust a.oxygen a.calm kd.tgt t.high.deep t.high.tall
  have hk := he.trans ek
  have hp : H ≤ P := (hk.trans kpr).trans (fun _ => min_le_left ..)
  have hr : H ≤ R := (hk.trans kpr).trans (fun _ => min_le_right ..)
  -- The first tile epoch controls the second.
  have dk : d.epoch ≤ (k.card f).tempo.regime.lo := w.valid.epoch_le (by simp)
  have de : d.epoch ≤ e.epoch := by
    have m : e.first ∈ e := t.valid.first_mem t.nonempty
    change d.epoch ≤ e.first.tempo.regime.lo
    rcases Finset.mem_insert.mp m with h|h
    · rw [h]
      exact dk
    rw [Finset.mem_singleton.mp h]
    exact dk.trans (Tick.lo_le y.step.1.2)
  have high : (steady z c I).base.High U e H :=
    ⟨w.high.tall,w.high.deep,w.high.frozen.mono de⟩
  exact ⟨H,hp,hr,
    u.lower (w.high.sub w.valid (g.incl x.inc₁).sub u.nonempty) hp,
    w,
    s.lower (w.high.sub w.valid kd.sub s.nonempty) hk,
    t.lower high he,
    v.lower (high.sub t.valid je.sub v.nonempty) hr⟩

variable [Theme.GrowLaw]
variable (h : Expedition T n) {W : ThroughWheel Q n} (roll : Y.Rolls μ T W)
include h roll

open scoped Classical in
private lemma across {r H}
    (x : ((steady z c I).chart U t f).Tile i j r)
    (u : (steady z c I).TallPort μ f {i.card f} i.data H)
    (b : (steady z c I).TallPort μ f {i.card f,j.card f} r H)
    (v : (steady z c I).TallPort μ f {j.card f} j.data H)
    (α) :
    W.rel (Y.stall U c i.data H {i.card f} α) (Y.stall U c j.data H {j.card f} α)
      (T.ride i j α) := by
  have g := a.climate c U
  have := h.iso g x α
  have e : T.ride i j α = T.hop U _ i.data r α ≫ inv (T.hop U _ j.data r α) :=
    (h.track g α).tile_factor x
  have cu := a.cert u α
  have cb := a.cert b α
  have cv := a.cert v α
  rw [e]
  exact W.comp cu cb cv (roll.hop (g.incl x.inc₁) u b cu cb).1
    ((roll.hop (g.incl x.inc₂) v b cv cb).2 (Expedition.tile_cofinal x))

lemma through_ride {P R}
    (u : (steady z c I).TallPort μ f {i.card f} i.data P)
    (v : (steady z c I).TallPort μ f {j.card f} j.data R)
    (le : i.tempo ≤ j.tempo) :
    T.Rides i j ∧ ∀ α,
      W.rel (Y.stall U c i.data P {i.card f} α) (Y.stall U c j.data R {j.card f} α)
        (T.ride i j α) := by
  have m : Dock f i := u.toPort
  have b : Dock f j := v.toPort
  obtain ⟨k,_,_,x,y⟩ := (h.valid (a.climate c U)).via m.apt b.apt le
  obtain ⟨H,hp,hr,ui,ux,uk,uy,uj⟩ := a.dip x y u v
  refine ⟨h.rides_via m b x y,fun α => ?_⟩
  have cu := a.cert u α
  have cv := a.cert v α
  have ci := a.cert ui α
  have ck := a.cert uk α
  have cj := a.cert uj α
  have mid := W.comp ci ck cj
    (a.across h roll x ui ux uk α)
    (a.across h roll y uk uy uj α)
  rw [h.ride_comp m uk.toPort b x.step.1 y.step.1] at mid
  simpa only [Category.id_comp,Category.comp_id] using W.comp cu ci cv
    (roll.height ui u hp ci cu).2
    (W.comp ci cj cv mid (roll.height uj v hr cj cv).1)

end Bay.Safe
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
