module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Visitor


public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Replay

/-!
# Reduction of Thaw to one Year stove plus reindexing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Lander Place Cabinet Supply Emission Chief FieldSetup.Scope
set_option linter.unusedSectionVars false
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} {U : UFrame I}
    {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f r : Face}

variable (t P ω f r)
    (c : I → Cabin) (e : I → ℝ) (W : ℝ) (d : Deck U) (n : (t.theme (rows z c)).Records)

structure Lodge : Prop extends Camp t w L z P ω f r c e W d where
  ok : (t.patch (rows z c)).OK d n
  tray (i) : (n i).tray = d.tray i

def till (lit : (run t s z c e W).Lit) :
    Coffer (run t s z c e W) n U r L.O where
  lit := lit
  d := d
  rate i := (B.fuel S).rates z.v.base.sched (d.tray i)
  W := W
  paint := L.paint z.v.base r
  prices A i := goods t w L (rows z c i) (e i) (aim n i A) A.slots

def Warmed := ∃ lit, (till t w L z r c e W d n lit).Stove

def Oven : Prop :=
  ∀ {Z σ} {L : Legend l y Z σ} {z f r} {I : Type} {U : UFrame I}
    {c e W} {d : Deck U} {n}, Lodge t w L z P ω f r c e W d n → Warmed t w L z r c e W d n


namespace Lodge
variable {t w L z P ω f r c e W d n}
variable (h : Lodge t w L z P ω f r c e W d n)
include h

lemma worth {lit} (k : Kiosk t g z L c e)
    (pay : ∀ i, (d.epoch.inn i).CI → ∀ A, Episode t w L z (d.epoch.inn i) (zoom d) A P ω f →
      Clear w L z (d.epoch.inn i) c e (zoom d) A k) :
    (till t w L z r c e W d n lit).TrueWorth k := by
  filter_upwards [h.season.episodes h.req.slots h.req.under] with i ep A ok fee live
  have good := pay i ep.1 A (ep.2 A ok)
  rw [← zoom_eq _ _ h.tray] at good
  change L.O.Live (L.paint z.v.base r (A.dyes r)) fee at live
  rw [L.paint_width (f := r) _ ok.face] at live
  exact good fee live


lemma earned [PrintingKit] {lit} (stove : (till t w L z r c e W d n lit).Stove)
    (k : Kiosk t g z L c e) (hedged : (till t w L z r c e W d n lit).Hedged k)
    (pay : ∀ i, (d.epoch.inn i).CI → ∀ A, Episode t w L z (d.epoch.inn i) (zoom d) A P ω f →
      Clear w L z (d.epoch.inn i) c e (zoom d) A k) :
    Earned (r := run t s z c e W) k (till t w L z r c e W d n lit).period := by
  obtain ⟨_,b⟩ := (till t w L z r c e W d n lit).backed _ hedged (h.worth k pay)
  exact (Coffer.trusted stove.good stove.single stove.flat
    (fun i => (d_civil t w (rows z c i)).rank _) b).earned

end Lodge

open Pillar PIT
variable [PrintingKit] [PeriodKit] [SpringKit]
variable {t w L z P ω f r c e W d n}
variable (oven : Oven (y := y) t w P ω) (recycle : Recycling (y := y) t w P ω)
include oven recycle


lemma Lodge.earnings (h : Lodge t w L z P ω f r c e W d n)
    {β : Pouch t w L} {v : t.Valid} (hv : β.Valid v) :
    (β.chief z).Earnings s c e W d v r n := by
  obtain ⟨lit,stove⟩ := oven h
  refine ⟨lit, stove.operating, ?_, fun c' j => ?_, fun {e'} _ le => ?_⟩
  · exact h.earned stove _ (hv.hedged z c e W d r n lit)
      fun _ _ _ ep => ep.clear c e hv
  · exact h.earned stove _ (hv.recore z c e W d r n lit c' j)
      fun _ _ _ ep => recycle ep hv c c' j e
  · exact h.earned stove _ (hv.narrow z c e W d r n lit e' le)
      fun _ _ _ ep => ep.clear_reduced c e hv e' le

variable (pack : Pack w P ω)
include pack

lemma Season.agrees (h : Season t w L z P ω f)
    {β : Pouch t w L} {v : t.Valid} (hv : β.Valid v) :
    (β.chief z).Agrees w v f where
  toStatic := hv.static z
  year req ok tray :=
    Lodge.earnings oven recycle ⟨⟨h,pack,req⟩,ok,tray⟩ hv
  ep req ok tray back :=
    Camp.visit_earnings ⟨h,pack,req⟩ hv ok tray back
  localYear atT booked wide covers slots tray :=
    FireYear.native ⟨h,pack,atT,wide,booked,covers,slots,tray⟩ hv


theorem launch_market (h : Thaw w t P ω y) :
    Market w h.gold.valid P y := by
  intro Z σ z L zone mix
  obtain ⟨β,hv⟩ := Pouch.exists_valid w h.gold.valid L h.sep
  exact ⟨β.chief z, fun slots islet mild =>
    Season.agrees oven recycle pack ⟨h,mild,islet,slots,zone,mix⟩ hv⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
