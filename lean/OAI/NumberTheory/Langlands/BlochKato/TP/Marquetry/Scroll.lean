module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Cut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Pavilion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gap
import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Carriage
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Loft

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Carving
/-! Lenses from the coat, realizing Gallery stock. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open ENV Local

section

variable (F : Festival A p I) (b : Board)

/-- Lens radii per level. -/
def rate (l : Layer) : ℝ :=
  F.coat.c * (Shader.ofKit F.kit).radius (low b l) (high b l) * Real.log p

def loupe (x : ℕ) (l : Layer) (n : ℕ) :
    Lens (((A.spools.warp p).pow I).F n) (((yard F b).warp x l).F n) where
  rad := boost K x (primeHole p) (rate F b l * n)
  e := timer p (tack K x)
  b := F.coat.cost (low b l) (high b l) n
  probe := F.coat.probe x _ _ n
  eqn := by
    rw [timer_apply, Spot.tick_apply, Spot.pin_top]
    unfold rate Coat.cost Shader.cost
    rw [mul_right_comm]
    rfl

theorem rate_glass : rate F b glass = 0 := by
  simp [rate,low,high,Shader.radius_zero]

theorem step (h : b.Ready) {l m} (s : Step l m) :
    (Shader.ofKit F.kit).Step (low b l) (high b l) (low b m) (high b m) := by
  cases s with
  | rise => exact ⟨fun _ => h.aPos.le, fun _ => le_rfl⟩
  | fall => exact ⟨fun _ => le_rfl, fun _ => h.cPos.le⟩
  | restore => exact ⟨fun _ => h.a_lt_C.le, fun _ => le_rfl⟩
  | climb => exact ⟨fun _ => h.c_lt_B.le, fun _ => le_rfl⟩

end

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {T : Tablet K A.E.R} (C : Canvas A p T)
  {F : Festival A p I} (H : F.Hyp) (b : Board)

open Armor

def stampTable (n : ℕ) (σ : (H.sound.banner n).G) : Matrix I I ℤ :=
  (chip n (F.ρ (((H.sound.banner n).surjective_proj σ).choose))).map
    fun z => (z.val : ℤ)

def hall : Gallery (yard F b) T where
  F := A.spools.warp p
  G := (A.spools.warp p).pow I
  S := (A.spools.warp p).powSpokes I
  B := C.reader
  L := loupe F b
  P := H.sound.banner
  Z := stampTable H

theorem palette : (hall C H b).Palette F.ρ := by
  intro n σ i j
  change chip n (F.ρ σ) i j = ↑(stampTable H n ((H.sound.banner n).proj σ) i j)
  rw [stampTable, Matrix.map_apply, H.sound.through n
    (((H.sound.banner n).surjective_proj ((H.sound.banner n).proj σ)).choose_spec)]
  simp

theorem clear : (hall C H b).Glass := by
  intro x n
  change boost K x _ (rate F b glass * n) = 0
  simp [rate_glass,boost]

include H in
theorem rate_nonneg (l) : 0 ≤ rate F b l :=
  mul_nonneg (mul_nonneg H.seated.pos.le (Shader.radius_nonneg ..))
    Ray.logFact.out.le

theorem stock (h : b.Ready) : (hall C H b).Stock where
  planed x l := by
    have o := H.seated.ok x (low b l) (high b l)
    have v := H.vital x (low b l) (high b l)
    exact ⟨o.good, fun n => (v.at_m n).imp fun _ k => k.1,
      v.flat, ⟨_,rate_nonneg H b l, fun _ => rfl⟩, o.peekAt _⟩
  mirror x _ _ s n := by
    have m := H.seated.raise x (step F b h s) n
    exact m

end Carving

section Scroll
/-! Westward travel authentication via Coat/Crew. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

theorem plain_tack (x : ℕ) (a : Pin) : Plain (tack K x a) :=
  ⟨Finsupp.single x (Pole.pin K a),rfl⟩

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {T : Tablet K A.E.R} (C : Canvas A p T)
  {F : Festival A p I} (H : F.Hyp) (b : Board)

theorem onward {d u} (cost : b.Priced F.coat F.J F.S d u)
    (e : Edge F.J) (r : (yard F b).Neat e) (n) :
    (hall C H b).Onward (e := e) r n d u := by
  have neat : Armor.Neat (b.ribbon K e) := ⟨_,_,_,(cost e).sash⟩
  obtain ⟨a,ha,V,t⟩ := H.orchestra.stamp n (cost e).ne neat
  have move := H.seated.move (cost e) (ENV.tariff_nonneg ha zero_le_one) t
  intro σ
  have g := tone_tinted (s := (yard F b).splint e r) V t
    ((hall C H b).P n) ((hall C H b).Z n) (palette C H b n) σ
  have plain : Plain (ENV.tariff K F.S a e.x 1) := plain_tack _ _
  exact ⟨_,V,plain,g,move⟩

theorem elite (n) : ((hall C H b).F.F n).Elite :=
  H.ready.elite _

theorem law (fine : b.Fine) {D w t t'} (le : t ≤ t')
    (trip : LongTrip ((yard F b).r D) (F.pass b) w t t') (n) (hne : w ≠ arch)
    (cool : (F.bench b D).Cool (F.pass b)) :
    ∀ᶠ s in atTop, (hall C H b).StampLaw D w t t' le n s ∧
      ∀ e, Carriage ((hall C H b).veneer n) (T.j n) ((yard F b).r D) w t t' s e := by
  have cost := H.priced fine trip.hot
  have r (e) : (yard F b).Neat e := by
    have neat : Armor.Neat (b.ribbon K e) := ⟨_,_,_,(cost e).sash⟩
    exact ⟨neat.nonneg, neat.compact⟩
  have a := stock C H b fine.toReady
  have i := elite C H b n
  have hot (e) := onward C H b cost e (r e) n
  have wide (e) := onward C H b (H.priced fine trip.wide) e (r e) n
  have stake (e) := onward C H b (H.priced fine trip.stake) e (r e) n
  apply (Gallery.law (hall C H b) D w t t' le n r a i ⟨hot,wide⟩ hne).and
  have bij : ClearTail (F.bench b D) n :=
    fun _ _ => H.off_jump (b:=b) D cool.ready.c_lt_B.le _ _ _ _ (by intro e; cases e) n
  apply eventually_all.mpr
  intro e
  exact Gallery.carriage (hall C H b) D (r e) w hne n a i
    cool bij t t' (wide e) (hot e) (stake e)

end Scroll

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
