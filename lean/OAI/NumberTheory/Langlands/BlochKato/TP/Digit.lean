module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Viaduct.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Swivel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Dose

/-! # Digitization of arch rectangles -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

lemma Scale.Batch.troupeBatch (I : Scale.Batch) : Studio.QBatch I where
  finite _ := inferInstance
  qp := by simpa [Nat.card_eq_fintype_card] using I.small

open Studio Scale Amp
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
variable (U : Zoom T.target) (W : D.Swivel dye) (R : Rates K)
variable (I : Batch)
variable (d : ℕ → (ℕ →₀ Pole K)) (w : HD I K)

namespace Braid

local notation "Z" => TanShift.zoom T U
local notation "A" => Cadre.Swivel.aura W (TanShift.zoom T U)

abbrev troupe := tray I fun n => B.cloud T (d n)

abbrev play := U.Obj (fun n => I n → B.Plot T (d n))

abbrev seats := (T.zoom U).Obj (fun n => I n → (D.tower (d n)).Full)

abbrev seatMap : seats T U I d →ₗ[U.target.R] B.play T U I d :=
  T.spread U I (fun n => B.bass (d n))

abbrev ticket :=
  (T.zoom U).lin fun n => LinearMap.piMap fun _ : I n => (D.tower (d n)).proj (mg n)

abbrev Backdrop := (A).Tableau w (fun n _ => (d n,0))


open Classical in
/-- Meaningful on room ice, high tableau, shining. -/
def digit (x : B.play T U I d) : ((A).dust I).X.W w :=
  if h : (A).Shines R ∧ Backdrop T U W I d w ∧ x ∈ U.ice (B.troupe T I d) room then
    Digit.send (h.1.rubbing I.troupeBatch h.2.1) (U.ice (B.troupe T I d))
      (B.seatMap T U I d) (ticket T U I d) (U.hz _) ⟨x,h.2.2⟩
  else 0

abbrev ascent (e : ℕ → (ℕ →₀ Pole K)) : B.play T U I d →ₗ[U.target.R] B.play T U I e :=
  U.lin fun n => LinearMap.piMap fun _ : I n => B.rise T (d n) (e n)

local notation "temp" => Zoom.ice U (troupe B T I d)
local notation "playdigit" => digit B T U W R I d w

structure Digital (h : (A).Shines R) (t : Backdrop T U W I d w) : Prop where
  surj (y) : ∃ x ∈ temp room, playdigit x = y
  ker {x} : x ∈ temp room → (playdigit x = 0 ↔ x ∈ temp pitch⁻¹)
  zero : playdigit 0 = 0
  add {x y} : x ∈ temp room → y ∈ temp room → playdigit (x+y) = playdigit x + playdigit y
  sub {x y} : x ∈ temp room → y ∈ temp room → playdigit (x-y) = playdigit x - playdigit y
  smul (a : (A).Z.R) {x} : x ∈ temp room → playdigit (a • x) = a • playdigit x
  rise {e w'} : Backdrop T U W I e w' → ∀ (l : w ≤ w') {x}, x ∈ temp room →
    B.digit T U W R I e w' (B.ascent T U I d e x) =
      ((A).dust I).X.Wup l (playdigit x)
  rise_ice {e w'} : Backdrop T U W I e w' → w ≤ w' → ∀ {r x}, x ∈ temp r →
    B.ascent T U I d e x ∈ U.ice (B.troupe T I e) r
  round (x) : ∃ p, B.seatMap T U I d p - x ∈ temp 1
  rep {z x p} : Den z → x ∈ temp room →
    B.seatMap T U I d p - U.hz _ (z * drone) x ∈ temp z.intReal →
    (h.rubbing I.troupeBatch t).Rep z (ticket T U I d p) (playdigit x)
  dose {a : HR} {z : HZ} : QP a → QP (z.intReal - Q.intReal * a) →
    ∀ {x v}, x ∈ temp room →
    (h.rubbing I.troupeBatch t).Rep 1 v (playdigit x) →
    (h.rubbing I.troupeBatch t).Rep Q ((A).T.hz _ z v)
      (playdigit (U.dose (B.troupe T I d) a x))
  sparse {x} : x ∈ temp room →
    (∀ᶠ ω in U.env, ∀ i, i ≠ I.first _ → U.rep x ω i = 0) →
    ∃ v, (h.rubbing I.troupeBatch t).Rep 1 v (playdigit x) ∧
      ∀ᶠ ω in (A).T.env, ∀ i, i ≠ I.first _ → (A).T.rep v ω i = 0
  spread {r} : 1 ≤ r → ∀ p,
    B.seatMap T U I d p ∈ temp r ↔
    (Z).Low (fun n s => {x | ∀ i, x i ∈ (B.bass (d n)).ball s}) r p
  smudge {r} : 1 ≤ r → ∀ v,
    v ∈ ((h.gauge_etch (h.sheet I.troupeBatch t)).ball (A).T).b r ↔
    (A).T.Smudge (fun n s => {x | ∀ i,
      x i ∈ dye.onBox (mg n) (d n) s}) r v

def Performing (h : (A).Shines R) : Prop :=
  ∀ {I d w} (t : Backdrop T U W I d w), B.Digital T U W R I d w h t

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
