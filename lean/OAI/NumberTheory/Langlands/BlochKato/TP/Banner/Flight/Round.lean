module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flight.Play
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flies.Align

/-!
# Playing a batch of columns: page representative

For an active axis, use the rounding of the lamp input to represent
all page digits of the transferred notes, at a large amplitude.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open _root_.Filter Amp

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment}
variable {B : Braid D dye} {desk : Desk K} {d : Type}

open Scale
open scoped TargetRingTC
variable {epochIndex : Unit} [epoch : Epoch epochIndex]

namespace Flight

variable (f : Flight B desk d) (T : TanShift D.E) (act : Finset ℕ)
variable (U : Zoom T.target) (I : Batch)
variable {W : D.Swivel dye} {R : Rates K}

-- Lamp seats (scalar analogue of `Braid.seats`).
abbrev Mat := Chorus (T.zoom U) I (fun _ => (D.piano 0).Full)

variable (B) in
def Rounded (x : Source (B := B) T U I) (p : Mat T U I) : Prop :=
  T.spread U I (fun _ => B.alto 0) p - U.hz _ drone (input (lamp B T) U I x) ∈
    U.ice (tray I fun _ => lamp B T) 1

variable {T U I}
variable {sh : (W.aura (T.zoom U)).Shines R}
variable {s : ℕ} {k : ℕ → ℕ}
variable {tf : Braid.Backdrop T U W I (sheet desk s k) (desk.Page I s k)}

lemma represented (ok : B.Digital T U W R I _ _ sh tf)
    (hs : s ∈ act) (hk : swift k)
    {a : ℕ → ℕ} {z : HZ} (ha : uf.cls (fun n => (a n : ℤ)) = z)
    (den : Den z) (hz : topCut ≤ z.intReal)
    {x : Source (B := B) T U I}
    (hx : input (lamp B T) U I x ∈ U.ice (tray I fun _ => lamp B T) room)
    {p : Mat T U I} (hp : Rounded B T U I x p) (l : d) :
    f.sound T act U I x s k l ∈ U.ice (B.troupe T I (sheet desk s k)) room ∧
      (sh.rubbing I.troupeBatch tf).Rep z
        (Braid.ticket T U I (sheet desk s k)
          (row (T.zoom U) I (fun n => f.op s l (k n) (a n)) p))
        (B.digit T U W R I (sheet desk s k) (desk.Page I s k)
          (f.sound T act U I x s k l)) := by
  refine (f.flies s l).align (y := f.sound T act U I x s k l) T U I
    (fun _ => by rw [B.bass_C, B.alto_C]) (POL.qp hk) ha hz hx ?_ hp
    |>.elim (fun u v => ⟨u, ok.rep den u v⟩)
  unfold sound input
  filter_upwards [rep_row U (fun _ => (lamp B T).tame.subtype) x, rep_row U
    (fun n => (B.cloud T (desk.page s (k n))).tame.subtype ∘ₗ f.tone T act s l (k n)) x]
    with ω v w
  intro i
  rw [v,w, LinearMap.comp_apply, tone, ite_eq_left hs]
  exact ⟨(U.rep x ω i).property, rfl⟩

end Flight
end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
