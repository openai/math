module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Echoes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Emit
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Mix

/-!
# Playing a batch of columns: the Archimedean side

Transfer the notes to a zoom. At each varying depth and axis,
the prefix of the transferred column is the combination of these
transferred notes by the column's insertion matrix.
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

abbrev Source := Chorus U I (fun _ => (lamp B T).tame)

variable (desk) in
abbrev sheet (s : ℕ) (k : ℕ → ℕ) := fun n => desk.page s (k n)

def sound (x : Source (B := B) T U I) (s : ℕ) (k : ℕ → ℕ) (l : d) :
    B.play T U I (sheet desk s k) :=
  row U I (fun n => (B.cloud T (desk.page s (k n))).tame.subtype ∘ₗ
    f.tone T act s l (k n)) x

variable {J : Type} [Fintype J] (r : Echo.Radar K J) (y : Bard K d J)

abbrev readout (x : Source (B := B) T U I) (s : ℕ) (k : ℕ → ℕ) :
    desk.Rack B T U I J s k :=
  (desk.concerto B T r).pre s k (row U I (fun _ => f.column T act r y) x)

lemma rep_readout (x : Source (B := B) T U I) (s k) :
    ∀ᶠ ω in U.env, ∀ i,
      U.rep (f.readout T act U I r y x s k) ω i =
        f.column T act r y (U.rep x ω i) s (k (U.idx ω)) := by
  filter_upwards [(desk.concerto B T r).rep_pre
    (row U I (fun _ => f.column T act r y) x) s k,
    rep_row U (fun _ => f.column T act r y) x] with ω v h
  intro i
  exact (v i).trans (by rw [h])

lemma readout_off (x : Source (B := B) T U I) {s} (hs : s ∉ act) (k) :
    f.readout T act U I r y x s k = 0 := by
  apply U.ext
  filter_upwards [f.rep_readout T act U I r y x s k,
    U.rep_zero (X := fun n => I n → desk.Loft B T J s (k n))] with ω v h
  funext i
  rw [v, f.column_off T act r y _ hs, h]
  rfl

lemma readout_decant (x : Source (B := B) T U I) (s k) (j) :
    U.decant I J _ (f.readout T act U I r y x s k) j =
      ∑ i, U.dose (B.troupe T I (sheet desk s k)) (uf.std (y.ins j i))
        (f.sound T act U I x s k (y.mark i)) := by
  apply U.ext
  filter_upwards [U.rep_decant I J _ (f.readout T act U I r y x s k),
    f.rep_readout T act U I r y x s k,
    rep_sum_dose U I _ (y.ins j) (fun i n => f.tone T act s (y.mark i) (k n)) x]
    with ω h v e
  funext u
  rw [h]
  exact (congrFun (v u) j).trans ((f.column_apply ..).trans (e u).symm)

lemma readout_low {x : Source (B := B) T U I} {s k}
    (hx : ∀ l, f.sound T act U I x s k l ∈ U.ice (B.troupe T I (sheet desk s k)) room) :
    f.readout T act U I r y x s k ∈ U.ice (desk.rack B T I J s k) room := by
  refine (U.decant_ice I J (fun n => B.cloud T (desk.page s (k n))) room _).mp (fun j => ?_)
  rw [readout_decant]
  exact Submodule.sum_mem _ (fun i _ => fixed_ice U _ (hx _) _)

end Flight
end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
