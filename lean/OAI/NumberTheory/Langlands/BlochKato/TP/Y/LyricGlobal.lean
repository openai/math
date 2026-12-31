module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Roster.LyricRoster
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Balcony
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pitch
import OAI.NumberTheory.Langlands.BlochKato.TP.MixOps

/-!
# Mixed reply with charge before extra scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {W : World (Chart.little K) w χ.weight}
variable {ι : Type} [Fintype ι] (r : Roster ι χ.weight)

def Pitched (e : Profile K) (u : ℝ) : Prop :=
  ∀ z, 0 < e z →
    chord χ (r.a • r.b • r.p) (-(r.a • ∑ i, r.c i • r.q i)) z ≤ u

def Soloist (L : Rail R w z) (car : Carol W M z) (l : dial W M) :=
  Chorus R W (L.turn car (r.mixed M)) L.e L.D (fun k => offer W.B W.E k l.val)

namespace Scene
variable [NeZero M] (h : Scene R W) (L : Rail R w z) (car : Carol W M z) {u : ℝ}
include h

-- Note binder order: r before h
private theorem lyric_charge (hu : 0 ≤ u) (fit : Pitched r L.e u) :
    4 * lyricSurcharge χ (L.turn car (r.mixed M)) M L.e ≤
      8 * (1 + Real.log M) * L.e.mass * u := by
  let g := L.turn car (r.mixed M)
  have mp : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have pos : 0 < (M:ℝ)^2 := by positivity
  have gp (i) (hi : 0 < L.e i) : chord χ g.u g.v i ≤ u / (M:ℝ)^2 := by
    rw [le_div_iff₀' pos,← chord_scale]
    change chord χ (M • (r.mixed M).1) (M • (r.mixed M).2) i ≤ u
    rw [r.scale_x,r.scale_y]
    exact fit i hi

  have bound := h.sound.charge_le gp
  have lg : 0 ≤ Real.log M :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ M from NeZero.pos M))
  have mass : 0 ≤ L.e.mass := MeasureTheory.integral_nonneg L.e.nonneg
  rw [lyricSurcharge,J.nat_card,Nat.cast_pow,Real.log_pow]
  calc
    _ ≤ 4 * ((M:ℝ)^2 * ((2:ℕ)*Real.log M) * (L.e.mass * (u / (M:ℝ)^2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left bound (by positivity)) (by norm_num)
    _ = 8 * Real.log M * L.e.mass * u := by
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      gcongr
      linarith

variable [RadAPI]

theorem lyric_global (hu : 0 ≤ u) (fit : Pitched r L.e u) (l : dial W M) :
    W.E.Force (8 * (1 + Real.log M) * L.e.mass * u) fun m =>
      ∃ G, Soloist r L car (m • l) G := by
  have hc := W.excellent.radial.closed
  have pay := h.chorus (L.duet car (r.mixed M)) car.paint L.fair L.deck L.wide
    (fun k => offer W.B W.E k l.val)
    (fun k => Budget.slot_mono hc L.nn (offer_mem W.E hc k l.property))
  apply (pay.mono (h.lyric_charge r L car hu fit)).imp
  rintro m ⟨G,hG⟩
  refine ⟨G,?_⟩
  have eq : (fun k => offer W.B W.E k (m • l).val) = (fun k => m • offer W.B W.E k l.val) := by
    funext k
    exact map_smul (offer W.B W.E k) (Point.R.gen m) l.val
  rw [Soloist,eq]
  exact hG

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
