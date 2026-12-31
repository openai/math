module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Grade

/-!
# Placing a tile at finite thickness

For a cell in a band, test vanishing on the cell in the reduction
window after crossing from a common root slot of sufficient
thickness. Primal representative of placing the corresponding
dual part into the dual root. The role of the large-width geometry
of `Track` is not limited to asymptotic calculations: it records
these cuts of a fixed slot exactly (at the evaluation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open RowGeometry Arith Profile
open scoped Ac
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}

variable {B C : Box L} {u w a b c d : ℝ}

/-- A cell test at thickness `u`, placed into a root box `B`. -/
def mount (l : t.Label G) (p : Nat.Primes) (B : Box L) (w a b : ℝ)
    (U : Tile G L) (u : ℝ) : t.SlotCut p B w a b :=
  if hu : 0 < u then
    let C : Box L := ⟨U.band, u, hu⟩
    (t.cross p B C w a b).pull (l.spSlotK p C w a b (U.cell.layer u))
  else ⊤

/-- The target band is on a nonnegative step from the root. -/
def Ahead (p : Nat.Primes) (B : Box L) (I : FBand L) : Prop :=
  ∃ j : ℕ, I = B.band.shift (j * logPrime p)

lemma Ahead.start {I : FBand L} (band : B.band = I) : Ahead p B I :=
  ⟨0, by rw [Nat.cast_zero, zero_mul, FBand.shift_zero, band]⟩

lemma Ahead.shift {I : FBand L} (g : Ahead p B I) (s : Stride p) :
    Ahead p B (I.shift s.time) := by
  obtain ⟨j, rfl⟩ := g
  exact ⟨j + s.n, by rw [← FBand.shift_add, Stride.time, Nat.cast_add, add_mul]⟩

lemma Ahead.cross (g : Ahead p B C.band) (ab : a ≤ b)
    (deep : C.age + (b-a) / (logPrime p * B.band.lower) < B.age) :
    ∃ j : ℤ, Cross p j B C a b := by
  obtain ⟨j, eq⟩ := g
  have dpos := mul_pos (logPrime_pos p) B.band.lower_pos
  refine ⟨j, ?_, ?_, ab, ?_⟩
  · rw [eq, Int.cast_natCast]
  · exact lt_of_le_of_lt (le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr ab) dpos.le)) deep
  · have low : B.band.lower ≤ C.band.lower := by
      rw [eq, FBand.lower, FBand.lower]
      exact Real.exp_le_exp.mpr (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (logPrime_pos p).le))
    rw [crossDepth, min_eq_left low, mul_assoc, ← div_le_iff₀ dpos]
    linarith

namespace Track

open Filter

variable [LengthComplete R.G] [EvalRank] (r : Track l h e) (k : Balloon t p)
variable {U : Tile G L}

lemma shown_test {j : ℤ} (z : Cross p j B C a b)
    {f : Profile G} (fit : f ≤ C.profile) (dt : b-a = d) :
    r.Shown k dt
      ((t.cross p B C w a b).pull (l.spSlotK p C w a b f)) (r.panel d f) := by
  apply (r.stamp_panel d f).cong
  filter_upwards [r.late w,r.late 0] with n wn h0
  have sq : t.cross p B C w a b ≫ₐ t.radSR p k.q C w (r.w n) a b =
      t.radSR p k.q B w (r.w n) a b ≫ₐ t.cross p B C (r.w n) a b :=
    (k.ht.radS_cross k.hp k.hq z wn).symm
  have push : (t.radSR p k.q C w (r.w n) a b).push (l.spSlotK p C w a b f) =
      l.spSlotK p C (r.w n) a b f := by
    rw [← r.val.slot_rad_pull k.hq k.ne C wn, (k.iso wn).epic.push_pull]
  have comp : ((P.place p).reduce a b).map (t.ev B (r.w n)) ≫ₐ t.cross p B C (r.w n) a b =
      t.evR p C (r.w n) a b := k.ht.ev_cross k.hp z h0
  rw [Balloon.up, k.pull_of_square wn wn sq, push,
    ← (P.place p).translate_pull _ (t.ev B (r.w n)), ← Mor.seq_pull, comp,
    ← r.val.actual_fit h0 a b fit, r.val.translate_actual h0]

lemma shown_mount (g : Ahead p B U.band) (u0 : 0 ≤ u) (ab : a ≤ b)
    (deep : u + (b-a) / (logPrime p * B.band.lower) < B.age) :
    r.Shown k (show b-a = _ from rfl)
      (l.mount p B w a b U u) ((r.tile U).rect u (b-a)) := by
  unfold mount
  split
  next hu =>
    let C : Box L := ⟨U.band, u, hu⟩
    obtain ⟨j, z⟩ := g.cross (C := C) ab deep
    have fit : U.cell.layer u ≤ C.profile := by
      change _ ≤ slab U.band.lo U.band.hi u
      rw [← strip_layer]
      exact Cell.layer_mono U.fits le_rfl
    exact r.shown_test k z fit rfl
  next hu =>
    rw [le_antisymm (not_lt.mp hu) u0, (r.tile U).age_zero (sub_nonneg.mpr ab)]
    exact r.shown_top k rfl

end Track

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
