module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Sheet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Bisect
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Tiles for computing a row

Spatial tiles index families of flags and panels. A tile consists of
a Borel cell (may mix time with labels) and enclosing band;
we can subdivide further along the band direction and use bisection.
A stride is any positive number of periods.
-/

@[expose] public section
noncomputable section
-- Keep ambient compact group on all API lemmas.
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open TimeGroup _root_.MeasureTheory Profile Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p : Nat.Primes} {L : ℝ}

structure Stride (p : Nat.Primes) where
  n : ℕ
  pos : 0 < n

namespace Stride

variable (s : Stride p)

def time := (s.n:ℝ) * logPrime p
def step (u : G) := hop p u s.n
def ratio := Real.exp s.time

lemma step_time (u : G) : (s.step u).1.toAdd = s.time := by
  rw [step,hop_time,time]
  simp

lemma le_time : logPrime p ≤ s.time :=
  le_mul_of_one_le_left (logPrime_pos _).le (by exact_mod_cast s.pos)

lemma two_le : 2 ≤ s.ratio := by
  apply le_trans _ (Real.exp_le_exp.mpr s.le_time)
  rw [exp_logPrime]
  exact_mod_cast p.property.two_le

lemma ratio_pos : 0 < s.ratio := Real.exp_pos _

end Stride

structure Tile (G : Type) [TopologicalSpace G] [MeasurableSpace G] [CompactSpace G]
    (L : ℝ) where
  band : FBand L
  cell : Cell G
  fits : cell ≤ strip band.lo band.hi

namespace Tile

variable (U : Tile G L)

def D (p : Nat.Primes) := logPrime p * U.band.lower
def H (p : Nat.Primes) := logPrime p * U.band.upper
def load (p : Nat.Primes) := logPrime p * (U.cell.layer 1).moment

lemma Dpos : 0 < U.D p := mul_pos (logPrime_pos _) U.band.lower_pos
lemma Dle : U.D p ≤ U.H p :=
  mul_le_mul_of_nonneg_left U.band.lower_lt_upper.le (logPrime_pos _).le
lemma Hpos : 0 < U.H p := U.Dpos.trans_le U.Dle

lemma load_pos : 0 ≤ U.load p :=
  mul_nonneg (logPrime_pos _).le (moment_nonneg _)

def forward (s : Stride p) (u : G) : Tile G L where
  band := U.band.shift s.time
  cell := U.cell.right (s.step u)
  fits := by
    have g := right_mono U.fits (s.step u)
    rw [right_strip,s.step_time] at g
    exact g

variable (s : Stride p) (u : G)

lemma size_forward : (U.forward s u).cell.size = U.cell.size :=
  size_right ..

lemma load_forward : (U.forward s u).load p = U.load p * s.ratio := by
  simp only [load,forward,Cell.layer_right,moment_right,s.step_time,Stride.ratio]
  ring

lemma D_forward : (U.forward s u).D p = U.D p * s.ratio := by
  simp only [D,forward,FBand.lower,FBand.shift,Real.exp_add,Stride.ratio]
  ring

lemma H_forward : (U.forward s u).H p = U.H p * s.ratio := by
  simp only [H,forward,FBand.upper,FBand.shift,Real.exp_add,Stride.ratio]
  ring

lemma within {z : TimeGroup G} (hz : z ∈ U.cell) :
    z.1.toAdd ∈ U.band.region := U.fits hz

lemma scale_low {z : TimeGroup G} (hz : z ∈ U.cell) :
    U.band.lower ≤ Real.exp z.1.toAdd := Real.exp_le_exp.mpr (U.within hz).1.le
lemma scale_high {z : TimeGroup G} (hz : z ∈ U.cell) :
    Real.exp z.1.toAdd ≤ U.band.upper := Real.exp_le_exp.mpr (U.within hz).2

lemma size_le : U.cell.size ≤ U.band.len := by
  let V := strip U.band.lo U.band.hi (G := G)
  have h : U.cell.size ≤ V.size := measureReal_mono U.fits V.measure_lt_top.ne
  rw [size_strip,max_eq_left] at h
  · exact h
  · exact U.band.len_pos.le

private lemma integ :
    Integrable (fun z => Real.exp z.1.toAdd * U.cell.layer 1 z) (kappa G) := by
  refine ((U.cell.layer 1).weight 1).integrable.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [weight_apply]

lemma load_low : U.cell.size * U.D p ≤ U.load p := by
  rw [D,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (logPrime_pos p).le
  have m : (U.cell.layer 1).mass = U.cell.size := by rw [Cell.mass_layer _ zero_le_one]; simp
  rw [← m,mul_comm,mass,← integral_const_mul]
  refine integral_mono ((U.cell.layer 1).integrable.const_mul _) U.integ fun z => ?_
  by_cases hz : z ∈ U.cell
  · exact mul_le_mul_of_nonneg_right (U.scale_low hz) (Profile.nonneg_apply ..)
  · rw [Cell.layer_notMem hz,mul_zero,mul_zero]

lemma load_high : U.load p ≤ U.cell.size * U.H p := by
  rw [H,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (logPrime_pos p).le
  have m : (U.cell.layer 1).mass = U.cell.size := by rw [Cell.mass_layer _ zero_le_one]; simp
  rw [← m,mul_comm,mass,← integral_const_mul]
  refine integral_mono U.integ ((U.cell.layer 1).integrable.const_mul _) fun z => ?_
  by_cases hz : z ∈ U.cell
  · exact mul_le_mul_of_nonneg_right (U.scale_high hz) (Profile.nonneg_apply ..)
  · rw [Cell.layer_notMem hz,mul_zero,mul_zero]

lemma load_error :
    U.load p - U.cell.size * U.D p ≤ logPrime p * U.band.len * U.band.moment := by
  calc
    _ ≤ U.cell.size * U.H p - U.cell.size * U.D p := sub_le_sub_right U.load_high _
    _ = logPrime p * U.cell.size * U.band.moment := by unfold D H FBand.moment; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left U.size_le (logPrime_pos p).le) U.band.moment_pos.le

lemma aperture_low : ∀ z ∈ U.cell, U.D p ≤ aperture p z (z * s.step u) := by
  intro z hz
  refine mul_le_mul_of_nonneg_left (le_min (U.scale_low hz) ?_) (logPrime_pos p).le
  refine (U.scale_low hz).trans (Real.exp_le_exp.mpr ?_)
  rw [Prod.fst_mul,toAdd_mul,s.step_time]
  exact le_add_of_nonneg_right ((logPrime_pos p).le.trans s.le_time)

lemma load_halves {U V W : Tile G L} (h : Halves U.cell V.cell W.cell) :
    U.load p = V.load p + W.load p := by
  have split : U.cell.layer 1 = V.cell.layer 1 + W.cell.layer 1 := by
    rw [h.1,Cell.layer_sup]
    ext z
    rw [sup_apply,Profile.add_apply]
    by_cases hz : z ∈ V.cell
    · rw [Cell.layer_notMem (Set.disjoint_left.mp h.2 hz),add_zero,
        max_eq_left (Profile.nonneg_apply ..)]
    · rw [Cell.layer_notMem hz,zero_add,max_eq_right (Profile.nonneg_apply ..)]
  rw [load,load,load,split,moment_add,mul_add]

lemma Danti {U V : Tile G L} (h : U.band ≤ V.band) : V.D p ≤ U.D p :=
  mul_le_mul_of_nonneg_left (FBand.lower_anti h) (logPrime_pos p).le

lemma Hmono {U V : Tile G L} (h : U.band ≤ V.band) : U.H p ≤ V.H p :=
  mul_le_mul_of_nonneg_left (FBand.upper_mono h) (logPrime_pos p).le

def crop (I : FBand L) : Tile G L where
  band := I
  cell := U.cell ⊓ strip I.lo I.hi
  fits := inf_le_right

lemma crop_self : U.crop U.band = U := by
  unfold crop
  cases U
  congr
  exact inf_eq_left.mpr (by assumption)

lemma mem_crop (I) (z) : z ∈ (U.crop I).cell ↔ z ∈ U.cell ∧ z.1.toAdd ∈ I.region :=
  Iff.rfl

lemma crop_halves {I J K} (h : FBand.Bisect I J K) :
    Halves (U.crop I).cell (U.crop J).cell (U.crop K).cell := by
  refine ⟨?_,Set.disjoint_left.mpr fun _ j k => Set.disjoint_left.mp h.disjoint j.2 k.2⟩
  ext z
  change _ ↔ z ∈ (U.crop J).cell ∨ z ∈ (U.crop K).cell
  rw [mem_crop,mem_crop,mem_crop,h.region,Set.mem_union,and_or_left]

lemma vanish (f : Tile G L → ℝ) (C : ℝ)
    (bound : ∀ V : Tile G L, V.band ≤ U.band →
      f V ≤ C * V.band.len * V.band.moment)
    (sub : ∀ V X Y : Tile G L, Halves V.cell X.cell Y.cell → f V ≤ f X + f Y) :
    f U ≤ 0 := by
  rw [← U.crop_self]
  refine FBand.vanish (fun J => f (U.crop J)) C ?_ ?_
  · exact fun J ji => bound _ ji
  · exact fun _ _ _ h _ => sub _ _ _ (U.crop_halves h)

end Tile

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
