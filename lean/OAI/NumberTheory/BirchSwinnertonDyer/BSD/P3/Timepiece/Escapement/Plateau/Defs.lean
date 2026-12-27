module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Fob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import Mathlib.MeasureTheory.Function.Floor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau

open P2 Filter MeasureTheory
open Phase (period period_pos)
open scoped Topology ContDiff Classical

lemma cofinal_levels : ∃ l : ℕ → Level, Tendsto l atTop atTop := exists_seq_tendsto _

def level : ℕ → Level := cofinal_levels.choose

lemma tall_level : Tendsto level atTop atTop := cofinal_levels.choose_spec

def gap (p : Nat.Primes) (n : ℕ) : ℝ := (period p / 16) / ((n:ℝ) + 1)

variable {p : Nat.Primes} {n : ℕ}

lemma gap_pos (p : Nat.Primes) (n : ℕ) : 0 < gap p n := by
  have := period_pos p
  unfold gap
  positivity

lemma gap_small (p : Nat.Primes) (n : ℕ) : 16 * gap p n ≤ period p := by
  have := period_pos p
  have : gap p n ≤ period p / 16 :=
    div_le_self (by positivity) (by simp)
  linarith

lemma gap_zero (p : Nat.Primes) : Tendsto (gap p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

section Bin

def quant (X : Fob p) (n : ℕ) (φ : Phase p) : ℤ × (level n).G :=
  (⌊(X.rep φ).t / gap p n⌋, (level n).res (X.rep φ).g)


structure Bin (X : Fob p) (n : ℕ) where
  index : ℤ × (level n).G
  attained : index ∈ Set.range (quant X n)

lemma finite_range_quant (X : Fob p) (n : ℕ) : (Set.range (quant X n)).Finite := by
  refine ((Set.finite_Icc ⌊X.start / gap p n⌋ ⌊(X.start + period p) / gap p n⌋).prod
    Set.finite_univ).subset ?_
  rintro _ ⟨φ,rfl⟩
  obtain ⟨a,b⟩ := X.rep_t_mem φ
  exact ⟨⟨Int.floor_mono (div_le_div_of_nonneg_right a (gap_pos p n).le),
    Int.floor_mono (div_le_div_of_nonneg_right b.le (gap_pos p n).le)⟩, trivial⟩

variable {X : Fob p}

@[ext] lemma Bin.ext {i j : Bin X n} (h : i.index = j.index) : i = j := by
  cases i; cases j; congr

instance : Fintype (Bin X n) :=
  letI := (finite_range_quant X n).fintype
  Fintype.ofInjective (fun i => (⟨i.index,i.attained⟩ : Set.range (quant X n)))
    (fun _ _ e => Bin.ext (congrArg Subtype.val e))

def bin (i : Bin X n) : Set (Phase p) := {φ | quant X n φ = i.index}

lemma measurable_bin (i : Bin X n) : MeasurableSet (bin i) := by
  have hres := (level n).continuous_res.measurable
  have := X.measurable_rep
  exact (show Measurable (quant X n) by unfold quant; fun_prop) (measurableSet_singleton _)

lemma disjoint_bin (X : Fob p) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (bin (X := X) (n := n))) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (Bin.ext (Eq.trans (Eq.symm hi) hj))

lemma cover_bin (X : Fob p) (n : ℕ) : (⋃ i : Bin X n, bin i) = Set.univ :=
  Set.eq_univ_of_forall fun φ =>
    Set.mem_iUnion.mpr ⟨⟨quant X n φ,φ,rfl⟩,rfl⟩

def Bin.T (i : Bin X n) : ℝ := i.index.1 * gap p n

def Bin.g (i : Bin X n) : (level n).G := i.index.2

lemma bin_g {i : Bin X n} {φ} (hφ : φ ∈ bin i) :
    (level n).res (X.rep φ).g = i.g := congrArg Prod.snd hφ

lemma bin_T {i : Bin X n} {φ} (hφ : φ ∈ bin i) :
    i.T ≤ (X.rep φ).t ∧ (X.rep φ).t ≤ i.T + gap p n := by
  let a := (X.rep φ).t
  have e : ⌊a / gap p n⌋ = i.index.1 := congrArg Prod.fst hφ
  unfold Bin.T
  rw [← e]
  refine ⟨(le_div_iff₀ (gap_pos _ _)).mp (Int.floor_le _),?_⟩
  simpa [add_mul] using (div_lt_iff₀ (gap_pos _ _)).mp (Int.lt_floor_add_one (a / gap p n)) |>.le

end Bin

variable {X Y : Fob p} (i : Bin X n) (j : Bin Y n)

def arc (σ : inert p) : (level n).G :=
  i.g * color p (level n) σ / j.g

def shade (g : (level n).G) : Prof p →ₗ[ℝ] ℝ :=
  if h : g ∈ Set.range (arc i j) then
    ⟨⟨fun f => f h.choose, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  else 0

lemma shade_mono (g : (level n).G) : Monotone (shade i j g) := by
  unfold shade
  split
  · exact fun _ _ h => h _
  · exact fun _ _ _ => le_rfl

/-- Constructing the plate. `r` is the plateau radius and
`back = true` refers to the recipe for the transposed shape. -/
def window (back : Bool) (r : ℝ) (t : ℝ) : ℝ :=
  trPlateau (-(r + gap p n)) (-r) r (r + gap p n) (t - (i.T - j.T)) *
    Real.exp (if back then -j.T - t else -i.T)

variable (back : Bool) (r : ℝ)

lemma window_nonneg (t : ℝ) : 0 ≤ window i j back r t :=
  mul_nonneg (trPlateau.nonneg ..) (Real.exp_pos _).le

lemma window_contDiff : ContDiff ℝ ∞ (window i j back r) := by
  unfold window
  refine ContDiff.mul ((trPlateau.contDiff ..).comp (by fun_prop)) ?_
  cases back <;> simp <;> fun_prop

lemma window_supp {t} (hne : window i j back r t ≠ 0) :
    |t - (i.T - j.T)| < r + gap p n :=
  abs_lt.mpr (trPlateau.support_subset (left_ne_zero_of_mul hne))

def melt (f : Prof p) (y : (level n).Time) : ℝ :=
  window i j back r y.t * shade i j y.g f

def made (f : Prof p) : Seam :=
  Seam.ofCompact (melt i j back r f ∘ (level n).resTime)
    ⟨level n, fun _ _ e => congrArg (melt i j back r f) e⟩
    (fun g => (window_contDiff i j back r).mul (contDiff_const (c := shade i j ((level n).res g) f)))
    ⟨(r + gap p n) + |i.T - j.T|, fun z hz => by
      have h : |z.t - (i.T - j.T)| < r + gap p n :=
        window_supp i j back r (left_ne_zero_of_mul hz)
      grw [← h]
      simpa using abs_add_le (z.t - (i.T - j.T)) (i.T - j.T)⟩

lemma made_apply (f : Prof p) (z) :
    made i j back r f z = melt i j back r f ((level n).resTime z) := rfl

def pour : Prof p →ₗ[ℝ] Seam where
  toFun := made i j back r
  map_add' _ _ := by ext; simp [made_apply, melt, mul_add]
  map_smul' c _ := by ext; simp [made_apply, melt]; ring

lemma pour_apply (f : Prof p) (z) :
    pour i j back r f z = melt i j back r f ((level n).resTime z) := rfl

lemma pour_level (f : Prof p) : (pour i j back r f).AtLevel (level n) :=
  fun _ _ e => congrArg (melt i j back r f) e

lemma pour_down (f : Prof p) (y) :
    (pour i j back r f).down (level n) y = melt i j back r f y := by
  simp [Profile.down, pour_apply]

lemma pour_compact (f : Prof p) : (pour i j back r f).Compact := by
  change (made i j back r f).Compact
  unfold made
  exact Seam.compact_ofCompact ..

lemma pour_mono : Monotone (pour i j back r) :=
  fun _ _ h _ => mul_le_mul_of_nonneg_left (shade_mono i j _ h) (window_nonneg ..)

lemma pour_nonneg {f : Prof p} (hf : 0 ≤ f) : 0 ≤ pour i j back r f := by
  simpa using pour_mono i j back r hf

/-- The approximating ordinary seam. -/
def plate : Prof p →ₗ[ℝ] Seam := pour i j false (2 * gap p n)

lemma plate_compact (f : Prof p) : (plate i j f).Compact := pour_compact ..

lemma plate_mono : Monotone (plate i j) := pour_mono ..

lemma plate_nonneg {f : Prof p} (hf : 0 ≤ f) : 0 ≤ plate i j f :=
  pour_nonneg i j _ _ hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau
