module

public import OAI.NumberTheory.BSD.C15.Advance
public import OAI.NumberTheory.BSD.C15.Pencil.AlignDefs

@[expose] public section

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C15
open Mixed
open RankCircuits.EC (Pt)

variable {X : Case} {S : ArithSys}

/-- A centered cut at some integral width. -/
structure Beam (F : Bank X S) (i : Fin X.a) (c : ℚ) (k : ℕ) where
  m : ℕ
  cut : (F.obj ((slot X i k).line c m)).DCut

namespace Beam

variable {F : Bank X S} {i : Fin X.a} {c : ℚ} {k : ℕ}

instance : Inhabited (Beam F i c k) := ⟨⟨0, ⊥⟩⟩

variable (B : Beam F i c k)

abbrev shape : Shape := (slot X i k).line c B.m
abbrev bundle := F.obj B.shape

structure Good (R : ℝ) (N : ℕ) : Prop where
  lo : N < B.m
  hi : B.m ≤ 2 * N
  ne : B.cut ≠ ⊥
  good : B.bundle.DGood B.cut
  fee : B.bundle.fee B.cut ≤ (R * B.m) * len B.cut

/-- A cut T at integral width w decoded along B. -/
abbrev Sees (l w : ℕ) (T : (F.obj ((slot X i l).line c w)).DCut) : Prop :=
  F.Aligned ((slot X i l).line c w) B.shape (slot X i l).z (slot X i k).z T B.cut (1e-5 * w)

end Beam

/-- Beam witnessing the point. -/
def Found (F : Bank X S) (R : ℝ) (N : ℕ) (i : Fin X.a) (c : ℚ) (P : ShaFiniteness.Algebraic X.E) : Prop :=
  ∃ B : Beam F i c 4, B.Good R N ∧ F.Support B.shape (slot X i 4).z B.cut P 2

/-- Comparison at a prime, aligned to both beams. -/
structure Match {F : Bank X S} {i : Fin X.a} {c : ℚ}
    (n : ℕ) (ρ : ℚ) (q : Nat.Primes) (b : Beam F i c 3) (d : Beam F i c 4)
    (T : (F.obj ((slot X i 1).line c n)).DCut)
    (U : (F.obj ((slot X i 2).line c ((q.val*n : ℕ) : ℚ))).DCut) : Prop where
  test : C14.Test F i c n ρ q T U
  goodT : (F.obj ((slot X i 1).line c n)).DGood T
  goodU : (F.obj ((slot X i 2).line c ((q.val*n : ℕ) : ℚ))).DGood U
  neT : T ≠ ⊥
  neU : U ≠ ⊥
  bT : b.Sees 1 n T
  bU : b.Sees 2 (q.val*n) U
  dT : d.Sees 1 n T
  dU : d.Sees 2 (q.val*n) U

/-- One axis of a simultaneous extraction. -/
structure Window (F : Bank X S) (R : ℝ) (i : Fin X.a) (c : ℚ) where
  n : ℕ
  ρ : ℚ
  npos : 0 < n
  pos : 0 < ρ
  lt : ρ < 0.0001
  b : ℕ → Beam F i c 3
  d : ℕ → Beam F i c 4
  good : ∀ᶠ N in atTop,
    (b N).Good R N ∧ (d N).Good R N ∧
    F.Aligned (b N).shape (d N).shape (slot X i 3).z (slot X i 4).z (b N).cut (d N).cut 1
  compare : ∀ᶠ q in cofinite, ∀ᶠ N in atTop,
    ∃ T U, Match n ρ q (b N) (d N) T U

class Propagate : Prop where
  run (X : Case) (h : C14.Milestone X) (R₀ : ℝ) :
    ∃ R ≥ R₀, ∃ (S : ArithSys) (F : Bank X S), ∀ i : Fin X.a,
      ∃ c : ℚ, R ≤ |(c : ℝ)| ∧ Nonempty (Window F R i c)

class Locate : Prop where
  run {X : Case} {S : ArithSys} {F : Bank X S} {R : ℝ} {i : Fin X.a} {c : ℚ}
      (h : 0 < R) (w : Window F R i c) :
    ∃ Z : Finset (ShaFiniteness.Algebraic X.E), ∀ᶠ N in atTop,
      ∃ P ∈ Z, (P : Pt) ∈ ShaFiniteness.Defined X.E ⊥ ∧ Found F R N i c P

class Independence : Prop where
  run (X : Case) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (S : ArithSys) (F : Bank X S) (c : Fin X.a → ℚ),
      (∀ i, R ≤ |(c i : ℝ)|) → ∀ P : Fin X.a → ShaFiniteness.Algebraic X.E,
      (∃ᶠ N in atTop, ∀ i, Found F R N i (c i) (P i)) →
      ∀ v : Fin X.a → ℤ, ∑ i, v i • (P i : Pt) = 0 → v = 0

/-! ## Assembly

Take a sufficiently large common rate. Each window gives a
finite set, with at least one rational point found therein for every
sufficiently large N. Thus there is a tuple that works frequently.
-/

theorem advance [Propagate] [Locate] [Independence] : Advance := by
  constructor
  intro X h
  obtain ⟨R₀, h₀⟩ := Independence.run X
  obtain ⟨R, hR, S, F, w⟩ := Propagate.run X h (max R₀ 1)
  obtain ⟨hR, hR'⟩ := max_le_iff.mp hR
  choose c hc W using w
  choose Z hZ using fun i => Locate.run (zero_lt_one.trans_le hR') (W i).some
  have e : ∀ᶠ N in atTop, ∃ P : ∀ i, ↥(Z i), ∀ i,
      ((P i).val : Pt) ∈ ShaFiniteness.Defined X.E ⊥ ∧ Found F R N i (c i) (P i).val := by
    filter_upwards [eventually_all.mpr hZ] with N hN
    choose P hP good using hN
    exact ⟨fun i => ⟨P i, hP i⟩, good⟩
  obtain ⟨P, hP⟩ := frequently_exists.mp e.frequently
  obtain ⟨_, hs⟩ := hP.exists
  exact HasPoints.subgroup (fun i => (P i).val.val) (fun i => (hs i).1)
    (h₀ R hR S F c hc (fun i => (P i).val) (hP.mono fun _ hn i => (hn i).2))

end OAI.NumberTheory.BSD.C15
