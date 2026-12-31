module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Path

/-!
# Arc layout

Half-widths. Moving across the prime pools remains in the
required arcs of all orders through each face rank. Widths
(and hence comparison-price constants) can depend on ranks.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter

variable (μ : Mission)

def maximum := Finset.univ.sup (rank μ)

lemma rank_le (r : Face μ) : rank μ r ≤ maximum μ :=
  Finset.le_sup (f := rank μ) (Finset.mem_univ _)

def count := (maximum μ : ℝ)+1
lemma count_one : 1 ≤ count μ :=
  le_add_of_nonneg_left (by positivity)
lemma count_pos : 0 < count μ := zero_lt_one.trans_le (count_one μ)

def aWidth := (1/1000) / count μ
lemma apos : 0 < aWidth μ := div_pos (by norm_num) (count_pos μ)
lemma atop : aWidth μ ≤ 1/1000 :=
  div_le_self (by norm_num) (count_one μ)

/-- Width of shared input and any output arc. -/
def narrow : Width := ⟨aWidth μ,apos μ, (atop μ).trans (by norm_num)⟩

/-- Width of a joint leap pool, also the vertical axis band. -/
def span : Width := ⟨3*aWidth μ,mul_pos (by norm_num) (apos μ), by linarith [atop μ]⟩

/-- Auxiliary input width. -/
def broad : Width := ⟨1/100,by norm_num,by norm_num⟩

/-- Wider pool for leap from auxiliary input. -/
def wide : Width := ⟨1/50,by norm_num,by norm_num⟩

/-- Medium arc and pool. -/
def tinyWidth : Width := ⟨aWidth μ / count μ, div_pos (apos μ) (count_pos μ),
  (div_le_self (apos μ).le (count_one μ)).trans (narrow μ).small⟩

lemma span_fits : (narrow μ).w + (narrow μ).w < (span μ).w :=
  show aWidth μ + aWidth μ < 3*aWidth μ by linarith [apos μ]

lemma wide_fits : broad.w + (narrow μ).w < wide.w :=
  show 1/100 + aWidth μ < 1/50 by linarith [atop μ]

lemma broad_fits {j : ℕ} (h : j ≤ maximum μ) :
    (narrow μ).w + j * (span μ).w ≤ broad.w := by
  have q : (j:ℝ) ≤ count μ :=
    (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  have e : count μ * aWidth μ = 1/1000 := mul_div_cancel₀ _ (count_pos μ).ne'
  change aWidth μ + _ * (3*aWidth μ) ≤ 1/100
  linarith [mul_le_mul_of_nonneg_right q (apos μ).le,atop μ]

lemma tiny_fits {j : ℕ} (h : j ≤ maximum μ) :
    (tinyWidth μ).w + j * (tinyWidth μ).w ≤ (narrow μ).w := by
  rw [add_comm, ← add_one_mul]
  apply (mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ count μ
    from add_le_add_left (Nat.cast_le.mpr h) _) (tinyWidth μ).pos.le).trans
  exact (mul_div_cancel₀ (aWidth μ) (count_pos μ).ne').le

lemma Width.plus {r s t : Width} {x y a b : ℝ} {n : ℕ}
    (c : r.w + n * s.w ≤ t.w) (p : x ∈ r.span a) (q : y ∈ s.span b) :
    x + n*y ∈ t.span (a+n*b) := by
  have e := mul_le_mul_of_nonneg_left q.1.le (Nat.cast_nonneg n)
  have f := mul_le_mul_of_nonneg_left q.2 (Nat.cast_nonneg n)
  constructor <;> linarith [p.1,p.2]

lemma Width.minus {r s t : Width} {x y a b : ℝ} {n : ℕ}
    (c : r.w + n * s.w ≤ t.w) (p : x ∈ r.span (-a)) (q : y ∈ s.span b) :
    x + - (n:ℝ)*y ∈ t.span (-(a+n*b)) := by
  have e := mul_le_mul_of_nonneg_left q.1.le (Nat.cast_nonneg n)
  have f := mul_le_mul_of_nonneg_left q.2 (Nat.cast_nonneg n)
  constructor <;> linarith [p.1,p.2]

/-! Itinerary abbreviations -/

def two : Grain := ⟨2,by norm_num⟩
def half : Grain := ⟨1/2,by norm_num⟩
def four : Grain := ⟨4,by norm_num⟩

-- waves
abbrev target (y : Peak) : Wave := ⟨narrow μ,y⟩
abbrev horizon := target μ Peak.far
abbrev vault (y : Peak) : Wave := ⟨span μ,Peak.far.joint y⟩
abbrev echo (y : Peak) (n : ℕ) : Wave := ⟨broad, Peak.far.extend (Peak.far.joint y) n⟩
abbrev localWave : Wave := ⟨tinyWidth μ, Peak.low⟩

abbrev tile (x : ℝ) : Tile := ⟨tinyWidth μ,x⟩

-- arc paths
abbrev input := (horizon μ).path μ false ordinary
abbrev output (y) := (target μ y).path μ true ordinary
abbrev extra (y n) := (echo y n).path μ false four
abbrev localPath (x) := (tile μ x).path μ


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
