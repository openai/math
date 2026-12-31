module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Letters

/-!
# A score: matrix of jets, with controlled variation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

lemma Pin.jet_zero_above (b : Pin p) (x : Pt P) (c : K) (f) {n i : ℕ} (h : n ≤ i) :
    b.jet x c n f i = 0 :=
  Finset.sum_eq_zero fun _ hj => by
    rw [shiftCoeff_eq_zero _ ((Finset.mem_range.mp hj).trans_le h),mul_zero]

lemma Pin.forward' {x y : Pt P} {b : Pin p} {f} {M}
    (hx : b.On x f) (hy : b.Small y f M) (t : Pin p)
    (hd : dist y x ≤ ‖b.a‖ * ‖t.a‖) {c : K} (hc : ‖c‖ ≤ 1)
    (n d i : ℕ) :
    dist (b.jet y c n f i - b.jet x c n f i)
      (∑ j ∈ Finset.range d,
        (b.jet y x.z n f (n-d+j) - b.jet x x.z n f (n-d+j)) *
        shiftCoeff (c-x.z) (n-d+j) i)
      ≤ M * b.R ^ n * ‖t.a‖ ^ d := by
  rcases le_total d n with hn|hn
  · exact forward hx hy t hd hc hn i
  simp only [Nat.sub_eq_zero_of_le hn,zero_add]
  rw [← Finset.sum_subset (Finset.range_mono hn)]
  · rw [b.jet_shift c x.z (x:=y),b.jet_shift c x.z (x:=x),← Finset.sum_sub_distrib]
    have := hy.nonneg
    have := b.R_pos
    simp only [← sub_mul,dist_self]
    positivity
  · intro j _ hj
    have hj : n ≤ j := by simpa using hj
    rw [jet_zero_above _ _ _ _ hj,jet_zero_above _ _ _ _ hj,sub_self,zero_mul]

structure Score (P : Panel p) (I J : Type) where
  n : ℕ
  c : K
  col : I → Pt P → K
  row : J → ℕ
  weight : J → K
  M : ℝ
  W : ℝ

namespace Score

variable {I J : Type} (s : Score P I J)
variable {b t : Pin p} {G : Set (Pt P)} {E : Subfield (Cp p)}
variable {x y : Pt P}

def mat (b : Pin p) (x : Pt P) (j : J) (i : I) : K :=
  b.jet x s.c s.n (s.col i) (s.row j) * s.weight j

def fee (b : Pin p) : ℝ := s.M * b.R ^ s.n * s.W

structure OK (s : Score P I J) (G : Set (Pt P)) (E : Subfield K) : Prop where
  norm_c : ‖s.c‖ ≤ 1
  c_mem : s.c ∈ E
  norm_weight (j) : ‖s.weight j‖ ≤ s.W
  weight_mem (j) : s.weight j ∈ E
  col (i) : Control G s.M E (s.col i)

/-- Approximant-basis columns on the target side. -/
def head (d : ℕ) (x : Pt P) (j : J) (l : ℕ) : K :=
  shiftCoeff (s.c-x.z) (s.n-d+l) (s.row j) * s.weight j

/-- Coefficients for `head`. -/
def headAmp (b : Pin p) (d : ℕ) (x y : Pt P) (i : I) (l : ℕ) : K :=
  b.jet y x.z s.n (s.col i) (s.n-d+l) - b.jet x x.z s.n (s.col i) (s.n-d+l)

def foot (b : Pin p) (x : Pt P) (i : I) (l : ℕ) : K :=
  b.coef x (s.col i) (s.n+l)

def footAmp (x y : Pt P) (j : J) (l : ℕ) : K :=
  Pin.mix x y s.c s.n (s.row j) (s.n+l) * s.weight j

variable {s}

lemma OK.control (h : s.OK G E) (hg : Guard b G) (hE : b.FieldOK P E)
    (j : J) (i : I) :
    Control G (s.fee b) E (fun x => s.mat b x j i) :=
  ((h.col i).jet hg hE h.c_mem h.norm_c _ _).mul
    (Control.const (h.weight_mem j) (h.norm_weight j))

lemma OK.head_mem (h : s.OK G E) (hx : Over E x) (d : ℕ) (j : J) (l : ℕ) :
    s.head d x j l ∈ E :=
  E.mul_mem (shiftCoeff_mem (E.sub_mem h.c_mem hx.1) ..) (h.weight_mem j)

lemma OK.headAmp_mem (h : s.OK G E) (hg : Guard b G) (hE : b.FieldOK P E)
    (hx : x ∈ G) (hy : y ∈ G) (hxE : Over E x) (hyE : Over E y)
    (d : ℕ) (i : I) (l : ℕ) :
    s.headAmp b d x y i l ∈ E := by
  have hc := (h.col i).jet hg hE hxE.1 x.norm_z s.n (s.n-d+l)
  exact E.sub_mem (hc.over hy hyE) (hc.over hx hxE)

lemma OK.foot_mem (h : s.OK G E) (hg : Guard b G) (hE : b.FieldOK P E)
    (hx : x ∈ G) (hxE : Over E x) (i : I) (l : ℕ) :
    s.foot b x i l ∈ E :=
  (h.col i).coef_mem hg hE hx hxE _

lemma OK.footAmp_mem (h : s.OK G E) (hx : Over E x) (hy : Over E y)
    (j : J) (l : ℕ) : s.footAmp x y j l ∈ E :=
  E.mul_mem (Pin.mix_mem hx hy h.c_mem ..) (h.weight_mem j)

lemma OK.error_head (h : s.OK G E) (hg : Guard b G)
    (hx : x ∈ G) (hy : y ∈ G) (hd : dist y x ≤ ‖b.a‖ * ‖t.a‖)
    (d : ℕ) (j : J) (i : I) :
    dist (s.mat b y j i - s.mat b x j i)
      (∑ l ∈ Finset.range d, s.headAmp b d x y i l * s.head d x j l)
      ≤ s.fee b * ‖t.a‖ ^ d := by
  simp only [mat,head, ← mul_assoc, ← sub_mul, ← Finset.sum_mul]
  rw [dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm, fee,
    mul_right_comm _ s.W _]
  exact mul_le_mul_of_nonneg_left (h.norm_weight j) dist_nonneg |>.trans
    (mul_le_mul_of_nonneg_right (Pin.forward' ((h.col i).small hg hx).reg
      ((h.col i).small hg hy) t hd h.norm_c ..)
        ((norm_nonneg _).trans (h.norm_weight j)))

lemma OK.error_foot (h : s.OK G E) (hg : Guard b G)
    (hx : x ∈ G) (hy : y ∈ G) (hd : dist y x ≤ ‖b.a‖ * ‖t.a‖)
    (d : ℕ) (j : J) (i : I) :
    dist (s.mat b y j i - s.mat b x j i)
      (∑ l ∈ Finset.range d, s.foot b x i l * s.footAmp x y j l)
      ≤ s.fee b * ‖t.a‖ ^ d := by
  simp only [mat,footAmp, ← mul_assoc, ← sub_mul, ← Finset.sum_mul]
  rw [dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm, fee,
    mul_right_comm _ s.W _]
  exact mul_le_mul_of_nonneg_left (h.norm_weight j) dist_nonneg |>.trans
    (mul_le_mul_of_nonneg_right (Pin.backward ((h.col i).small hg hx)
      ((h.col i).small hg hy).reg t hd h.norm_c ..)
        ((norm_nonneg _).trans (h.norm_weight j)))

end Score

lemma rate (p : ℕ) [Fact p.Prime] (C H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Pin p, ∀ᶠ k : ℕ in atTop,
      Real.exp (C*k) * ‖t.a‖ ^ ⌊ε*k⌋₊ ≤ Real.exp (-H*k) := by
  let D := max (C+H) 0
  obtain ⟨t,ht⟩ := pin_small p (Real.exp_pos (-D * (2/ε)))
  refine ⟨t,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/ε))]
    with k hk
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.pos.le ht.le _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hp : (k:ℝ) ≤ (2/ε) * ⌊ε*k⌋₊ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith [Nat.lt_floor_add_one (ε*k), (div_le_iff₀ hε).mp hk]
  linarith [mul_le_mul (show C + H ≤ D from le_max_left ..) hp (by positivity)
    (show 0 ≤ D from le_max_right ..)]

/-- Finite matrix block for the moving evaluation matrix or the
transpose moving pole matrix; allows reindexing, weighting and even
combining columns of both types.

`order`: length of the moving jet. Row `j` requests its coefficient `row j`
(expressed in fixed polynomial coordinates) multiplied by `rowWeight j`.
Column `i` gives the letter's entry times `weight i`.
-/
structure Tile (p : ℕ) [Fact p.Prime] (Λ I J : Type) where
  order : ℕ
  letter : I → Λ
  i : I → ℕ
  j : I → ℕ
  weight : I → Cp p
  row : J → ℕ
  rowWeight : J → Cp p

namespace Tile

variable {Λ I J : Type} (T : Tile p Λ I J)

def column (L : Λ → Letter P) (b : Pin p) (i : I) (x : Pt P) : K :=
  (L (T.letter i)).entry b (T.i i) (T.j i) x * T.weight i

def matrix (L : Λ → Letter P) (b : Pin p) (x : Pt P) (j : J) (i : I) : K :=
  b.jet x 0 T.order (T.column L b i) (T.row j) * T.rowWeight j

/-- Explicit entry formula: fixed-coordinate jet of the letter, with any
requested column and row weights. For a pole row see `pole_jet` for the
form reading a terminal coefficient of a jet of the Cauchy kernel. -/
lemma matrix_apply {L : Λ → Letter P} {b : Pin p} {x : Pt P} (j : J) (i : I)
    (hb : ‖b.a‖ < (L (T.letter i)).radius) (hx : x ∈ (L (T.letter i)).region) :
    T.matrix L b x j i =
      b.jet x 0 T.order ((L (T.letter i)).entry b (T.i i) (T.j i)) (T.row j) *
        T.weight i * T.rowWeight j := by
  obtain ⟨_,hc⟩ := ((L _).control hb).exists
  unfold matrix column
  rw [Pin.jet_mul_const ((hc ..).small ((L _).guard hb) hx).reg]

structure Bound (D : ℕ) (B : ℝ) : Prop where
  order : T.order ≤ D
  i : ∀ i, T.i i ≤ D
  weight : ∀ i, ‖T.weight i‖ ≤ B
  rowWeight : ∀ j, ‖T.rowWeight j‖ ≤ B

def Fixed (E : Subfield K) : Prop :=
  (∀ i, T.weight i ∈ E) ∧ (∀ j, T.rowWeight j ∈ E)

def score (L : Λ → Letter P) (b : Pin p) (D : ℕ) (B : ℝ) : Score P I J where
  n := T.order
  c := 0
  col := T.column L b
  row := T.row
  weight := T.rowWeight
  M := 2*b.R * b.R^D * B
  W := B

lemma ok {L : Λ → Letter P} {b : Pin p} {G : Set (Pt P)} {E : Subfield K}
    {D : ℕ} {B : ℝ} (h : T.Bound D B) (hf : T.Fixed E)
    (hc : ∀ l i j, Control G (2*b.R * b.R^i) E ((L l).entry b i j)) :
    (T.score L b D B).OK G E := by
  refine ⟨by simp [score],E.zero_mem,h.rowWeight,hf.2,fun i => ?_⟩
  have hp := b.R_pos
  exact ((hc ..).mono (Set.Subset.refl _) (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ b.R_ge (h.i i)) (by positivity))).mul
      (Control.const (hf.1 i) (h.weight i))

lemma cost (b : Pin p) (D : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ {P : Panel p} {Λ I J : Type}
      (L : Λ → Letter P) (T : Tile p Λ I J),
      T.Bound (D*(k+1)) (B^(k+1)) →
      (T.score L b (D*(k+1)) (B^(k+1))).fee b ≤ Real.exp (C*k) := by
  have hp := b.R_pos
  have bp := zero_lt_one.trans_le hB
  refine ⟨Real.log (2*b.R * (b.R^D)^2 * B^2 * (b.R^D)^2 * B^2),?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk P Λ I J L T h
  rw [mul_comm (Real.log ..), Real.exp_nat_mul, Real.exp_log (by positivity)]
  change 2*b.R * b.R^(D*(k+1)) * B^(k+1) * b.R^T.order * B^(k+1) ≤ _
  rw [mul_pow _ (B^2),mul_pow _ ((b.R^D)^2),mul_pow _ (B^2),mul_pow _ ((b.R^D)^2)]
  simp only [← pow_mul]
  have h₁ : k+1 ≤ 2*k := by omega
  have h₂ : D*(k+1) ≤ D*2*k := by rw [mul_assoc]; gcongr
  have h₃ := h.order.trans h₂
  have h₄ : 2*b.R ≤ (2*b.R)^k :=
    le_self_pow₀ (by linarith [b.R_ge]) (by omega)
  have := b.R_ge
  gcongr

end Tile
end Panel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
