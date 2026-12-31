module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Packets

/-!
# Placing the seeds

Choose exponents and spatial scales. The radial gaps among the summands
of each denominator variable will come from the exponents, which amplify
one seed's radius but still use only one copy for reflection.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


variable {ι σ κ : Type} {P : σ → Rect ι}

/-- Spatial scale S, padding d, exponent m (total exponent m+1). -/
structure Spot (e : Aspect) (N : ℕ) (δ : ℝ) (q : Rect ι) where
  S : ℕ
  m : ℕ
  d : ℝ
  pos : 0 < (S:ℝ)
  room j : walls q j / S ≤ d
  lower : (1 - δ/2)/N ≤ 2*(q.lo/S)/e
  upper : 2*(q.hi/S)/e ≤ (1 + δ/2)/N
  small : (m + (4:ℝ))*d ≤ δ/N/4

namespace Spot

variable {e : Aspect} {N : ℕ} {δ : ℝ} {q : Rect ι} (s : Spot e N δ q)

def edges (j : Face ι) : ℝ := walls q j / s.S

def plot [Fintype ι] : Plot ι := block e s.edges

def lo : ℝ := q.lo / s.S
def hi : ℝ := q.hi / s.S

def bottom : ℝ := (s.m + (1:ℝ)) * s.lo
def top : ℝ := (s.m + (1:ℝ)) * s.hi

theorem lo_pos : 0 < s.lo := div_pos q.pos s.pos

theorem lo_hi : s.lo ≤ s.hi := div_le_div_of_nonneg_right q.le s.pos.le

theorem hi_d : s.hi ≤ s.d := s.room (none, true)

theorem d_pos : 0 < s.d := (s.lo_pos.trans_le s.lo_hi).trans_le s.hi_d

theorem bottom_pos : 0 < s.bottom := mul_pos (by positivity) s.lo_pos

theorem bottom_top : s.bottom ≤ s.top :=
  mul_le_mul_of_nonneg_left s.lo_hi (by positivity)

theorem top_le : s.top ≤ δ/N/4 :=
  (mul_le_mul (by linarith : (s.m:ℝ)+1 ≤ s.m+4) s.hi_d
    (s.lo_pos.le.trans s.lo_hi) (by positivity)).trans s.small

/-- Gap whenever the total exponents are separated. -/
theorem gap {q' : Rect ι} (s' : Spot e N δ q') (hd : δ ≤ 1)
    (hm : 4*(s.m+1) ≤ s'.m+1) :
    s.top < s'.bottom := by
  have h : (1 + δ/2)/(N:ℝ) ≤ 3*((1 - δ/2)/N) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h' : 2*s.hi/e ≤ 3*(2*s'.lo/e) :=
    (s.upper.trans h).trans (mul_le_mul_of_nonneg_left s'.lower (by norm_num))
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right e.pos] at h'
  have hm' : (4:ℝ)*(s.m+1) ≤ s'.m+1 := by exact_mod_cast hm
  calc
    _ ≤ (s.m+(1:ℝ))*(3*s'.lo) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (3*(s.m+(1:ℝ))) * s'.lo := by ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith) s'.lo_pos

theorem place [Finite ι] (hd : 0 < δ)
    (ht : Tight (δ/2) q) (m : ℕ) :
    ∃ c > 0, ∀ e : Aspect, e.val < c → ∀ N : ℕ, 0 < N →
      ∃ s : Spot e N δ q, s.m = m := by
  obtain ⟨w,hw,hw'⟩ := raise_pos (walls q)
  have hl := q.pos
  let R := (m+(4:ℝ))*w*4/δ
  have hr : 0 < R := by unfold R; positivity
  refine ⟨min (δ*q.lo) (2*q.lo/R), by positivity, ?_⟩
  intro e he N hn
  have he' := e.pos
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  let b := ⌈2*q.lo/e⌉₊
  have hb : 2*q.lo/e ≤ (b:ℝ) := Nat.le_ceil _
  have hb' : (b:ℝ) - 1 < 2*q.lo/e := by
    rw [sub_lt_iff_lt_add]
    exact Nat.ceil_lt_add_one (by positivity)
  have hbp : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hb
  have hr' : R ≤ (b:ℝ) :=
    (show R ≤ 2*q.lo/e from (le_div_iff₀ he').mpr
      (by rw [mul_comm]; exact ((lt_div_iff₀ hr).mp he₂).le)).trans hb
  rw [div_le_iff₀ he'] at hb
  rw [lt_div_iff₀ he'] at hb'
  have hN : 0 < (N:ℝ) := by positivity
  have hp : 0 < ((b*N:ℕ):ℝ) := by rw [Nat.cast_mul]; positivity
  refine ⟨⟨b*N, m, w / ((b*N:ℕ):ℝ), hp, fun j =>
    div_le_div_of_nonneg_right (hw' j).le hp.le, ?_, ?_, ?_⟩, rfl⟩
  · rw [Nat.cast_mul]
    field_simp
    linarith only [hb', he₁, mul_le_mul_of_nonneg_left hb hd.le]
  · rw [Nat.cast_mul]
    field_simp
    unfold Tight at ht
    linarith only [hb, ht, mul_le_mul_of_nonneg_left hb hd.le]
  · rw [Nat.cast_mul]
    field_simp
    linarith only [(div_le_iff₀ hd).mp hr']

end Spot

structure Layout (t : Tranches κ P) (e : Aspect) (N : ℕ) (δ : ℝ) where
  s (i : κ) : Spot e N δ (t.q i)
  gap {i j} : i ≠ j → (s i).top < (s j).bottom ∨ (s j).top < (s i).bottom
  tol : 0 < δ
  pos : 0 < N

theorem Tranches.layout [Finite ι] [Fintype κ] (t : Tranches κ P)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : ∀ i, Tight (δ/2) (t.q i)) :
    ∃ c > 0, ∀ e : Aspect, e.val < c → ∀ N : ℕ, 0 < N →
      Nonempty (Layout t e N δ) := by
  let r := Fintype.equivFin κ
  let f (i : κ) := 8 ^ (r i).val
  have boost (i j) (h : r i < r j) : 4*(f i+1) ≤ f j+1 := by
    have hh : f i*8 ≤ f j := by
      unfold f
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    have : 0 < f i := by unfold f; positivity
    omega
  choose c hc ok using fun i => Spot.place hd (ht i) (f i)
  obtain ⟨d,hp,h⟩ := lower_pos hc
  refine ⟨d,hp,fun e he N hn => ?_⟩
  choose s hs using fun i => ok i e (he.trans (h i)) N hn
  refine ⟨⟨s, ?_, hd, hn⟩⟩
  intro i j hij
  rcases lt_or_gt_of_ne (r.injective.ne hij) with lt|gt
  · exact .inl ((s i).gap (s j) hd' (by rw [hs,hs]; exact boost i j lt))
  · exact .inr ((s j).gap (s i) hd' (by rw [hs,hs]; exact boost j i gt))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
