module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob.SelectorPair

@[expose] public section
noncomputable section

/-!
# Realizing the selector

First realize a fixed-line formula after sign choices, using the geometric
bins and final splits. Then sign-split and assemble.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

namespace Knob

open Filter
variable (k : Knob)
variable {W : Type} [CommRing W] [Shop W] {M : Clock W} {d : ℕ}

/-- A truncation far enough for sign margin 1/(M d). -/
lemma truncation (hk : 1 / M d ≤ k.h) :
    ∃ n : ℕ, 0 < n ∧ (2:ℝ)*n ≤ M (d+1) ∧
      ∀ i > d, k.plus (-n) + 1 / M i ≤ 1 / M d ∧ M d ≤ k.plus n - 1 / M i := by
  let n := ⌈M d ^ 3⌉₊
  have mp := M.pos d
  have pn : 0 < M d ^ 3 := pow_pos mp _
  refine ⟨n, Nat.ceil_pos.mpr pn, ?_, ?_⟩
  · calc
      _ ≤ 4*M d ^ 3 := by
        linarith [one_le_pow₀ (n := 3) (M.one d), Nat.ceil_lt_add_one pn.le]
      _ ≤ M d ^ 4 := by
        rw [pow_succ' _ 3]
        exact mul_le_mul_of_nonneg_right (by linarith [M.huge d]) pn.le
      _ ≤ _ := M.step (by omega) (by decide)
  intro i hi
  have a : 2*M d ≤ (n:ℝ)*k.h :=
    calc
      _ ≤ M d ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (M.two d) mp.le
      _ = M d ^ 3 * (1 / M d) := by field_simp
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) hk (by positivity) (Nat.cast_nonneg _)
  have b : 2*M d ≤ k.plus n := by
    rw [plus, Int.cast_natCast]; linarith [Real.add_one_le_exp ((n:ℝ)*k.h)]
  constructor
  · rw [show k.plus (-n) = 1 / k.plus n by simp [plus, neg_mul, Real.exp_neg]]
    have p : 0 < 2*M d := by positivity
    refine (add_le_add (one_div_le_one_div_of_le p b)
      (one_div_le_one_div_of_le p (M.step_two hi))).trans ?_
    exact le_of_eq (by field_simp; norm_num)
  · linarith [one_div_le_one_div_of_le zero_lt_one (M.one i), M.one d]

variable {B C : ℝ} {x y : W}

/-- Final splits array. -/
private lemma runGrid (l : Line) {F G : ℤ → W} {n : ℕ}
    (hf : ∀ i, M.Fits d (F i) B) (hg : ∀ j, M.Fits d (G j) C)
    (hc : (bins n).card ≤ M d) :
    M.Run d (d+3) (fun u => ∃ H : ℤ → ℤ → W,
      (∀ i ∈ bins n, ∀ j ∈ bins n, M.Fits (d+3) (H i j) (B*C)) ∧
      ∀ t ∈ u, ∀ i ∈ bins n, ∀ j ∈ bins n,
        CutPair l (k.slope i j) (M (d+3)) (t (F i)*t (G j))
          (t (H i j)) (t (F i)*t (G j) - t (H i j))) := by
  have p (i j) := ((hf i).mul (hg j) (show d < d+2 by omega)).high
    l (k.slope i j) (show d+2 < d+3 by omega)
  have q (i) := Clock.Run.finset (i := d+1) (bins n) (fun j _ => p i j)
    (by omega) (by omega) (hc.trans (M.mono (by omega)))
  refine (Clock.Run.finset (bins n) (fun i _ => q i) (by omega) (by omega) hc).map ?_
  intro u hu
  have ex (i) (hi : i ∈ bins n) (j) (hj : j ∈ bins n) :
      ∃ z, M.Fits (d+3) z (B*C) ∧ ∀ t ∈ u, CutPair l (k.slope i j) (M (d+3))
        (t (F i)*t (G j)) (t z) (t (F i)*t (G j) - t z) := by
    obtain ⟨_,e,h⟩ := hu i hi
    obtain ⟨_,e',z,f,c⟩ := h j hj
    exact ⟨_, f, fun t ht => by simpa using c t (e' (e ht))⟩
  choose! H f c using ex
  exact ⟨_,f,fun t ht i hi j hj => c i hi j hj t ht⟩

lemma runLine (hk : 1 / M d ≤ k.h) (l : Line)
    (hx : M.Fits d x B) (hy : M.Fits d y C) :
    M.Run d (d+8) (fun u => ∃ z, M.Fits (d+8) z (B*C) ∧
      ∀ t ∈ u, Zone l (t x) (1 / M d) (M d) → Zone l (t y) (-M d) (-(1 / M d)) →
        k.SameLine l (t x) (t y) (t z)) := by
  obtain ⟨n,hn,hc,tr⟩ := k.truncation hk
  have hc' : (n:ℝ) ≤ M (d+1) := by linarith
  have card {i} (h : d+1 ≤ i) : (bins n).card ≤ M i := by
    simpa using hc.trans (M.mono h)
  refine Clock.Run.before ?_ (show d ≤ d+1 by omega)
  refine ((hx.mono (by omega)).slice (j := d+2) l k.plus hn hc' (by omega)).bind ?_
  rintro u ⟨F,f,c⟩
  refine ((hy.mono (by omega)).slice (j := d+3) l k.minus hn
    (hc'.trans (M.mono (by omega))) (by omega)).bind ?_
  rintro v ⟨G,g,c'⟩
  refine (k.runGrid l (fun i => (f i).mono (by omega)) g (card (by omega))).bind ?_
  rintro w ⟨H,h,c''⟩
  refine .pure (by omega)
    ⟨∑ i ∈ bins n, ∑ j ∈ bins n, H i j, ?_, ?_⟩
  · have ne : (bins n).Nonempty := ⟨0, mem_bins.mpr (by omega)⟩
    refine Clock.Fits.sum' (i := d+7) ?_ (by omega) (card (by omega)) ne
    exact fun i hi => .sum' (h i hi) (by omega) (card (by omega)) ne
  · rintro t ⟨a,b,ct,-⟩ zx zy
    obtain ⟨lm,rm⟩ := tr (d+2) (by omega)
    simp only [map_sum]
    refine k.same_of_cuts hn (M.nn _) (M.nn _) (c t a) (c' t b) (zx.mono lm rm)
      ?_ (c'' t ct)
    obtain ⟨ll,rr⟩ := tr (d+3) (by omega)
    rw [minus,neg_neg,minus]
    exact zy.mono (by linarith only [rr]) (by linarith only [ll])

/-! Sign assembly -/

lemma assemble {R : Type} [CommRing R] [Spectra R] [Spectral R]
    {x y : R} {F : Bool → R} {G H : Bool → Bool → R} {S T}
    (hf : Signed first S x F)
    (hg : ∀ p, Signed (next p) T y (G p))
    (hh : ∀ p q, k.SameLine (both p q) (F p) (G p q) (H p q)) :
    k.Selects x y (∑ p, ∑ q, H p q) := by
  intro I hI
  filter_upwards [eventually_all.mpr fun p => eventually_all.mpr fun q => hh p q I hI,
    eventually_all.mpr fun p => cues_small (hf.proj (k.mid I) p),
    eventually_all.mpr fun p => eventually_all.mpr fun q =>
      cues_small ((hg p).proj (k.other I) q)] with c eh ef eg
  simp only [map_sum,eh,ef,eg,Finset.sum_add_distrib]
  simp only [← map_sum,← Finset.mul_sum,fun p => (hg p).sum,← Finset.sum_mul,
    hf.sum, kernel, heart, map_add]

theorem run (hk : 1 / M d ≤ k.h) (hx : M.Fits d x B) (hy : M.Fits d y C) :
    M.Run d (d+14) (fun u => ∃ z, M.Fits (d+14) z (B*C) ∧
      ∀ t ∈ u, k.Selects (t x) (t y) (t z)) := by
  have cb (i) : Fintype.card Bool ≤ M i := by simpa using M.two i
  refine (hx.sign first (show d < d+1 by omega)).bind ?_
  rintro u ⟨F,f,c⟩
  refine (Clock.Run.many (fun p => (hy.mono (show d ≤ d+2 by omega)).sign
    (next p) (show d+2 < d+3 by omega)) (by omega) (by omega) (cb _)).bind ?_
  intro v hv
  choose v' ev G g c' using hv
  have hk' : 1 / M (d+4) ≤ k.h :=
    (one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))).trans hk
  have buy (s : Bool × Bool) := k.runLine hk' (both s.1 s.2)
    ((f s.1).mono (by omega)) ((g s.1 s.2).mono (by omega))
  have card : Fintype.card (Bool × Bool) ≤ M (d+3) := by
    exact le_trans (by norm_num) (M.huge _)
  refine (Clock.Run.many buy (by omega) (by omega) card).bind ?_
  intro w hw
  choose w' ew H h c'' using hw
  refine .pure (by omega) ⟨∑ p, ∑ q, H (p,q), ?_, ?_⟩
  · refine .total (i := d+13) (fun p => .total (fun q => h (p,q)) (by omega) (cb _))
      (by omega) (cb _)
  · rintro t ⟨tu,tv,tw,-⟩
    simp only [map_sum]
    have cf := (c t tu).mono (M.mono (show d+1 ≤ d+4 by omega))
    have cg (p) := (c' p t (ev p tv)).mono (M.mono (show d+3 ≤ d+4 by omega))
    refine k.assemble cf cg fun p q =>
      c'' (p,q) t (ew _ tw) (cf.plus p q) ?_
    exact Signed.minus (l := first.dir p) (cg p) q

end Knob
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
