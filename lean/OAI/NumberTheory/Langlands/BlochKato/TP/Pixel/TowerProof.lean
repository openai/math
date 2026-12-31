module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.StepProof
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.EraProof
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short

/-!
# Pixel: tower proof

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}


open TimeGroup

namespace Rim
variable {q : Bells I} {t : HT I} {E F : HS I K} {a b : HB I}

lemma period (q : Nat.Primes) : (pier q).period = logPrime q := by simp [pier, logPrime]

lemma pitch (q : Nat.Primes) : 0 < logPrime q := by
  rw [← period]
  exact Place.finite_period_pos _

lemma fit_log (h : Portable q) : TimeFit (fun n i => logPrime (q n i)) := by
  refine RowQP.congr h ?_
  filter_upwards with n i
  rw [abs_of_pos (pitch _), logPrime, exp_log]
  exact_mod_cast (q n i).property.pos

lemma tower_add (u : Tower q t E) (v : Tower q t F) : Tower q t (E+F) where
  nn := add_nonneg u.nn v.nn
  short := u.short.add v.short
  support := by
    filter_upwards [u.support,v.support,((draw E).add (draw F)).eventually] with n u v e i z
    rw [e]
    change 0 < (reps E n i : Seam K) z + (reps F n i : Seam K) z → _
    intro h
    by_cases w : 0 < (reps E n i : Seam K) z
    · exact u i z w
    · exact v i z (by linarith)

lemma hails_mono (u : Hails q a b E) (h : E ≤ F) : Hails q a b F := by
  unfold Hails at *
  ultra [u,h] with n u h i
  obtain ⟨p,_,s⟩ := u i
  exact ⟨p,_,fun z hz => (s z hz).trans (mul_le_mul_of_nonneg_left (h i z) p.le)⟩


lemma at_top {l : LieQuotient K} (s : Soundings l q) (t : HT I) (a b : HB I) :
    ∃ P : HS I K, Tower q t P ∧ Hails q a b P := by
  let f n i := reps t n i - logPrime (q n i)/2
  let g n i := reps t n i + logPrime (q n i)/2
  let h n i := max |reps a n i| (|reps b n i| * exp (-f n i))
  have nn n i : 0 ≤ h n i := le_max_of_le_left (abs_nonneg _)
  have w := (fit_log s.qp).half
  have ft : TimeFit f := t.fit.add w.neg
  have gt : TimeFit g := t.fit.add w
  have hp : RowQP h := a.qp.abs.max (b.qp.abs.mul ft.neg.exponential)
  obtain ⟨P,t₁,t₂,t₃⟩ := glow K (δ := 1/5) (by norm_num) ft gt hp
    (.of_forall fun n i => ⟨by dsimp [f,g]; linarith [pitch (q n i)],nn n i⟩)
  refine ⟨P,⟨t₁,t₂,?_⟩,?_⟩
  · filter_upwards [t₃] with n t i z hz
    obtain ⟨u,v⟩ := (t i).1.support z hz
    dsimp [f,g] at u v
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · filter_upwards [t₃,s.good] with n sh o i
    dsimp only
    rw [period]
    refine ⟨pitch _, f n i, ?_⟩

    rw [show f n i + logPrime (q n i) = g n i by dsimp [f,g]; ring]
    intro z hz
    rw [(sh i).2 _ (Ico_subset_Icc_self hz),mul_div_assoc,
      ← mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (o i).tall.le (nn _ _))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine max_le_max (le_abs_self _) ?_
    rw [scale,div_eq_mul_inv, ← exp_neg]
    exact mul_le_mul (le_abs_self _) (exp_le_exp.mpr (neg_le_neg hz.1))
      (exp_pos _).le (abs_nonneg _)

end Rim


variable (K) in
theorem towerAPI [HaveSpray] : TowerAPI K where
  raise {I q l t E F} a b s e f := by
    obtain ⟨P,u,h⟩ := Rim.at_top s t a b
    exact ⟨E+F+P, le_add_of_le_of_nonneg (le_add_of_nonneg_right f.nn) u.nn,
      le_add_of_le_of_nonneg (le_add_of_nonneg_left e.nn) u.nn,
      Rim.tower_add (Rim.tower_add e f) u,
      Rim.hails_mono h (le_add_of_nonneg_left (add_nonneg e.nn f.nn))⟩
  port nn s h ij a b x y := by
    obtain ⟨_,u⟩ := (allow_print nn s).exists
    obtain ⟨_,f⟩ := u.exists
    unfold Hails at h
    ultra [a,b,Draw.eventually x, Draw.eventually y,f,h] with n a b x y f h k
    obtain ⟨_,p,_⟩ := f k
    obtain ⟨w,c,g⟩ := h k
    rw [x,y]
    refine eligible_plateau ij p (a k) (b k) ⟨w,c,fun z hz => ?_⟩
    rw [p.eqn]
    exact le_trans (max_le_max (by linarith [a k])
      (div_le_div_of_nonneg_right (by linarith [b k]) (scale_pos z).le)) (g z hz)
  erase {I q _ _} u a b s := by
    have t : RowQP (fun n i => (pier (q n i)).period) := by
      simpa only [Rim.period] using (Rim.fit_log u).qp
    exact propagate t a b s

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
