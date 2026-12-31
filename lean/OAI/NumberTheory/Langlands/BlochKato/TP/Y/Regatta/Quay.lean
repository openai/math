module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Bay

/-!
# Descending charge for passive

Splice improved low caps onto global, starting with the trivial
high range. Gap decays dyadically, splicing needs overlap
extending dyadically farther to the right. Each step therefore
pays log-mass growing **linearly** with step index n, while the
charge rate decays like 2^(-n).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

/-- Races of passive estimates with geometric scale. -/
structure Regatta where
  H : ℝ
  δ : ℝ
  big : 2 ≤ H
  pos : 0 < δ

namespace Regatta

variable (p : Regatta)

def S (n : ℕ) := (512*p.H) * 2^n
def swell (n : ℕ) := 24 * p.S n^2 * p.δ

theorem Hpos : 0 < p.H := by linarith [p.big]

theorem strong (n) : 16 ≤ p.S n := by
  unfold S
  exact le_trans (by linarith [p.big])
    (le_mul_of_one_le_right (by linarith [p.big]) (one_le_pow₀ (by norm_num)))

theorem ordered : Monotone p.S := fun _ _ le =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (by linarith [p.big])

theorem S_pos (n) : 0 < p.S n := by linarith [p.strong n]

theorem swell_pos (n) : 0 < p.swell n := by
  have := p.S_pos n
  exact mul_pos (by positivity) p.pos

private theorem Sstep (n) : p.S (n+1) = p.S n * 2 := by unfold S; ring

private theorem jump (n) : p.swell (n+1) = 4 * p.swell n := by
  unfold swell
  rw [Sstep]; ring

def window (n) := (2^n*32)*p.swell n

theorem some_window : ∃ n, 1 ≤ p.window n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/p.δ) (by norm_num : (1:ℝ)<2)
  use n
  unfold window swell
  refine ((div_le_iff₀ p.pos).mp hn.le).trans (mul_le_mul
    (le_mul_of_one_le_right (by positivity) (by norm_num))
    (le_mul_of_one_le_left p.pos.le (by nlinarith [p.strong n]))
    p.pos.le (by positivity))

def stop := Nat.find p.some_window

private def gap (n : ℕ) := (1:ℝ) / 2^n
private theorem gap_mono (n) : gap (n+1) ≤ gap n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) n.le_succ)

private theorem slack (n) : 2 / p.S n ≤ gap (n+1) := by
  refine (div_le_div_iff₀ (p.S_pos n) (by positivity)).mpr ?_
  rw [pow_succ,S]
  nlinarith [p.big, show 0 < (2:ℝ)^n by positivity]

private theorem tax (n) : p.swell (n+1) + p.swell (n+1) + p.swell (n+1) ≤
    p.swell n + p.window n * (gap n - gap (n+1)) := by
  have eq : p.window n * (gap n - gap (n+1)) = 16 * p.swell n := by
    unfold window gap
    rw [pow_succ]
    field_simp; ring
  rw [eq,jump]
  linarith [p.swell_pos n]

private def tail (n) := 1280*((n:ℕ)+7:ℝ) / p.S n
private theorem tail_pos (n) : 0 < p.tail n := div_pos (by positivity) (p.S_pos n)
private theorem price (n : ℕ) :
    p.tail (n+1) + 640*(n+6:ℝ)/p.S n = p.tail n := by
  unfold tail
  rw [Sstep]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem width (n : ℕ) (r : Rim) (le : r.r ≤ p.window n) :
    Real.log r.r - Real.log (12 * p.S n^2 * p.δ) ≤ n+6 := by
  have pos : 0 < 12 * p.S n^2 * p.δ := by
    have := p.S_pos n
    exact mul_pos (by positivity) p.pos
  have eq : p.window n = 2^(n+6) * (12 * p.S n^2 * p.δ) := by
    unfold window swell; ring
  rw [eq] at le
  refine sub_le_iff_le_add.mpr ((Real.log_le_log r.pos le).trans ?_)
  rw [Real.log_mul (by positivity) pos.ne',Real.log_pow]
  push_cast
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  exact add_le_add (mul_le_of_le_one_right (by positivity) (by linarith)) le_rfl

open Cap Shape Projector ED

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U}

omit [Module ℝ U] in
private theorem through_one (G : AddSubgroup B.Trunc) :
    thru (B := B) ⟨1,one_pos,le_rfl⟩ G ≤ G := by
  intro x hx
  have eq : B.clock.cut 1 x = x := Spectrum.Trunc.ext x.below.eq
  rw [← eq]; exact hx

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
  [Algebra K0 R] [Quartic] [Package] [SMulCommClass K0 E.R R]

theorem win {X : Shape B ℝ} {ι : Type} [Nonempty ι] {C : ι → Shape B ℝ}
    (h : X.Regular) (hc : ∀ i, (C i).Regular)
    {A : Line B.Trunc} {d f : U} {V : ℝ} (hf : 0 ≤ f) (hV : 0 ≤ V)
    (pass : ∀ i, Under (pipe (C i) d (p.δ • f) 0) A)
    (shape : ∀ n ≤ p.stop, Bay E X C d f (p.S n) V) :
    E.Force (V * (32/p.H)) (fun m =>
      Under (pipe X (d+f) (p.swell 0 • f) (p.swell 0)) (map (B.onTrunc.actAlg E m) A)) := by

  have low (n) (hn : n ≤ p.stop) (r : Rim) (le : r.r ≤ p.window n) :
      E.Force (V * (640*(n+6:ℝ)/p.S n)) (fun m =>
        Under (thru r (eddy X d f (gap (n+1)) (p.swell n))) (map (B.onTrunc.actAlg E m) A)) :=
    Bay.charge E h hc (by linarith [p.strong n]) hV p.pos hf (p.slack n)
      pass (shape n hn) r (by positivity) (p.width n r le)
  have race (n) (hn : n ≤ p.stop) : E.Force (V * p.tail n) (fun m =>
      Under (eddy X d f (gap n) (p.swell n)) (map (B.onTrunc.actAlg E m) A)) := by
    refine Nat.decreasingInduction ?_ ?_ hn
    · intro k lt prev
      let r : Rim := ⟨p.window k, mul_pos (by positivity) (p.swell_pos k),
        le_of_not_ge (Nat.find_min p.some_window lt)⟩
      rw [← p.price k,mul_add]
      exact (prev.and (low k lt.le r le_rfl)).imp (fun _ pair =>
        Eddy.splice h hf r (gap_mono k) (by rw [p.jump k]; linarith [p.swell_pos k])
          (p.swell_pos (k+1)).le (p.tax k) pair.1 pair.2)
    · rw [← p.price p.stop]
      exact ((low p.stop le_rfl ⟨1,one_pos,le_rfl⟩ (Nat.find_spec p.some_window)).mono
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (p.tail_pos _).le) hV)).imp
          (fun _ lo => (lo.mono (through_one _)).mono (Eddy.mono h hf (gap_mono _) le_rfl))

  rw [← eddy_one, show (1:ℝ) = gap 0 by norm_num [gap]]
  refine (race _ (Nat.zero_le _)).mono (mul_le_mul_of_nonneg_left ?_ hV)
  refine (div_le_div_iff₀ (p.S_pos 0) p.Hpos).mpr ?_
  simp only [S,Nat.cast_zero,pow_zero]
  linarith [p.big]

end Regatta

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
