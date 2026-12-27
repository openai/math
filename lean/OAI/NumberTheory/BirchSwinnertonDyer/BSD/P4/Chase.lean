module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Brisk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChaseImpl.ChaseImpl

/-! # Arithmetic estimates on the paired lanes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Shore Rope P3.Paired Filter

/-- A clearing horizon for the finite window list at a tier. -/
def PierHigh (k : ℕ) (z : ℝ) : Prop :=
  ∃ S c, Set.Finite S ∧ (program P₀).FineAt k S c ∧
    ∀ w ∈ S, Spoke.height (fun _ => w) < Real.exp z

theorem eventually_pierHigh (k : ℕ) : ∀ᶠ z in atTop, PierHigh k z := by
  obtain ⟨S,c,m,g⟩ := program_quality P₀ k
  have : ∀ᶠ z in atTop, ∀ w ∈ S, Spoke.height (fun _ => w) < Real.exp z :=
    m.eventually_all.mpr fun _ _ => Real.tendsto_exp_atTop.eventually (eventually_gt_atTop _)
  exact this.mono fun _ h => ⟨_,_,m,g,h⟩

variable {R : P2.Realization} {X Y : ℤ → Shore R}

/-- Quantitative recurrence output in range [a,b] above clearing threshold z. -/
def Chases (z a b : ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ q r, max q z + b ≤ r → ∀ w : Place ℚ,
    EW (↑) (ell ∘ (↑)) (fun _ => w) (fun _ => q) (fun _ => r)
      (fun _ => a) (fun _ => b) f


namespace Basin
variable (B : Basin) (M : Primary) {k : ℕ} {z : ℝ}

theorem delta_chases (h : PierHigh 0 z) (t : Tag) :
    Chases z 9 (7*T₀) (B.delta M t) := by
  exact ChaseImpl.delta B M h t

theorem readOld_chases (h : PierHigh 0 z) :
    Chases z (-1) (4*T₀) (B.readOld M) := by
  exact (ChaseImpl.read B M h).1

theorem readNew_chases (h : PierHigh 0 z) :
    Chases z (-1) (4*T₀) (B.readNew M) := by
  exact (ChaseImpl.read B M h).2

theorem spotOld_chases (h : PierHigh k z) :
    Chases z 9 (((k:ℝ)+2)*(7*T₀)) (B.spotOld M k) := by
  exact (ChaseImpl.spot B M h).1

theorem spotNew_chases (h : PierHigh k z) :
    Chases z 9 (((k:ℝ)+2)*(7*T₀)) (B.spotNew M k) := by
  exact (ChaseImpl.spot B M h).2

end Basin

namespace Chases
variable {z a b : ℝ} {f : ∀ i, X i ⟶ Y i} (h : Chases z a b f)
include h


lemma reaches {q r} (k : max q z + b ≤ r) (i) : (f i).Reaches q r :=
  (h q r k Shore.arch).reaches i

lemma cut (q) : ∃ r, ∀ i, (f i).Reaches q r :=
  ⟨_,h.reaches le_rfl⟩

lemma betti : ARuns (↑) (ell ∘ (↑)) (fun _ => a) (fun _ => b)
    (fun i => (f i).betti) :=
  (h 0 _ le_rfl Shore.arch).betti

lemma le : a ≤ b := h.betti.span.le 0

lemma zone (p : Nat.Primes) :
    ∃ e : ℤ → ℝ, Poly (↑) e ∧
      ∀ i x, (f i).Allows p x (bow a b x - e i) :=
  let ⟨_,me,k⟩ := (h 0 _ le_rfl (.finite p)).zone
  ⟨_,me.poly_ell,fun i => k i p rfl⟩

lemma forward {I : Type} {s : I → ℝ} {n : I → ℤ}
    (mn : Poly s (fun i => (n i : ℝ))) (p : Nat.Primes) {x : I → ℝ}
    (mx : Poly s x) :
    ∃ y, Poly s y ∧ ∀ i, (f (n i)).Allows p (x i) (y i) :=
  let ⟨_,me,k⟩ := h.zone p
  ⟨_, (((Poly.const ..).mul mx).min ((Poly.const ..).mul mx)).sub
    ((me.comp n).mono mn), fun _ => k _ _⟩


lemma threshold (d : 9 ≤ a) (p : Nat.Primes) :
    ∃ u : ℤ → ℝ, Poly (↑) u ∧ ∀ i x, u i ≤ x → (f i).Allows p x (1000*x) := by
  obtain ⟨e,me,k⟩ := h.zone p
  refine ⟨_,me.abs,fun i x hx => (k i x).mono le_rfl ?_⟩
  have hx' : 0 ≤ x := (abs_nonneg _).trans hx
  rw [bow.positive h.le hx']
  have l : 1001 ≤ Real.exp a := by
    refine le_trans ?_ (Real.exp_le_exp.mpr d)
    rw [show (9 : ℝ) = (18:ℕ) * (1/2 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _)
  linarith only [mul_le_mul_of_nonneg_right l hx', le_of_abs_le hx]

lemma zippy (d : 9 ≤ a) (l : ℤ) :
    ∀ᶠ s : Soundings in atTop, ∀ i, s.Zippy (f i) (i-l) := by
  choose e me k using h.threshold d
  have m (p) : Poly (↑) (fun i => e p (i+l)) :=
    ((me p).comp _).mono (by simpa using
      (Poly.refl (fun i : ℤ => (i:ℝ))).add (Poly.const _ (l:ℝ)))
  exact (Soundings.eventually_ge _ m).mono fun s t i p x hx => k p i x
    ((show e p i ≤ s.β p (i-l) from by simpa using t p (i-l)).trans hx)

end Chases


namespace Basin

variable (B : Basin) (M : Primary)

lemma eventually_brisk : ∀ᶠ s : Soundings in atTop, s.Brisk (B.pair M) :=
  let ⟨_,h⟩ := (eventually_pierHigh 0).exists
  Soundings.eventually_brisk _ fun t => (B.delta_chases M h t).threshold le_rfl

lemma eventually_spot (k : ℕ) :
    ∀ᶠ s : Soundings in atTop,
      (∀ i, s.Stream (B.spotOld M k i) (i-1) i) ∧ ∀ i, s.Stream (B.spotNew M k i) i i := by
  obtain ⟨_,h⟩ := (eventually_pierHigh k).exists
  filter_upwards [(B.spotOld_chases M h).zippy le_rfl 1,
    (B.spotNew_chases M h).zippy le_rfl 0] with s p q
  simp only [sub_zero] at q
  exact ⟨fun i => (p i).stream (by simp), fun i => (q i).stream (by simp)⟩

lemma chase_shift {z q r} (h : PierHigh 0 z) (g : max q z + 7*T₀ ≤ r) :
    Soundings.Shift (B.pair M) q r where
  le := by linarith [le_max_left q z,T₀_pos]
  reaches t := (B.delta_chases M h t).reaches g

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
