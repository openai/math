module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Visibility
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Bootstrap
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-! # Controlling costs of paths along the grid -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory Filter

variable {C : TriCat.{0}} {P : Price C} {a : Bow C}
  {j : ℕ} {δ : ℝ}

/-- Many transfers on fresh supports; if total loss is small
then costs grow only linearly. -/
lemma iter_weight {w : ℝ} (hw : 0 ≤ w) (hp : P.Sends P a.T δ)
    (hm : ∀ X, w * P.mass (a.T.obj X) ≤ (1+δ)*P.mass X)
    (hd : 0 ≤ δ) (hj : j*δ ≤ 1/2) :
    P.Sends P (a^j).T (j*δ) ∧
      ∀ X, w^j * P.mass ((a^j).T.obj X) ≤ (1+2*(j*δ)) * P.mass X := by
  induction j with
  | zero =>
    simp
    exact (Price.Display.refl _).sends
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at *
    have hj' : j*δ ≤ 1/2 := by linarith
    obtain ⟨p,m⟩ := ih hj'
    rw [pow_succ,pow_succ]
    refine ⟨p.trans hp, fun X => ?_⟩
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hm _) (by positivity)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (m X) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hj' hd])
      (P.mass_nonneg X)

lemma Loss.iter (h : Loss P a.T δ) (hd : 0 ≤ δ) (hj : j*δ ≤ 1/2) :
    P.Sends P (a^j).T (j*δ) ∧
      ∀ X, P.mass ((a^j).T.obj X) ≤ (1+2*(j*δ)) * P.mass X := by
  simpa using iter_weight zero_le_one h.phase (fun X => by simpa using h.mass X) hd hj

/-- Weighted longer path rank bounded by the short path rank, with only a
constant cost (assuming the remaining continuation has bounded cost). -/
lemma Tight.long_weight (t : Tight P a) {b : Bow C} {w : ℝ} (hw : 0 ≤ w)
    (m : ∀ I, w * P.mass (b.T.obj I) ≤ 2*P.mass I)
    {p : ℝ} {X : C} (hx : P.Icc (p+1/8) (p+1-1/8) X) :
    w * P.rk p ((a*b).β.app X) ≤ 32 * P.rk p (a.β.app X) := by
  obtain ⟨_,I,_,_,_,_,_,eq,_,_,_,_,e,band⟩ := P.factor_band (a.β.app X)
    ((t.src.ge hx.1).weaken (by linarith : p+1/16 ≤ _))
    (P.low_mono (t.dst.low hx.2) (by linarith : _ ≤ p+1-1/16))
    (by linarith : _ ≤ p+1) (by linarith)
  rw [← e, Bow.mul_beta', ← eq, b.T.map_comp, ← Category.assoc]
  exact (mul_le_mul_of_nonneg_left (P.rk_mass_middle ..) hw).trans
    ((m I).trans (by linarith only [P.mass_le_r16 band]))

lemma Tight.long (t : Tight P a) {b : Bow C}
    (m : ∀ I, P.mass (b.T.obj I) ≤ 2*P.mass I)
    {p : ℝ} {X : C} (hx : P.Icc (p+1/8) (p+1-1/8) X) :
    P.rk p ((a*b).β.app X) ≤ 32 * P.rk p (a.β.app X) := by
  simpa using t.long_weight (b := b) zero_le_one (fun I => by simpa using m I) hx

lemma sends_source (h : P.Sends P a.A 0) (j : ℕ) : P.Sends P (a^j).A 0 := by
  induction j with
  | zero => rw [pow_zero]; exact (Price.Display.refl _).sends
  | succ j ih => rw [pow_succ, ← add_zero (0:ℝ)]; exact ih.trans h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory Filter

variable {C : TriCat.{0}} {P : ℝ → Price C} {a : Bow C}
  {j g : ℕ} {u r : ℝ} {G : Grid}

lemma Rate.tight (h : Rate P g a r) (hu : 1 ≤ u) (hj : r*(128*j)^g ≤ u) :
    Tight (P u) (a^j) ∧ ∀ X, (P u).mass ((a^j).T.obj X) ≤ 2 * (P u).mass X := by
  rcases Nat.eq_zero_or_pos j with he|hp
  · rw [he, pow_zero]
    have t := (Price.Display.refl (P u)).sends
    refine ⟨⟨t,t.mono (by norm_num)⟩, fun X => ?_⟩
    simp
    linarith [(P u).mass_nonneg X]
  let δ := (128*(j:ℝ))⁻¹
  have jl : (1:ℝ) ≤ j := by exact_mod_cast hp
  have jl' : (0:ℝ) < j := by linarith
  have dp : 0 < δ := by unfold δ; positivity
  have cost : j*δ = 1/128 := by unfold δ; field_simp
  have loss := h.loss u δ hu dp ((inv_le_one₀ (by positivity)).mpr (by linarith)) (by
    unfold δ
    rw [inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm]
    exact hj)
  obtain ⟨p,m⟩ := loss.iter dp.le (by linarith : j*δ ≤ 1/2)
  rw [cost] at p m
  exact ⟨⟨sends_source (h.src _ hu) _,p⟩,fun X =>
    (m X).trans (mul_le_mul_of_nonneg_right (by norm_num) ((P u).mass_nonneg X))⟩

lemma Grid.one_pow (G : Grid) (n : ℕ) : 1 ≤ G.b^n := one_le_pow₀ G.base.le

lemma Grid.fast (G : Grid) (n : ℕ) :
    (2^n : ℝ) * (2^n : ℝ)^G.g ≤ G.b^(G.s*n) := by
  rw [← pow_succ', ← pow_mul, mul_comm, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) G.growth _

lemma Grid.fast_eventually (G : Grid) (c : ℝ) :
    ∀ᶠ n in atTop, c * (2^n : ℝ)^G.g ≤ G.b^(G.s*n) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop n] with k hk
  refine le_trans ?_ (G.fast k)
  exact mul_le_mul_of_nonneg_right
    (hn.le.trans (pow_le_pow_right₀ (by norm_num) hk)) (by positivity)

lemma Grid.higher (G : Grid) (c : ℝ) :
    ∀ᶠ n in atTop, c * (2^n : ℝ) ≤ G.b^(G.s*n) := by
  filter_upwards [G.fast_eventually |c|] with k h
  exact le_trans (mul_le_mul (le_abs_self _) (le_self_pow₀ (one_le_pow₀ (by norm_num)) G.degree.ne')
    (by positivity) (by positivity)) h

lemma Grid.room (hf : G.Fits r j) (hr : 0 ≤ r)
    (n : ℕ) {k i : ℕ} (hk : k ≤ n+1) (hi : G.s*n ≤ i) :
    r * (128 * ↑(j * 2^k))^G.g ≤ G.b^i := by
  push_cast
  calc
    _ ≤ r * ((256 * j) * (2^n : ℝ))^G.g := by
      gcongr r * ?_^_
      have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
      rw [pow_succ] at p
      linarith only [mul_le_mul_of_nonneg_left p
        (by positivity : (0:ℝ) ≤ j)]
    _ ≤ (2^n : ℝ) * (2^n : ℝ)^G.g := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hf.2.trans (one_le_pow₀ (by norm_num))) (by positivity)
    _ ≤ _ := (G.fast n).trans (pow_le_pow_right₀ G.base.le hi)

lemma Rate.ladder (h : Rate P G.g a r) (hf : G.Fits r j) (hp : G.ready P) :
    Ladder (G.run P) G.s (a^j) where
  adj m := by
    unfold Grid.run
    rw [pow_succ]
    exact hp _ (G.one_pow _)
  tight n := by
    rw [← pow_mul]
    exact (h.tight (G.one_pow _) (G.room hf h.nonneg n (Nat.le_succ _) le_rfl)).1
  next n i hi := by
    rw [← pow_mul]
    exact (h.tight (G.one_pow _) (G.room hf h.nonneg n le_rfl hi)).1

lemma Grid.mass_growth (hp : G.ready P) (n : ℕ) (X : C) :
    (P (G.b^n)).mass X ≤ 2^n * (P 1).mass X ∧
    (P 1).mass X ≤ 2^n * (P (G.b^n)).mass X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have s := hp _ (G.one_pow n)
    exact ⟨by linarith only [s.mass_le X, ih.1],
      ih.2.trans (by rw [mul_assoc]; gcongr; exact s.mass_ge X)⟩


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

/-! ## Closure and use of sharp bounds -/

open CategoryTheory Filter

variable {C : TriCat.{0}} {P : ℕ → Price C} {a : Bow C}
  {f g : C → ℝ} {s : ℕ} {c d : ℝ}

lemma Sharp.rough (h : Sharp P s a f c) : Rough P s a f := by
  intro e he
  refine ⟨(2*2^s), by positivity, ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop n] with k hk
  refine (h k).mono (by norm_num) ?_ (by positivity)
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (hn.le.trans (pow_le_pow_right₀ (by norm_num) hk)) (by positivity)

lemma Sharp.add (h : Sharp P s a f c) (k : Sharp P s a g d) :
    Sharp P s a (f+g) (c+d) := by
  intro n p X hx
  rw [Pi.add_apply]
  linarith only [h n hx, k n hx, abs_add_le (f X) (g X)]

lemma Sharp.zero : Sharp P s a 0 0 := by
  intro n p X hx
  simp

lemma Sharp.smul (h : Sharp P s a f c) (x : ℝ) :
    Sharp P s a (x • f) (|x| * c) := by
  intro n p X hx
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (h n hx) (abs_nonneg x)]


lemma Sharp.span {S : Set (C → ℝ)} (h : ∀ x ∈ S, ∃ c, Sharp P s a x c)
    (hf : f ∈ Submodule.span ℝ S) :
    ∃ c, Sharp P s a f c := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨_,Sharp.zero⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨_,w⟩ := ih
    obtain ⟨_,z⟩ := jh
    exact ⟨_,w.add z⟩
  | smul x _ _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,w.smul x⟩

lemma Sharp_of_mem_closure {S : Set (C → ℝ)} (h : ∀ x ∈ S, Sharp P s a x c)
    (hf : f ∈ closure S) : Sharp P s a f c := by
  intro n p X hx
  change f ∈ {f : C → ℝ | |f X| ≤ _}
  exact closure_minimal (fun x mx => h x mx n hx)
    (isClosed_le ((continuous_apply X).abs) continuous_const) hf

lemma Sharpen (boot : Bootstrap)
    {P : ℝ → Price C} {G : Grid} {M r : ℝ} {j : ℕ} (hp : G.ready P)
    (hr : Rate P G.g a r) (hm : Measured P a f M) (hj : G.Fits r j)
    (h : Rough (G.run P) G.s (a^j) f) :
    Sharp (G.run P) G.s (a^j) f (cost G.s * M) := by
  refine boot (hr.ladder hj hp) hm.charge (fun n => ?_) hm.pos ?_ h
  · rw [← pow_mul]
    exact hm.scales _ (G.one_pow _) _
  · simpa [Grid.run] using hm.bound
