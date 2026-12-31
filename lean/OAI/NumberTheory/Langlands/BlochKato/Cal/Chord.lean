module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tune

/-!
# Metric and shear estimates on noise states

All the tame covariances here allow .86 on a run, so the estimates
will apply both at hue scale in final assembly and on driver
probes during pressure.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {g : Ground} {D : Hub} {r : ℝ}
variable {m n : Type} [Fintype m] [Fintype n]
variable [DecidableEq m] [DecidableEq n] {I : Type} {p : Run I}

abbrev Timbre (p : Run I) := Tame (I := m) (p.scale 0.86)

lemma Budget.width {X : Type*} [SeminormedAddCommGroup X] {x : I → X}
    (h : Budget (p.scale 0.86) x) :
    ∀ᶠ i in p.f, ‖x i‖ ≤ Noise.bound (p.k i) :=
  let g : p.M 0.86 (fun i => ‖x i‖) := h
  (g.ev (by norm_num) (by norm_num : (0.86 : ℝ) < 0.87)).mono fun _ e =>
    le_trans (le_abs_self _) e

lemma Budget.back {X : Type} [SeminormedAddCommGroup X] {x : ℕ → X} {a : ℝ}
    (h : Budget (home.scale a) x) (p : Run I) :
    Budget (p.scale a) (fun i => x (p.k i)) :=
  (Run.m_pull (p := p) (z := fun k => ‖x k‖)).mpr h

lemma Hue.timbre (p : Run I) {Q : ℕ → Point m} (q : Hue Q) :
    Timbre p fun i => Q (p.k i) := by
  have e := home.scales (by norm_num : (0.81:ℝ) ≤ 0.86)
  exact ⟨(q.1.mono e).back p,(q.2.mono e).back p⟩

lemma Tame.fits {Q : I → Point m} (q : Timbre p Q) :
    ∀ᶠ i in p.f, Noise.Fits (p.k i) (Q i) := by
  filter_upwards [q.1.width,q.2.width] with i h g
  rw [Matrix.GeneralLinearGroup.coe_inv] at g
  exact ⟨h,g⟩

omit [DecidableEq m] in
lemma levels (p : Run I) (l : m → ℕ) : ∀ᶠ i in p.f, ∀ j, Noise.Level (p.k i) (l j) :=
  eventually_all.mpr fun j =>
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).comp p.grow).eventually
      (eventually_ge_atTop _)

lemma fades (p : Run I) :
    Tendsto (fun i => Noise.loss (p.k i)) p.f (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.02)).comp p.grow

abbrev sharp (p : Run I) := small p 0.6

lemma sharp_tiny : sharp p ≤ tiny p := small_le (by norm_num)

lemma noise_sharp (p : Run I) : p.N 0.6 (fun i => Noise.tiny (p.k i)) :=
  (Run.N.inv (p := p) (by norm_num) (by norm_num : (0.6:ℝ) < 0.8)).congr
    (.of_forall fun _ => (Real.exp_neg _).symm)

/-- Allowed on a run, all entries. -/
def Chord (D : Hub) (p : Run I) (l : m → ℕ) (b : n → ℕ)
    (A : I → Matrix n m ℂ)
    (f : ∀ i, Ribbon (D.W (p.k i)) m → Ribbon (D.W (p.k i)) n) :=
  ∀ᶠ i in p.f, (sax D (p.k i)).Arrows l b (A i) (f i)

lemma Budget.safeLower {U : UFrame I} {s : U.H ℝ} {A : I → Matrix n m ℂ}
    (h : Budget s A) : Safe s fun i => lower (A i) := by
  constructor <;> refine budget_matrix.mpr ?_ <;>
    rintro (j | j) (k | k) <;> simp only [inv_lower, coe_lower,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  · exact .const _
  · exact .const _
  · exact h.entry ..
  · exact .const _
  · exact .const _
  · exact .const _
  · exact h.neg.entry ..
  · exact .const _

namespace Tune
variable (T : Tune g D r)
include T

variable (l : m → ℕ) {Q P : I → Point m}

lemma est (q : Timbre p Q) (u : Timbre p P) :
    ∀ᶠ i in p.f,
      |dist (jazz g D l (p.k i) (Q i)) (jazz g D l (p.k i) (P i))
        - √r * dist (Q i) (P i)| ≤
      √r * (Noise.loss (p.k i) * dist (Q i) (P i) + Noise.tiny (p.k i)) := by
  filter_upwards [p.tendsto.eventually (T.good (Fintype.card m)), p.tendsto.eventually T.speed,
    q.fits, u.fits, levels p l] with i good e a b c
  rw [← e]
  exact good.dist_est (T.physical _) le_rfl c a b

lemma mild (q : Timbre p Q) (u : Timbre p P)
    {b : Grant p} (hb : sharp p ≤ b) (hd : b.Pays fun i => dist (Q i) (P i)) :
    b.Pays fun i => dist (jazz g D l (p.k i) (Q i)) (jazz g D l (p.k i) (P i)) := by
  apply ((hd.times √r).add ((hd.add (hb (pays_small (noise_sharp p)))).times √r)).pay
  filter_upwards [T.est l q u, (fades p).eventually (ge_mem_nhds zero_lt_one)] with i h e
  apply le_add_of_sub_left_le
  exact (le_trans (le_abs_self _) h).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_of_le_one_left ((Q i).dist_nonneg _) e) _) (Real.sqrt_nonneg _))

lemma metric (Q P : Point m) :
    Tendsto (fun k => dist (jazz g D l k Q) (jazz g D l k P)) home.f
      (𝓝 (√r * dist Q P)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (T.est (p := home) l (.const Q) (.const P)) ?_
  simpa using (((fades home).mul_const (dist Q P)).add
    (noise_sharp home).limit).const_mul √r

variable {d : m ⊕ n → ℕ} {A : I → Matrix n m ℂ}
    {f : ∀ i, Ribbon (D.W (p.k i)) m → Ribbon (D.W (p.k i)) n}

lemma chord {Q : I → Point (m ⊕ n)} (q : Timbre p Q)
    (a : Chord D p (d ∘ Sum.inl) (d ∘ Sum.inr) A f) :
    (sharp p).Pays fun i =>
      dist (push (Noise.lowerGate (f i)) (jazz g D d (p.k i) (Q i)))
        (jazz g D d (p.k i) (lower (A i) • Q i)) := by
  apply ((pays_small (noise_sharp p)).times √r).pay
  filter_upwards [p.tendsto.eventually (T.good (max (Fintype.card m) (Fintype.card n))),
    p.tendsto.eventually T.speed, q.fits, levels p d, a] with i good e fits h ha
  rw [← e]
  exact good.lower_est (T.physical _) (le_max_left ..) (le_max_right ..) h fits ha

lemma chordNear {Q P : I → Point (m ⊕ n)} (q : Timbre p Q) (u : Timbre p P)
    (a : Chord D p (d ∘ Sum.inl) (d ∘ Sum.inr) A f) (c : Budget (p.scale 0.86) A)
    {b : Grant p} (hb : sharp p ≤ b)
    (hd : b.Pays fun i => dist (lower (A i) • Q i) (P i)) :
    b.Pays fun i =>
      dist (push (Noise.lowerGate (f i)) (jazz g D d (p.k i) (Q i)))
        (jazz g D d (p.k i) (P i)) :=
  ((hb (T.chord (d := d) q a)).add (T.mild d (q.act c.safeLower) u hb hd)).pay
    (.of_forall fun _ => dist_triangle ..)

end Tune

end OAI.NumberTheory.Langlands.BlochKato.Cal
