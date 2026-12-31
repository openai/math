module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Thermal

/-!
# Support consequence of saturation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open _root_.Matrix Filter EN Probability.Langlands.Cov

variable {I m n : Type} {q : Filter I} {G : I → Geo finiteKit} {r : ℝ}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {L X Y : I → Lab finiteKit}
  [Fintype m] [Fintype n]

lemma Moderate.zero : Moderate q G (0 : Probes L) where
  good := .of_forall fun _ => Tone.good_zero
  temp := ⟨0, .of_forall fun _ _ _ => abs_zero.le⟩
  bdd := ⟨0, .of_forall fun _ => by simp⟩

lemma Moderate.congr {t u : Probes L} (ht : Moderate q G t)
    (he : ∀ᶠ i in q, t i = u i) : Moderate q G u where
  good := by filter_upwards [ht.good, he]; exact fun _ hi h => h ▸ hi
  temp := by obtain ⟨c,h⟩ := ht.temp; exact ⟨c,(h.and he).mono fun _ hi => hi.2 ▸ hi.1⟩
  bdd := by obtain ⟨c,h⟩ := ht.bdd; exact ⟨c,(h.and he).mono fun _ hi => hi.2 ▸ hi.1⟩

lemma Moderate.prod (e : ∀ i, L i ≃ X i × Y i) {t : Probes X} {u : Probes Y}
    (ht : Moderate q G t) (hu : Moderate q G u) : Moderate q G (pair e t u) where
  good := (ht.good.and hu.good).mono fun _ hi => blend_good _ hi.1 hi.2
  temp := by
    obtain ⟨a,ha⟩ := ht.temp
    obtain ⟨b,hb⟩ := hu.temp
    refine ⟨max a b, ?_⟩
    filter_upwards [ha,hb] with i hi hj x y
    have h₁ := (hi (e i x).1 (e i y).1).trans (le_max_left a b)
    have h₂ := (hj (e i x).2 (e i y).2).trans (le_max_right a b)
    simp only [pair, Tone.pull, Tone.product]
    split_ifs <;> try assumption
    rcases max_choice (t i (e i x).1 (e i y).1) (u i (e i x).2 (e i y).2) with h|h <;> rwa [h]
  bdd := by
    obtain ⟨a,ha⟩ := ht.bdd
    obtain ⟨b,hb⟩ := hu.bdd
    refine ⟨√(a^2 + b^2), ?_⟩
    filter_upwards [ha,hb,ht.good,hu.good] with i hi hj gt gu
    apply Real.le_sqrt_of_sq_le
    change dist (Tone.state _ (blend (e i) (t i) (u i))) _ ^ 2 ≤ _
    rw [blend_state _ gt gu, dist_push_zero, dist_tens_zero_sq]
    gcongr

lemma moderate_of_beam {t : Probes L} (c : ℝ)
    (h : ∀ᶠ i in q, Beam (G i) (t i) (t i) c)
    (ht : ∃ a : ℝ, ∀ᶠ i in q, ∀ x y, |t i x y| ≤ a) : Moderate q G t :=
  ⟨h.mono (fun _ hi => hi.left), ht, √c, h.mono fun _ hi => Real.le_sqrt_of_sq_le hi.self.le⟩

lemma WordRate.reg (hr : WordRate q G r W) :
    ∀ᶠ i in q, (G i).rate (Cal.reg n (W i)) = Fintype.card n * r := by
  filter_upwards [hr.eq] with i hi
  rw [rate_reg,hi]

lemma WordRate.moderate_full (hr : WordRate q G r W) (a : ℝ) :
    Moderate q G (fun i => Tone.full (Cal.reg n (W i)) a) := by
  refine moderate_of_beam (a*a * (Fintype.card n * r)) ?_
    ⟨|a|, .of_forall fun i x y => by unfold Tone.full; split; simp; exact le_rfl⟩
  filter_upwards [hr.reg (n := n)] with i hi
  rw [← hi]
  exact .total

lemma WordRate.moderate_heat (hr : WordRate q G r W) (p : Ports L m W)
    {A : ∀ i, Matrix n m (W i)} (hA : ∀ᶠ i in q, On (A i)) {a : ℝ} (ha : 0 ≤ a) :
    Moderate q G (fun i => heat (p i) (A i) a) := by
  refine moderate_of_beam (a*a * (Fintype.card n * r)) ?_
    ⟨|a|, .of_forall fun i x y => by simp only [heat, Tone.single]; split <;> simp⟩
  filter_upwards [hr.reg (n := n),hA] with i hi h
  rw [← hi]
  exact h.beam _ ha ha


lemma WordRate.moderate_cool (hr : WordRate q G r W) (p : Ports L m W)
    {A : ∀ i, Matrix m n (W i)} (hA : ∀ᶠ i in q, Into (A i)) {a : ℝ} (ha : 0 ≤ a) :
    Moderate q G (fun i => cool (p i) (A i) a) := by
  refine moderate_of_beam (a*a * (Fintype.card n * r)) ?_
    ⟨|a|, .of_forall fun i x y => by simp only [cool]; split <;> simp⟩
  filter_upwards [hr.reg (n := n),hA] with i hi h
  rw [← hi]
  exact h.beam _ ha ha


variable [DecidableEq m] {j : Reward L m} {t : Probes L}

lemma JLaw.exists_lip (hj : JLaw q G r j) (hr : 0 < r) (ht : Moderate q G t) :
    ∃ c, Lip c (j t) := by
  obtain ⟨c,hc⟩ := ht.bdd
  refine ⟨c / √r, ?_⟩
  simpa only [hj.zero, sub_zero] using hj.lip ht Moderate.zero (c := c / √r) (by
    simpa only [Pi.zero_apply, Tone.state_zero, mul_div_cancel₀ _ (Real.sqrt_pos.2 hr).ne'] using hc)

lemma JLaw.congr (hj : JLaw q G r j) {u} (ht : Moderate q G t)
    (he : ∀ᶠ i in q, t i = u i) : j t = j u := by
  have hu := ht.congr he
  funext Q
  have h := hj.lip ht hu (c := 0) (by filter_upwards [he] with _ hi; simp [hi]) 1 Q
  rwa [Pi.sub_apply, Pi.sub_apply, hj.origin ht, hj.origin hu, sub_self, sub_zero,
    zero_mul, abs_nonpos_iff, sub_eq_zero] at h

private lemma support_algebra {a k s c d e b z : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (h : a * s * k ≤ e) (h' : e - d ≤ c * (s * √k))
    (hc : c^2 = a*a*k + z - 2*a*b) :
    a * (s*b - d) ≤ s*z/2 := by
  have hy : 2*a * (c*√k) ≤ a*a*k + c^2 := by
    nlinarith [sq_nonneg (a*√k - c), congrArg (fun w => a*a*w) (Real.sq_sqrt hk)]
  rw [hc] at hy
  linarith [mul_le_mul_of_nonneg_left h ha.le, mul_le_mul_of_nonneg_left h' ha.le,
    mul_le_mul_of_nonneg_left hy hs]

/-- Along a secant of saturated growth, every moderate probe with known
pairing grows at least as fast as the pairing. Used with matrix readings
for `f`. -/
lemma JLaw.support [q.NeBot] (hj : JLaw q G r j) (hr : 0 < r)
    (ht : Moderate q G t)
    {s k : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k)
    {P Q : Point m} (hd : dist P Q = s * √k)
    (f : ℝ → Probes L)
    (hf : ∀ a : ℝ, 0 ≤ a → Moderate q G (f a))
    (hnorm : ∀ a : ℝ, 0 ≤ a → ∀ᶠ i in q, Beam (G i) (f a i) (f a i) (a*a * (k*r)))
    (hsat : ∀ a : ℝ, 0 ≤ a → a*s*k ≤ j (f a) Q - j (f a) P)
    {b : ℝ} (hb : ∀ a : ℝ, 0 ≤ a → ∀ᶠ i in q, Beam (G i) (f a i) (t i) (a*b*r)) :
    s*b ≤ j t Q - j t P := by
  obtain ⟨B,hB⟩ := ht.bdd
  let z := B^2/r
  have hz : r*z = B^2 := mul_div_cancel₀ _ hr.ne'
  let d := j t Q - j t P
  by_contra! h
  let a := (s*z/2+1)/(s*b - d)
  have ha : 0 < a := div_pos (by unfold z; positivity) (sub_pos.mpr h)
  let c := a*a*k + z - 2*a*b
  have he : ∀ᶠ i in q, dist (Tone.state (G i) (f a i)) (Tone.state (G i) (t i)) ^ 2 ≤ r*c := by
    filter_upwards [hB,hnorm a ha.le,hb a ha.le] with i hi hn hh
    rw [hh.eq, hn.self]
    have e : r*c = a*a * (k*r) + B^2 - 2*(a*b*r) := by unfold c; rw [← hz]; ring
    rw [e]
    gcongr
  have hc : 0 ≤ c := by
    obtain ⟨i, hi⟩ := he.exists
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hi) hr
  have hl := (abs_le.mp (hj.lip (hf a ha.le) ht (c := √c) (by
    filter_upwards [he] with i hi
    rw [← Real.sqrt_mul hr.le]
    exact Real.le_sqrt_of_sq_le hi) P Q)).2
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, hd] at hl
  have hi := support_algebra ha hk hs (hsat a ha.le) hl (z := z) (b := b) (Real.sq_sqrt hc)
  exact (lt_add_one (s*z/2)).not_ge ((div_mul_cancel₀ _ (sub_pos.mpr h).ne').symm.le.trans hi)

end OAI.NumberTheory.Langlands.BlochKato.Cal
