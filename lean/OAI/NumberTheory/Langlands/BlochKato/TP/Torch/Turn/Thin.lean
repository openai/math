module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Pay

/-!
# Thin band disjointness

For the Edge request. Factor out the common low monomial,
then use non-divisibility after specializing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

def bar (i : μ) (c : K) : Poly μ := X i - C c

lemma plug_C (i : μ) (c a : K) : plug i c (C a) = C a := by simp [plug]

lemma plug_here (i : μ) (c : K) : plug i c (X i) = C c := by simp [plug]

lemma plug_other {i j : μ} (h : j ≠ i) (c : K) : plug i c (X j) = X j := by simp [plug,h]

variable {f g : Poly μ}

lemma width_dvd (hf : f ≠ 0) (h : g ∣ f) (i : μ) : width g i ≤ width f i := by
  obtain ⟨q,rfl⟩ := h
  rw [width_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)]
  exact le_add_of_nonneg_right (width_nonneg _ _)

lemma width_add_C (f : Poly μ) (c : K) : width (f + C c) = width f := by
  have h (g : Poly μ) (d : K) : width (g + C d) ≤ width g :=
    (width_add_le _ _).trans (sup_le le_rfl ((width_C _).le.trans (width_nonneg _)))
  refine le_antisymm (h _ _) ?_
  have := h (f+C c) (-c)
  rw [map_neg,add_assoc,add_neg_cancel,add_zero] at this
  exact this

lemma width_bar (i : μ) (c : K) : width (bar i c) = width (X i) := by
  rw [bar,sub_eq_add_neg,← map_neg,width_add_C]

lemma width_bar_one (i : μ) (c : K) : width (bar i c) i = 1 := by
  classical
  rw [width_bar,width_X,ite_eq_left rfl]

lemma bar_ne (i : μ) (c : K) : bar i c ≠ 0 := by
  intro h
  have e := width_bar_one i c
  simp [h,width_zero] at e

lemma plug_bar (i : μ) (c : K) : plug i c (bar i c) = 0 := by
  rw [bar,map_sub,plug_C,plug_here,sub_self]

lemma dvd_sub_plug (i : μ) (c : K) (f : Poly μ) :
    bar i c ∣ f - plug i c f := by
  induction f using MvPolynomial.induction_on with
  | C => rw [plug_C,sub_self]; exact dvd_zero _
  | add f g ih jh => rw [map_add,add_sub_add_comm]; exact dvd_add ih jh
  | mul_X f j ih =>
    rcases eq_or_ne j i with rfl|hne
    · rw [map_mul, plug_here, ← sub_add_sub_cancel (f * X j) (plug j c f * X j), ← sub_mul, ← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)
    · rw [map_mul,plug_other hne, ← sub_mul]
      exact dvd_mul_of_dvd_left ih _

lemma bar_dvd_iff (i : μ) (c : K) : bar i c ∣ f ↔ plug i c f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩; rw [map_mul,plug_bar,zero_mul]
  · intro h
    simpa [h] using dvd_sub_plug i c f

lemma bar_prime (i : μ) (c : K) : Prime (bar i c) := by
  refine ⟨bar_ne i c, fun h => ?_,?_⟩
  · exact (h.map (plug i c)).ne_zero (plug_bar ..)
  · simp only [bar_dvd_iff,map_mul,mul_eq_zero]
    exact fun _ _ h => h

lemma width_attain (hf : f ≠ 0) (i : μ) :
    ∃ e ∈ f.support, (e i : ℝ) = width f i := by
  obtain ⟨e,he,hm⟩ := f.support.exists_max_image (fun e => e i) (support_nonempty.mpr hf)
  exact ⟨e,he, le_antisymm (le_width he i) (Nat.cast_le.mpr (degreeOf_le_iff.mpr hm))⟩

lemma X_pow_dvd (i : μ) (k : ℕ) :
    X i ^ k ∣ f ↔ ∀ e ∈ f.support, k ≤ e i := by
  classical
  rw [X_pow_eq_monomial]
  constructor
  · rintro ⟨f,rfl⟩ e he
    obtain ⟨a,ha,b,_,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
    have : a = Finsupp.single i k := by simpa [support_monomial] using ha
    subst a
    simp
  · intro h
    rw [f.as_sum]
    refine Finset.dvd_sum fun e he => ?_
    have le : Finsupp.single i k ≤ e := by
      intro j; rcases eq_or_ne i j with rfl|hne
      · simpa using h e he
      · simp [hne]
    exact ⟨monomial (e - Finsupp.single i k) (f.coeff e), by
      rw [monomial_mul_monomial,add_tsub_cancel_of_le le,one_mul]⟩

variable {n : ℕ} {p : Base μ}

lemma rect_width (hf : f ≠ 0) (hr : rectAt n (lo p) (hi p) f) (i : μ) :
    width f i < n.factorial * hi p i := by
  obtain ⟨e,he,h⟩ := width_attain hf i
  exact h.ge.trans_lt (hr e he i).2

lemma rect_lip (hr : rectAt n (lo p) (hi p) f) (i : μ) :
    X i ^ lip n (lo p i) ∣ f :=
  (X_pow_dvd ..).mpr fun e he => Nat.ceil_le.mpr (hr e he i).1

lemma thin {i : μ} {c : K} (hn : plug i c f ≠ 0) {q : Base μ} {k : ℕ}
    (len : (k : ℝ) = n.factorial * (hi p i - lo p i)) (same : lo q i = lo p i)
    {g g' : Poly μ}
    (hp : rectAt n (lo p) (hi p) g) (hq : rectAt n (lo q) (hi q) g')
    (eq : f * g = bar i c ^ k * g') : g = 0 := by
  classical
  by_contra hg
  have hwidth := rect_width hg hp i
  obtain ⟨a,rfl⟩ := rect_lip hp i
  have h' := rect_lip hq i
  rw [same] at h'
  obtain ⟨b,rfl⟩ := h'
  have hx := left_ne_zero_of_mul hg
  have ha := right_ne_zero_of_mul hg
  rw [mul_left_comm f, mul_left_comm (_ ^ k)] at eq
  have hd := (bar_prime i c).pow_dvd_of_dvd_mul_left k (mt (bar_dvd_iff i c).mp hn)
    (show bar i c ^ k ∣ f*a from ⟨b, mul_left_cancel₀ hx eq⟩)
  have hw := width_dvd ha hd i
  rw [width_pow, width_bar_one,mul_one,len,mul_sub] at hw
  rw [width_mul hx ha,width_pow,width_X,ite_eq_left rfl,mul_one] at hwidth
  have hl : n.factorial * lo p i ≤ (lip n (lo p i) : ℝ) := Nat.le_ceil _
  linarith only [hl,hw,hwidth]

lemma edge {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) (i : μ)
    {c : K} (hc : c = 0 ∨ c = 1)
    {f : Poly μ} (hf : Good f) (hn : plug i c f ≠ 0)
    {r d : ℚ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    {p q : Base μ} (_hp : 0 ≤ lo p) (len : (p.2 i).1 + (p.2 i).2 = d)
    (same : (q.2 i).2 = (p.2 i).2) :
    ∀ᶠ F in atTop, parcel u p (atom f r) F ⊓ parcel u q (atom (bar i c) d) F = ⊥ := by
  have hc' : IsIntegral ℤ c := by rcases hc with rfl|rfl; exact isIntegral_zero; exact isIntegral_one
  have hg : Good (bar i c) := ⟨(integral_X i).sub (integral_C hc'),bar_ne i c⟩
  refine Eventually.of_forall fun F => bot_unique ?_
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  change twist u (atom f r) * x = 0
  suffices x = 0 by rw [this,mul_zero]
  change twist u _ * y = twist u _ * x at he
  rw [← film_ok y,← film_ok x] at he
  unfold twist at he
  rw [← Germ.coe_mul, ← Germ.coe_mul] at he
  rw [← film_ok x]
  apply Germ.coe_eq.mpr
  filter_upwards [mem_rect_film.mp (book_rect hx), mem_rect_film.mp (book_rect hy),
    Germ.coe_eq.mp he.symm,(copies_cast hd).filter_mono hu] with n hp hq eq hd'
  rw [Pi.mul_apply, Pi.mul_apply,rope_atom hf hr,rope_atom hg hd] at eq
  refine thin (i:=i) ?_ ?_ ?_ hp hq eq
  · rw [map_pow]; exact pow_ne_zero _ hn
  · simpa [hi,lo,len] using hd'
  · simp [lo,same]

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
