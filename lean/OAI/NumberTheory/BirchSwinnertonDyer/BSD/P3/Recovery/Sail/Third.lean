module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail.Wing

/-!
# Aligning the remote windows and paying to join
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail

open Stars P2 P4 Real Set Filter
open scoped NNReal Topology

variable {F : Level} {γ : F.G} {p q : Window} {v : Place ℚ}

variable {T : ℝ}

def aligned (v : Place ℚ) (m : ℕ) : ℝ := (m + 1/3) * stride v

lemma tendsto_aligned (v : Place ℚ) : Tendsto (aligned v) atTop atTop :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
    (by linarith [stride_lower v])

lemma band_late {t} (h : 0 < (wing T).transpose t) : t ∈ Icc T (T+0.01) := by
  rw [Window.transpose_apply] at h
  have h' := wing_band (pos_of_mul_pos_right h (exp_pos _).le)
  constructor <;> linarith [h'.1,h'.2]

lemma late_mass (hT : 0 ≤ T) :
    (wing T).transpose.mass ≤ ceiling (-T) * ceiling (-0.01) := by
  rw [← ceiling_add]
  refine (mass_span (by linarith) (fun _ h => band_late h) (H:=ceiling (-T+ -0.01)) ?_).trans
    (mul_le_of_le_one_left (exp_pos _).le (by linarith))
  rintro t ⟨l,_⟩
  rw [Window.transpose_apply]
  exact (mul_le_of_le_one_left (Window.nonneg ..) (exp_le_one_iff.mpr (by linarith))).trans
    ((wing_current T).max (-t))

def factor (p : Window) := 4 * (germ.mass + (ceiling (-0.01) + p.mass))

lemma cost_bound (hT : 0 ≤ T) (le : q ≤ (wing T).transpose + p) :
    (wing T).mass + q.mass ≤ (factor p * decay (-T)) * (exp T / 4) := by
  have pm : p.mass ≤ ceiling (-T) * p.mass :=
    le_mul_of_one_le_left p.mass_nonneg (one_le_exp_iff.mpr (by linarith))
  rw [mass_wing]
  have u := Window.mass_mono le
  rw [Window.mass_add] at u
  refine (add_le_add le_rfl (u.trans (add_le_add (late_mass hT) pm))).trans_eq ?_
  rw [factor, ← exp_ceiling,exp_neg]
  field_simp

lemma miss {y : ℝ} {n : ℕ} (hy : y - n * stride v ∈ Ioo (0:ℝ) (stride v)) (k : ℤ) :
    y ≠ k * stride v := by
  intro e
  exact no_wrap hy.1 hy.2 (k - (n : ℤ)) (by rw [e]; push_cast; ring)

lemma avoid {m : ℕ} (e : T = aligned v m) {s t : ℝ}
    (early : s ∈ Icc (-T-0.01) (-T))
    (other : t ∈ Icc T (T+0.01) ∨ |t| ≤ 0.01)
    (k : ℤ) : t-s ≠ k * stride v := by
  unfold aligned at e
  obtain ⟨_,_⟩ := early
  have := stride_lower v
  rcases other with ⟨l,r⟩|h
  · exact miss (n:=2*m) (by push_cast; constructor <;> linarith) k
  rw [abs_le] at h
  exact miss (n:=m) (by constructor <;> linarith) k

/-- Modulus exp(T)/2 separator, slack exp(T)/4. -/
lemma join_fee {m : ℕ} (e : T = aligned v m) (hT : 0 ≤ T) (far : 4 * exp 0.01 ≤ exp T)
    (near : Near 0.01 p) (le : q ≤ (wing T).transpose + p) :
    Cheap v (factor p * decay (-T)) γ (wing T) q := by
  have other t (h : 0 < q t) : t ∈ Icc T (T+0.01) ∨ |t| ≤ 0.01 := by
    have u := h.trans_le (le t)
    rw [Window.add_apply] at u
    by_cases k : 0 < (wing T).transpose t
    · exact .inl (band_late k)
    · exact .inr (near t (by linarith))
  apply cheap_radius (z:=exp T / 2) (d:=exp T / 4) (by positivity) (by positivity)
  · intro t h
    have b := (wing_band h).2
    linarith [exp_pos T, exp_le_exp.mpr (by linarith : T ≤ -t)]
  · intro t h
    have bound : -t ≤ 0.01 := by
      rcases other t h with a|a
      · linarith [a.1]
      · linarith [(abs_le.mp a).1]
    exact (exp_le_exp.mpr bound).trans (by linarith)
  · intro s t hs ht; exact avoid e (wing_band hs) (other t ht)
  · exact cost_bound hT le

lemma tender : Tendsto (fun T => decay (-T)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.const_mul_atBot (by norm_num)).atBot_div_const
    (by norm_num))

lemma bid (F : Level) (v : Place ℚ) (near : Near 0.01 p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ q ≤ (wing (aligned v m)).transpose + p, ∀ γ : F.G,
      Cheap v ε γ (wing (aligned v m)) q := by
  have b := tender.const_mul (factor p)
  rw [mul_zero] at b
  filter_upwards [(tendsto_aligned v).eventually (eventually_ge_atTop 0),
      (tendsto_exp_atTop.comp (tendsto_aligned v)).eventually (eventually_ge_atTop (4 * exp 0.01)),
      (b.comp (tendsto_aligned v)).eventually (ge_mem_nhds hε)]
    with m hT far fee q le γ
  obtain ⟨ap,g,g1,g2,g3⟩ := join_fee (γ:=γ) rfl hT far near le
  exact ⟨ap,g,g1,g2,g3.trans fee⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail
