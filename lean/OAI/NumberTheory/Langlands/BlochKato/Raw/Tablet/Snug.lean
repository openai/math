module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet.Cell

/-!
# Finite raw energy on all cells forces exact endpoints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Raw

open MeasureTheory
open scoped ENNReal

namespace Tablet

variable {L : Type} [CompleteLattice L] [Ranked L]
variable {T : Tablet L} {D : Degree L} (h : T.Fits D) {x y w : L}

private def snug (T : Tablet L) (x y w : L) := ∀ ε > 0, ∃ δ > 0, ∀ z, T.good z →
  x ≤ z → z ≤ y → rdist z w < δ → T.bill z < T.bill w + ε

private lemma tiny (hx : T.energy x y < ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ t ≥ 0, T.call x y (-t) + (T.call x y t - T.ask x t y) < ε := by
  by_contra! e
  refine hx.not_ge (le_trans (b := 2 * ∫⁻ _ in Set.Ici (0 : ℝ), ENNReal.ofReal ε) ?_ ?_)
  · simp [ENNReal.mul_top,he]
  · exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ici fun t ht => ENNReal.ofReal_le_ofReal (e t ht))

include h

private lemma test {z} (hz : T.good z) (xz : x ≤ z) (zy : z ≤ y) (t) :
    T.ask x t z ≤ T.call x y t := by
  obtain ⟨c,b⟩ := D.bounded
  refine le_csSup ⟨c-T.bill x + |t| * (rk y-rk x), ?_⟩ ⟨z,⟨hz,xz,zy⟩,rfl⟩
  rintro _ ⟨v,⟨hv,xv,vy⟩,rfl⟩
  unfold ask
  exact add_le_add
    (sub_le_sub_right (EReal.coe_le_coe_iff.mp ((h.le hv).trans (b v))) _)
    (mul_le_mul (le_abs_self _) (sub_le_sub_right (rk_mono vy) _)
      (sub_nonneg.mpr (rk_mono xv)) (abs_nonneg _))

private lemma inside (hx : T.good x) (hy : T.good y) (g : T.energy x y < ∞)
    (edge : w = x ∨ w = y) : snug T x y w := by
  intro ε he
  obtain ⟨t,pos,d⟩ := tiny g (half_pos he)
  refine ⟨(ε/2)/(t+1), by positivity, fun z hz xz zy close => ?_⟩
  have u := test h hx le_rfl (xz.trans zy) (-t)
  have v := test h hy (xz.trans zy) le_rfl t
  have p := test h hz xz zy (-t)
  have q := test h hz xz zy t
  unfold ask at d u v p q
  rw [lt_div_iff₀ (by positivity)] at close
  have := rdist_nonneg z w
  rcases edge with rfl|rfl
  · rw [rdist_comm,rdist_of_le xz] at this close
    linarith
  · rw [rdist_of_le zy] at this close
    linarith

private lemma stitch (hy : T.good y) {u} (xy : x ≤ y) (yu : y ≤ u)
    (p : snug T x y (w ⊓ y)) (q : snug T y u (w ⊔ y))
    (c : w ≤ y ∨ y ≤ w) : snug T x u w := by
  intro ε he
  obtain ⟨a,ha,wa⟩ := p _ (half_pos he)
  obtain ⟨b,hb,wb⟩ := q _ (half_pos he)
  refine ⟨min a b, by positivity, fun z hz xz zu close => ?_⟩
  rw [lt_min_iff] at close
  have e := rdist_sup_add_rdist_inf z y w y
  rw [rdist_self] at e
  have l := wa _ (h.inf hz hy) (le_inf xz xy) inf_le_right
    (by linarith [rdist_nonneg (z ⊔ y) (w ⊔ y)])
  have r := wb _ (h.sup hz hy) le_sup_right (sup_le zu yu)
    (by linarith [rdist_nonneg (z ⊓ y) (w ⊓ y)])
  have : T.bill (w ⊓ y) + T.bill (w ⊔ y) = T.bill w + T.bill y := by
    rcases c with c|c
    · rw [inf_eq_left.mpr c,sup_eq_right.mpr c]
    · rw [inf_eq_right.mpr c,sup_eq_left.mpr c,add_comm]
  linarith [h.super hz hy]

variable {n : ℕ} {A : FlagChain L n}

private lemma snug_grid (g : T.Grid A) (i k) (e : k ≤ i) :
    snug T ⊥ (A.cut i) (A.cut k) := by
  induction i using Fin.induction generalizing k with
  | zero =>
    rw [show k = _ from le_antisymm e (Fin.zero_le k), FlagChain.cut_zero]
    intro ε he
    exact ⟨_, he, fun _ _ _ zy _ => by rw [le_bot_iff.mp zy]; linarith⟩
  | succ i ih =>
    have l : A.cut i.castSucc ≤ A.cut i.succ := A.le i
    rcases e.eq_or_lt with rfl|hlt
    · refine stitch h (g.1 _) bot_le l ?_ ?_ (.inr l)
      · rw [inf_eq_right.mpr l]; exact ih _ le_rfl
      · exact inside h (g.1 _) (g.1 _) (g.2 i) (.inr (sup_eq_left.mpr l))
    · have lo : k ≤ i.castSucc := Nat.le_of_lt_succ hlt
      have m := A.mono lo
      refine stitch h (g.1 _) bot_le l ?_ ?_ (.inl m)
      · rw [inf_eq_left.mpr m]; exact ih _ lo
      · exact inside h (g.1 _) (g.1 _) (g.2 i) (.inl (sup_eq_right.mpr m))

theorem Fits.seals (g : T.Grid A) (k) : T.Seal D (A.cut k) := by
  refine ⟨g.1 _, le_antisymm ?_ (h.le (g.1 _))⟩
  have f := h.finite (g.1 k)
  rw [← EReal.coe_toReal (D.ne_top _) f,EReal.coe_le_coe_iff]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ,pos,s⟩ := snug_grid h g _ _ (Fin.le_last k) _ (half_pos he)
  rw [A.cut_last] at s
  obtain ⟨z,hz,d,b⟩ := h.approx f (lt_min pos (half_pos he))
  linarith [s z hz bot_le le_top (lt_min_iff.mp d).1,min_le_right δ (ε/2)]

theorem Fits.grid [CutOK L] [Degree.EnergyAPI.{0}] (g : T.Grid A) :
    ∀ k, D.Regular (A.cut k) := by
  rw [← D.ef.grid_finite, Degree.gridEnergy]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  erw [← (h.cell (h.seals g _) (h.seals g _) (A.le i)).energy]
  exact g.2 i


lemma Fits.call_mono (hx : T.good x) (xy : x ≤ y) : Monotone (T.call x y) := by
  intro s t le
  refine csSup_le ⟨_, x, ⟨hx,le_rfl,xy⟩, rfl⟩ ?_
  rintro _ ⟨z,⟨hz,xz,zy⟩,rfl⟩
  refine le_trans ?_ (test h hz xz zy t)
  exact add_le_add_right (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr (rk_mono xz))) _

lemma Fits.energy_sum (hx : T.good x) (hy : T.good y) (xy : x ≤ y) :
    T.energy x y = 2 * ((∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (T.call x y (-t))) +
      (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (T.call x y t - T.ask x t y))) := by
  rw [energy, ← lintegral_add_left]
  · congr 1
    refine lintegral_congr fun t => ENNReal.ofReal_add ?_ (sub_nonneg.mpr (test h hy xy le_rfl _))
    simpa [ask] using test h hx le_rfl xy (-t)
  · exact ((h.call_mono hx xy).measurable.comp (measurable_id'.neg)).ennreal_ofReal

end Tablet

end OAI.NumberTheory.Langlands.BlochKato.Raw
