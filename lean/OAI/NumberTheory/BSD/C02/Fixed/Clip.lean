module

public import OAI.NumberTheory.HeckeWeil.AR.Escape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Fixed
open HeckeWeil.AR

variable {X : Type*} [BT X] {x y : X} {H : ℝ}

theorem dist_sq_le (hH : 0 ≤ H)
    (hx : x ≤ shift y H) (hy : y ≤ shift x H) :
    dist x y ^ 2 ≤ H * d1 x y := by
  rw [← dist_inf_sup, d1_eq_sub]
  apply dist_sq_le_of_le inf_le_sup
  rw [shift_inf]
  exact sup_le (le_inf (le_shift _ hH) hx) (le_inf hy (le_shift _ hH))

theorem dist_le (rate_one : Axis.rate X = 1) (hH : 0 ≤ H)
    (hx : x ≤ shift y H) (hy : y ≤ shift x H) : dist x y ≤ H := by
  have h : d1 x y ≤ dist x y := by simpa [rate_one] using d1_le x y
  nlinarith [dist_sq_le hH hx hy]

def snip (z : X) (H : ℝ) (x : X) : X :=
  (x ⊓ shift z H) ⊔ shift z (-H)

theorem snip_mem (z : X) (hH : 0 ≤ H) (x : X) :
    snip z H x ∈ Set.Icc (shift z (-H)) (shift z H) :=
  ⟨le_sup_right, sup_le inf_le_right (shift_le_shift le_rfl (by linarith))⟩

theorem call_le_of_le {s : ℝ} {g : X} (hx : x ≤ g) (hy : shift y (-s) ≤ g) :
    call x y s ≤ len g - len x := by
  rw [call_left, ← gap_of_ge hx]
  exact gap_mono_left hy _

theorem d1_snip (z : X) (H : ℝ) (x : X) :
    d1 x (snip z H x) ≤ call z x H + call x z H := by
  rw [d1_eq, call, call_left]
  apply add_le_add
  · calc
      _ ≤ gap x (x ⊓ shift z H) := gap_anti_right _ le_sup_left
      _ = _ := gap_inf _ _
  · calc
      _ ≤ gap (x ⊔ shift z (-H)) x :=
        gap_mono_left (sup_le_sup inf_le_left le_rfl) _
      _ = _ := gap_sup' _ _

theorem call_snip (z : X) (H : ℝ) (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call (snip z H x) (snip z H y) s ≤ call x y s := by
  calc
    _ ≤ call (x ⊓ shift z H) (y ⊓ shift z H) s := by
      let u := x ⊓ shift z H
      let v := y ⊓ shift z H
      let w := shift z (-H)
      have h := call_sort u w v w s
      rw [call_self_nonneg w hs, add_zero] at h
      exact le_trans (le_add_of_nonneg_left (call_nonneg _ _ _)) h
    _ ≤ call x y s := by
      let w := shift z H
      have h := call_sort x w y w s
      rw [call_self_nonneg w hs, add_zero] at h
      exact le_trans (le_add_of_nonneg_right (call_nonneg _ _ _)) h

theorem mem_le_shift {z : X}
    (hx : x ∈ Set.Icc (shift z (-H)) (shift z H))
    (hy : y ∈ Set.Icc (shift z (-H)) (shift z H)) :
    x ≤ shift y (2 * H) := by
  apply hx.2.trans
  calc
    shift z H = shift (shift z (-H)) (2 * H) := by rw [shift_shift]; ring_nf
    _ ≤ _ := shift_le_shift hy.1 le_rfl

open intervalIntegral

private theorem integral_le {a ε : ℝ} (H : ℝ) :
    (∫ t in (0 : ℝ)..H, a * Real.exp (-t / a) + ε) ≤ a^2 + H * ε := by
  by_cases ha : a = 0
  · simp [ha, smul_eq_mul]
  let f : ℝ → ℝ := fun t => -a^2 * Real.exp (-t / a) + t * ε
  have h (t : ℝ) : HasDerivAt f (a * Real.exp (-t / a) + ε) t := by
    convert! ((((hasDerivAt_id' t).neg.div_const a).exp.const_mul (-(a^2))).add
      ((hasDerivAt_id' t).mul_const ε)) using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f]
  nlinarith [mul_nonneg (sq_nonneg a) (Real.exp_pos (-H / a)).le]

theorem callCost_le {a ε : ℝ} (hH : 0 ≤ H)
    (hb : y ≤ shift x H)
    (hc : ∀ t, 0 ≤ t → t ≤ H → call x y t ≤ a * Real.exp (-t / a) + ε) :
    callCost x y ≤ 2 * (a^2 + H * ε) := by
  have hzero := callCost_of_le hb
  rw [(BT.areaMetric X).calls.callCost_shift, sub_eq_zero] at hzero
  rw [hzero]
  gcongr
  refine le_trans ?_ (integral_le _)
  exact integral_mono_on hH ((call_cont ..).intervalIntegrable ..)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t ht => hc t ht.1 ht.2)

theorem dist_sq_snip (z : X) {a ε : ℝ} (hH : 0 ≤ H)
    (hf : ∀ t, 0 ≤ t → t ≤ 2*H → call x y t ≤ a * Real.exp (-t / a) + ε)
    (hb : ∀ t, 0 ≤ t → t ≤ 2*H → call y x t ≤ a * Real.exp (-t / a) + ε) :
    dist (snip z H x) (snip z H y) ^ 2 ≤ 4 * (a^2 + 2*H * ε) := by
  have hx := snip_mem z hH x
  have hy := snip_mem z hH y
  have h1 := callCost_le (by positivity) (mem_le_shift hy hx)
    (fun t ht k => (call_snip _ _ _ _ ht).trans (hf t ht k))
  have h2 := callCost_le (by positivity) (mem_le_shift hx hy)
    (fun t ht k => (call_snip _ _ _ _ ht).trans (hb t ht k))
  rw [(BT.areaMetric X).cost]
  linarith

/-- Transfer to the new swap. Here `x` is a repetition in one index, `y` the
internal swap, and `g`, `g'` are enlargements certifying displacement. `i` repeats
in another index and `j` repeats then performs the new swap. We assume this new
displacement on `x` keeps the old first moment; conclude a positive distance
lower bound even on the clipped `x`. -/
theorem snip_lower {Y : Type*} [BT Y] (i j : X → Y) (rate : Axis.rate Y = 1)
    (hi : ∀ a b, d1 (i a) (i b) = d1 a b)
    (hj : ∀ a b, d1 (j a) (j b) = d1 a b)
    (hxy : d1 (i x) (j x) = d1 x y)
    (hH : 0 < H) {κ δ : ℝ} (small : δ ≤ κ / H / 12)
    (hf : call x y H ≤ δ) (hb : call y x H ≤ δ)
    {g g' : X} (hx : x ≤ g) (hy : y ≤ g')
    (hg : len g - len x ≤ δ) (hg' : len g' - len y ≤ δ)
    (h₁ : g ≤ shift g' H) (h₂ : g' ≤ shift g H)
    (lower : κ ≤ dist g g' ^ 2) :
    κ / H / 2 ≤ dist (i (snip y H x)) (j (snip y H x)) := by
  let p := snip y H x
  have hgg' : κ / H ≤ d1 g g' := (div_le_iff₀' hH).mpr
    (lower.trans (dist_sq_le hH.le h₁ h₂))
  have hgg : κ / H ≤ δ + d1 x y + δ := by
    apply hgg'.trans
    apply (d1_triangle _ y _).trans
    apply add_le_add
    · apply (d1_triangle _ x _).trans
      rw [d1_of_ge hx]
      exact add_le_add hg le_rfl
    · rw [d1_of_le hy]
      exact hg'
  have hp : d1 x p ≤ δ + δ := (d1_snip y H x).trans (add_le_add hb hf)
  have hij : d1 x y ≤ δ + δ + dist (i p) (j p) + (δ + δ) := by
    rw [← hxy]
    apply (d1_triangle _ (j p) _).trans
    apply add_le_add
    · apply (d1_triangle _ (i p) _).trans
      rw [hi]
      exact add_le_add hp (by simpa [rate] using d1_le (i p) (j p))
    · rw [hj, d1_comm]
      exact hp
  linarith only [hij, hgg, small]

end OAI.NumberTheory.BSD.C02.Fixed
