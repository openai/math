module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Compact

/-!
# Manipulating secured prices and rays on compact signals
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}

/-- Reduce a price by a constant. -/
def lower (f : Price) (r : ℝ) : Price := (f.1, f.2 - r)

@[simp] lemma lower_fst (f r) : (lower f r).1 = f.1 := rfl

@[simp] lemma lower_snd (f r) : (lower f r).2 = f.2 - r := rfl

@[simp] lemma lower_zero (f) : lower f 0 = f := Prod.ext rfl (sub_zero _)

lemma lower_sub (f r g) : lower f r - g = lower (f-g) r :=
  Prod.ext rfl (sub_right_comm ..)

lemma neg_lower (f r) : -lower f r = lower (-f) (-r) := by
  refine Prod.ext rfl ?_
  simp only [lower_snd, Prod.snd_neg]
  abel

lemma continuous_lower (f) : Continuous (lower f) := by unfold lower; fun_prop

@[simp] lemma eval_lower (f r q) : eval (lower f r) q = eval f q - r :=
  (add_sub_assoc ..).symm

namespace Data

variable {d : Data p N L} [Law d] {w : d.W} {x y : d.Z}
    {a : Apt N} {f g : Price} {t b c : ℝ}

open BaseLaw

lemma Secured.drop (hf : d.Secured w a x f) (hx : d.Live w t x) (hb : 0 ≤ b) :
    d.Secured w a x (lower f b) :=
  hf.mono hx rfl (sub_le_self _ hb)

lemma Secured.rename (hf : d.Secured w a x f) (hx : d.Live w t x) (ρ) :
    d.Secured (d.renameW ρ w) a (d.renameZ ρ x) f :=
  Law.rename_read ρ hx hf

lemma Ray.rename (hf : d.Ray w a x f) (hx : d.Live w t x) (ρ) :
    d.Ray (d.renameW ρ w) a (d.renameZ ρ x) f :=
  let ⟨_, h⟩ := hf; ⟨_, fun r hr => (h r hr).rename hx ρ⟩

lemma secured_zero : d.Secured w a 0 f := read_zero

lemma ray_zero : d.Ray w a 0 f := ⟨0, fun _ _ => secured_zero⟩

lemma Secured.neg (hf : d.Secured w a x f) (hx : d.Live w t x) :
    d.Secured w a (-x) f :=
  read_neg hx hf

lemma Ray.neg (hf : d.Ray w a x f) (hx : d.Live w t x) :
    d.Ray w a (-x) f :=
  let ⟨_, h⟩ := hf; ⟨_, fun r hr => (h r hr).neg hx⟩

lemma Secured.add (hf : d.Secured w a x f) (hg : d.Secured w a y f)
    (hx : d.Compact w x) (hy : d.Compact w y) :
    d.Secured w a (x+y) f :=
  Law.read_add hx hy hf hg

lemma Secured.sub (hf : d.Secured w a x f) (hg : d.Secured w a y f)
    (hx : d.Compact w x) (hy : d.Compact w y) :
    d.Secured w a (x-y) f := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.neg (hy.live 0)) hx hy.neg

lemma Ray.add_signal (hf : d.Ray w a x f) (hg : d.Ray w a y f)
    (hx : d.Compact w x) (hy : d.Compact w y) :
    d.Ray w a (x+y) f := by
  obtain ⟨b, gb⟩ := (hx.live 0).has
  obtain ⟨c, gc⟩ := (hy.live 0).has
  exact ⟨vert 0 (min b c), fun _ hr =>
    (((gb.mono (min_le_left ..)).secured a).along gb.1 hf hr).add
      (((gc.mono (min_le_right ..)).secured a).along gc.1 hg hr) hx hy⟩

lemma Ray.sub (hf : d.Ray w a x f) (hg : d.Ray w a y f)
    (hx : d.Compact w x) (hy : d.Compact w y) :
    d.Ray w a (x-y) f := by
  rw [sub_eq_add_neg]
  exact hf.add_signal (hg.neg (hy.live 0)) hx hy.neg

lemma Ray.mul {q} (hf : d.Ray w a x (q,b)) (hg : d.Ray w a y (q,c))
    (hx : d.Live w t x) (hy : d.Live w t y) :
    d.Ray w a (x*y) (q,b+c) := by
  obtain ⟨r, gr⟩ := hx.has
  obtain ⟨s, gs⟩ := hy.has
  refine ⟨vert t (r+s), fun u hu => ?_⟩
  change d.Read _ _ _ (r+s+u*(b+c))
  rw [mul_add, add_add_add_comm]
  exact read_mul hx hy ((gr.secured a).along hx hf hu) ((gs.secured a).along hy hg hu)

lemma ray_sc (z) (hb : f.2 ≤ 0) : d.Ray w a (d.sc z) f := by
  obtain ⟨b, gb⟩ := exists_grade z
  exact ⟨(0,b), fun _ hr => read_sc (gb.mono <|
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr hb))⟩

lemma Live.secured_of_lower (hx : d.Live w t x)
    (h : ∀ b, 0 < b → d.Secured w a x (lower f b)) : d.Secured w a x f := by
  have c := closure_minimal (s := Set.Ioi (0 : ℝ)) (fun b hb => h b hb)
    ((isClosed_secured hx a).preimage (continuous_lower f))
  rw [closure_Ioi] at c
  rw [← lower_zero f]
  exact c Set.self_mem_Ici

/-- From a price and a low nearby price, get a short secant after
dropping an arbitrarily small amount. -/
lemma Secured.short (hf : d.Secured w a x f)
    (hg : d.Secured w a x (lower (f-g) c)) (hx : d.Live w t x)
    (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ d.Secured w a x (lower f b - r • g) := by
  have cont : Continuous fun r : ℝ => r * c := by fun_prop
  obtain ⟨r, h, hr, hr'⟩ :=
    ((cont.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.eventually
      (gt_mem_nhds (by simpa using hb : 0*c < b))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have k := convex_secured hx a hf hg (sub_nonneg.mpr hr'.le) hr.le (sub_add_cancel ..)
  change d.Secured _ _ _ _ at k
  refine ⟨_, hr, k.mono hx ?_ ?_⟩
  · simp only [Prod.fst_sub, Prod.smul_fst, lower_fst, Prod.fst_add,
      sub_smul, smul_sub, one_smul]
    abel
  · simp only [Prod.snd_sub, Prod.smul_snd, lower_snd, Prod.snd_add, smul_eq_mul]
    linarith [show r*c < b from h]

/-- Uniform small steps rule for costs, descending to zero. -/
lemma cost_descent {P : d.W → ℝ → Prop} {δ m : ℝ} (hδ : 0 < δ)
    (hb : 0 ≤ b) (hb' : P w b)
    (step : ∀ u, w ≤ u → ∀ r s, P u r → 0 ≤ s → s < r → r-s ≤ δ →
      ∃ v, d.Cost u v ((r-s)*m) ∧ P v s) :
    ∃ v, d.Cost w v (b*m) ∧ P v 0 := by
  have descend (n : ℕ) (u) (h : w ≤ u) (r : ℝ)
      (hr : 0 ≤ r) (p : P u r) (hn : r ≤ n*δ) :
      ∃ v, d.Cost u v (r*m) ∧ P v 0 := by
    induction n generalizing u r with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hn
      obtain rfl := le_antisymm hn hr
      rw [zero_mul]; exact ⟨_, cost_refl, p⟩
    | succ n ih =>
      rcases le_or_gt r ((n:ℝ)*δ) with k | k
      · exact ih u h r hr p k
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      obtain ⟨_, c, p'⟩ := step u h _ _ p (by positivity) k (by linarith)
      obtain ⟨_, c', p''⟩ := ih _ (h.trans c.le) _ (by positivity) p' le_rfl
      exact ⟨_, by simpa [sub_mul] using cost_trans c c', p''⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (b/δ)
  exact descend n w le_rfl b hb hb' ((div_lt_iff₀ hδ).mp hn).le

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
