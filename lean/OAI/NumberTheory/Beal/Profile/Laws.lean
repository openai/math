module
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {W : World Z.series}
variable {I J : Sector} {c : Cut} {S T V : Shape}
variable {a b t : ℝ} {f g h : ℝ → ℝ}

omit [WindowLaws Z] in
lemma view_full : Z.view (.full I) S a f = Z.win I S a f :=
  Probe.focus_self ..

lemma win_mono₂ (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g :=
  win_mono_ae hf hg hab (logHaar_ae_pos.mono h)

lemma win_mono (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S a g :=
  win_mono₂ hf hg le_rfl h

lemma win_congr_ae (hf : Radial a f) (hg : Radial a g)
    (h : f =ᵐ[logHaar] g) :
    Z.win I S a f = Z.win I S a g :=
  le_antisymm (win_mono_ae hf hg le_rfl h.le) (win_mono_ae hg hf le_rfl h.ge)

lemma win_congr (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r = g r) :
    Z.win I S a f = Z.win I S a g :=
  win_congr_ae hf hg (logHaar_ae_pos.mono h)

lemma tap_le_win (hf : Radial a f) :
    Probe.tap (up a) ≤ Z.win I S a f :=
  win_const.ge.trans (win_mono (.const _) hf (fun _ hr => hf.le hr))

lemma tap_le_win_zero (hf : Radial 0 f) :
    Probe.tap 0 ≤ Z.win I S 0 f :=
  up_zero ▸ tap_le_win hf

lemma win_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.win I S a f ≤ Probe.tap (up t) :=
  (win_mono₂ hf (.const _) ((hf.le one_pos).trans (h _ one_pos)) h).trans win_const.le

lemma view_const : Z.view c S a (fun _ => a) = Probe.tap (up a) := by
  rw [view, win_const, Probe.focus_tap _ c.le]

omit [WindowLaws Z] in
lemma view_res : (Z.view c S a f).res c.J = Z.win c.J S a f :=
  Probe.res_focus _ _ c.le

lemma tap_le_view (hf : Radial a f) :
    Probe.tap (up a) ≤ Z.view c S a f := by
  rw [view, ← Probe.focus_tap (up a) c.le]
  exact Probe.focus_mono c.le (tap_le_win hf)

lemma tap_le_view_zero (hf : Radial 0 f) :
    Probe.tap 0 ≤ Z.view c S 0 f :=
  up_zero ▸ tap_le_view hf

lemma view_le_win (hf : Radial a f) :
    Z.view c S a f ≤ Z.win c.I S a f := by
  apply (Probe.focus_le_iff c.le (tap_le_win hf)).mpr
  exact (win_res hf c.le).ge

lemma view_le_mask (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.view c S a f ≤ Probe.mask c.J (up a) (up t) :=
  Probe.focus_mono c.le (win_le_tap hf h)

lemma view_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.view c S a f ≤ Probe.tap (up t) :=
  (view_le_win hf).trans (win_le_tap hf h)

lemma view_mono_ae (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S b g := by
  apply (Probe.focus_le_iff c.le ((Probe.tap_mono ?_).trans (tap_le_view hg))).mpr
  · rw [view_res]
    exact win_mono_ae hf hg hab h
  · simpa only [temp_up] using fun _ _ => hab

lemma view_mono₂ (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S b g :=
  view_mono_ae hf hg hab (logHaar_ae_pos.mono h)

lemma view_mono (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S a g :=
  view_mono₂ hf hg le_rfl h

lemma view_congr_ae (hf : Radial a f) (hg : Radial a g)
    (h : f =ᵐ[logHaar] g) :
    Z.view c S a f = Z.view c S a g :=
  le_antisymm (view_mono_ae hf hg le_rfl h.le) (view_mono_ae hg hf le_rfl h.ge)

lemma view_congr (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r = g r) :
    Z.view c S a f = Z.view c S a g :=
  view_congr_ae hf hg (logHaar_ae_pos.mono h)

lemma view_sup (hf : Radial a f) (hg : Radial a g) :
    Z.view c S a f ⊔ Z.view c S a g = Z.view c S a (fun r => max (f r) (g r)) := by
  unfold view
  rw [← Probe.focus_sup _ _ _ c.le, win_sup hf hg]

lemma view_inf (hf : Radial a f) (hg : Radial a g) :
    Z.view c S a f ⊓ Z.view c S a g = Z.view c S a (fun r => min (f r) (g r)) := by
  unfold view
  rw [← Probe.focus_inf _ _ _ c.le, win_inf hf hg]

lemma view_raise (hf : Radial a f) (hab : a ≤ b) :
    Z.view c S a f ⊔ Probe.tap (up b) = Z.view c S b (fun r => max b (f r)) := by
  unfold view
  rw [Probe.focus_raise _ c.le, win_raise hf hab]
  simpa only [temp_up] using fun _ _ => hab

lemma view_shift (hf : Radial a f) (t : ℝ) :
    (Z.view c S a f).shift (up t) = Z.view c S (a + t) (fun r => f r + t) := by
  unfold view
  rw [Probe.shift_focus _ _ _ c.le, win_shift hf, up_add]

lemma view_pull_scale (hf : Radial a f) {x d} (hx : Z.Val x d) :
    (Z.view c S a f).pull (up a) (fun j => S.scale (x j)) =
      Z.view c S a (fun r => max a (f r - d / r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_scale hf hx]

lemma view_pull_unary_le (hf : Radial a f) {m n} (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
    (Z.view c T a f).pull (up a) (fun _ => g.f) ≤
      Z.view c S a (fun r => f ((n : ℝ) / m * r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le]
  exact Probe.focus_mono c.le (win_pull_unary_le hf g hm hn)

lemma view_pull_unary (hf : Radial a f) {m n} (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
    (Z.view c T a f).pull (up a) (fun _ => g.f) =
      Z.view c S a (fun r => f ((n : ℝ) / m * r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_unary hf g hm hn hg]

lemma view_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin S T V)
    (x : ∀ j, S.X (Z.R j)) :
    (Z.view c V a f).pull (up a) (fun j => g.f (x j)) ≤ Z.view c T a f := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le]
  exact Probe.focus_mono c.le (win_pull_bilin_le hf g x)

lemma has_view_bilin_const (hf : Radial a f) (g : Shape.Bilin S T V)
    (x : ∀ j, S.X (Z.R j)) {y}
    (hy : W.Has (Z.view c T a f) y) :
    W.Has (Z.view c V a f) (fun j ω => g.f (x j) (y j ω)) :=
  (World.has_pull.mp (hy.mono (view_pull_bilin_le hf g x))).2

lemma has_view_const_mul (hf : Radial a f) (x : ∀ j, Z.R j) {y : W.Val Z.R}
    (hy : W.Has (Z.view c .id a f) y) :
    W.Has (Z.view c .id a f) (fun j ω => x j * y j ω) :=
  has_view_bilin_const hf Shape.mul x hy

lemma has_view_scale (hf : Radial a f) {x d} (hx : Z.Val x d) {y}
    (hy : W.Has (Z.view c S a (fun r => max a (f r - d / r))) y) :
    W.Has (Z.view c S a f) (fun j ω => S.scale (x j) (y j ω)) :=
  (World.has_pull.mp (hy.mono (view_pull_scale hf hx).le)).2

lemma has_view_bilin (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    (β : Shape.Bilin S T V)
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S a f) x) (hy : W.Has (Z.win J T a g) y) :
    W.Has (Z.view c V a h) (fun j ω => β.f (x j ω) (y j ω)) :=
  has_view_bilin_mixed hf hg hh le_rfl le_rfl hI hJ he β hx hy

lemma has_view_mul_mixed {u v' : ℝ} (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v') (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    {x y : W.Val Z.R}
    (hx : W.Has (Z.win I .id u f) x) (hy : W.Has (Z.win J .id v' g) y) :
    W.Has (Z.view c .id a h) (x * y) :=
  has_view_bilin_mixed hf hg hh hu hv hI hJ he Shape.mul hx hy

lemma has_view_mul (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    {x y : W.Val Z.R}
    (hx : W.Has (Z.win I .id a f) x) (hy : W.Has (Z.win J .id a g) y) :
    W.Has (Z.view c .id a h) (x * y) :=
  has_view_bilin hf hg hh hI hJ he Shape.mul hx hy

lemma view_pull_scale_tap (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d) :
    (Z.view c S a f).pull (up a) (fun j => S.scale (x j)) = Probe.tap (up a) := by
  rw [view_pull_scale hf hx, ← view_const]
  apply view_congr (hf.tilt hx.nonneg) (.const _)
  exact fun r hr => max_eq_left <| sub_le_comm.mpr <| (le_div_iff₀' hr).mpr (he r hr)

lemma has_view_of_range (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y : W.Val (fun j => S.X (Z.R j))}
    (hy : W.Typed c.I y) (hy' : W.At (up a) y)
    (hr : ∀ᶠ j in Z.U, ∀ ω, y j ω ∈ Set.range (S.scale (x j))) :
    W.Has (Z.view c S a f) y := by
  let t := fun j => Function.invFun (S.scale (x j))
  have hh := (World.has_pull.mp (show W.Has ((Z.view c S a f).pull (up a) (fun j => S.scale (x j)))
      (fun j ω => t j (y j ω)) from by
        rw [view_pull_scale_tap hf hx he]
        exact World.has_tap.mpr ⟨hy.map t, hy'.map t⟩)).2
  apply hh.congr
  exact hr.mono fun _ hj => funext fun _ => Function.invFun_eq (hj _)

lemma has_view_of_dvd (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y : W.Val Z.R} (hy : W.Typed c.I y) (hy' : W.At (up a) y)
    (hr : ∀ᶠ j in Z.U, ∀ ω, x j ∣ y j ω) :
    W.Has (Z.view c .id a f) y :=
  has_view_of_range hf hx he hy hy'
    (hr.mono fun _ hj ω => (hj ω).imp fun _ h => h.symm)

lemma has_view_congr (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y z : W.Val Z.R} (hy : W.Has (Z.view c .id a f) y)
    (hz : W.Typed c.I z) (hz' : W.At (up a) z)
    (hr : ∀ᶠ j in Z.U, ∀ ω, x j ∣ z j ω - y j ω) :
    W.Has (Z.view c .id a f) z := by
  have hy' := (World.has_tap.mp (hy.mono (tap_le_view hf))).2
  rw [← sub_add_cancel z y]
  exact (has_view_of_dvd hf hx he (hz.sub hy.typed) (hz'.sub hy') hr).add hy

/-! ## Capacity and defect -/

lemma view_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.view c S a f).len - (Z.view c S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - g r ∂logHaar) := by
  rw [← sub_sub_sub_cancel_right _ _ (Probe.tap (up a) : Probe Z.series c.I
    (fun j => S.X (Z.R j))).len, ← Probe.cap, ← Probe.cap,
    view, view, Probe.cap_focus _ _ c.le, Probe.cap_focus _ _ c.le,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, win_len_sub hf hg hi]

lemma win_defect (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => max (f r - g r) 0) logHaar) :
    (Z.win I S a f).defect (Z.win I S a g) =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, max (f r - g r) 0 ∂logHaar) := by
  have e : (fun r => max (f r - g r) 0) = (fun r => max (f r) (g r) - g r) := by
    ext r
    rw [← max_sub_sub_right, sub_self]
  rw [e] at hi ⊢
  rw [Probe.defect, win_sup hf hg, win_len_sub (hf.sup hg) hg hi]

lemma view_defect (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => max (f r - g r) 0) logHaar) :
    (Z.view c S a f).defect (Z.view c S a g) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, max (f r - g r) 0 ∂logHaar) := by
  rw [view, view, Probe.defect_focus _ _ _ c.le, win_defect hf hg hi]

lemma win_cap (hf : Window a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - a ∂logHaar) := by
  rw [Probe.cap, ← win_const]
  exact win_len_sub hf.toRadial (.const _) hf.logIntegrable

lemma view_cap (hf : Window a f) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  rw [view, Probe.cap_focus _ _ c.le, win_cap hf]

lemma win_cap_zero (hf : Window 0 f) :
    (Z.win I S 0 f).cap 0 =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar) := by
  simpa only [up_zero, sub_zero] using Z.win_cap (I := I) (S := S) hf

lemma view_cap_zero (hf : Window 0 f) :
    (Z.view c S 0 f).cap 0 =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r ∂logHaar) := by
  simpa only [up_zero, sub_zero] using Z.view_cap (c := c) (S := S) hf

@[simp] lemma _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id : Nat.card Shape.id.D = 1 := by
  change Nat.card Unit = 1
  simp

lemma win_cap_up (D : Band) :
    (Z.win I .id a (D.up a t)).cap (up a) =
      Asymptotic.const Z.U (I.mass * D.len * (max a t - a)) := by
  rw [win_cap (D.window_up ..), D.integral_up, Shape.card_id, Nat.cast_one, one_mul, mul_assoc]

lemma view_cap_up (D : Band) :
    (Z.view c .id a (D.up a t)).cap (up a) =
      Asymptotic.const Z.U (c.J.mass * D.len * (max a t - a)) := by
  rw [view, Probe.cap_focus _ _ c.le, win_cap_up]

lemma view_defect_up (D : Band) (hb : a ≤ b) (ht : b ≤ t) :
    (Z.view c .id a (D.up a t)).defect (Z.view c .id a (D.up a b)) =
      Asymptotic.const Z.U (c.J.mass * D.len * (t - b)) := by
  rw [Probe.defect_of_ge, ← sub_sub_sub_cancel_right _ _
      (Probe.tap (up a) : Probe Z.series c.I Z.R).len,
    ← Probe.cap, ← Probe.cap, view_cap_up, view_cap_up, ← map_sub,
    max_eq_right hb, max_eq_right (hb.trans ht), ← mul_sub, sub_sub_sub_cancel_right]
  apply view_mono (D.window_up ..).toRadial (D.window_up ..).toRadial
  intro r _
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h, D.up_of_mem _ _ h]; exact max_le_max_left _ ht
  · rw [D.up_of_notMem _ _ h, D.up_of_notMem _ _ h]

lemma view_cap_lid (D : Band) (ht : ∀ r ∈ D, a ≤ t + b / r) :
    (Z.view c .id a (D.lid a t b)).cap (up a) =
      Asymptotic.const Z.U (c.J.mass * (D.len * (t - a) + b * D.width)) := by
  rw [view_cap (D.window_lid ..), D.integral_lid _ _ _ ht, Shape.card_id, Nat.cast_one, one_mul]

lemma interp_win {m : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (ht : t ∈ Set.Icc 0 1)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    Read.Interp t ((Z.win I S a f).read x : Read Z.series A)
      ((Z.win I S b g).read x) ((Z.win I S m h).read x) := by
  simpa only [view_full] using! (interp_view (c := Cut.full I) hf hg hh ht hle hx)

end OAI.NumberTheory.Beal.ScaledModel
