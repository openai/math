module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local

/-!
# Paying at a frequency

This file collects convenience rules for `Pays`, a lower bound
on detected prices (real packets, width exponent zero).
Includes window versions of detector inversion and some
simple jet rules in that form (also for the equation on the chamber).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section

section

open Ultra Param
open scoped FastInstances

variable [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Hy (V 4 → E)} {x y k : Hy (V 4)} {a b p q r : Hy ℝ}

namespace Pays

lemma mono (h : Pays f x k a) (e : Ev (b ≤ a)) : Pays f x k b :=
  fun d sd hd => (e.and (h d sd hd)).mono (fun ⟨e,h⟩ => e.trans h)

lemma congr (h : Pays f x k a) (e : ∀ y : Hy (V 4), Mic 0 x y → Ev (f y = g y)) :
    Pays g x k a :=
  fun d sd hd => h d sd (hd.congr fun y hy => (e y hy).mono Eq.symm)

lemma congr_ev (h : Pays f x k a) (e : Ev (f = g)) :
    Pays g x k a :=
  fun d sd hd => h d sd (hd.congr_ev (e.mono Eq.symm))

lemma neg (h : Pays f x k a) : Pays (-f) x k a :=
  fun d sd hd => h d sd hd.of_neg

lemma add (h : Pays f x k a) (u : Pays g x k a) : Pays (f + g) x k a :=
  fun d sd hd => hd.of_add.elim (h d sd) (u d sd)

lemma sub (h : Pays f x k a) (u : Pays g x k a) : Pays (f - g) x k a :=
  fun d sd hd => hd.of_sub.elim (h d sd) (u d sd)

lemma trans {v : Hy (V 4 → E)} (h : Pays (f - g) x k a) (u : Pays (g - v) x k a) :
    Pays (f - v) x k a := by
  simpa only [sub_add_sub_cancel] using h.add u

lemma zero (ok : Scale.Ok) : Pays (0 : Hy (V 4 → E)) x k a :=
  fun _ _ hd => (not_foundK_zero ok hd).elim

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Hy (E →L[ℝ] F)} (h : Pays f x k a) (hl : ‖l‖ ≲[CPU.sub] 1) :
    Pays (fun y => l (f y)) x k a :=
  fun d sd hd => h d sd (hd.of_clm hl)

lemma sum (ok : Scale.Ok) {ι : Type} {s : Hy (Finset ι)}
    (hs : s.card ≲[CPU.sub] 1)
    {v : Hy (ι → V 4 → E)} (h : ∀ i : Hy ι, Ev (i ∈ s) → Pays (v i) x k a) :
    Pays (fun y => ∑ i ∈ s, v i y) x k a := by
  intro d sd hd
  obtain ⟨i, hi, hdi⟩ := hd.of_sum_small ok hs
  exact h i hi d sd hdi

lemma sum_loss (ok : Scale.Ok) (sb : Std YY b)
    {ι : Type} {s : Hy (Finset ι)} (hs : s.card ≲[CPU.sub] hh ^ (-b))
    {v : Hy (ι → V 4 → E)} (h : ∀ i : Hy ι, Ev (i ∈ s) → Pays (v i) x k a) :
    Pays (fun y => ∑ i ∈ s, v i y) x k (a - b) := by
  intro d sd hd
  obtain ⟨i, hi, hdi⟩ := hd.of_sum ok hs
  exact (h i hi _ (sd.map₂ sb _) hdi).mono sub_le_iff_le_add.mpr

lemma of_value (ok : Scale.Ok) (ha : Std YY a) (hc : MicCont 0 f x)
    (hv : ∀ y : Hy (V 4), Mic 0 x y → ‖f y‖ ≲[CPU.sub] hh ^ a) :
    Pays f x k a := by
  intro d sd hd
  simpa only [mul_zero, add_zero] using hd.price ok (.const _) sd ha hc hv

end Pays

variable [FocusTheory]

namespace Pays

lemma recenter (h : Pays f x k a) (e : Mic 0 x y) : Pays f y k a :=
  fun d sd hd => h d sd (hd.recenter e.symm)

lemma of_jet {n : Hy ℕ}
    (ok : Scale.Ok) (hk : Freq k r)
    (sn : Std YY n) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hv : ∀ y : Hy (V 4), Mic 0 x y → Jet n p a f y) :
    Pays f x k (a + n * (r - p)) := by
  intro d sd hd
  have e := hd.decay ok (.const _) (.of_forall le_rfl) sd sp sa sn hv hk.std hk.same.2
  simp only [mul_zero, add_zero] at e
  filter_upwards [hp, e] with _ hp e
  rwa [max_eq_right hp] at e

lemma of_jet_zero {n : Hy ℕ}
    (ok : Scale.Ok) (hk : Freq k r)
    (sn : Std YY n) (sa : Std YY a)
    (hv : ∀ y : Hy (V 4), Mic 0 x y → Jet n 0 a f y) :
    Pays f x k (a + n * r) := by
  simpa only [sub_zero] using of_jet ok hk sn (.const 0) (.of_forall le_rfl) sa hv

protected lemma pds (h : Pays f x k a) (ok : Scale.Ok) (hk : Freq k r)
    {l : Hy (List (Fin 4))} (sl : Std YY l.length)
    (hf : ∀ y : Hy (V 4), Mic 0 x y → Ev (ContDiffAt ℝ l.length f y)) :
    Pays (pds l f) x k (a - l.length * r) :=
  fun d sd hd => (h _ (by ustd [sd, sl, hk.std]) (hd.of_pds ok (.const _)
    (.of_forall le_rfl) sl hf (hk.nonneg ok) hk.bound)).mono sub_le_iff_le_add.mpr

end Pays

/-! ## Effective frequencies -/

namespace FoundK

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]
    {z l : Hy (V n)} {u : Hy (V n → E)}

lemma freq_le_max (h : FoundK 𝕜 p u z l a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hu : MicTyped p q u z)
    (hl : Freq l r) :
    Ev (r ≤ max p q) :=
  (hl.bound_iff ok (sp.map₂ sq _) (hp.mono (·.trans (le_max_left _ _)))).mp
    (h.freq ok sp hp sa sq hu)

lemma exists_freq (h : FoundK 𝕜 p u z l a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hu : MicTyped p q u z) :
    ∃ r : Hy ℝ, Freq l r :=
  Freq.exists ok (((h.freq ok sp hp sa sq hu).mono sub_le_powb).trans
    (ok.powb_rpow (sp.map₂ sq (fun p q => -max p q))).1)

lemma freq_le_of_zero (h : FoundK 𝕜 0 u z l a)
    (ok : Scale.Ok) (sa : Std YY a) (sq : Std YY q) (hq : Ev (0 ≤ q))
    (hu : MicTyped 0 q u z) (hl : Freq l r) :
    Ev (r ≤ q) := by
  filter_upwards [hq, h.freq_le_max ok (.const _) (.of_forall le_rfl) sa sq hu hl]
    with _ hq h'
  rwa [max_eq_right hq] at h'

end FoundK

lemma Pays.of_high (ok : Scale.Ok) (sq : Std YY q) (hq : Ev (0 ≤ q))
    (hf : MicTyped 0 q f x) (hk : Freq k r) (hr : Ev (q < r)) :
    Pays f x k a := by
  intro _ sd hd
  filter_upwards [hr, hd.freq_le_of_zero ok sd sq hq hf hk] with _ hr hr' using
    (hr.not_ge hr').elim

/-! ## Detector inversion -/

lemma value_of_pays (ok : Scale.Ok)
    (sq : Std YY q) (hq : Ev (0 ≤ q)) (sa : Std YY a)
    (hf : MicTyped 0 q f x)
    (hp : ∀ (k : Hy (V 4)) (r : Hy ℝ), Freq k r → Pays f x k (a + 4*q)) :
    ‖f x‖ ≲[sub] hh ^ a := by
  by_cases h : ‖f x‖ ≺[powb] 1
  · exact ok.negl_iff.mp h a sa
  have h' : 1 ≲[powb] ‖f x‖ := of_not_not h
  obtain ⟨c, sc, e⟩ := ok.exists_exponent ⟨(hf.mod ok).2 x (.refl _), h'⟩
  obtain ⟨k, hk⟩ := exists_foundK ℝ ok (.const _) (.of_forall le_rfl) sc sq hf e.2
  obtain ⟨r, hr⟩ := hk.exists_freq ok (.const _) (.of_forall le_rfl)
    (by ustd [sc, sq]) sq hf
  apply e.1.trans (ok.rpow_le _)
  filter_upwards [hq, hp k r hr _ (by ustd [sc, sq]) hk] with _ hq le
  rw [max_eq_right hq, Nat.cast_ofNat] at le
  exact le_of_add_le_add_right le

lemma jet_of_pays (ok : Scale.Ok)
    (sq : Std YY q) (hq : Ev (0 ≤ q)) (sa : Std YY a)
    {n : Hy ℕ} (sn : Std YY n) (sp : Std YY p)
    (hf : MicTyped 0 q f x)
    (hp : ∀ (k : Hy (V 4)) (r : Hy ℝ), Freq k r →
      Pays f x k (a + 4*q + n * max (r-p) 0)) :
    Jet n p a f x := by
  obtain ⟨d, sd, hf⟩ := hf
  refine Jet.of_pds sn (hf x (.refl _) n sn).cd fun l hl => ?_
  have sl := sn.of_le hl
  refine value_of_pays ok sq hq (by ustd [sa, sl, sp])
    ⟨_, by ustd [sd, sl, sq], fun y hy => (hf y hy).pds sl⟩ ?_
  intro k r hk
  refine ((hp k r hk).pds ok hk sl (fun y hy => (hf y hy _ sl).cd)).mono ?_
  filter_upwards [hl] with i hl
  have he : l.length * (r-p) ≤ (n:ℝ) * max (r-p) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ 0) (Nat.cast_nonneg l.length)
      |>.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (le_max_right ..))
  linarith only [he]

lemma typed_of_pays (ok : Scale.Ok)
    (sq : Std YY q) (hq : Ev (0 ≤ q)) (sa : Std YY a)
    (hf : MicTyped 0 q f x)
    (hp : ∀ (k : Hy (V 4)) (r : Hy ℝ), Freq k r → Pays f x k (a + 4*q)) :
    Typed q a f x := by
  intro n sn
  refine jet_of_pays ok sq hq sa sn sq hf ?_
  intro k r hk d sd hd
  filter_upwards [hp k r hk d sd hd, hd.freq_le_of_zero ok sd sq hq hf hk] with _ h le
  rwa [max_eq_right (sub_nonpos.mpr le), mul_zero, add_zero]

end

/-! ## Raising finite order -/

section

open Ultra Param
open scoped FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [Scale] {d : ℕ} {x : Hy (V d)} {q a : Hy ℝ} {f : Hy (V d → E)}

/-- Use available `Typed` control to raise finite jet order,
paying one power of the type per additional derivative. -/
lemma jet_raise (ok : Scale.Ok)
    (sq : Std YY q) (hq : Ev (0 ≤ q)) (sa : Std YY a)
    {n k : Hy ℕ} (sn : Std YY n) (sk : Std YY k)
    (hf : MicTyped q q f x)
    (hj : ∀ y : Hy (V d), Mic q x y → Jet n 0 a f y) :
    Jet (n+k) 0 (a - k * q) f x := by
  have := ok.fact
  obtain ⟨b, sb, hf⟩ := hf
  have snk := sn.map₂ sk (· + ·)
  refine Jet.of_pds snk (hf x (.refl _) _ snk).cd fun l hl => ?_
  let u : Hy (List (Fin d)) := l.take k
  let v : Hy (List (Fin d)) := l.drop k
  have hu : Ev (u.length ≤ k) := .of_forall (List.length_take_le ..)
  have hv : Ev (v.length ≤ n) := by
    simp only [v, List.length_drop, Nat.sub_le_iff_le_add]
    exact hl
  have sv := sn.of_le hv
  -- The tail derivative inherits the full cost, at type q.
  have tv : Typed q a (pds v f) x := by
    refine typed_sharpen (by ustd [sb, sv, sq]) sa hq
      (fun y hy => (hf y hy).pds sv) ?_
    intro y hy
    simpa only [mul_zero, sub_zero] using (hj y hy).val_pds hv
  have pd := (tv.jet sk).val_pds hu
  have append [UIdx] : u ++ v = l := List.take_append_drop ..
  simp only [← pds_append, append] at pd
  refine pd.trans (ok.rpow_le ?_)
  simp only [mul_zero, sub_zero]
  filter_upwards [hu, hq] with _ h g using
    sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g) _

end

/-! ## Windows -/

variable [Clock] {a b c d p q : Hy ℝ} {n m : Hy ℕ} {f g : Hy (V 4 → E)}

namespace WindowJet

variable [Scale]

lemma shift (h : WindowJet c n p a f) (e : NearTime c d) :
    WindowJet d n p a f :=
  fun x hx hd => h x hx (e.trans hd)

lemma of_le (h : WindowJet c n p a f) (e : Ev (m ≤ n)) : WindowJet c m p a f :=
  fun x hx hc => (h x hx hc).of_le e

lemma mono (h : WindowJet c n p a f) (ep : Ev (p ≤ q)) (ea : Ev (b ≤ a)) :
    WindowJet c n q b f :=
  fun x hx hc => letI := hx.ok.fact; (h x hx hc).mono ep ea

lemma mono_cost (h : WindowJet c n p a f) (e : Ev (b ≤ a)) :
    WindowJet c n p b f :=
  h.mono (.of_forall le_rfl) e

lemma zero : WindowJet c n p a (0 : Hy (V 4 → E)) :=
  fun _ hx _ => letI := hx.ok.fact; Jet.zero

lemma add (h : WindowJet c n p a f) (u : WindowJet c n p a g) :
    WindowJet c n p a (f + g) :=
  fun x hx hc => letI := hx.ok.fact; (h x hx hc).add (u x hx hc)

protected lemma sub (h : WindowJet c n p a f) (u : WindowJet c n p a g) :
    WindowJet c n p a (f - g) :=
  fun x hx hc => letI := hx.ok.fact; (h x hx hc).sub (u x hx hc)

lemma neg (h : WindowJet c n p a f) : WindowJet c n p a (-f) :=
  fun x hx hc => letI := hx.ok.fact; (h x hx hc).neg

lemma trans {v : Hy (V 4 → E)} (h : WindowJet c n p a (f - g))
    (u : WindowJet c n p a (g - v)) :
    WindowJet c n p a (f - v) := by
  simpa only [sub_add_sub_cancel] using h.add u

lemma congr_ev (h : WindowJet c n p a f) (e : Ev (f = g)) :
    WindowJet c n p a g :=
  fun x hx hc => (h x hx hc).congr (e.mono (fun v => v.symm.eventuallyEq))

lemma mono_top (h : WindowJet c n p a f)
    (e : Ev (b ≤ a ∧ b - n * q ≤ a - n * p)) :
    WindowJet c n q b f := by
  intro x hx hc
  let := hx.ok.fact
  apply (h x hx hc).mono_each
  filter_upwards [e] with _ e i hi
  rcases le_total p q with hp | hp
  · exact sub_le_sub e.1 (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg i))
  · have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (sub_nonneg.mpr hp)
    linarith only [this, e.2]

variable [ClockOK] {x k : Hy (V 4)} {r : Hy ℝ}

lemma mic (h : WindowJet c n p a f) (hx : InCh x) (hc : NearTime c (x 0)) :
    ∀ y : Hy (V 4), Mic q x y → Jet n p a f y :=
  fun y hy => h y (hx.mic hy) (hc.trans (.of_mic hx.ok hy.time))

lemma congr (h : WindowJet c n p a f)
    (e : ∀ x : Hy (V 4), InCh x → NearTime c (x 0) → Ev (f x = g x)) :
    WindowJet c n p a g := by
  intro x hx hc
  let := hx.ok.fact
  exact (h x hx hc).congr (Mic.eventuallyEq (p := 0) fun y hy =>
    (e y (hx.mic hy) (hc.trans (.of_mic hx.ok hy.time))).mono Eq.symm)

lemma interp (h : WindowJet c n p a f) (sn : Std YY n) (hq : Ev (0 ≤ q))
    (v : ∀ x : Hy (V 4), InCh x → NearTime c (x 0) → ‖f x‖ ≲[sub] hh ^ b)
    (e : Ev (b - n * q ≤ a - n * p)) :
    WindowJet c n q b f := by
  intro x hx hc
  let := hx.ok.fact
  exact jet_interp sn hq (h.mic hx hc)
    (fun y hy => v y (hx.mic hy) (hc.trans (.of_mic hx.ok hy.time))) e

lemma pays [FocusTheory] (h : WindowJet c n p a f)
    (hx : InCh x) (hc : NearTime c (x 0)) (hk : Freq k r)
    (sn : Std YY n) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a) :
    Pays f x k (a + n * (r-p)) :=
  .of_jet hx.ok hk sn sp hp sa (h.mic hx hc)

end WindowJet

namespace DiskJet

lemma jet [Scale] {x : Hy (V 4)} (h : DiskJet n p a f) (hx : InCh x) :
    Jet n p a f x :=
  Scaled.now h x hx

lemma window [Scale] (h : DiskJet n p a f) (c : Hy ℝ) :
    WindowJet c n p a f :=
  fun _ hx _ => h.jet hx

lemma mk (h : ∀ [Scale] (x : Hy (V 4)), InCh x → Jet n p a f x) :
    DiskJet n p a f :=
  Scaled.mk h

lemma of_window (h : ∀ [Scale] (c : Hy ℝ), Alive c → WindowJet c n p a f) :
    DiskJet n p a f :=
  mk fun x hx => h _ hx.alive x hx (.refl _)

lemma of_le (h : DiskJet n p a f) (e : Ev (m ≤ n)) :
    DiskJet m p a f :=
  mk fun _ hx => (h.jet hx).of_le e

lemma mono (h : DiskJet n p a f) (ep : Ev (p ≤ q)) (ea : Ev (b ≤ a)) :
    DiskJet n q b f :=
  of_window fun c _ => (h.window c).mono ep ea

lemma mono_cost (h : DiskJet n p a f) (e : Ev (b ≤ a)) :
    DiskJet n p b f :=
  h.mono (.of_forall le_rfl) e

lemma mono_top (h : DiskJet n p a f) (e : Ev (b ≤ a ∧ b - n * q ≤ a - n * p)) :
    DiskJet n q b f :=
  of_window fun c _ => (h.window c).mono_top e

lemma zero : DiskJet n p a (0 : Hy (V 4 → E)) :=
  of_window fun _ _ => .zero

lemma add (h : DiskJet n p a f) (u : DiskJet n p a g) : DiskJet n p a (f + g) :=
  of_window fun c _ => (h.window c).add (u.window c)

lemma neg (h : DiskJet n p a f) : DiskJet n p a (-f) :=
  of_window fun c _ => (h.window c).neg

protected lemma sub (h : DiskJet n p a f) (u : DiskJet n p a g) :
    DiskJet n p a (f - g) :=
  of_window fun c _ => (h.window c).sub (u.window c)

lemma trans {v : Hy (V 4 → E)} (h : DiskJet n p a (f - g))
    (u : DiskJet n p a (g - v)) :
    DiskJet n p a (f - v) :=
  of_window fun c _ => (h.window c).trans (u.window c)

lemma congr_ev (h : DiskJet n p a f) (e : Ev (f = g)) :
    DiskJet n p a g :=
  of_window fun c _ => (h.window c).congr_ev e

variable [ClockOK]

lemma congr (h : DiskJet n p a f)
    (e : ∀ [Scale] (x : Hy (V 4)), InCh x → Ev (f x = g x)) :
    DiskJet n p a g :=
  of_window fun c _ => (h.window c).congr (fun x hx _ => e x hx)

lemma interp (h : DiskJet n p a f) (sn : Std YY n) (hq : Ev (0 ≤ q))
    (v : ∀ [Scale] (x : Hy (V 4)), InCh x → ‖f x‖ ≲[sub] hh ^ b)
    (e : Ev (b - n * q ≤ a - n * p)) :
    DiskJet n q b f :=
  of_window fun c _ => (h.window c).interp sn hq (fun x hx _ => v x hx) e

lemma mic [Scale] {x : Hy (V 4)} (h : DiskJet n p a f) (hx : InCh x) :
    ∀ y : Hy (V 4), Mic q x y → Jet n p a f y :=
  fun _ hy => h.jet (hx.mic hy)

lemma pays [FocusTheory] [Scale] {x k : Hy (V 4)} {r : Hy ℝ}
    (h : DiskJet n p a f)
    (hx : InCh x) (hk : Freq k r)
    (sn : Std YY n) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a) :
    Pays f x k (a + n * (r-p)) :=
  .of_jet hx.ok hk sn sp hp sa (h.mic hx)

lemma raise (h : DiskJet n 0 a f)
    (hf : Ch q b f)
    (sn : Std YY n) (sa : Std YY a) (sq : Std YY q)
    (hq : Ev (0 ≤ q)) (sb : Std YY b) (sm : Std YY m) :
    DiskJet (n+m) 0 (a - m * q) f :=
  mk fun _ hx => jet_raise hx.ok sq hq sa sn sm
    ⟨_, sb, fun y hy => hf.2.now y (hx.mic hy)⟩ (h.mic hx)

end DiskJet

/-! ## Cutting bands -/

lemma DiskJet.val [Scale] {x : Hy (V 4)} (h : DiskJet n p a f) (hx : InCh x) :
    ‖f x‖ ≲[sub] hh ^ a :=
  (h.jet hx).val

lemma Ch.disk_jet (h : Ch p a f) (sn : Std YY n) : DiskJet n p a f :=
  DiskJet.mk fun _ hx => (h.typed hx).jet sn

variable [ClockOK]

section

variable [Scale] {x k : Hy (V 4)} {r : Hy ℝ}

lemma Ch.mic_typed (h : Ch p a f) (hx : InCh x) (sa : Std YY a) : MicTyped q p f x :=
  ⟨_, sa, fun _ m => h.typed (hx.mic m)⟩

lemma DiskJet.mic_mod (h : DiskJet n p a f) (hx : InCh x) (sa : Std YY a) : MicMod q f x :=
  ⟨fun _ m => (h.mic hx _ m).cd.mono (fun c => c.continuousAt),
    fun _ m => hx.ok.moderate_iff.mpr ⟨_, sa, (h.mic hx _ m).val⟩⟩

lemma DiskJet.pays_val (h : DiskJet n p a f) (hx : InCh x) (sa : Std YY a) : Pays f x k a :=
  .of_value hx.ok sa (h.mic_mod hx sa).1 (fun _ m => h.val (hx.mic m))

lemma Ch.mic_mod (h : Ch p a f) (hx : InCh x) (sa : Std YY a) : MicMod q f x :=
  (h.disk_jet (.const 0)).mic_mod hx sa

lemma Ch.pays_val (h : Ch p a f) (hx : InCh x) (sa : Std YY a) : Pays f x k a :=
  (h.disk_jet (.const 0)).pays_val hx sa

variable [CompleteSpace E] [CbLow]

protected lemma Pays.low (h : Pays f x k a) (sp : Std YY p) (pp : Ev (0 < p))
    (hx : InCh x) (hf : MicMod 0 f x) : Pays (low p f) x k a :=
  fun d sd hd => h d sd ((low_at sp pp hx.alive).found hd (.const _) (.of_forall le_rfl)
    (pp.mono le_of_lt) sd hf)

lemma not_found_low_residual (sp : Std YY p) (pp : Ev (0 < p))
    (hx : InCh x) (hf : MicMod 0 f x)
    (hk : Freq k r) (hr : Ev (r < p)) (sa : Std YY a) :
    ¬ FoundR 0 (low p f - f) x k a := by
  refine (low_at sp pp hx.alive).not_found_error (.const _) (.of_forall le_rfl) pp sa hf ?_
  have lt := (hx.ok.rpow_lt_rpow (hk.std.map (-·)) (sp.map (-·))).mpr (hr.mono neg_lt_neg)
  exact fun g => lt (g.trans hk.bound)

lemma pays_low_residual (sp : Std YY p) (pp : Ev (0 < p))
    (hx : InCh x) (hf : MicMod 0 f x) (hk : Freq k r)
    (h : Ev (p ≤ r) → Pays f x k a) :
    Pays (low p f - f) x k a := by
  by_cases hr : Ev (p ≤ r)
  · exact ((h hr).low sp pp hx hf).sub (h hr)
  · exact fun _ sd hd => (not_found_low_residual sp pp hx hf hk
      ((ev_not.mpr hr).mono lt_of_not_ge) sd hd).elim

end

namespace DiskJet

variable [CompleteSpace E] [CbLow]

lemma low_ch (h : DiskJet n p a f) (sq : Std YY q) (pq : Ev (0 < q)) :
    Ch q a (low q f) :=
  ch_low sq pq (fun _ hx => (h.jet hx).cd.mono (fun c => c.continuousAt))
    (fun _ hx => h.val hx)

variable (h : DiskJet n p a f)
    (sq : Std YY q) (pq : Ev (0 < q)) (sn : Std YY n) (sp : Std YY p) (le : Ev (p ≤ q))
include h sq pq sn sp le

protected lemma low : DiskJet n p a (low q f) :=
  DiskJet.mk fun _ hx => (low_at sq pq hx.alive).jet sn sp le (h.mic hx)

lemma low_error : DiskJet n q (a + n * (q-p)) (low q f - f) :=
  DiskJet.mk fun _ hx => (low_at sq pq hx.alive).jet_error sn sp le (h.mic hx)

lemma low_error' (lm : Ev (m ≤ n)) :
    DiskJet m p (a + ((n:ℝ)-m) * (q-p)) (low q f - f) :=
  DiskJet.mk fun _ hx => (low_at sq pq hx.alive).jet_error' sn sp le (h.mic hx) lm

end DiskJet

/-! ## Drum perturbations -/

end

open Ultra Param
open scoped FastInstances FastInstances.Elementwise Matrix.Norms.Elementwise

variable [Clock] {f g : Hy Fld} {k : Hy ℕ} {p a : Hy ℝ}

structure DiskFirm (f : Hy Fld) : Prop where
  firm [Scale] {x : Hy (V 4)} : InCh x → Firm f x

lemma Buttoned.disk_firm (h : Buttoned p f) : DiskFirm f := ⟨h.firm⟩

namespace DiskFirm

lemma perturb (hf : DiskFirm f) (hd : DiskJet 2 0 a (g - f))
    (sa : Std YY a) (pa : Ev (0 < a)) : DiskFirm g :=
  ⟨fun hx => letI := hx.ok.fact; (hf.firm hx).perturb sa pa (hd.jet hx)⟩

lemma j2_diff (hf : DiskFirm f) (hg : DiskFirm g)
    (hd : DiskJet (k+2) p a (g - f)) (pp : Ev (0 ≤ p)) :
    DiskJet k p (a - 2*p) (WJ.j2 g - WJ.j2 f) := by
  refine DiskJet.mk fun _ hx => ?_
  let := hx.ok.fact
  exact ((hd.jet hx).j2 pp).congr (((hg.firm hx).cd.and (hf.firm hx).cd).mono
    (fun h => (j2_sub_germ h.1 h.2).symm))

variable [ClockOK]

lemma snug [Scale] {x : Hy (V 4)} (hf : DiskFirm f) (hx : InCh x) :
    Snug f x :=
  ⟨hx.alive, hf.firm hx, fun _ e => (hf.firm (e.inCh hx.alive)).prior⟩

variable [Drum] [DrumOK]

lemma env_diff (hf : DiskFirm f) (hg : DiskFirm g)
    (hd : DiskJet k p a (WJ.j2 g - WJ.j2 f)) :
    Ch 0 a (env g - env f) := by
  refine Ch.mk (((env_cd g).and (env_cd f)).mono (fun e => e.1.sub e.2)) (fun x hx => ?_)
  let := hx.ok.fact
  exact env_lip hx.alive (hg.snug hx).ready (hf.snug hx).ready
    (fun _ e => (hd.jet (e.inCh hx.alive)).fst.val)

lemma state_diff (hf : DiskFirm f) (hg : DiskFirm g)
    (hd : DiskJet (k+2) p a (g - f)) (sk : Std YY k) (pp : Ev (0 ≤ p)) :
    DiskJet k p (a - 2*p) (state g - state f) := by
  have j := hf.j2_diff hg hd pp
  have e := (hf.env_diff hg j).mono_p pp
  exact DiskJet.mk fun _ hx =>
    letI := hx.ok.fact
    ((e.typed hx).jet sk).prodMk (j.jet hx)

lemma accel_diff (hf : DiskFirm f)
    (hj : DiskJet (k+2) 0 0 f) (hd : DiskJet (k+2) 0 a (g - f))
    (sk : Std YY k) (sa : Std YY a) (pa : Ev (0 < a)) :
    DiskJet k 0 a (accel g - accel f) := by
  have hg := hf.perturb (hd.of_le (.of_forall (Nat.le_add_left ..))) sa pa
  have e := hf.state_diff hg hd sk (.of_forall le_rfl)
  simp only [mul_zero, sub_zero] at e
  exact DiskJet.mk fun _ hx =>
    (hf.snug hx).accel_diff sk sa pa ((hf.snug hx).jet sk (hj.jet hx)) (e.jet hx)

end DiskFirm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
