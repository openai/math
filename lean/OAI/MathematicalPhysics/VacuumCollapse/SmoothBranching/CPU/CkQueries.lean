module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketNarrowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoPermit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkCoarse

/-!
# Field tests for the high solver

We work with global chamber fields, with both frequency tests and both
coarse and fine accounting. Here is some infrastructure so later the
pricing arguments can proceed nearly entirely at the level of (real)
exponents.

A `Ping` will be evidence of a field at a given beam and price. We will
reason backwards from pings, showing they must have come from alternatives
of certain frequencies / prices and so on. A field is `Legal` if
in some chamber ball of type 1, and `Solid` if moreover earning some
fixed positive (even if tiny) coarse cost. We also define the sharper
primary balls here and show them sound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped CArith Ultra.ShowStd Ultra.UPar

section
namespace Hard
open Ultra Param
open scoped ContDiff FastInstances

variable [Clock]
  {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {f g : Hy (V 4 → E)} {x : Hy (V 4)} {b : Hy Beam} {p r a d : Hy ℝ}

/-! ## Field bounds -/

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

def Legal (f : Hy (V 4 → E)) : Prop := ∃ d : Hy ℝ, Std YY d ∧ Ch 1 d f

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.legal (h : Ch 1 d f) (sd : Std YY d) : Legal f := ⟨_, sd, h⟩

namespace Legal

lemma mic (h : Legal f) [Scale] [ClockOK] (hx : InCh x) : MicTyped p 1 f x := by
  obtain ⟨_, sc, c⟩ := h
  exact ⟨_, sc, fun _ hy => c.typed (hx.mic hy)⟩

lemma sharpen [ClockOK] (h : Legal f) (sd : Std YY d)
    (val : ∀ [Scale] (x : Hy (V 4)), InCh x → ‖f x‖ ≲[sub] hh ^ d) :
    Ch 1 d f := by
  obtain ⟨_, sc, c⟩ := h
  exact c.sharpen sc sd (by upar) val

end Legal

end

/-! ## Query rules -/

/-- Ordinary, or narrow? -/
inductive Test
  | plane
  | bent

open Test
section
variable [Drum] [Scale] [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {l : Test}

structure Ping (l : Test) (f : Hy (V 4 → E)) (b : Hy Beam) (d : Hy ℝ) : Prop where
  hx : InCh b.x
  std : Std YY d
  hit : match l with
    | plane => Found 0 f b.x b.k d
    | bent => Narrow f b d

namespace Ping

lemma wf (h : Ping plane f b d) : Found 0 f b.x b.k d := h.hit

lemma box (h : Ping bent f b d) : Narrow f b d := h.hit

lemma ok (h : Ping l f b d) : Scale.Ok := h.hx.ok

lemma mono (h : Ping l f b d) (sa : Std YY a) (le : Ev (d ≤ a)) :
    Ping l f b a := by
  refine ⟨h.hx, sa, ?_⟩
  cases l with
  | plane => exact h.wf.mono h.ok le
  | bent => exact h.box.mono h.ok le

lemma lower (h : Ping l f b d) (sa : Std YY a) (deny : ¬ Ping l f b a) : Ev (a ≤ d) := by
  by_contra no
  exact deny (h.mono sa ((ev_not.mpr no).mono le_of_not_ge))

lemma congr (h : Ping l f b d) (e : Ev (f = g)) : Ping l g b d := by
  refine ⟨h.hx, h.std, ?_⟩
  cases l with
  | plane => exact h.wf.congr_ev e
  | bent => exact h.box.congr_ev e

lemma of_neg (h : Ping l (-f) b d) : Ping l f b d := by
  refine ⟨h.hx, h.std, ?_⟩
  cases l with
  | plane => exact h.wf.of_neg
  | bent => exact h.box.of_neg

lemma of_add (h : Ping l (f + g) b d) : Ping l f b d ∨ Ping l g b d := by
  cases l with
  | plane => exact h.wf.of_add.imp (.mk h.hx h.std) (.mk h.hx h.std)
  | bent => exact h.box.of_add.imp (.mk h.hx h.std) (.mk h.hx h.std)

lemma of_sub (h : Ping l (f - g) b d) : Ping l f b d ∨ Ping l g b d := by
  simp only [sub_eq_add_neg] at h
  exact h.of_add.imp_right of_neg

lemma zero (h : Ping l (0 : Hy (V 4 → E)) b d) : False := by
  cases l with
  | plane => exact not_foundK_zero h.ok h.wf
  | bent => exact not_narrowK_zero h.ok h.box

lemma of_sum {I : Type} {s : Finset I} {f : Hy (I → V 4 → E)}
    (h : Ping l (∑ i ∈ s, f i) b d) :
    ∃ i ∈ s, Ping l (f i) b d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact h.zero.elim
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h
    rcases h.of_add with h | h
    · exact ⟨i, Finset.mem_insert_self .., h⟩
    obtain ⟨j, hj, h⟩ := ih h
    exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

lemma of_map (m : E →L[ℂ] F) (h : Ping l (fun x => m (f x)) b d) : Ping l f b d := by
  refine ⟨h.hx, h.std, ?_⟩
  cases l with
  | plane => exact FoundK.of_clm_const m h.wf
  | bent => exact NarrowK.of_clm_const m h.box

lemma of_pi {I : Type} [Fintype I] {f : Hy (V 4 → I → E)} (h : Ping l f b d) :
    ∃ i : I, Ping l (fun x => f x i) b d := by
  cases l with
  | plane =>
    obtain ⟨i, hi⟩ := (foundK_pi_iff h.ok).mp h.wf
    exact ⟨i, h.hx, h.std, hi⟩
  | bent =>
    obtain ⟨i, hi⟩ := (narrowK_pi_iff h.ok).mp h.box
    exact ⟨i, h.hx, h.std, hi⟩

section

variable [ClockOK] [NormedSpace ℝ E] [BoxChartAPI]

omit [ClockOK] in
lemma price_local (h : Ping l f b d) (cd : Ev (ContDiff ℝ ∞ f)) (sc : Std YY a)
    (val : ∀ x : Hy (V 4), Mic 0 b.x x → ‖f x‖ ≲[sub] hh ^ a) :
    Ev (a ≤ d) := by
  have v (p : Hy ℝ) (x : Hy (V 4)) (m : Mic p b.x x) := val x m.zero
  have cont (p : Hy ℝ) : MicCont p f b.x :=
    fun x _ => cd.mono fun hc => hc.continuous.continuousAt
  cases l with
  | plane => upar [h.wf.price h.ok (.const _) h.std sc (cont _) (v _)]
  | bent => upar [h.box.price h.hx h.std sc (cont _) (v _)]

lemma price (h : Ping l f b d) (c : Ch p a f) (sc : Std YY a) : Ev (a ≤ d) :=
  h.price_local c.cd sc fun _ m => c.val (h.hx.mic m)

variable [FocusTheory]

lemma band (h : Ping l f b d) (hf : Legal f) :
    ‖b.k‖ ≲[sub] hh ^ (-(1 : ℝ)) := by
  cases l with
  | plane =>
    simpa using h.wf.freq h.ok (.const _) (by upar) h.std (.const _) (hf.mic h.hx)
  | bent =>
    simpa only [max_eq_right (show (1 : ℝ) / 3 ≤ 1 by norm_num)] using
      h.box.freq h.hx h.std (.const _) (by upar) (hf.mic h.hx)

lemma cap (h : Ping l f b d) (hf : Legal f) (fr : Freq b.k r) : Ev (r ≤ 1) :=
  (fr.bound_iff h.ok (.const _) (by upar)).mp (h.band hf)

lemma freq (h : Ping l f b d) (hf : Legal f) :
    ∃ r : Hy ℝ, Freq b.k r ∧ Ev (r ≤ 1) := by
  obtain ⟨r, fr⟩ := Freq.exists h.ok
    (((h.band hf).mono sub_le_powb).trans (h.ok.powb_rpow (.const _)).1)
  exact ⟨r, fr, h.cap hf fr⟩

omit [BoxChartAPI] in
lemma low {p : ℝ} (h : Ping plane f b d) (fr : Freq b.k r)
    (c : Ch p a f) (sa : Std YY a) (pos : 0 ≤ p) :
    Ev (r ≤ p) := by
  apply (fr.bound_iff h.ok (.const _) (.of_forall pos)).mp
  simpa only [max_eq_right pos] using
    h.wf.freq h.ok (.const _) (by upar) h.std (.const p)
      ⟨_, sa, fun _ m => c.typed (h.hx.mic m)⟩

lemma low_box {p : ℝ} (h : Ping bent f b d) (fr : Freq b.k r)
    (c : Ch p a f) (sa : Std YY a) (pos : 0 ≤ p) (low : p ≤ 1 / 3) :
    Ev (r ≤ 1 / 3) := by
  apply (fr.bound_iff h.ok (.const _) (by upar)).mp
  simpa only [max_eq_left low] using
    h.box.freq h.hx h.std (.const p) (.of_forall pos)
      ⟨_, sa, fun _ m => c.typed (h.hx.mic m)⟩

lemma of_bilinear [FiniteDimensional ℂ E] [NormedSpace ℝ F]
    (m : E →L[ℂ] F →L[ℂ] G) {g : Hy (V 4 → F)}
    (h : Ping l (fun x => m (f x) (g x)) b d)
    (hf : Legal f) (hg : Legal g) :
    ∃ (k : Hy (V 4)) (a : Hy ℝ),
      Ping l f ⟨b.x, k⟩ a ∧ Ping l g ⟨b.x, b.k - k⟩ (d + 4 - a) := by
  cases l with
  | plane =>
    obtain ⟨k, a, s, h₁, h₂⟩ := FoundK.of_bilinear (B := m) (f := @f) (g := @g)
      h.wf h.ok (.const _) (by upar) h.std (.const _) (hf.mic h.hx) ((hg.mic h.hx).mod h.ok)
      (.const _)
    exact ⟨k, a, ⟨h.hx, s, h₁⟩, h.hx, by show_std [h.std, s], by simpa using h₂⟩
  | bent =>
    obtain ⟨k, a, s, h₁, h₂⟩ := NarrowK.of_bilinear (B := m) (f := @f) (g := @g)
      h.box h.hx h.std (.const _) (by upar) (hf.mic h.hx) ((hg.mic h.hx).mod h.ok)
      (.const _)
    norm_num at h₂
    exact ⟨k, a, ⟨h.hx, s, h₁⟩, h.hx, by show_std [h.std, s], h₂⟩

lemma of_value (l : Test) (hf : Legal f) (hx : InCh x)
    (sa : Std YY a) (v : hh ^ a ≲[sub] ‖f x‖) :
    ∃ k : Hy (V 4), Ping l f ⟨x, k⟩ (a + 4) := by
  cases l with
  | plane =>
    obtain ⟨k, h⟩ := FocusTheory.exists_foundK ℂ hx.ok (.const 0) (by upar) sa
      (.const _) (hf.mic hx) v
    exact ⟨k, hx, by show_std [sa], by simpa using h⟩
  | bent =>
    obtain ⟨k, h⟩ := exists_narrowK ℂ hx sa (.const _) (by upar) (hf.mic hx) v
    norm_num at h
    exact ⟨k, hx, by show_std [sa], h⟩

omit [ClockOK] [BoxChartAPI] in
lemma of_pd [NarrowAPI] {i : Hy (Fin 4)}
    (h : Ping l (pd i f) b d) (hf : Legal f) (band : ‖b.k‖ ≲[sub] hh ^ (-(1 : ℝ))) :
    Ping l f b (d + 1) := by
  obtain ⟨_, sc, c⟩ := hf
  have cd (p : Hy ℝ) (y : Hy (V 4)) (_ : Mic p b.x y) : Ev (ContDiffAt ℝ 1 f y) :=
    c.1.mono fun h => (h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  refine ⟨h.hx, by show_std [h.std], ?_⟩
  cases l with
  | plane => exact h.wf.of_pd h.ok (.const _) (by upar) (cd _) (by upar) band
  | bent => exact h.box.of_pd h.hx (by upar) band (cd _)

variable [NarrowAPI]

lemma unbend (h : Ping bent f b d) (hf : Legal f) (fr : Freq b.k r)
    (hi : Ev (1 / 3 < r)) :
    ∃ k : Hy (V 4), Freq k r ∧ Ping plane f ⟨b.x, k⟩ (d + 4) := by
  obtain ⟨k, e, hk⟩ := h.box.found h.hx h.std fr (h.cap hf fr)
    (.const 0) (by upar) ((hf.mic h.hx).mod h.ok)
  exact ⟨k, fr.box_perturb h.ok hi e, h.hx, by show_std [h.std], hk⟩

lemma bend_of (h : Ping plane f b d) (hf : Legal f) (fr : Freq b.k r)
    (high : ∀ (b' : Hy Beam) (r' : Hy ℝ), Ping bent f b' (d + 6) → Freq b'.k r' →
      Ev (1 / 3 < r) ∨ Ev (1 / 3 < r')) :
    ∃ b' : Hy Beam, Freq b'.k r ∧ Ping bent f b' (d + 6) := by
  obtain ⟨y, k, m, e, hk⟩ := h.wf.narrow h.hx h.std fr (h.cap hf fr)
    (.const 0) (by upar) ((hf.mic h.hx).mod h.ok)
  have q : Ping bent f ⟨y, k⟩ (d + 6) := ⟨h.hx.mic m, by show_std [h.std], hk⟩
  refine ⟨⟨y, k⟩, fr.box_perturb h.ok ?_ e, q⟩
  by_contra hi
  obtain ⟨r', fr', _⟩ := q.freq hf
  have hi' := (high _ _ q fr').resolve_left hi
  have lo : Ev (r ≤ 1 / 3) := (ev_not.mpr hi).mono le_of_not_gt
  change Freq k _ at fr'
  have back : ‖b.k - k‖ ≲[sub] hh ^ (-max (1 / 3) (r' - 1 / 3)) := by
    refine Budget.Bound.trans (.of_ev_eq (.of_forall (norm_sub_rev ..))) ?_
    exact e.trans (h.ok.rpow_le ((lo.and hi').mono fun ⟨x, y⟩ =>
      neg_le_neg (max_le_max le_rfl (sub_le_sub (x.trans y.le) le_rfl))))
  exact hi (by upar [hi', fr.unique h.ok (fr'.box_perturb h.ok hi' back)])

end
end Ping

section
omit [Scale]
variable [ClockOK] [NormedSpace ℝ E] [BoxChartAPI] [FocusTheory]

lemma Legal.test (hf : Legal f) (l : Test) (sa : Std YY a)
    (pay : ∀ [Scale] (b : Hy Beam) (d : Hy ℝ), Ping l f b d → Ev (a + 5 ≤ d)) :
    Ch 1 a f := by
  refine hf.sharpen sa fun x hx => ?_
  by_contra cheap
  obtain ⟨k, h⟩ := Ping.of_value l hf hx sa (Budget.StrictBound.bound cheap)
  exact ev_const.mp (by upar [pay _ _ h])

end

/-! ## Complexification and frequency sign -/

omit [Clock] [Drum] in
lemma found_toCFld {k : Hy (V 4)} {f : Hy Fld} (ok : Scale.Ok) :
    Found p (toCFld f) x k d ↔ FoundR p f x k d := by
  unfold Found FoundR
  rw [foundK_pi_iff ok, foundK_pi_iff ok]
  exact exists_congr fun _ => foundR_real_iff.symm

lemma Ping.of_star {I : Type} [Fintype I] {f : Hy (V 4 → I → ℂ)}
    (h : Ping l (star f) b d) :
    Ping l f b.neg d := by
  refine ⟨h.hx, h.std, ?_⟩
  cases l with
  | bent => exact (narrow_star_iff h.ok).mp h.box
  | plane =>
    obtain ⟨i, hi⟩ := (foundK_pi_iff h.ok).mp h.wf
    exact (foundK_pi_iff h.ok).mpr ⟨i, found_conj_iff.mp hi⟩

end

/-! ## Coarse range

All coarse frequencies and prices in this part are in units of 1 / 1000
of full. `Span` is the *upper* band qualification at a coarse frequency.
-/

variable {l : Test} {u v w : ℝ}

section

omit [Clock]
variable [Scale] {k k' : Hy (V 4)}

def Span (k : Hy (V 4)) (v : ℝ) :=
  ∃ r : Hy ℝ, Freq k r ∧ Ev (r ≤ 1) ∧ Freq0 r v

namespace Span

variable [Fact Scale.Ok]

lemma unique (h : Span k u) (h' : Span k v) : u = v := by
  obtain ⟨_, p, _, r⟩ := h
  obtain ⟨_, p', _, s⟩ := h'
  carith [r, s, p.unique scaleOk p']

omit [Fact Scale.Ok] in
lemma upper (h : Span k v) : v ≤ 1000 := by
  obtain ⟨_, _, p, r⟩ := h
  exact r.le Freq0.one p

omit [Fact Scale.Ok] in
lemma neg (h : Span k u) : Span (-k) u := by
  obtain ⟨_, p, q, r⟩ := h
  exact ⟨_, p.neg, q, r⟩

lemma perturb (h : Span k u) {s : Hy ℝ} {t : ℝ}
    (e : ‖k' - k‖ ≲[sub] hh ^ (-s)) (hs : Std YY s)
    (g : Freq0 s t) (gap : t < u) : Span k' u := by
  obtain ⟨_, p, q, r⟩ := h
  exact ⟨_, p.perturb_of_bound scaleOk hs (g.ev_lt r gap) e, q, r⟩

lemma dominant (h : Span k u) (h' : Span k' v) (lt : v < u) :
    Span (k - k') u := by
  obtain ⟨_, p, _, r⟩ := h'
  apply h.perturb _ p.std r lt
  simpa only [sub_sub_cancel_left, norm_neg] using p.bound

lemma split (h : Span k u) (h₁ : Span k' v) (h₂ : Span (k - k') w) :
    u = v ∨ u = w ∨ (u ≤ v ∧ u ≤ w) := by
  rcases lt_or_ge v u with e | e
  · exact .inr (.inl ((h.dominant h₁ e).unique h₂))
  rcases lt_or_ge w u with d | d
  · have := h.dominant h₂ d
    simp only [sub_sub_cancel] at this
    exact .inl (this.unique h₁)
  exact .inr (.inr ⟨e, d⟩)

end Span
end

/-! ## Coarse bills -/

omit [Clock] in
lemma price_step {d' : Hy ℝ} (base : Price0 d w)
    (free : Price0 d' 0) :
    Price0 (d + d') w := by
  simpa only [add_zero] using base.add free

omit [Clock] in
lemma price_packetFee : Price0 packetFee 0 := by carith

section

variable [NormedSpace ℝ E]

/-- Expensive. This fixed coarse price is a useful baseline for iteration. -/
def Solid (f : Hy (V 4 → E)) :=
  ∃ d : Hy ℝ, Std YY d ∧ Price0 d b0 ∧ Ch 1 d f

lemma Solid.legal (h : Solid f) : Legal f := by
  obtain ⟨_, s, _, c⟩ := h
  exact c.legal s

omit [Clock] in
lemma price_base : Price0 (b0 / 1000 * S) b0 := by carith

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.solid (h : Ch 1 a f) (e : Ev (b0 / 1000 * S ≤ a)) : Solid f :=
  ⟨_, by upar, price_base, h.mono_cost e⟩

lemma Ping.expensive [Drum] [Scale] [ClockOK] [NormedSpace ℂ E] [BoxChartAPI]
    (h : Ping l f b d) (s : Solid f) (p : Price0 d v) :
    b0 ≤ v := by
  obtain ⟨_, sa, pa, c⟩ := s
  exact pa.le p (h.price c sa)

variable [Drum] [Scale] [ClockOK] [NormedSpace ℂ E] [BoxChartAPI]

lemma Ping.span [FocusTheory] (h : Ping l f b d) (hf : Legal f) :
    ∃ u, Span b.k u := by
  obtain ⟨r, fr, hi⟩ := h.freq hf
  obtain ⟨u, c⟩ := exists_freq0 _ _ ((fr.nonneg h.ok).and hi)
  exact ⟨_, _, fr, hi, c⟩

lemma Ping.fair (h : Ping l f b d) (s : Solid f) : Ev (4 ≤ d) := by
  obtain ⟨_, sa, pa, c⟩ := s
  carith [pa, h.price c sa]

lemma Ping.bill {b' : Hy Beam} {g : Hy (V 4 → F)} [NormedSpace ℝ F] [NormedSpace ℂ F]
    (p : Price0 d v) (h : Ping l f b a) (k : Ping l g b' (d + 4 - a))
    (hf : Solid f) (hg : Solid g) :
    ∃ u w, Price0 a u ∧ Price0 (d + 4 - a) w ∧ v = u + w ∧ b0 ≤ u ∧ b0 ≤ w := by
  obtain ⟨u, c⟩ := Price0.exists_between Price0.zero p
    (t := a) (by upar [h.fair hf, k.fair hg])
  have c' : Price0 (d + 4 - a) (v - u) := by carith [c, p]
  exact ⟨_, _, c, c', by ring, h.expensive hf c, k.expensive hg c'⟩

end

section

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

omit [Clock] in
lemma hy_sum {I X : Type} [AddCommMonoid X] {s : Finset I} {f : Hy (I → X)}
    (P : Hy X → Prop) (zero : P 0)
    (add : ∀ {x y : Hy X}, P x → P y → P (x + y)) (h : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.short_sum {I : Type} {s : Finset I} {f : Hy (I → V 4 → E)}
    (h : ∀ i ∈ s, Ch p a (f i)) : Ch p a (∑ i ∈ s, f i) :=
  hy_sum (Ch p a) .zero (fun h k => h.add k) h

namespace Solid

lemma zero : Solid (0 : Hy (V 4 → E)) :=
  ⟨_, by upar, price_base, .zero⟩

lemma add (h : Solid f) (k : Solid g) : Solid (f + g) := by
  obtain ⟨a, sa, p, c⟩ := h
  obtain ⟨d, sd, q, e⟩ := k
  by_cases le : Ev (a ≤ d)
  · exact ⟨_, sa, p, c.add (e.mono_cost le)⟩
  · exact ⟨_, sd, q, (c.mono_cost ((ev_not.mpr le).mono le_of_not_ge)).add e⟩

lemma congr (h : Solid f) (e : Ev (f = g)) : Solid g := by
  obtain ⟨_, s, p, c⟩ := h
  exact ⟨_, s, p, c.congr e⟩

lemma neg (h : Solid f) : Solid (-f) := by
  obtain ⟨_, s, p, c⟩ := h
  exact ⟨_, s, p, c.neg⟩

lemma sub (h : Solid f) (k : Solid g) : Solid (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma map (m : E →L[ℝ] F) (h : Solid f) : Solid (fun x => m (f x)) := by
  obtain ⟨_, s, p, c⟩ := h
  exact ⟨_, s, p, c.map m⟩

protected lemma pd (h : Solid f) (i : Hy (Fin 4)) : Solid (pd i f) := by
  obtain ⟨_, s, p, c⟩ := h
  exact ⟨_, by show_std [s], by carith [p], c.pd i⟩

lemma sum {I : Type} {s : Finset I} {f : Hy (I → V 4 → E)}
    (h : ∀ i ∈ s, Solid (f i)) : Solid (∑ i ∈ s, f i) :=
  hy_sum Solid .zero add h

lemma mul {f g : Hy (V 4 → ℂ)} (h : Solid f) (k : Solid g) : Solid (f * g) := by
  obtain ⟨_, _, p, c⟩ := h
  obtain ⟨_, _, q, e⟩ := k
  exact (c.mul e).solid (by carith [p, q])

lemma slow {f g : Hy (V 4 → ℂ)} (h : Ch b0 0 f) (k : Solid g) : Solid (f * g) := by
  obtain ⟨_, s, p, c⟩ := k
  exact ⟨_, s, p, ((h.mono_p (by upar)).mul c).mono_cost (by upar)⟩

end Solid
end

section
variable {f : Hy Fld} {g : Hy CFld}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.cfld (h : Ch p a f) : Ch p a (toCFld f) := h.map includeTen
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.rfld (h : Ch p a g) : Ch p a (ofCFld g) := h.map realTen

lemma Legal.cfld (h : Legal f) : Legal (toCFld f) := by
  obtain ⟨_, s, c⟩ := h
  exact c.cfld.legal s

variable [Scale] {c : Hy ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChPath.cfld {f : Hy (ℝ → Fld)} (h : ChPath c f) :
    ChPath c (fun t => toCFld (f t)) := h.map includeTen

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChPath.rfld {f : Hy (ℝ → CFld)} (h : ChPath c f) :
    ChPath c (fun t => ofCFld (f t)) := h.map realTen
end

end Hard
end

/-!
## The primary balls

Following Ck5, the primary state consists of an amplified field P and
a red output J. The former need not have a component per pin: it is
enough that each high packet has **some** forward license, at a
voltage consistent with its price. More precisely we impose lower
bounds serving this purpose; the definition thus reduces entirely
to (linear) packet price tests, as with J.

These are the two enhanced ball systems on which we'll use Schwarz.
-/

namespace Hard
open scoped Ultra.LocalTactic
open Ultra Param Code Test
open scoped FastInstances

/-- A gain unit, far beyond A but still negligible at coarse scale. -/
@[upar_def] def gap : Hy ℝ := Param.eta * S

/-- Basic cost in both primary balls. -/
@[upar_def] def floor : Hy ℝ := 0.1 * b * S

/-- Fixed allowance (≪ A) on pin amplitudes. -/
@[upar_def] def cushion : Hy ℝ := giant 1193

lemma price_gap : Price0 gap 0 := by carith
lemma price_cushion : Price0 cushion 0 := by carith

variable [Clock] [Drum]

/-- The rewards going with a field. -/
def Carries (l : Test) (reward : [Scale] → Hy Beam → Hy ℝ → Prop)
    (e : Hy ℝ) (z : Hy CFld) : Prop :=
  Scaled (∀ (x : Hy Beam) (d : Hy ℝ), Ping l z x d →
    ∀ u : Hy ℝ, Std YY u → reward x u → Ev (u + e ≤ d))

/-- Basic real ball, enhanced. -/
def Ball (l : Test) (reward : [Scale] → Hy Beam → Hy ℝ → Prop)
    (e : Hy ℝ) (f : Hy Fld) :=
  Ch 1 (e + floor) f ∧ Carries l reward e (toCFld f)

/-- Natural-cost schedule with one gain unit of slack. -/
def jReward [Scale] (w : Hy Beam) (u : Hy ℝ) :=
  ∃ r : Hy ℝ, Freq w.k r ∧ Ev (u = r * S - gap)

abbrev jBall := Ball plane jReward

section
variable [Built] [Badges] [Ribbons]

/-- Eligible license. -/
def Eligible [Scale] (w : Hy Beam) (v : Hy ℝ) :=
  Fire 0.30 v w ∧ NearCone w ∧
  (∃ r : Hy ℝ, Freq w.k r ∧ Ev (1 - Param.eta ≤ r)) ∧
  Std YY v ∧ Ev (a ≤ v ∧ v ≤ aG)

/-- Any lower bound on eligible voltages, less a cushion.
In particular we test all prices when no license is available. -/
def pReward [Scale] (w : Hy Beam) (u : Hy ℝ) :=
  ∀ v : Hy ℝ, Eligible w v → Ev (u ≤ v - cushion)

abbrev pBall := Ball bent pReward

end

section
variable {l : Test} {reward : [Scale] → Hy Beam → Hy ℝ → Prop}
  {f g : Hy CFld} {e e' : Hy ℝ}

lemma Carries.add (h : Carries l reward e f) (k : Carries l reward e g) :
    Carries l reward e (f + g) :=
  Scaled.mk fun _ _ p => p.of_add.elim (h.now _ _) (k.now _ _)

lemma Carries.sub (h : Carries l reward e f) (k : Carries l reward e g) :
    Carries l reward e (f - g) :=
  Scaled.mk fun _ _ p => p.of_sub.elim (h.now _ _) (k.now _ _)

lemma Carries.mono (h : Carries l reward e f) (le : Ev (e' ≤ e)) :
    Carries l reward e' f :=
  Scaled.mk fun _ _ p u su won => by upar [h.now _ _ p u su won, le]

lemma Carries.j_price [Scale] {w : Hy Beam} {d r : Hy ℝ}
    (h : Carries plane jReward e f)
    (p : Ping plane f w d) (fr : Freq w.k r) :
    Ev (r * S - gap + e ≤ d) :=
  h.now _ _ p _ (by show_std [fr.std]) ⟨_, fr, .of_forall rfl⟩

lemma Carries.pin [Scale] [Built] [Badges] [Ribbons] {w : Hy Beam} {d : Hy ℝ}
    (h : Carries bent pReward e f) (se : Std YY e)
    (p : Ping bent f w d) :
    ∃ v : Hy ℝ, Eligible w v ∧ Ev (v - cushion + e ≤ d + 1) := by
  by_contra none
  have won : pReward w (d + 1 - e) := by
    intro v el
    have : ¬ Ev (v - cushion + e ≤ d + 1) := fun ge => none ⟨_, el, ge⟩
    upar [ev_not.mpr this]
  have := h.now _ _ p _ (by show_std [p.std, se]) won
  exact ev_const.mp (by upar [this])

end

/-! ## Locality of tests -/

section
variable [Scale] {f : Hy CFld} {w : Hy Beam} {d : Hy ℝ}

private lemma plane_ping :
    Ping plane f w d ↔ InCh w.x ∧ Std YY d ∧ Found 0 f w.x w.k d :=
  ⟨fun h => ⟨h.hx, h.std, h.hit⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

private lemma bent_ping :
    Ping bent f w d ↔ InCh w.x ∧ Std YY d ∧ Narrow f w d :=
  ⟨fun h => ⟨h.hx, h.std, h.hit⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
end

private lemma local_ping (l : Test) :
    Local YY (fun v : Hy (ℝ × CFld × Beam × ℝ) =>
      letI : Scale := ⟨v.1⟩
      Ping l v.2.1 v.2.2.1 v.2.2.2) := by
  cases l with
  | plane =>
    simp only [plane_ping]
    show_local
  | bent =>
    simp only [bent_ping]
    show_local

lemma local_jBall : Local₂ YY jBall := by
  show_local [local_ping plane]

section
variable [Built] [Badges] [Ribbons]

private lemma local_fire :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ × Beam) =>
      letI : Scale := ⟨v.1⟩
      Fire v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

lemma local_pBall : Local₂ YY pBall := by
  show_local [local_ping bent, local_fire]

end

/-! ## Enhancement

The extra conditions involving pings are bounds on linear probes.
-/

private abbrev raw (e : Hy ℝ) (x : Hy Fld) := Ch 1 (e + floor) x

variable {l : Test} {reward : [Scale] → Hy Beam → Hy ℝ → Prop}

section
variable [Scale] {w : Hy Beam} {f : Hy Fld} {a d : Hy ℝ}
  {m : Hy (Fld →ₗ[ℝ] ℂ)}

private def Sensor (l : Test) (w : Hy Beam) (m : Hy (Fld →ₗ[ℝ] ℂ)) :=
  ∀ (f : Hy Fld) (d : Hy ℝ), Std YY d → hh ^ d ≲[sub] ‖m f‖ → Ping l (toCFld f) w d

private lemma Ping.sensor (p : Ping l (toCFld f) w d) :
    ∃ m : Hy (Fld →ₗ[ℝ] ℂ), Sensor l w m ∧ hh ^ d ≲[sub] ‖m f‖ := by
  cases l with
  | plane =>
    obtain ⟨t, s, k, hk, v⟩ := p.wf
    exact ⟨(detector t k w.k).restrictScalars ℝ ∘ₗ toCFld,
      fun _ _ sd v => ⟨p.hx, sd, t, s, k, hk, v⟩, v⟩
  | bent =>
    obtain ⟨t, s, k, hk, v⟩ := p.box
    exact ⟨(detector t k w.k).restrictScalars ℝ ∘ₗ
        LinearMap.funLeft ℝ _ (fromBox w.x) ∘ₗ toCFld,
      fun _ _ sd v => ⟨p.hx, sd, t, s, k, hk, v⟩, v⟩

variable [Fact Scale.Ok]

private lemma Sensor.bound (s : Sensor l w m) (sa : Std YY a)
    (h : ∀ d : Hy ℝ, Ping l (toCFld f) w d → Ev (a ≤ d)) :
    ‖m f‖ ≲[sub] hh ^ a := by
  refine scaleOk.close_loss fun ε se pos => ?_
  by_contra cheap
  have := h _ (s _ _ (by show_std [sa, se]) (Budget.StrictBound.bound cheap))
  exact ev_const.mp (by upar [this, pos])

private lemma Sensor.rewarded (s : Sensor l w m) {u : Hy ℝ} (su : Std YY u)
    (r : reward w u) : Reward (Ball l reward) (fun x => m x) u :=
  fun _ se _ h => s.bound (by show_std [su, se]) fun _ p =>
    by upar [h.2.now _ _ p u su r]

private lemma Sensor.detector [ClockOK] [BoxChartAPI]
    (s : Sensor l w m) :
    Detector raw ChPath (w.x 0) (fun x => m x) where
  add _ _ _ := .of_forall (map_add ..)
  smul _ _ _ := .of_forall (map_smul ..)
  raw := ⟨floor, by upar, fun a sa _ h =>
    have std : Std YY (a + floor) := by show_std [sa]
    s.bound std fun _ p => p.price h.cfld std⟩
  path sa field hp := by
    refine hp.detect field (.const _) (by show_std [sa]) (by upar) m (.const 0)
      (fun d sd _ h typed => s.bound (by show_std [sd]) fun e p => ?_)

    simp only [add_zero]
    refine p.price_local h.cfld.cd sd fun y my => ?_
    exact ((typed y (p.hx.mic my)
      (.of_lim p.ok my.time.lim)).map includeTen).val

end

lemma ball_sound [ClockOK] [BoxChartAPI]
    (loc : Local₂ YY (Ball l reward)) : Sound (Ball l reward) ChPath := by
  have base : Sound raw ChPath := (Ch.sound (by upar)).offset (by upar)
  refine base.enhance loc (fun _ h => h.1) fun sa c bound => ⟨c, .mk ?_⟩
  intro _ w d p u su r
  have := p.ok.fact
  obtain ⟨m, s, h⟩ := p.sensor
  have cap := bound _ p.hx.alive _ s.detector u su (s.rewarded su r)
  have le := (p.ok.rpow_le_rpow p.std (by show_std [sa, su])).mp (h.trans cap)
  upar [le]

/-! ## Working with the balls -/

variable {f g : Hy Fld} {e e' : Hy ℝ}

lemma Ball.add (h : Ball l reward e f) (k : Ball l reward e g) :
    Ball l reward e (f + g) :=
  ⟨h.1.add k.1, by simp only [map_add]; exact h.2.add k.2⟩

lemma Ball.sub (h : Ball l reward e f) (k : Ball l reward e g) :
    Ball l reward e (f - g) :=
  ⟨h.1.sub k.1, by simp only [map_sub]; exact h.2.sub k.2⟩

lemma Ball.mono (h : Ball l reward e f) (le : Ev (e' ≤ e)) :
    Ball l reward e' f :=
  ⟨h.1.mono_cost (by upar [le]), h.2.mono le⟩

lemma Ball.solid (h : Ball l reward 0 f) : Solid (toCFld f) :=
  h.1.cfld.solid (by upar)

variable [ClockOK] [BoxChartAPI] [FocusTheory]

lemma Legal.red_ball (hf : Legal (toCFld f)) (se : Std YY e)
    (pay : ∀ [Scale] {w : Hy Beam} {d r : Hy ℝ},
      Ping plane (toCFld f) w d → Freq w.k r →
        Ev (b / 4 ≤ r ∧ r * S - gap + e ≤ d)) :
    jBall e f := by
  constructor
  · refine (hf.test plane (a := e + floor) (by show_std [se]) fun _ _ p => ?_).rfld
    obtain ⟨_, fr, _⟩ := p.freq hf
    upar [pay p fr]
  · refine Scaled.mk fun _ _ p _ _ won => ?_
    obtain ⟨_, fr, rfl'⟩ := won
    upar [pay p fr, rfl']

lemma Legal.pin_ball [Built] [Badges] [Ribbons] (hf : Legal (toCFld f)) (se : Std YY e)
    (pay : ∀ [Scale] {w : Hy Beam} {d : Hy ℝ},
      Ping bent (toCFld f) w d →
        ∃ v : Hy ℝ, Eligible w v ∧ Ev (v - cushion + e ≤ d)) :
    pBall e f := by
  constructor
  · refine (hf.test bent (a := e + floor) (by show_std [se]) fun _ _ p => ?_).rfld
    obtain ⟨_, el, h⟩ := pay p
    upar [el.2.2.2.2, h]
  · refine Scaled.mk fun _ _ p _ _ won => ?_
    obtain ⟨_, el, h⟩ := pay p
    upar [won _ el, h]

end Hard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
