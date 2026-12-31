module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQueries
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkTint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkMapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSpots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQuart

/-!
# Coarse accounting for reconstruction

The event certificates are propagated right on fields (rather than
expanding and checking diagrams one by one). Track prices up to a
coarse ceiling, as well as a small positive floor on all the fields
under consideration. Nonlinear operations then give the increment
that lets the induction run.

* `Merit`: rules on two kinds of pings. They are used together;
  the plane rule keeps control of low frequencies where packet
  geometry would be useless.
* `concert`: if transport is funded, all fields round the loop uphold
  their certificates. This is a static argument; the fields stay
  fixed, the ceiling improves.
* Pin leaves: the full bridge to physical fields and prices (Ck1–4).
* `Forecast` lemmas: strict resulting prices after removing full colors
  from the source. The fine margins (100 gaps) come for free because a
  violation would give a dangerous **non-strict** estimate coarsely.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped CArith Ultra.ShowStd Ultra.UPar

section
open Ultra Param Event Test
open scoped FastInstances

def cutoff : ℝ := 200 * b

lemma cutoff_gap : 1000 * b0 < cutoff := by unfold cutoff b0 b; norm_num
lemma positive : 0 < b0 := by unfold b0; norm_num

variable [Cal.Device] [Drum] [EventKit]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {f g : Hy (V 4 → E)}
  {bank : Bank} {p q : Prop} {c c' : Color} {r s u v w : ℝ}
  {l : Test} {j : Hy Beam}

def Score [Scale] (bank : Bank) (p : Prop) (c : Color) (l : Test)
    (j : Hy Beam) (v : ℝ) : Prop :=
  match l with
  | .plane => ∀ ⦃u⦄, Span j.k u → cutoff ≤ u → Bargain p u v
  | .bent => tone j.k ≠ 0 → Tracks (scene j.x) bank p c (tone j.k) v

/-- Simultaneous certificate. `p` means source (an interaction, not
yet propagated); `s` is the ceiling. We can pay the event prices on
every ping cheap enough to matter, keeping the color `c`. -/
structure Merit (bank : Bank) (p : Prop) (s : ℝ) (c : Color) (f : Hy (V 4 → E)) : Prop where
  solid : Solid f
  score [Scale] {l : Test} {j : Hy Beam} {d : Hy ℝ} {v : ℝ} :
    Ping l f j d → Price0 d v → v ≤ s → Score bank p c l j v

namespace Merit

lemma zero : Merit bank p s c (0 : Hy (V 4 → E)) :=
  ⟨.zero, fun a => a.zero.elim⟩

lemma add (h : Merit bank p s c f) (k : Merit bank p s c g) :
    Merit bank p s c (f + g) :=
  ⟨h.solid.add k.solid, fun a => a.of_add.elim h.score k.score⟩

lemma sub (h : Merit bank p s c f) (k : Merit bank p s c g) :
    Merit bank p s c (f - g) :=
  ⟨h.solid.sub k.solid, fun a => a.of_sub.elim h.score k.score⟩

lemma congr (h : Merit bank p s c f) (e : Ev (f = g)) :
    Merit bank p s c g :=
  ⟨h.solid.congr e, fun a => h.score (a.congr (e.mono Eq.symm))⟩

lemma sum {I : Type} {t : Finset I} {f : Hy (I → V 4 → E)}
    (h : ∀ i ∈ t, Merit bank p s c (f i)) :
    Merit bank p s c (∑ i ∈ t, f i) :=
  hy_sum _ zero add h

lemma map (m : E →L[ℂ] F) (h : Merit bank p s c f) :
    Merit bank p s c (fun x => m (f x)) :=
  ⟨h.solid.map (m.restrictScalars ℝ), fun a => h.score (a.of_map m)⟩

lemma pi {I : Type} [Fintype I] {f : Hy (V 4 → I → E)}
    (h : ∀ i, Merit bank p s c (fun x => f x i)) : Merit bank p s c f := by
  classical
  let m : I → E →L[ℂ] (I → E) := fun i => ContinuousLinearMap.single ℂ (fun _ => E) i
  refine (sum (f := fun i x => m i (f x i)) (t := Finset.univ)
    (fun i _ => (h i).map (m i))).congr (.of_forall ?_)
  intro
  ext x i
  rw [Finset.sum_apply]
  change (∑ j, Pi.single j (f x j)) i = _
  simp [Pi.single_apply]

lemma lower (h : Merit bank p s c f) (le : r ≤ s) : Merit bank p r c f :=
  ⟨h.solid, fun a price cap => h.score a price (cap.trans le)⟩

lemma weaken (h : Merit bank p s c f) : Merit bank False s c f := by
  refine ⟨h.solid, ?_⟩
  intro _ l j d v a price cap
  have h := h.score a price cap
  cases l with
  | plane => exact fun _ span cut => (h span cut).weaken
  | bent => exact fun hi => (h hi).weaken

lemma repaint (h : Merit bank p s c f)
    (same : ∀ u, c u ≤ Event.full → c u = c' u) :
    Merit bank p s c' f := by
  refine ⟨h.solid, ?_⟩
  intro _ l j d v a price cap
  have h := h.score a price cap
  cases l with
  | plane => exact h
  | bent => exact fun hi => (h hi).reframe id (fun u hu _ _ _ => same u hu)

end Merit

variable [ClockOK] [BoxChartAPI]

lemma Solid.start (h : Solid f) : Merit bank p 0 c f :=
  ⟨h, fun a price cap => ((a.expensive h price).not_gt (cap.trans_lt positive)).elim⟩

lemma Merit.huge (h : Ch 1 (2 * S) f) : Merit bank p 1200 c f := by
  refine ⟨h.solid (by upar), fun a price cap => ?_⟩
  have := a.price h (by upar)
  exfalso
  carith [price, cap, this]

variable [FocusTheory]

lemma Merit.pd [NarrowAPI] (h : Merit bank p s c f) (i : Hy (Fin 4)) :
    Merit bank p s c (pd i f) := by
  have k := h.solid.pd i
  refine ⟨k, fun a price => h.score (a.of_pd h.solid.legal (a.band k.legal)) ?_⟩
  carith [price]

section

variable [NarrowAPI] {I : Type} [Fintype I] {v : Hy (V 4 → I → ℂ)}

lemma Merit.diff (h : Merit bank p s c v) (i : Fin 4) :
    Merit bank p s c (diff i v) := by
  obtain ⟨_, _, bnd⟩ := h.solid.legal
  exact (h.pd i).congr (bnd.1.mono fun cd => funext fun _ =>
    (diff_eq (cd.differentiable (by simp) _) i).symm)

lemma Merit.axis (h : Merit bank p s c v) (j : Cc.JetIx I) :
    Merit bank p s c (fun x => diffJet x v j) := by
  rcases j with ⟨k, i⟩
  let m : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  cases k with
  | val => exact h.map m
  | d a => exact (h.diff a).map m
  | dd a b => exact ((h.diff b).diff a).map m

end

variable [Built] [Ribbons] [Badges] [EventKitOK]

lemma Merit.mul {f g : Hy (V 4 → ℂ)} (h : Merit bank p s c f) (k : Merit bank q s c' g) :
    Merit bank True (s + b0) (c + c') (f * g) := by
  refine ⟨h.solid.mul k.solid, ?_⟩
  intro _ l j d v a price cap
  have := a.ok.fact
  obtain ⟨m, e, a₁, a₂⟩ := Ping.of_bilinear (ContinuousLinearMap.mul ℂ ℂ)
    a h.solid.legal k.solid.legal
  obtain ⟨u, w, pu, pw, rfl, bu, bw⟩ := Ping.bill price a₁ a₂ h.solid k.solid
  have s₁ := h.score a₁ pu (le_of_add_le_add_right (cap.trans (by gcongr)))
  have s₂ := k.score a₂ pw (le_of_add_le_add_left
    (cap.trans ((add_comm ..).le.trans (by gcongr))))
  have zu := positive.trans_le bu
  have zw := positive.trans_le bw
  cases l with
  | plane =>
    intro _ sp cut
    obtain ⟨_, sp₁⟩ := a₁.span h.solid.legal
    obtain ⟨_, sp₂⟩ := a₂.span k.solid.legal
    exact .combine zu zw (sp.split sp₁ sp₂)
      (fun h => s₁ sp₁ (cut.trans h)) (fun h => s₂ sp₂ (cut.trans h))
  | bent =>
    have eq : tone j.k = tone m + tone (j.k - m) :=
      (EventKitOK.tone_congr (.of_forall (add_sub_cancel _ _).symm)).trans (EventKitOK.tone_add ..)
    simp only [Score] at s₁ s₂ ⊢
    rw [eq]
    by_cases h : tone m = 0
    · rw [h, zero_add]
      exact fun hi => (s₂ hi).slack (lt_add_of_pos_left _ zu)
    by_cases h' : tone (j.k - m) = 0
    · rw [h', add_zero]
      exact fun hi => (s₁ hi).slack (lt_add_of_pos_right _ zw)
    exact fun hi => (s₁ h).add (s₂ h') hi

namespace Merit
open Finset
variable {I : Type} {t : Finset I} {f : Hy (V 4 → I → ℂ)} {C : I → Color}

lemma prod (ne : t.Nonempty) (h : ∀ i ∈ t, Merit bank p s (C i) (fun x => f x i)) :
    Merit bank False s (∑ i ∈ t, C i) (fun x => ∏ i ∈ t, f x i) := by
  classical
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [sum_singleton, prod_singleton]
    exact (h i (mem_singleton_self _)).weaken
  | cons i t ht ne ih =>
    simp only [sum_cons, prod_cons]
    exact (((h i (mem_cons_self ..)).mul
      (ih fun j hj => h j (mem_cons_of_mem hj))).lower
        (le_add_of_nonneg_right positive.le)).weaken

lemma prod' (ne : 2 ≤ t.card) (h : ∀ i ∈ t, Merit bank p s (C i) (fun x => f x i)) :
    Merit bank True (s + b0) (∑ i ∈ t, C i) (fun x => ∏ i ∈ t, f x i) := by
  induction t using Finset.cons_induction with
  | empty => simp at ne
  | cons i t ht _ =>
    simp only [sum_cons, prod_cons]
    rw [card_cons] at ne
    have pos : 0 < t.card := by omega
    exact (h i (mem_cons_self ..)).mul
      (prod (card_pos.mp pos) (fun j hj => h j (mem_cons_of_mem hj)))

end Merit

/-! ## Low types and natural prices -/

section

variable [Scale] {k : Hy (V 4)}

omit [ClockOK] [BoxChartAPI] [FocusTheory]

omit [Drum] [EventKit] [Built] [Ribbons] [Badges] [EventKitOK] in
lemma Span.note (sp : Span j.k u) (hx : InCh j.x) : Note j u := by
  have := hx.ok.fact
  refine ⟨hx, ?_, sp.upper⟩
  obtain ⟨_, fr, _, g⟩ := sp
  exact ⟨_, fr, g⟩

lemma tone_iff (h : Note j u) : tone j.k ≠ 0 ↔ 430 < u := by
  rw [Ne, h.zero, not_le]

lemma tone_freq (h : Note j u) (hi : tone j.k ≠ 0) : (scene j.x).freq (tone j.k) = u :=
  (EventKitOK.freq h).trans (max_eq_right ((tone_iff h).mp hi).le)

end

section

variable [Scale] {a d : Hy ℝ}

omit [EventKit] [Built] [Ribbons] [Badges] [EventKitOK] [BoxChartAPI] in
lemma Ping.slow (p : Ping plane f j d) (h : Ch b0 a f) (sa : Std YY a)
    (sp : Span j.k u) : u < cutoff := by
  obtain ⟨_, fr, _, g⟩ := sp
  carith [g, p.low fr h sa positive.le, cutoff_gap]

lemma Ping.slow_bent (p : Ping bent f j d) (h : Ch b0 a f) (sa : Std YY a) :
    tone j.k = 0 := by
  have leg : Legal f := (h.mono_p (by upar)).legal sa
  obtain ⟨_, sp⟩ := p.span leg
  by_contra hi
  have := (tone_iff (sp.note p.hx)).mp hi
  obtain ⟨_, fr, _, g⟩ := sp
  carith [g, p.low_box fr h sa positive.le (by unfold b0; norm_num), this]

end

lemma Merit.slow {a : Hy ℝ} (hf : Solid f) (h : Ch b0 a f) (sa : Std YY a) :
    Merit bank p s c f := by
  refine ⟨hf, ?_⟩
  intro _ l j d v z _ _
  cases l with
  | plane => exact fun _ sp cut => ((z.slow h sa sp).not_ge cut).elim
  | bent => exact fun hi => (hi (z.slow_bent h sa)).elim

lemma Merit.by_slow {f g : Hy (V 4 → ℂ)} (z : Ch b0 0 f) (h : Merit bank p s c g) :
    Merit bank p s c (f * g) := by
  refine ⟨Solid.slow z h.solid, ?_⟩
  have leg : Legal f := (z.mono_p (by upar)).legal (.const _)
  intro _ l j d v a price cap
  have := a.ok.fact
  obtain ⟨m, e, a₁, a₂⟩ := Ping.of_bilinear (ContinuousLinearMap.mul ℂ ℂ)
    a leg h.solid.legal
  have p₁ := a₁.price z (.const _)
  have z₂ : Ping l g ⟨j.x, j.k - m⟩ (d + 4) :=
    a₂.mono (by show_std [a.std]) (p₁.mono fun h => sub_le_self _ h)
  have sc := h.score z₂ (by carith [price]) cap
  cases l with
  | plane =>
    intro u sp cut
    obtain ⟨u₁, s₁⟩ := a₁.span leg
    obtain ⟨u₂, s₂⟩ := a₂.span h.solid.legal
    have lt := (a₁.slow z (.const _) s₁).trans_le cut
    have e : u = u₂ :=
      ((sp.split s₁ s₂).resolve_left lt.ne').resolve_right fun h => lt.not_ge h.1
    subst u₂
    exact sc s₂ cut
  | bent =>
    have hm : tone m = 0 := a₁.slow_bent z (.const _)
    simp only [Score] at sc ⊢
    have e := EventKitOK.tone_add (j.k - m) m
    simp only [sub_add_cancel, hm, add_zero] at e
    rw [e]
    exact sc

lemma Merit.natural [NarrowAPI] (hf : Solid f)
    (pay : ∀ [Scale] {j : Hy Beam} {d : Hy ℝ} {u v : ℝ},
      Ping plane f j d → Span j.k u → Price0 d v → cutoff ≤ u → u ≤ v) :
    Merit bank False s c f := by
  refine ⟨hf, ?_⟩
  intro _ l j d v a price _
  cases l with
  | plane => exact fun _ sp cut => .natural (pay a sp price cut)
  | bent =>
    intro hi
    refine .natural (EventKitOK.rules a.hx) hi ?_
    obtain ⟨u, sp⟩ := a.span hf.legal
    have note := sp.note a.hx
    have high := (tone_iff note).mp hi
    rw [tone_freq note hi]
    obtain ⟨_, fr, cap, g⟩ := sp
    obtain ⟨_, fr', a'⟩ := a.unbend hf.legal fr (by carith [g, high])
    exact pay a' ⟨_, fr', cap, g⟩ (by carith [price])
      (le_trans (by unfold cutoff b; norm_num) high.le)

end

section
open Ultra Param Event Test Finset
open scoped FastInstances

/-! ## Funding the Taylor table -/

variable {I : Type} [Fintype I]

section
variable [Clock]

def Glaze (e : Hy ℝ) (a : Hy (Rows I)) :=
  ∀ (n : ℕ) (i : Fin n → Cc.JetIx I) (j : I),
    Ch b0 e (fun x => (a n i j x : ℂ))

/-- Approximation of the dangerous source by diagonal Taylor terms:
regular terms (degree at least two) and ones with small coefficients
(positive degree, accounting for the change in environment). -/
def Expansion (a : Hy (Rows I)) (v z : Hy (V 4 → I → ℂ)) : Prop :=
  Glaze 0 a ∧
    ∃ (d : ℕ) (g : Hy (Rows I)), 4 ≤ d ∧ Glaze (b0 / 1000 * S) g ∧
      Ch 1 (2 * S) (z - diagonal (Icc 2 d) a v - diagonal (Icc 1 d) g v)

end

variable [Cal.Device] [Drum] [EventKit]
  {bank : Bank} {s r : ℝ} {p : Hy (Palette I)}

def Choir (bank : Bank) (src : Prop) (s : ℝ) (f : Hy (Bucket → V 4 → I → ℂ)) :=
  ∀ z : Bucket, Merit bank src s (dye z) (f z)

lemma Choir.lower {src : Prop} {f : Hy (Bucket → V 4 → I → ℂ)}
    (h : Choir bank src s f) (le : r ≤ s) :
    Choir bank src r f := fun z => (h z).lower le

variable [ClockOK] [BoxChartAPI] [FocusTheory] [NarrowAPI]
  [Built] [Ribbons] [Badges] [EventKitOK]

lemma Choir.freight (h : Choir bank False s p.fields)
    (slow : Glaze 0 p.recipe.row) (d : ℕ) :
    Choir bank True (s + b0) (p.freight d) := by
  intro z
  unfold Palette.freight
  refine .sum fun n hn => .sum fun b hb => .sum fun i _ => .pi fun j => ?_
  have n2 := (mem_Icc.mp hn).1
  obtain rfl := (mem_filter.mp hb).2
  unfold atom
  refine (Merit.by_slow (slow n i j) ?_).repaint fun _ => batch_dye (by omega)
  refine Merit.prod' (by rw [card_univ, Fintype.card_fin]; exact n2)
    fun l _ => (h (b l)).axis _

lemma Choir.tail {g : Hy (Rows I)} (h : Choir bank False s p.fields)
    (small : Glaze (b0 / 1000 * S) g) (d : ℕ) :
    Merit bank True (s + b0) (dye none) (diagonal (Icc 1 d) g p.field) := by
  simp only [Palette.diagonal_expand]
  refine .sum fun n hn => .sum fun b _ => .sum fun i _ => .pi fun j => ?_
  have n1 := (mem_Icc.mp hn).1
  have slow := small n i j
  have solid := (slow.mono_p (by upar : Ev (b0 ≤ (1 : ℝ)))).solid (.of_forall le_rfl)
  have m := Merit.slow (bank := bank) (s := s) (c := dye none) (p := False)
    solid slow (by upar)
  have ne : (univ : Finset (Fin n)).Nonempty :=
    card_pos.mp (by rw [card_univ, Fintype.card_fin]; exact n1)
  unfold atom
  refine (m.mul (Merit.prod ne (fun l _ => (h (b l)).axis (i l)))).repaint fun u le => ?_
  exact (poison_bad ((le_add_of_nonneg_right (by simp)).trans le)).elim

lemma Choir.generate (h : Choir bank False s p.fields)
    (ex : Expansion p.recipe.row p.field p.source)
    (inc : r ≤ s + b0) (cap : r ≤ 1200) :
    Choir bank True r p.sources := by
  obtain ⟨slow, d, g, hd, small, err⟩ := ex
  have fr := (h.freight slow d).lower inc
  intro z
  cases z with
  | some t =>
    simp only [Palette.sources_some _ hd]
    exact fr _
  | none =>
    have extra : Merit bank True r (dye none) (p.tail d) :=
      (((Merit.huge err).lower cap).add ((h.tail small d).lower inc)).congr
        (.of_forall (sub_add_cancel _ _))
    simp only [Palette.sources_none _ hd]
    exact extra.add (fr none)

/-- Both certificates. We choose ceiling 1200 for definiteness; only
needed up to 1000. -/
def Concert (bank : Bank) (p : Hy (Palette I)) :=
  Choir bank False 1200 p.fields ∧ Choir bank True 1200 p.sources

lemma concert
    (begin : ∀ z : Bucket, Solid (p.fields z))
    (ex : Expansion p.recipe.row p.field p.source)
    (transport : ∀ s : ℝ, s ≤ 1200 →
      Choir bank True s p.sources → Choir bank False s p.fields) :
    Concert bank p := by
  have aux (n : ℕ) {s : ℝ} (cap : s ≤ 1200) (le : s ≤ n * b0) :
      Choir bank False s p.fields := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at le
      exact fun z => (begin z).start.lower le
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at le
      have k := ih (s := s - b0) ((sub_le_self _ positive.le).trans cap) (sub_le_iff_le_add.mpr le)
      exact transport s cap (k.generate ex (sub_add_cancel _ _).ge cap)
  obtain ⟨n, hn⟩ := exists_nat_gt (1200 / b0)
  have k := aux n le_rfl ((div_lt_iff₀ positive).mp hn).le
  exact ⟨k, k.generate ex (le_add_of_nonneg_right positive.le) le_rfl⟩

end

/-!
# The pin leaves

Turning sources back into signals and back into physical fields. In
particular, the recalled pins (clamped back on the logic or write
arms of the actual, not necessarily enabled, marks) start the
reconstruction event certificates with precisely the desired colors.
-/

section
open Ultra Param Test EAlg
open scoped FastInstances

/-! ## Signs -/

/-- `true` is positive; `false` for the conjugate. -/
def side : Bool → CFld → CFld
  | true => id
  | false => star

lemma side_orient (u : Bool) (j : Fin 4) (y : Terms) :
    side u (orient y j) = side (armPol u j) (y j) := by
  unfold orient armPol
  split
  · rfl
  · cases u <;> simp [side]

def flipMap : Ten ℂ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi fun i =>
    Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

lemma double (f : CFld) : toCFld (twiceReal f) = f + star f := by
  ext x i
  apply Complex.ext
  · change ((2 * (f x i).re : ℝ) : ℂ).re = _
    simp [two_mul]
  · change ((2 * (f x i).re : ℝ) : ℂ).im = _
    simp

lemma real_flip (f : Fld) : star (toCFld f) = toCFld f :=
  funext fun _ => funext fun _ => Complex.conj_ofReal _

variable [Clock] {p d : Hy ℝ} {f : Hy CFld}

lemma ch_flip (h : Ch p d f) : Ch p d (star f) := h.map flipMap

lemma ch_side (h : Ch p d f) (u : Bool) : Ch p d (side u f) := by
  cases u
  · exact ch_flip h
  · exact h

lemma ch_twice (h : Ch p d f) : Ch p d (twiceReal f) :=
  (h.add (ch_flip h)).congr (.of_forall (double _).symm) |>.rfld

variable {y : Hy Terms}

lemma orient_ch (h : SignalBall d y) : SignalBall d (orient y) :=
  fun j => (ch_side (h j) (armPol true j)).congr
    (.of_forall (side_orient true j _).symm)

variable [Scale] {c : Hy ℝ}

lemma path_flip {v : Hy (ℝ → CFld)} (h : ChPath c v) :
    ChPath c (fun t => star (v t)) := h.map flipMap

lemma orient_path {v : Hy (ℝ → Terms)} (h : SignalPath c v) :
    SignalPath c (fun t => orient (v t)) := by
  intro j
  by_cases g : j < 2
  · simp only [orient, ite_eq_left g]
    exact h j
  · simp only [orient, ite_eq_right g]
    exact path_flip (h j)

lemma path_twice {v : Hy (ℝ → CFld)} (h : ChPath c v) :
    ChPath c (fun t => twiceReal (v t)) :=
  have aux : ChPath c (fun t => toCFld (twiceReal (v t))) :=
    (h.add (path_flip h)).congr (fun _ _ => .of_forall (double _).symm)
  aux.rfld

variable [Drum] {u : Bool} {j : Hy Beam}

lemma Ping.of_side (z : Ping bent (side u f) j d) :
    Ping bent f (j.polar u) d := by
  cases u
  · exact z.of_star
  · exact z

lemma Ping.turn {P : Hy Fld} (z : Ping bent (toCFld P) j d) (u : Bool) :
    Ping bent (toCFld P) (j.polar u) d := by
  cases u
  · exact (z.congr (.of_forall (real_flip _).symm)).of_star
  · exact z

lemma Ping.unturn {P : Hy Fld} (z : Ping bent (toCFld P) (j.polar u) d) :
    Ping bent (toCFld P) j d := by
  have e (j : Beam) : (j.polar u).polar u = j := by cases u <;> simp [Beam.polar, Beam.neg]
  simpa only [e] using z.turn u

end

section
open Ultra Param Test Event Cal
open scoped FastInstances

variable [Device] [Drum] [Built] [Badges] [Ribbons]

/-! ## Shadow of a pin -/

section

variable {P : Hy Fld} {f g : Hy CFld}

/-- A field taking its packets from P, allowing a small fee. -/
def Shadow (P : Hy Fld) (f : Hy CFld) : Prop :=
  ∀ [Scale] {j : Hy Beam} {d : Hy ℝ},
    Ping bent f j d → Ping bent (toCFld P) j (d + cushion)

omit [Built] [Badges] [Ribbons]

namespace Shadow

lemma self : Shadow P (toCFld P) :=
  fun z => z.mono (by show_std [z.std]) (by upar)

lemma congr (h : Shadow P f) (e : Ev (f = g)) : Shadow P g :=
  fun z => h (z.congr (e.mono Eq.symm))

lemma add (h : Shadow P f) (k : Shadow P g) : Shadow P (f + g) :=
  fun z => z.of_add.elim h k

lemma sub (h : Shadow P f) (k : Shadow P g) : Shadow P (f - g) :=
  fun z => z.of_sub.elim h k

lemma sum {I : Type} {s : Finset I} {f : Hy (I → CFld)}
    (h : ∀ i ∈ s, Shadow P (f i)) :
    Shadow P (∑ i ∈ s, f i) := by
  intro _ _ _ z
  obtain ⟨i, hi, z⟩ := z.of_sum
  exact h i hi z

lemma side (h : Shadow P f) (u : Bool) : Shadow P (side u f) :=
  fun z => (h z.of_side).unturn

end Shadow
end

section
variable {P : Hy Fld} {f : Hy CFld}
  {j : Hy Beam} {d r : Hy ℝ}

lemma Shadow.pin [Scale] (h : Shadow P f) (bp : pBall 0 P)
    (z : Ping bent f j d) :
    ∃ e : Hy ℝ, Eligible j e ∧ Ev (e - 3 * cushion ≤ d) := by
  obtain ⟨e, ok, le⟩ := bp.2.pin (.const _) (h z)
  exact ⟨e, ok, by upar [le]⟩

lemma Shadow.high [Scale] (h : Shadow P f) (bp : pBall 0 P)
    (z : Ping bent f j d) (fr : Freq j.k r) :
    Ev (1 - Param.eta ≤ r) := by
  obtain ⟨_, ⟨_, _, ⟨_, fr', lt⟩, _⟩, _⟩ := h.pin bp z
  upar [fr.unique z.ok fr', lt]

variable [ClockOK] [BoxChartAPI] [FocusTheory] [NarrowAPI]

lemma Shadow.plane [Scale] (h : Shadow P f) (bp : pBall 0 P) (leg : Legal f)
    (z : Ping plane f j d) (fr : Freq j.k r) :
    Ev (1 - Param.eta ≤ r ∧ a - 4 * cushion ≤ d) := by
  obtain ⟨_, fr', z'⟩ := z.bend_of leg fr
    (fun _ _ z f => .inr (by upar [h.high bp z f]))
  obtain ⟨_, ⟨_, _, _, _, lo⟩, pay⟩ := h.pin bp z'
  upar [lo, pay, h.high bp z' fr']

lemma Shadow.merit [EventKit] [EventKitOK] {bank : Bank} {s : ℝ} {c : Color}
    (h : Shadow P f) (bp : pBall 0 P) (solid : Solid f)
    (test : ∀ [Scale] {j : Hy Beam} {d : Hy ℝ} {u : Bool},
      Ping bent f j d → Note j 1000 → (scene j.x).marked bank u (tone j.k) →
        {(scene j.x).arm bank (tone j.k)} = c u) :
    Merit bank False s c f := by
  refine ⟨solid, ?_⟩
  intro _ l j d v z price _
  cases l with
  | plane =>
    intro _ sp _
    obtain ⟨_, fr, cap, freq⟩ := sp
    have facts := h.plane bp solid.legal z fr
    exact .pin (by carith [freq, cap, facts]) (by carith [price, facts])
  | bent =>
    intro hi
    obtain ⟨e, ⟨fire, cone, ⟨_, fr, low⟩, _, range⟩, pay⟩ := h.pin bp z
    obtain ⟨_, pe⟩ := price0_a.exists_between price0_aG range
    have cap := z.cap solid.legal fr
    have note : Note j 1000 := ⟨z.hx, ⟨_, fr, by carith [cap, low]⟩, le_rfl⟩
    exact .pin note.rules hi (tone_freq note hi)
      (note.char (by norm_num) cone) (note.fast cone fire pe)
      (by carith [pe, range]) (by carith [pe, price, pay])
      (fun _ => test z note)

end

end

section
open Ultra Param Test Event Cal Code Touch
open scoped FastInstances

/-! ## Sampling and recalling -/

variable {s : Shelf}

lemma shelf_bound : Ev (a ≤ Shelf.price s ∧ Shelf.price s ≤ aW) := by
  cases s
  · change Ev (a ≤ a ∧ a ≤ aW); upar
  · change Ev (a ≤ aW ∧ aW ≤ aW); upar

lemma shelf_std : Std YY (Shelf.price s) := by
  cases s
  · change Std YY a; upar
  · change Std YY aW; upar

variable [Device] [Built]

lemma stamp_price [Scale] {g : Hy Gate} {i : Hy ℤ} (st : StampOn s g i)
    (j : Fin 4) :
    Ev (volts.target ⟨g, j⟩ = Shelf.price s) :=
  st.shelf.mono fun e => by
    rw [← e]
    simp [Levels.target, Gate.shelf, Shelf.price, Gate.Emits, volts]

variable [Drum] [Badges] [Ribbons] [Touch] [Quartic] [Signals] [GreenOps] [TouchAPI]
  {P : Hy Fld} {d e : Hy ℝ}

lemma sample_ping [Scale] (se : Std YY e) (h : pBall e P)
    (j : Fin 4) {w : Hy Beam} (z : Ping bent (sample s P j) w d) :
    Ping bent (toCFld P) w (d + touchFee + Shelf.price s) ∧
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn s g i ∧ Matches (inFace g i j) w := by
  obtain ⟨p, st⟩ := TouchAPI.sample_wf s j z.hx (by show_std [se]) h.1 z.std z.box
  exact ⟨⟨z.hx, by show_std [z.std, shelf_std (s := s)], p⟩, st⟩

variable [EventKit] [EventKitOK] [ClockOK] [BoxChartAPI] [FocusTheory]

lemma sampled (s : Shelf) (se : Std YY e) (h : pBall e P) :
    SignalBall (e - 2 * cushion) (sample s P) := by
  intro j
  have hf := TouchAPI.sample_cost s (by show_std [se]) h.1 j
  refine (hf.legal (by show_std [se, shelf_std (s := s)])).test bent (by show_std [se]) ?_
  intro _ w d z
  obtain ⟨p, g, i, st, m⟩ := sample_ping se h j z
  obtain ⟨_, el, pay⟩ := h.2.pin se p
  have low := matched_price (u := true) st.toStamp m el.1
  upar [pay, low, stamp_price st j]

lemma sampled_zero (s : Shelf) (h : pBall 0 P) :
    SignalBall (-2 * cushion) (sample s P) :=
  fun j => (sampled s (.const _) h j).mono_cost (by upar)

/-- Signed recall of a pin. -/
def twig : Hy (Shelf → Fld → Bool → Terms) :=
  fun s P u j => side u (orient (pullBackSignal s P) j)

lemma twig_cost (s : Shelf) (h : pBall 0 P) (u : Bool) :
    SignalBall (0.24 * S) (twig s P u) :=
  fun j => (ch_side (orient_ch
    (TouchAPI.widen_cost s (by upar) (sampled_zero s h)) j) u).mono_cost
      (by upar [shelf_bound (s := s)])

lemma twig_ping [Scale] (h : pBall 0 P) {u : Bool} {j : Fin 4}
    {w : Hy Beam} (z : Ping bent (twig s P u j) w d) :
    Ping bent (toCFld P) w (d + cushion) ∧
      ∃ (g : Hy Gate) (i : Hy ℤ),
        StampOn s g i ∧ Matches (inFace g i j) (w.polar (armPol u j)) := by
  have y := (z.congr (.of_forall (side_orient _ _ _))).of_side
  obtain ⟨m, st⟩ := TouchAPI.widen_wf s j y.hx (by upar) (sampled_zero s h) y.std y.box
  obtain ⟨p, _⟩ := sample_ping (.const _) h j
    ⟨y.hx, by show_std [z.std, shelf_std (s := s)], m⟩
  exact ⟨p.unturn.mono (by show_std [z.std]) (by upar), st⟩

omit [Device] [Built] [Drum] [Badges] [Ribbons] [Quartic] [Signals] [GreenOps] [TouchAPI]
  [EventKit] [EventKitOK] [ClockOK] [BoxChartAPI] [FocusTheory] in
lemma rubble (s : Shelf) (P : Hy Fld) :
    Ev (toCFld (debris s P) =
      toCFld P - ∑ j, (twig s P true j + twig s P false j)) :=
  .of_forall (by
    intro
    have slot (j : Fin 4) : toCFld (twiceReal (pullBackSignal s P j)) =
        twig s P true j + twig s P false j := by
      rw [double]
      simp only [twig, side, orient, id_eq]
      split
      · rfl
      · rw [star_star, add_comm]
    simp only [← slot]
    funext x
    simp only [debris, toCFld, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum])

lemma twig_solid (s : Shelf) (h : pBall 0 P) (u : Bool) (j : Fin 4) :
    Solid (twig s P u j) :=
  (twig_cost s h u j).solid (by upar)

lemma twig_shadow (s : Shelf) (h : pBall 0 P) (u : Bool) (j : Fin 4) :
    Shadow P (twig s P u j) := fun z => (twig_ping h z).1

variable [NarrowAPI]

lemma merit_debris (bank : Bank) (h : pBall 0 P) :
    Merit bank False 1200 (dye none) (toCFld (debris bank.shelf P)) := by
  refine Shadow.merit ?_ h ?_ ?_
  · refine Shadow.congr ?_ ((rubble _ P).mono Eq.symm)
    refine Shadow.sub Shadow.self (Shadow.sum ?_)
    exact fun _ _ => Shadow.add (twig_shadow _ h _ _) (twig_shadow _ h _ _)
  · exact Solid.congr (h.solid.sub (.sum fun _ _ =>
      (twig_solid _ h _ _).add (twig_solid _ h _ _))) ((rubble _ P).mono Eq.symm)
  · intro _ w d u z note mark
    obtain ⟨_, _, st, hot⟩ := note.marked mark
    have y := z.turn (armPol u ((scene w.x).arm bank (tone w.k)))
    exact (TouchAPI.debris_hot _ _ y.hx (by upar) h.1 st hot y.std y.box).elim

lemma merit_twig [StampOK] (bank : Bank) (h : pBall 0 P) (v : Bool) (j : Fin 4) :
    Merit bank False 1200 (dye (some (v, {j}))) (twig bank.shelf P v j) := by
  refine Shadow.merit (twig_shadow _ h _ _) h (twig_solid _ h _ _) ?_
  intro _ w d u z note mark
  have := z.ok.fact
  obtain ⟨_, _, st, hot⟩ := note.marked mark
  obtain ⟨_, _, st', m⟩ := (twig_ping h z).2
  obtain ⟨_, rfl, eq⟩ := st.toStamp.match_unique st'.toStamp hot.as_matches m
  have e : u = v := by
    unfold armPol at eq
    split at eq
    · exact eq
    · simpa using eq
  rw [e, dye_good _ (Finset.singleton_nonempty _)]
  rfl

open EAlg

def setup : Hy (Recipe SymIx → Shelf → Fld → CFld → CFld → Palette SymIx) :=
  fun r s P y z => ⟨r, twig s P true, toCFld P, y, z⟩

lemma pins [StampOK] (r : Hy (Recipe SymIx)) (bank : Bank) (h : pBall 0 P)
    (y z : Hy CFld) :
    Choir bank False 1200 (setup r bank.shelf P y z).pins := by
  rintro (_|⟨u, T⟩)
  · simp only [Palette.pins_none]
    exact (merit_debris bank h).congr (rubble _ P)
  · simp only [Palette.pins, parcel]
    by_cases ht : T.card = 1
    · obtain ⟨_, rfl⟩ := Finset.card_eq_one.mp ht
      simp only [sprout_one]
      cases u <;> exact merit_twig bank h _ _
    · simp only [sprout_other _ ht]
      exact .zero

end

section
open Ultra Param Touch Finset
open scoped FastInstances

/-! ## Sending a pin quartet: hail or writing -/

lemma orient_sub (y z : Terms) : orient y - orient z = orient (y - z) :=
  funext fun j => by simp only [Pi.sub_apply, orient]; split <;> simp

lemma twice_sub (f g : CFld) : twiceReal f - twiceReal g = twiceReal (f - g) :=
  funext fun _ => funext fun _ => (mul_sub ..).symm

variable {n : Hy Fld} {y z : Hy Terms} {d e c : Hy ℝ}

section
variable [Clock] [Drum] [Quartic] [RootOK]

lemma root_ch (hn : ValidN n) (sd : Std YY d) (hy : SignalBall d y) :
    Ch 1 (4 * d - rootFee) (qRoot n y) := by
  simpa using! RootOK.cost (d := fun _ => d) hn (fun _ => sd) hy

lemma root_diff (hn : ValidN n) (sd : Std YY d) (se : Std YY e)
    (hy : SignalBall d y) (hz : SignalBall d z) (hd : SignalBall e (y - z)) :
    Ch 1 (3 * d + e - rootFee) (qRoot n y - qRoot n z) := by
  let edge : Hy (Fin 4 → Terms) :=
    fun i j => if j < i then y j else if i = j then y j - z j else z j
  have eq : Ev (∑ i, qRoot n (edge i) = qRoot n y - qRoot n z) :=
    RootOK.multilinear.mono fun h => by
      obtain ⟨m, hm⟩ := h n
      rw [hm]
      simpa [edge] using (m.map_sub_map_piecewise y z univ).symm
  refine (Ch.short_sum ?_).congr eq
  intro i _
  let rate : Hy (Fin 4 → ℝ) := fun j => if i = j then e else d
  have sr (j : Fin 4) : Std YY (rate j) := by
    by_cases g : i = j
    · simpa only [rate, ite_eq_left g] using! se
    · simpa only [rate, ite_eq_right g] using! sd
  have ch (j : Fin 4) : Ch 1 (rate j) (edge i j) := by
    by_cases g : i = j
    · simp only [rate, edge, ite_eq_left g, ite_eq_right (not_lt.mpr g.le)]
      exact hd j
    simp only [rate, edge, ite_eq_right g]
    by_cases lt : j < i
    · simp only [ite_eq_left lt]
      exact hy j
    · simp only [ite_eq_right lt]
      exact hz j
  refine (RootOK.cost hn sr ch).mono_cost (.of_forall ?_)
  intro
  apply le_of_eq
  have rewrite (j : Fin 4) : rate j = d + if i = j then e - d else 0 := by
    unfold rate; split <;> simp
  simp [rewrite, sum_add_distrib]
  ring
end

variable [Cal.Device] [Drum] [Built] [Ribbons] [Quartic] [RootOK] [Touch]
  [Signals] [GreenOps] [TouchAPI]

def packet : Hy (Shelf → Fld → Terms → CFld) :=
  fun s n y => qRoot n (orient (widen s y))

lemma packet_cost (s : Shelf) (hn : ValidN n) (sd : Std YY d) (hy : SignalBall d y) :
    Ch 1 (4 * Shelf.price s + 4 * d - 0.01 * cushion) (packet s n y) :=
  (root_ch hn (by show_std [sd, shelf_std (s := s)])
    (orient_ch (TouchAPI.widen_cost s sd hy))).mono_cost (by upar)

lemma packet_diff (s : Shelf) (hn : ValidN n) (sd : Std YY d) (se : Std YY e)
    (hy : SignalBall d y) (hz : SignalBall d z) (hd : SignalBall e (y - z)) :
    Ch 1 (4 * Shelf.price s + 3 * d + e - 0.01 * cushion)
      (packet s n y - packet s n z) := by
  have eq : Ev (orient (widen s (y - z)) = orient (widen s y) - orient (widen s z)) :=
    TouchAPI.widen_linear.mono fun m => by rw [(m s).map_sub, orient_sub]
  have cost := orient_ch (TouchAPI.widen_cost s se hd)
  exact (root_diff hn (by show_std [sd, shelf_std (s := s)])
    (by show_std [se, shelf_std (s := s)])
    (orient_ch (TouchAPI.widen_cost s sd hy)) (orient_ch (TouchAPI.widen_cost s sd hz))
    (fun j => (cost j).congr (eq.mono fun h => congrFun h j))).mono_cost (by upar)

lemma write_cost (hn : ValidN n) (sd : Std YY d) (hy : SignalBall d y) :
    Ch 1 (4 * aW + 4 * d - 0.01 * cushion) (writing n y) :=
  (ch_twice (packet_cost .write hn sd hy)).congr
    (TouchAPI.write.mono fun e => (e _ _).symm)

lemma write_diff (hn : ValidN n) (sd : Std YY d) (se : Std YY e)
    (hy : SignalBall d y) (hz : SignalBall d z) (hd : SignalBall e (y - z)) :
    Ch 1 (4 * aW + 3 * d + e - 0.01 * cushion) (writing n y - writing n z) :=
  (ch_twice (packet_diff .write hn sd se hy hz hd)).congr
    (TouchAPI.write.mono fun e => by rw [e, e, twice_sub]; rfl)

lemma logic_cost (hn : ValidN n) (sd : Std YY d) (hy : SignalBall d y) :
    Ch 1 (4 * a + 4 * d - 0.01 * cushion) (packet .logic n y) :=
  packet_cost .logic hn sd hy

lemma hail_cost (hn : ValidN n) (sd : Std YY d) (hy : SignalBall d y) :
    Ch 1 (4 * a + 4 * d - 0.02 * cushion) (hail n y) :=
  (ch_twice (TouchAPI.flare_cost (by show_std [sd]) (logic_cost hn sd hy))).mono_cost
    (by upar)

lemma hail_diff (hn : ValidN n) (sd : Std YY d) (se : Std YY e)
    (hy : SignalBall d y) (hz : SignalBall d z) (hd : SignalBall e (y - z)) :
    Ch 1 (4 * a + 3 * d + e - 0.02 * cushion) (hail n y - hail n z) := by
  have cost : Ch 1 (4 * a + 3 * d + e - 0.01 * cushion)
      (packet .logic n y - packet .logic n z) :=
    packet_diff .logic hn sd se hy hz hd
  refine ((ch_twice (TouchAPI.flare_cost (by show_std [sd, se]) cost)).mono_cost ?_).congr ?_
  · upar
  · exact TouchAPI.flare_linear.mono fun m => by rw [m.map_sub, ← twice_sub]; rfl

lemma hail_path [Scale] {n : Hy (ℝ → Fld)} {v : Hy (ℝ → Terms)}
    (ac : Alive c) (sd : Std YY d) (hn : ChPath c n) (hv : SignalPath c v)
    (ok : ∀ t : Hy ℝ, Lim t → ValidN (n t))
    (b : ∀ t : Hy ℝ, Lim t → SignalBall d (v t)) :
    ChPath c (fun t => hail (n t) (v t)) :=
  path_twice (TouchAPI.flare_path ac (by show_std [sd])
    (fun t ht => logic_cost (ok t ht) sd (b t ht))
    (RootOK.path ac (by show_std [sd, shelf_std (s := .logic)])
      (fun t ht => ⟨ok t ht, orient_ch (TouchAPI.widen_cost .logic sd (b t ht))⟩) hn
      (orient_path (TouchAPI.widen_path .logic ac sd b hv))))

open Test
variable [Badges] [EventKit] [EventKitOK] [Scale] {j : Hy Beam} {r : Hy ℝ}

lemma hail_bent (hn : ValidN n) (sd : Std YY d) (hy : SignalBall d y)
    (z : Ping bent (toCFld (hail n y)) j e) (fr : Freq j.k r) :
    Ev (0.994 ≤ r) ∧ ¬ Horizon j := by
  obtain ⟨u, p⟩ : ∃ u : Bool, Ping bent (flare (packet .logic n y)) (j.polar u) e := by
    rcases (z.congr (.of_forall (double _))).of_add with p | p
    · exact ⟨true, p⟩
    · exact ⟨false, p.of_star⟩
  obtain ⟨_, _, _, st, m⟩ := TouchAPI.flare_wf p.hx (by show_std [sd]) (logic_cost hn sd hy)
    p.std p.box
  refine ⟨?_, matched_not_red st m⟩
  have e : hh ^ (-(0.994 : ℝ)) ≲[sub] ‖j.k‖ := by
    have h := m.1
    cases u
    · simpa [Beam.polar, Beam.neg] using h
    · exact h
  have := z.ok.fact
  have := (z.ok.rpow_le_rpow (.const _) (by show_std [fr.1])).mp (e.trans fr.bound)
  upar [this]

lemma hail_plane [ClockOK] [BoxChartAPI] [FocusTheory] [NarrowAPI]
    (hn : ValidN n) (sd : Std YY d) (hy : SignalBall d y)
    (z : Ping plane (toCFld (hail n y)) j e) (fr : Freq j.k r) :
    Ev (0.994 ≤ r) := by
  obtain ⟨_, fr', z'⟩ := z.bend_of ((hail_cost hn sd hy).cfld.legal (by show_std [sd])) fr
    (fun _ _ p f => .inr (by upar [(hail_bent hn sd hy p f).1]))
  exact (hail_bent hn sd hy z' fr').1

end

open Ultra Param Test Event EAlg Finset Cal Touch
open scoped FastInstances

/-! ## The prices predicted after shedding full colors -/

variable [Device] [Drum] [EventKit] [Quartic] [Touch]

/-- The certificate, packaged to predict the prices needed by the solver,
with the incidental Taylor table and inverse hidden. Here n is the
displacement, P the pin field, V the field increment and D the dangerous
source, all real. -/
def Forecast (bank : Bank) (n P V D : Hy Fld) : Prop :=
  ∃ r : Hy (Recipe SymIx), Ev (r.Real) ∧ Ev (r.root = qRoot n) ∧
    Concert bank (setup r bank.shelf P (toCFld V) (toCFld D))

namespace Forecast
variable {bank : Bank} {n P V D : Hy Fld}

lemma field_high [Scale] {j : Hy Beam} {d : Hy ℝ} {u : ℝ}
    (h : Forecast bank n P V D)
    (z : Ping plane (toCFld V) j d)
    (sp : Span j.k u) (hi : 1100 * b ≤ u) :
    Ev (1.05 * b * S ≤ d) := by
  obtain ⟨r, _, _, cert, _⟩ := h
  let p : Hy (Palette SymIx) := setup r bank.shelf P (toCFld V) (toCFld D)
  obtain ⟨t, _, z'⟩ := (z.congr (.of_forall (p.sum_fields).symm)).of_sum
  refine z'.lower (by upar) fun a => ?_
  have price : Price0 (1.05 * b * S) (1050 * b) := by carith
  have cap : 1050 * b < 244 := by unfold b; norm_num
  have B := (cert t).score a price (cap.le.trans (by norm_num))
    sp (le_trans (by unfold cutoff b; norm_num) hi)
  have lt : 1050 * b < u := lt_of_lt_of_le (by unfold b; norm_num) hi
  exact cap.not_ge (B (cap.trans (by norm_num)) lt.le (.inr lt)).1

def head : Hy (Bank → Fld → Fld → CFld) :=
  fun b n P => packet b.shelf n (sample b.shelf P)

lemma shed (h : Forecast bank n P V D) :
    ∃ f : Hy (Bucket → CFld), Choir bank True 1200 f ∧
      Ev (toCFld D - (head bank n P + star (head bank n P)) =
        ∑ t ∈ Palette.omitted, f t) ∧
      Ev (∀ u, side u (head bank n P) = f (some (u, univ))) := by
  obtain ⟨r, real, eq, _, cert⟩ := h
  let p : Hy (Palette SymIx) := setup r bank.shelf P (toCFld V) (toCFld D)
  have root : Ev (head bank n P = r.root p.leaf) :=
    eq.mono fun e => by rw [e]; rfl
  refine ⟨p.sources, cert, ?_, ?_⟩
  · exact (root.and real).mono fun h => by rw [h.1]; exact p.sources_omit h.2
  · exact (root.and real).mono fun h => by
      rw [h.1]
      intro u
      cases u
      · exact (r.root_star p.leaf h.2).symm
      · rfl

variable [Built] [Ribbons] [Signals] [GreenOps] [TouchAPI] [Scale]
  {j : Hy Beam} {d r : Hy ℝ} {u : ℝ}

lemma write_score {l : Test} (h : Forecast .write n P V D)
    (z : Ping l (toCFld (D - writing n (sample .write P))) j d)
    (price : Price0 d u) (cap : u ≤ 1000) :
    ∃ c, (∀ v, c v ≠ Event.full) ∧ Score .write True c l j u := by
  obtain ⟨f, cert, shed, _⟩ := h.shed
  have eq : Ev (toCFld (D - writing n (sample .write P)) = ∑ t ∈ Palette.omitted, f t) :=
    (TouchAPI.write.and shed).mono fun h => by
      rw [h.1, ← h.2, ← double]
      exact funext fun _ => map_sub includeTen _ _
  obtain ⟨t, ht, z'⟩ := (z.congr eq).of_sum
  exact ⟨_, fun v h => (mem_filter.mp ht).2 v (dye_full h),
    (cert t).score z' price (cap.trans (by norm_num))⟩

lemma red_plane (h : Forecast .write n P V D)
    (z : Ping plane (toCFld (D - writing n (sample .write P))) j d)
    (fr : Freq j.k r) (freq : Freq0 r u)
    (lo : cutoff ≤ u) (hi : u < 488) :
    Ev (r * S + 100 * gap ≤ d) := by
  refine z.lower (by show_std [fr.1]) fun a => ?_
  have lt : u < 1000 := hi.trans (by norm_num)
  obtain ⟨_, _, sc⟩ := h.write_score a (by carith [freq]) lt.le
  have sp : Span j.k u := ⟨_, fr, by carith [freq, lt], freq⟩
  exact lt.ne (sc sp lo hi le_rfl (.inl trivial)).2

variable [Badges] [EventKitOK]

lemma red_bent (h : Forecast .write n P V D)
    (z : Ping bent (toCFld (D - writing n (sample .write P))) j d)
    (fr : Freq j.k r) (freq : Freq0 r u) (cap : u ≤ 1000)
    (hi : 488 ≤ u) (cone : NearCone j) (hor : Horizon j) :
    Ev (r * S + 100 * gap ≤ d) := by
  refine z.lower (by show_std [fr.1]) fun a => ?_
  obtain ⟨_, miss, sc⟩ := h.write_score a (by carith [freq]) cap
  have note : Note j u := ⟨z.hx, ⟨_, fr, freq⟩, cap⟩
  have nz := (tone_iff note).mpr (lt_of_lt_of_le (by norm_num) hi)
  have tgt := note.horizon hi cone hor
  exact (Tracks.red note.rules (sc nz) tgt miss).ne (tone_freq note nz)

omit [Badges] [EventKit] [EventKitOK] [Built] [Ribbons] [Quartic] [Touch]
  [Signals] [GreenOps] [TouchAPI] in
lemma ping_side {v : Bool} {f : Hy CFld} (p : Ping bent f (j.polar v) d) :
    Ping bent (side v f) j d := by
  cases v
  · have e (j : Beam) : (j.polar false).neg = j := by simp [Beam.polar, Beam.neg]
    have h := (p.congr (.of_forall (star_star _).symm)).of_star
    simpa only [e] using! h
  · exact p

lemma relay {v : Bool} {f : Hy CFld} (note : Note j 1000) (leg : Legal f)
    (z : Ping bent (side v (f - flare f)) j d) :
    Ping bent (side v f) j (d + touchFee) ∧ ¬ (scene j.x).output v (tone j.k) := by
  obtain ⟨_, sd, ch⟩ := leg
  have p := z.of_side
  refine ⟨ping_side ?_, fun out => ?_⟩
  · rcases p.of_sub with t | t
    · exact t.mono (by show_std [p.std]) (by upar)
    · exact ⟨p.hx, by show_std [p.std], (TouchAPI.flare_wf p.hx sd ch p.std t.box).1⟩
  · obtain ⟨_, _, st, hot⟩ := note.output out
    exact TouchAPI.flare_hot p.hx sd ch st hot p.std p.box

lemma logic_block (h : Forecast .logic n P V D)
    (z : Ping bent (toCFld (D - hail n (sample .logic P))) j d)
    (price : Price0 d u) (cap : u ≤ 976) (note : Note j 1000)
    (tgt : (scene j.x).target (tone j.k) u) :
    False := by
  let x : Hy CFld := head .logic n P
  obtain ⟨f, cert, shed, full⟩ := h.shed
  have eqside (v : Bool) : Ev (side v x = f (some (v, univ))) :=
    full.mono fun h => h v
  have leg : Legal x :=
    ((cert _).congr ((eqside true).mono Eq.symm)).solid.legal
  have eq : Ev (toCFld (D - hail n (sample .logic P)) =
      (∑ t ∈ Palette.omitted, f t) + ((x - flare x) + star (x - flare x))) :=
    shed.mono fun e => by
      rw [← e, star_sub]
      have add : toCFld (D - hail n (sample .logic P)) =
          toCFld D - (flare x + star (flare x)) := by
        rw [← double]; exact funext fun _ => map_sub includeTen _ _
      rw [add]
      change _ = toCFld D - (x + star x) + _
      abel
  have hi := (tone_iff note).mpr (by norm_num)
  have block (c : Color) (sc : Score .logic True c bent j u)
      (miss : ∀ v, (scene j.x).output v (tone j.k) → c v ≠ Event.full) : False :=
    (lt_irrefl u) (Tracks.amplified note.rules (sc hi) tgt cap (tone_freq note hi) miss)
  have cap' : u ≤ 1200 := cap.trans (by norm_num)
  rcases (z.congr eq).of_add with p | p
  · obtain ⟨t, ht, p⟩ := p.of_sum
    exact block _ ((cert t).score p price cap')
      fun v _ h => (mem_filter.mp ht).2 v (dye_full h)
  · obtain ⟨v, p⟩ : ∃ v, Ping bent (side v (x - flare x)) j d :=
      p.of_add.elim (fun p => ⟨true, p⟩) (fun p => ⟨false, p⟩)
    obtain ⟨q, no⟩ := relay note leg p
    refine block _ ((cert _).score (q.congr (eqside v)) (by carith [price]) cap')
      (fun w out h => ?_)
    have : v = w := congrArg Prod.fst (Option.some.inj (dye_full h))
    subst w
    exact no out

lemma amplified (h : Forecast .logic n P V D)
    (z : Ping bent (toCFld (D - hail n (sample .logic P))) j d)
    (note : Note j 1000) (cone : NearCone j)
    {v : Hy ℝ} (sv : Std YY v) (range : Ev (a ≤ v ∧ v ≤ aG))
    (catcher : Catch 0.001 v j) :
    Ev (v + 100 * gap ≤ d) := by
  obtain ⟨_, price⟩ := price0_a.exists_between price0_aG range
  have tgt := note.caught (by norm_num) cone catcher price
  exact z.lower (by show_std [sv]) fun z =>
    h.logic_block z (by carith [price]) (by carith [price, range]) note tgt

end Forecast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard
