module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Intervals

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open H Filter NumberField
open Real (exp log)

def amplitude (t : ℝ) (n : ℕ) : ℝ := n * exp (-t/2)

def Eligible (t : ℝ) (n : ℕ) : Prop :=
  (∃ k : ℕ, n = 2^k) ∧ t^3 ≤ n ∧ amplitude t n ≤ 2

def Allowed (T t : ℝ) (n : ℕ) : Prop := T ≤ t ∧ Eligible t n

private lemma exp_lim : Tendsto (fun t => exp (-5*t)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))

/-- Choice of well-prepared windows for large times and all eligible multiplicities,
independent of color. In particular fixes the perturbation as a function of t, n. -/
structure Calendar (K : Type) [Field K] [NumberField K] [Places K] where
  e : Axis
  basis : Packet.Basis K
  C : ℝ
  pos : 0 < C
  T : ℝ
  large : 1536 * dg K ≤ T
  w : ℝ → ℕ → Window
  anchor : ∀ n, w 0 n = .anchor
  valid : ∀ {t n}, Allowed T t n →
    (w t n).t = t ∧ (w t n).m = n ∧ 0 < (w t n).θ
  ready : ∀ t n g, ((w t n).slot g).Ready e basis (w t n).loss (C * (w t n).cost)

namespace Calendar

theorem exists_calendar (K : Type) [Field K] [NumberField K] [Places K] [IsGalois ℚ K] :
    Nonempty (Calendar K) := by
  let e : Axis := ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0, by simp⟩
  let b := RingOfIntegers.basis K
  obtain ⟨C₀, h₀, start⟩ := Packet.anchor e b Window.anchor.band Window.anchor_a Window.anchor_b
  obtain ⟨C, hC, move⟩ := Packet.moving e b
  let D := max C₀ C
  have hD : 0 < D := h₀.trans_le (le_max_left ..)
  obtain ⟨T, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1536 * dg K)).and
      ((exp_lim.eventually (ge_mem_nhds (show (0:ℝ)<1/100 by norm_num))).and move))
  have T3 : 3 ≤ T := by linarith only [one_le_dg (K := K), (h T le_rfl).1]
  have get (t m) : ∃ w : Window, (t = 0 → w = .anchor) ∧
      (Allowed T t m → w.t = t ∧ w.m = m ∧ 0 < w.θ) ∧
      ∀ g, (w.slot g).Ready e b w.loss (D * w.cost) := by
    by_cases a : Allowed T t m
    · obtain ⟨ht, dy, lo, hi⟩ := a
      obtain ⟨θ, I, θp, tiny, ae, be, packets⟩ := (h t ht).2.2 m dy lo hi
      have tp : 0 < t := by linarith only [T3, ht]
      have mp : 0 < m := Nat.cast_pos.mp ((pow_pos tp _).trans_le lo)
      let w : Window :=
        ⟨t, m, θ, ⟨θp.le, tiny.le.trans (h t ht).2.1⟩, tiny, mp, hi, .inr (T3.trans ht)⟩
      rw [show I = w.band from Band.ext ae be] at packets
      refine ⟨w, fun hz => (tp.ne' hz).elim, fun _ => ⟨rfl, rfl, θp⟩, fun g n hn => ?_⟩
      obtain ⟨q, p, elev, ex⟩ := packets g.toAlgHom n hn
      rw [Window.loss, _root_.ite_eq_right (show 0 < w.t from tp).ne']
      refine ⟨q, p, elev, ex.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_max_right ..) w.cost_nn))⟩
      rw [mul_assoc, w.later_cost tp]; exact le_rfl
    refine ⟨.anchor, fun _ => rfl, fun ha => (a ha).elim, fun g n hn => ?_⟩
    obtain ⟨q, p, elev, ex⟩ := start g.toAlgHom n hn
    rw [Window.loss, _root_.ite_eq_left (show Window.anchor.t = 0 from rfl), Window.anchor_cost, mul_one,
      Slot.ell, Slot.μ, show (Window.anchor.slot g).m = 1 from rfl,
      Nat.cast_one, one_mul, one_mul, sub_zero]
    exact ⟨q, p, elev, ex.trans (le_max_left ..)⟩
  choose w anchor valid ready using get
  exact ⟨⟨e, b, D, hD, T, (h T le_rfl).1, w, fun n => anchor 0 n rfl, @valid, ready⟩⟩

def Separate (S : Finset ℝ) :=
  (S : Set ℝ).Pairwise (fun x y => 3 ≤ |x-y|)

lemma Separate.gap {S} (h : Separate S) {x y} (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) :
    x + 3 ≤ y := by
  have k : 3 ≤ |x-y| := h hx hy lt.ne
  rw [abs_of_neg (by linarith)] at k; linarith

private lemma Separate.decay {S} (h : Separate S) {a} (lo : ∀ t ∈ S, a ≤ t) :
    ∑ t ∈ S, exp (-t/3) ≤ 2 * exp (-a/3) := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => rw [Finset.sum_empty]; positivity
  | insert t S lt ih =>
    have mt := Finset.mem_insert_self t S
    have sub := Finset.subset_insert t S
    rw [Finset.sum_insert (fun m => (lt t m).false)]
    apply le_trans (add_le_add le_rfl (ih (h.mono sub)
      (fun x m => h.gap mt (sub m) (lt x m))))
    have d : 2 * exp (-(t+3)/3) ≤ exp (-t/3) := by
      rw [show -t/3 = 3/3 + -(t+3)/3 by ring, Real.exp_add]
      gcongr
      linarith only [Real.add_one_le_exp (3/3)]
    have d' : exp (-t/3) ≤ exp (-a/3) := Real.exp_le_exp.mpr (by linarith only [lo t mt])
    linarith only [d, d']

variable {K : Type} [Field K] [NumberField K] [Places K]
  (c : Calendar K) {s : Finset ℝ}

lemma T3 : 3 ≤ c.T := by linarith only [one_le_dg (K := K), c.large]
lemma Tpos : 0 < c.T := by linarith only [c.T3]

def θ (t n) := (c.w t n).θ

variable {t : ℝ} {n : ℕ}

lemma theta (a : Allowed c.T t n) : 0 < c.θ t n ∧ c.θ t n < exp (-5*t) :=
  ⟨(c.valid a).2.2, (c.w t n).tiny.trans_le (by rw [(c.valid a).1])⟩

lemma amp (a : Allowed c.T t n) : (c.w t n).amp = amplitude t n := by
  rw [Window.amp, amplitude, (c.valid a).1, (c.valid a).2.1]

lemma cost (a : Allowed c.T t n) : (c.w t n).cost = t * amplitude t n ^ 2 := by
  have tp : 0 < (c.w t n).t := by rw [(c.valid a).1]; exact c.Tpos.trans_le a.1
  rw [Window.later_cost _ tp, (c.valid a).1, c.amp a]

def plan (m : ℝ → ℕ) (g : ℝ → Gal(K/ℚ)) : Plan K :=
  fun t => (c.w t (m t)).slot (if t = 0 then 1 else g t)

lemma plan_zero (m g) : c.plan m g 0 = Window.anchor.slot 1 := by
  rw [plan, _root_.ite_eq_left rfl, c.anchor]

variable {m : ℝ → ℕ}

lemma narrow (h : ∀ᶠ t in atTop, Allowed c.T t (m t)) :
    Tendsto (fun t => c.θ t (m t)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds exp_lim
    (h.mono fun _ a => (c.theta a).1.le) (h.mono fun _ a => (c.theta a).2.le)

lemma plan_later (g) (a : Allowed c.T t (m t)) :
    c.plan m g t = (c.w t (m t)).slot (g t) := by
  rw [plan, _root_.ite_eq_right (c.Tpos.trans_le a.1).ne']

variable (later : ∀ t ∈ s, Allowed c.T t (m t))
include later

lemma notin : 0 ∉ s := fun i => c.Tpos.not_ge (later 0 i).1

lemma test (g) : (c.plan m g).test (insert 0 s) = unitBand 0 0 1 +
    ∑ t ∈ s, amplitude t (m t) • unitBand (c.θ t (m t)) t (g t) := by
  rw [Plan.test_insert _ (c.notin later), c.plan_zero, Window.test, Window.anchor_amp, one_smul]
  congr 1
  exact Finset.sum_congr rfl (fun t i => by
    rw [c.plan_later g (later t i), Window.test, c.amp (later t i), (c.valid (later t i)).1]
    rfl)

lemma total :
    (∑ t ∈ insert 0 s, (c.w t (m t)).cost) = 1 + ∑ t ∈ s, t * amplitude t (m t) ^ 2 := by
  rw [Finset.sum_insert (c.notin later), c.anchor, Window.anchor_cost]
  exact congrArg (1 + ·) (Finset.sum_congr rfl (fun t i => c.cost (later t i)))

lemma time (i : t ∈ insert 0 s) : (c.w t (m t)).t = t := by
  rcases Finset.mem_insert.mp i with rfl|i
  · rw [c.anchor]; rfl
  exact (c.valid (later t i)).1

lemma slack (i : t ∈ insert 0 s) (tp : 0 < t) :
    1536 * dg K ≤ (c.w t (m t)).t := by
  rw [c.time later i]
  exact c.large.trans (later _ ((Finset.mem_insert.mp i).resolve_left tp.ne')).1

variable (sep : Separate s) (g : ℝ → Gal(K/ℚ))
include sep

lemma separate : Separate (insert 0 s) := by
  intro x hx y hy ne
  rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
  · exact (ne rfl).elim
  · simpa [zero_sub] using (show 3 ≤ |y| from c.T3.trans ((later y hy).1.trans (le_abs_self y)))
  · simpa using c.T3.trans ((later x hx).1.trans (le_abs_self x))
  · exact sep hx hy ne

lemma plan_ready : (c.plan m g).Ready (insert 0 s) c.e c.basis
    (fun t => (c.w t (m t)).loss) (fun t => c.C * (c.w t (m t)).cost) where
  zero := Finset.mem_insert_self ..
  nn t i := by rw [← c.time later i]; exact Window.nn _
  slot t _ := c.ready t _ _
  pair t i t' j h := by
    apply Window.sep
    rw [c.time later i, c.time later j]; exact (c.separate later sep).gap i j h
  starts t i _ := by
    simpa [plan, Window.slot, c.time later i, div_eq_mul_inv] using (c.w t (m t)).a
  pay t i tp := by
    rw [c.plan_zero, Window.anchor_μ]
    simpa only [plan, c.time later i] using! Window.pay _ _ (c.slack later i tp)

lemma rate : (c.plan m g).rate (insert 0 s) * dg K ≤ 8 := by
  rw [Plan.rate, div_mul_cancel₀ _ dg_pos.ne']
  calc
    _ ≤ ∑ t ∈ insert 0 s, 4 * exp (-t/3) := Finset.sum_le_sum (fun t i =>
      (Window.μ_decay _ _).trans (by
        rw [c.time later i]
        gcongr 4 * exp ?_
        linarith only [(c.plan_ready later sep g).nn t i]))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have d := (c.separate later sep).decay (c.plan_ready later sep g).nn
      norm_num at d
      linarith only [d]

variable [IsGalois ℚ K]

lemma l2 :
    l2Sq ((c.plan m g).test (insert 0 s)) ≤
      2 * (1 + ∑ t ∈ s, t * amplitude t (m t)^2) := by
  rw [Plan.l2 (c.plan_ready later sep g).spaced, ← c.total later, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => Window.l2 _ _

local notation "L" => c.plan m g
local notation "S" => insert 0 s

omit [IsGalois ℚ K] in
lemma errors {a} (lo : ∀ t ∈ s, a ≤ t) :
    ∑ t ∈ S, (L t).error t ((L).rate S) (c.w t (m t)).loss ≤
      160 * exp (-a/3) := by
  rw [Finset.sum_insert (c.notin later), c.anchor]
  have eq : (L 0).error 0 ((L).rate S) Window.anchor.loss = 0 := by
    simp [Slot.error, Window.loss, Window.anchor, friction]
  rw [eq, zero_add]
  calc
    _ ≤ ∑ t ∈ s, 80 * exp (-t/3) := Finset.sum_le_sum (fun t i => by
      have wt := (c.valid (later t i)).1
      have tp : 0 < (c.w t (m t)).t := wt.symm ▸ c.Tpos.trans_le (later t i).1
      simpa only [wt, c.plan_later g (later t i)] using
        Window.error _ (g t) (c.rate later sep g) tp)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [sep.decay lo]

/-- Fine form of the arithmetic inequality, with the anchor's own excess
and exponentially small error in a lower bound on the moving times. -/
theorem fine :
    ∃ N q, Stream.Terms L S c.e c.basis (fun t => (c.w t (m t)).loss)
        (fun t => c.C * (c.w t (m t)).cost) N q ∧
      ∀ a, (∀ t ∈ s, a ≤ t) →
        dg K * pSum K (cut K) ((L).test S) ((L).test S) ≤
          (∑ t ∈ S, (L t).pole ((L).rate S)) +
          ((L 0).excess (q 0) + c.C * ∑ t ∈ s, (c.w t (m t)).cost) +
          160 * exp (-a/3) := by
  obtain ⟨N, q, h, ar⟩ := (c.plan_ready later sep g).bound
  refine ⟨N, q, h, fun a lo => ar.trans (add_le_add (add_le_add le_rfl ?_)
    (c.errors later sep g lo))⟩
  rw [Finset.sum_insert (c.notin later), Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun t i => h.ht t (Finset.mem_insert_of_mem i)))

/-- Separated intervals: uniform arithmetic inequality. On both sides the terms
are exactly the mixed terms, with diagonal excluded. -/
theorem bound :
    let l := c.plan m g
    let u := insert 0 s
    dg K * pSum K (cut K) (l.test u) (l.test u) ≤
      (∑ t ∈ u, (l t).pole (l.rate u)) +
        (c.C+22)*(1 + ∑ t ∈ s, t * amplitude t (m t)^2) := by
  obtain ⟨_, q, h, ar⟩ := c.fine later sep g
  apply (ar _ (fun t i => (later t i).1)).trans
  have h₀ := h.ht 0 (Finset.mem_insert_self ..)
  rw [c.anchor, Window.anchor_cost, mul_one] at h₀
  have e : 160 * exp (-c.T/3) ≤ 22 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (c.T/3), c.large, one_le_dg (K := K)]
  rw [← c.total later, Finset.sum_insert (f := fun t => (c.w t (m t)).cost) (c.notin later),
    c.anchor, Window.anchor_cost]
  have p : 0 ≤ ∑ t ∈ s, (c.w t (m t)).cost := Finset.sum_nonneg fun _ _ => Window.cost_nn _
  linear_combination h₀ + e + 22 * p

end Calendar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
