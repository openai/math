module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.Expand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules

-- internal

/-!
# Closure under composition and requantization

Full expansions and derivative identities (as actual symbols). These results are a basis for
V A3.2 and Conv.2. They work for the ordinary smooth calculus and for estimates through each
fixed order with asymptotic losses.

Strengthening (`compRem_of`, `rebaseRem_of`): the remainder gains the actual orders of
the derived symbols after `N` contracted pairs. Useful for the rough calculus to obtain
sharp gains for a finite number of pairs. No extra sharp pairs are required.

We first prove the estimates for scalar, time-dependent symbols, then extend to matrices
by taking entries (lemmas in the first section), then specialize to time-independent
symbols. For example:

* `Plan.S.comp` for the estimate on the composite
* `Plan.S.compRem` for the remainder estimate (see `compRem` in `Rem`); `_of` variant as above
* `Plan.S.pd_comp` for the derivative, any phase space coordinate
* `Plan.TS.comp`, `Plan.TS.dt_comp` for time-dependent symbols
* Add `M` for matrices
* `rebase` instead of `comp` for change of quantization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan

set_option autoImplicit false

public section
noncomputable section

open Torus
open RuleAux Gauge Impl Impl.Shift -- internal

open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

variable {P : Plan d} {T : Clock} {q : ℕ∞} {m n : ℝ} {s t : ℋ ℝ}
  {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

/-! ## Entry identities -/

section
variable {a : ℋ (Symb d (Matrix ι κ ℂ))} {b : ℋ (Symb d (Matrix κ ν ℂ))}

lemma S.entry_compTerm (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) :
    Ev (∀ i k, PDO.entry (PDO.compTerm τ N a b) i k =
      ∑ j, PDO.compTerm τ N (PDO.entry a i j) (PDO.entry b j k)) := /-impl-/ by
  induction N generalizing a b m n with
  | zero =>
    exact Ev.all fun i k => funext fun z => by rw [Finset.sum_apply]; rfl
  | succ N ih =>
    evt [ev_all.mpr fun l => ih (ha.pd l) (hb.pd l.swap),
      ev_all.mpr (entry_pd ha), ev_all.mpr (entry_pd hb)] with ih ea eb
    intro i k
    simp only [compStep, entry_sum, entry_smul, ih, ea, eb, Finset.smul_sum]
    exact Finset.sum_comm

lemma S.entry_rebaseTerm (ha : P.S m s a) (τ : ℝ) (N : ℕ) :
    Ev (∀ i j, PDO.entry (PDO.rebaseTerm τ N a) i j =
      PDO.rebaseTerm τ N (PDO.entry a i j)) := /-impl-/ by
  induction N generalizing a m with
  | zero => exact Ev.all fun i j => rfl
  | succ N ih =>
    have map (l : Fin d) :
        Ev (∀ i j, PDO.entry (PDO.dv l (PDO.dx l a)) i j = PDO.dv l (PDO.dx l (PDO.entry a i j))) :=
      ha.entry_pds [.inr l, .inl l] le_top
    evt [ev_all.mpr fun l => ih ((ha.dx l).dv l), ev_all.mpr map] with ih e
    intro i j
    simp only [PDO.rebaseTerm, entry_sum, entry_smul, ih, e]

lemma S.entry_compRemM (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) :
    Ev (∀ i k, PDO.entry (PDO.compRemM τ N a b) i k =
      ∑ j, PDO.compRem τ N (PDO.entry a i j) (PDO.entry b j k)) := /-impl-/ by
  induction N with
  | zero =>
    simp only [compRemM_zero, compRem_zero]
    exact Ev.all fun i k => funext fun z => by rw [Finset.sum_apply]; rfl
  | succ N ih =>
    evt [ih, ha.entry_compTerm hb τ N] with ih e
    intro i k
    simp only [compRemM_succ, compRem_succ, entry_sub, ih, e, Finset.sum_sub_distrib]

lemma S.entry_rebaseRemM (ha : P.S m s a) (τ : ℝ) (N : ℕ) :
    Ev (∀ i j, PDO.entry (PDO.rebaseRemM τ N a) i j =
      PDO.rebaseRem τ N (PDO.entry a i j)) := /-impl-/ by
  induction N with
  | zero =>
    simp only [rebaseRemM_zero, rebaseRem_zero]
    exact Ev.all fun i j => rfl
  | succ N ih =>
    evt [ih, ha.entry_rebaseTerm τ N] with ih e
    intro i j
    rw [rebaseRemM_succ, rebaseRem_succ, entry_sub, ih, e]

end

-- begin internal

private lemma gain_cross (P : Plan d) (m n : ℝ) {N : ℕ} {w : List (Letter d)}
    (hw : w.length = N) :
    (m + P.deg w) + (n + P.deg (w.map Sum.swap)) ≤ m + n - N * P.gain := by
  rw [← hw]
  linarith only [P.gain_deg w]

private lemma gain_diag (P : Plan d) (m : ℝ) {N : ℕ} {w : List (Letter d)}
    (hw : w.length = N) :
    m + P.deg (w ++ w.map Sum.swap) ≤ m - N * P.gain := by
  simpa [Rates.deg_append, add_assoc] using P.gain_cross m 0 hw

-- end internal

/-! ## Time-dependent -/

section
variable {a b : ℋ (ℝ → Symb d)}

lemma TS.compRem_of (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      ∃ (m' n' : ℝ) (s' t' : ℋ ℝ),
        P.TS T q m' s' (fun t => StableAttractors.pds w (a t)) ∧
        P.TS T q n' t' (fun t => StableAttractors.pds (w.map Sum.swap) (b t)) ∧
        m' + n' ≤ p ∧ P.g.Dom (s' * t') u) :
    P.TS T q p u (fun t => PDO.compRem τ N (a t) (b t)) := /-impl-/ by
  simp_rw [← cross_rem]
  refine rem_TS _ ha hb ?_
  intro w hw
  simpa only [cross_lw, cross_rw] using h w hw

lemma TS.rebaseRem_of (ha : P.TS T q m s a) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      P.TS T q p u (fun t => StableAttractors.pds (w ++ w.map Sum.swap) (a t))) :
    P.TS T q p u (fun t => PDO.rebaseRem τ N (a t)) := /-impl-/ by
  simp_rw [← diag_rem]
  refine rem_TS _ ha TS.one ?_
  intro w hw
  simp only [diag_rw]
  exact ⟨_, _, _, _, cong_TS (h w hw)
    (fun v hv => (ha.eval v hv).perm (diag_lw τ w).symm le_top),
    TS.one, by simp, by simpa using (Dom.refl : P.g.Dom u u)⟩

lemma TS.compRem (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) (N : ℕ) :
    P.TS T q (m + n - N * P.gain) (s * t) (fun t => PDO.compRem τ N (a t) (b t)) := /-impl-/
  ha.compRem_of hb τ N fun _ hw =>
    ⟨_, _, _, _, ha.pds _, hb.pds _, P.gain_cross m n hw, Dom.refl⟩

lemma TS.rebaseRem (ha : P.TS T q m s a) (τ : ℝ) (N : ℕ) :
    P.TS T q (m - N * P.gain) s (fun t => PDO.rebaseRem τ N (a t)) := /-impl-/
  ha.rebaseRem_of τ N fun _ hw => (ha.pds _).order (P.gain_diag m hw)

lemma TS.comp (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) :
    P.TS T q (m + n) (s * t) (fun t => PDO.comp τ (a t) (b t)) := /-impl-/ by
  simpa using ha.compRem hb τ 0

lemma TS.rebase (ha : P.TS T q m s a) (τ : ℝ) :
    P.TS T q m s (fun t => PDO.rebase τ (a t)) := /-impl-/ by
  simpa using ha.rebaseRem τ 0

lemma TS.compTerm (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) (N : ℕ) :
    P.TS T q (m + n - N * P.gain) (s * t) (fun t => PDO.compTerm τ N (a t) (b t)) := /-impl-/ by
  simpa only [cross_piece] using (cross τ).piece_TS ha hb N

lemma TS.rebaseTerm (ha : P.TS T q m s a) (τ : ℝ) (N : ℕ) :
    P.TS T q (m - N * P.gain) s (fun t => PDO.rebaseTerm τ N (a t)) := /-impl-/ by
  simpa [diag_piece] using (diag τ).piece_TS ha TS.one N

lemma TS.dt_compRem (ha : P.TS T q m s a) (hb : P.TS T q n t b) (hq : 1 ≤ q)
    (τ : ℝ) (N : ℕ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.compRem τ N (a t) (b t)) v =
      PDO.compRem τ N (PDO.dt a v) (b v) + PDO.compRem τ N (a v) (PDO.dt b v)) := /-impl-/ by
  simp_rw [← cross_rem]
  exact ((cross τ).rem_step ha hb hq N).eq

lemma TS.dt_rebaseRem (ha : P.TS T q m s a) (hq : 1 ≤ q) (τ : ℝ) (N : ℕ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.rebaseRem τ N (a t)) v =
      PDO.rebaseRem τ N (PDO.dt a v)) := /-impl-/ by
  simp_rw [← diag_rem]
  evt [((diag τ).rem_step ha TS.one hq N).eq] with h
  intro v hv
  have e : PDO.dt (1 : ℝ → Symb d) v = 0 :=
    funext fun _ => deriv_const _ (1 : ℂ)
  simpa only [e, diag_rem_zero, add_zero] using! h hv

lemma TS.dt_comp (ha : P.TS T q m s a) (hb : P.TS T q n t b) (hq : 1 ≤ q)
    (τ : ℝ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.comp τ (a t) (b t)) v =
      PDO.comp τ (PDO.dt a v) (b v) + PDO.comp τ (a v) (PDO.dt b v)) := /-impl-/ by
  simpa using ha.dt_compRem hb hq τ 0

lemma TS.dt_rebase (ha : P.TS T q m s a) (hq : 1 ≤ q) (τ : ℝ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.rebase τ (a t)) v =
      PDO.rebase τ (PDO.dt a v)) := /-impl-/ by
  simpa using ha.dt_rebaseRem hq τ 0

end

/-! ## Time-dependent matrices -/

section
variable {a : ℋ (ℝ → Symb d (Matrix ι κ ℂ))} {b : ℋ (ℝ → Symb d (Matrix κ ν ℂ))}

lemma TS.compRemM_of (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      ∃ (m' n' : ℝ) (s' t' : ℋ ℝ),
        P.TS T q m' s' (fun t => StableAttractors.pds w (a t)) ∧
        P.TS T q n' t' (fun t => StableAttractors.pds (w.map Sum.swap) (b t)) ∧
        m' + n' ≤ p ∧ P.g.Dom (s' * t') u) :
    P.TS T q p u (fun t => PDO.compRemM τ N (a t) (b t)) := /-impl-/ by
  refine TS.of_entry fun i k =>
    cong_TS (sum_TS (a := fun j v =>
      PDO.compRem τ N (PDO.entry (a v) i j) (PDO.entry (b v) j k)) ?_) ?_
  · intro j
    refine (ha.entry i j).compRem_of (hb.entry j k) τ N ?_
    intro w hw
    obtain ⟨_, _, _, _, h₁, h₂, hle, hu⟩ := h w hw
    exact ⟨_, _, _, _,
      cong_TS (h₁.entry i j) (fun v hv =>
        ((ha.eval v hv).entry_pds _ le_top).mono fun e => e i j),
      cong_TS (h₂.entry j k) (fun v hv =>
        ((hb.eval v hv).entry_pds _ le_top).mono fun e => e j k),
      hle, hu⟩
  · exact fun v hv => ((ha.eval v hv).entry_compRemM (hb.eval v hv) τ N).mono
      fun e => (e i k).symm

lemma TS.rebaseRemM_of (ha : P.TS T q m s a) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      P.TS T q p u (fun t => StableAttractors.pds (w ++ w.map Sum.swap) (a t))) :
    P.TS T q p u (fun t => PDO.rebaseRemM τ N (a t)) := /-impl-/ by
  refine TS.of_entry fun i j => cong_TS ((ha.entry i j).rebaseRem_of τ N ?_)
    (fun v hv => ((ha.eval v hv).entry_rebaseRemM τ N).mono fun e => (e i j).symm)
  exact fun w hw => cong_TS ((h w hw).entry i j) (fun v hv =>
    ((ha.eval v hv).entry_pds _ le_top).mono fun e => e i j)

lemma TS.compRemM (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) (N : ℕ) :
    P.TS T q (m + n - N * P.gain) (s * t) (fun t => PDO.compRemM τ N (a t) (b t)) := /-impl-/
  ha.compRemM_of hb τ N fun _ hw =>
    ⟨_, _, _, _, ha.pds _, hb.pds _, P.gain_cross m n hw, Dom.refl⟩

lemma TS.rebaseRemM (ha : P.TS T q m s a) (τ : ℝ) (N : ℕ) :
    P.TS T q (m - N * P.gain) s (fun t => PDO.rebaseRemM τ N (a t)) := /-impl-/
  ha.rebaseRemM_of τ N fun _ hw => (ha.pds _).order (P.gain_diag m hw)

lemma TS.compM (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) :
    P.TS T q (m + n) (s * t) (fun t => PDO.compM τ (a t) (b t)) := /-impl-/ by
  simpa using ha.compRemM hb τ 0

lemma TS.rebaseM (ha : P.TS T q m s a) (τ : ℝ) :
    P.TS T q m s (fun t => PDO.rebaseM τ (a t)) := /-impl-/ by
  simpa using ha.rebaseRemM τ 0

lemma TS.compTermM (ha : P.TS T q m s a) (hb : P.TS T q n t b) (τ : ℝ) (N : ℕ) :
    P.TS T q (m + n - N * P.gain) (s * t) (fun t => PDO.compTerm τ N (a t) (b t)) := /-impl-/ by
  exact TS.of_entry fun i k =>
    cong_TS (sum_TS (fun j => (ha.entry i j).compTerm (hb.entry j k) τ N))
      (fun v hv => ((ha.eval v hv).entry_compTerm (hb.eval v hv) τ N).mono
        fun e => (e i k).symm)

lemma TS.rebaseTermM (ha : P.TS T q m s a) (τ : ℝ) (N : ℕ) :
    P.TS T q (m - N * P.gain) s (fun t => PDO.rebaseTerm τ N (a t)) := /-impl-/ by
  exact TS.of_entry fun i j => cong_TS ((ha.entry i j).rebaseTerm τ N)
    (fun v hv => ((ha.eval v hv).entry_rebaseTerm τ N).mono fun e => (e i j).symm)

lemma TS.dt_compRemM (ha : P.TS T q m s a) (hb : P.TS T q n t b) (hq : 1 ≤ q)
    (τ : ℝ) (N : ℕ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.compRemM τ N (a t) (b t)) v =
      PDO.compRemM τ N (PDO.dt a v) (b v) + PDO.compRemM τ N (a v) (PDO.dt b v)) := /-impl-/ by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ev_entry fun i k => ?_
  have he := dt_at (a := fun v => PDO.entry (PDO.compRemM τ N (a v) (b v)) i k)
    (b := fun v => ∑ j, PDO.compRem τ N (PDO.entry (a v) i j) (PDO.entry (b v) j k))
    (fun v hv => ((ha.eval v hv).entry_compRemM (hb.eval v hv) τ N).mono fun e => e i k) hv
  evt [dt_entry (ha.compRemM hb τ N) hq hv, he,
    dt_sum (fun j => (ha.entry i j).compRem (hb.entry j k) τ N) hq hv,
    (dt_S ha hq v hv).entry_compRemM (hb.eval v hv) τ N,
    (ha.eval v hv).entry_compRemM (dt_S hb hq v hv) τ N,
    ev_all.mpr (fun j => (ha.entry i j).dt_compRem (hb.entry j k) hq τ N),
    dt_entry ha hq hv, dt_entry hb hq hv, hv] with hd he hs hl hr h ha hb hv
  rw [← hd, he, hs, entry_add, hl, hr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [h j v hv, ha, hb]

lemma TS.dt_rebaseRemM (ha : P.TS T q m s a) (hq : 1 ≤ q) (τ : ℝ) (N : ℕ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.rebaseRemM τ N (a t)) v =
      PDO.rebaseRemM τ N (PDO.dt a v)) := /-impl-/ by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ev_entry fun i j => ?_
  have he := dt_at (a := fun v => PDO.entry (PDO.rebaseRemM τ N (a v)) i j)
    (b := fun v => PDO.rebaseRem τ N (PDO.entry (a v) i j))
    (fun v hv => ((ha.eval v hv).entry_rebaseRemM τ N).mono fun e => e i j) hv
  evt [dt_entry (ha.rebaseRemM τ N) hq hv, he, (dt_S ha hq v hv).entry_rebaseRemM τ N,
    (ha.entry i j).dt_rebaseRem hq τ N, dt_entry ha hq hv, hv] with hd he hr h ha hv
  rw [← hd, he, hr, h v hv, ha]

lemma TS.dt_compM (ha : P.TS T q m s a) (hb : P.TS T q n t b) (hq : 1 ≤ q)
    (τ : ℝ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.compM τ (a t) (b t)) v =
      PDO.compM τ (PDO.dt a v) (b v) + PDO.compM τ (a v) (PDO.dt b v)) := /-impl-/ by
  simpa using ha.dt_compRemM hb hq τ 0

lemma TS.dt_rebaseM (ha : P.TS T q m s a) (hq : 1 ≤ q) (τ : ℝ) :
    Ev (∀ v ∈ T.dom, PDO.dt (fun t => PDO.rebaseM τ (a t)) v =
      PDO.rebaseM τ (PDO.dt a v)) := /-impl-/ by
  simpa using ha.dt_rebaseRemM hq τ 0

end

-- begin internal

private def anyTime : Clock where
  dom := Set.univ
  isOpen := Ev.all isOpen_univ

private lemma untime {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℋ (Symb d E)} (ha : P.TS anyTime 0 m s (fun _ => a)) :
    P.S m s a :=
  ha.eval 0 (Ev.all trivial)

-- end internal

/-! ## Specialization: scalar (also phase derivative identities) -/

section
variable {a b : ℋ (Symb d)}

lemma S.compRem_of (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      ∃ (m' n' : ℝ) (s' t' : ℋ ℝ),
        P.S m' s' (StableAttractors.pds w a) ∧
        P.S n' t' (StableAttractors.pds (w.map Sum.swap) b) ∧
        m' + n' ≤ p ∧ P.g.Dom (s' * t') u) :
    P.S p u (PDO.compRem τ N a b) := /-impl-/ by
  refine untime (ha.ts.compRem_of hb.ts τ N fun w hw => ?_)
  obtain ⟨_, _, _, _, h₁, h₂, hle, hu⟩ := h w hw
  exact ⟨_, _, _, _, h₁.ts, h₂.ts, hle, hu⟩

lemma S.rebaseRem_of (ha : P.S m s a) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      P.S p u (StableAttractors.pds (w ++ w.map Sum.swap) a)) :
    P.S p u (PDO.rebaseRem τ N a) := /-impl-/
  untime (ha.ts.rebaseRem_of τ N fun w hw => (h w hw).ts)

lemma S.compRem (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) :
    P.S (m + n - N * P.gain) (s * t) (PDO.compRem τ N a b) := /-impl-/
  untime (ha.ts.compRem hb.ts τ N)

lemma S.rebaseRem (ha : P.S m s a) (τ : ℝ) (N : ℕ) :
    P.S (m - N * P.gain) s (PDO.rebaseRem τ N a) := /-impl-/
  untime (ha.ts.rebaseRem τ N)

lemma S.comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    P.S (m + n) (s * t) (PDO.comp τ a b) := /-impl-/
  untime (ha.ts.comp hb.ts τ)

lemma S.rebase (ha : P.S m s a) (τ : ℝ) :
    P.S m s (PDO.rebase τ a) := /-impl-/
  untime (ha.ts.rebase τ)

lemma S.compTerm (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) :
    P.S (m + n - N * P.gain) (s * t) (PDO.compTerm τ N a b) := /-impl-/
  untime (ha.ts.compTerm hb.ts τ N)

lemma S.rebaseTerm (ha : P.S m s a) (τ : ℝ) (N : ℕ) :
    P.S (m - N * P.gain) s (PDO.rebaseTerm τ N a) := /-impl-/
  untime (ha.ts.rebaseTerm τ N)

lemma S.pd_compRem (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.compRem τ N a b) =
      PDO.compRem τ N (StableAttractors.pd i a) b + PDO.compRem τ N a (StableAttractors.pd i b)) := /-impl-/ by
  simp_rw [← cross_rem]
  exact ((cross τ).phase_rem ha hb (Ev.all Shift.one_mem) N).mono fun h => h.2.2 i

lemma S.pd_rebaseRem (ha : P.S m s a) (τ : ℝ) (N : ℕ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.rebaseRem τ N a) = PDO.rebaseRem τ N (StableAttractors.pd i a)) := /-impl-/ by
  simp_rw [← diag_rem]
  evt [(diag τ).phase_rem ha S.one (Ev.all Shift.one_mem) N] with h
  have e : StableAttractors.pd i (1 : Symb d) = 0 := funext fun _ => pd_const i 1
  rw [h.2.2, e, diag_rem_zero, add_zero]

lemma S.pd_comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.comp τ a b) =
      PDO.comp τ (StableAttractors.pd i a) b + PDO.comp τ a (StableAttractors.pd i b)) := /-impl-/ by
  simpa using ha.pd_compRem hb τ 0 i

lemma S.pd_rebase (ha : P.S m s a) (τ : ℝ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.rebase τ a) = PDO.rebase τ (StableAttractors.pd i a)) := /-impl-/ by
  simpa using ha.pd_rebaseRem τ 0 i

end

/-! ## Specialization: matrices -/

section
variable {a : ℋ (Symb d (Matrix ι κ ℂ))} {b : ℋ (Symb d (Matrix κ ν ℂ))}

lemma S.compRemM_of (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      ∃ (m' n' : ℝ) (s' t' : ℋ ℝ),
        P.S m' s' (StableAttractors.pds w a) ∧
        P.S n' t' (StableAttractors.pds (w.map Sum.swap) b) ∧
        m' + n' ≤ p ∧ P.g.Dom (s' * t') u) :
    P.S p u (PDO.compRemM τ N a b) := /-impl-/ by
  refine untime (ha.ts.compRemM_of hb.ts τ N fun w hw => ?_)
  obtain ⟨_, _, _, _, h₁, h₂, hle, hu⟩ := h w hw
  exact ⟨_, _, _, _, h₁.ts, h₂.ts, hle, hu⟩

lemma S.rebaseRemM_of (ha : P.S m s a) (τ : ℝ) (N : ℕ)
    {p : ℝ} {u : ℋ ℝ}
    (h : ∀ w : List (Letter d), w.length = N →
      P.S p u (StableAttractors.pds (w ++ w.map Sum.swap) a)) :
    P.S p u (PDO.rebaseRemM τ N a) := /-impl-/
  untime (ha.ts.rebaseRemM_of τ N fun w hw => (h w hw).ts)

lemma S.compRemM (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) :
    P.S (m + n - N * P.gain) (s * t) (PDO.compRemM τ N a b) := /-impl-/
  untime (ha.ts.compRemM hb.ts τ N)

lemma S.rebaseRemM (ha : P.S m s a) (τ : ℝ) (N : ℕ) :
    P.S (m - N * P.gain) s (PDO.rebaseRemM τ N a) := /-impl-/
  untime (ha.ts.rebaseRemM τ N)

lemma S.compM (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    P.S (m + n) (s * t) (PDO.compM τ a b) := /-impl-/
  untime (ha.ts.compM hb.ts τ)

lemma S.rebaseM (ha : P.S m s a) (τ : ℝ) :
    P.S m s (PDO.rebaseM τ a) := /-impl-/
  untime (ha.ts.rebaseM τ)

lemma S.compTermM (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) :
    P.S (m + n - N * P.gain) (s * t) (PDO.compTerm τ N a b) := /-impl-/
  untime (ha.ts.compTermM hb.ts τ N)

lemma S.rebaseTermM (ha : P.S m s a) (τ : ℝ) (N : ℕ) :
    P.S (m - N * P.gain) s (PDO.rebaseTerm τ N a) := /-impl-/
  untime (ha.ts.rebaseTermM τ N)

lemma S.pd_compRemM (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (N : ℕ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.compRemM τ N a b) =
      PDO.compRemM τ N (StableAttractors.pd i a) b + PDO.compRemM τ N a (StableAttractors.pd i b)) := /-impl-/ by
  evt [entry_pd (ha.compRemM hb τ N) i, entry_pd ha i, entry_pd hb i,
    ha.entry_compRemM hb τ N, (ha.pd i).entry_compRemM hb τ N,
    ha.entry_compRemM (hb.pd i) τ N,
    ev_all.mpr fun j => ev_all.mpr fun l => ev_all.mpr fun k =>
      (ha.entry j l).pd_compRem (hb.entry l k) τ N i,
    ev_all.mpr fun j => ev_all.mpr fun l => ev_all.mpr fun k =>
      ((ha.entry j l).compRem (hb.entry l k) τ N).diff le_top]
    with e ea eb h h₁ h₂ hp hd
  refine entry_ext (fun j k => ?_)
  simp only [entry_add, e, h, h₁, h₂, ea, eb]
  rw [pd_sum_fun _ (fun l => hd j l k)]
  simp only [hp, Finset.sum_add_distrib]

lemma S.pd_rebaseRemM (ha : P.S m s a) (τ : ℝ) (N : ℕ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.rebaseRemM τ N a) = PDO.rebaseRemM τ N (StableAttractors.pd i a)) := /-impl-/ by
  evt [entry_pd (ha.rebaseRemM τ N) i, entry_pd ha i,
    ha.entry_rebaseRemM τ N, (ha.pd i).entry_rebaseRemM τ N,
    ev_all.mpr fun j => ev_all.mpr fun k => (ha.entry j k).pd_rebaseRem τ N i]
    with e ea h h₁ hp
  exact entry_ext fun j k => by rw [e, h, hp, h₁, ea]

lemma S.pd_compM (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.compM τ a b) =
      PDO.compM τ (StableAttractors.pd i a) b + PDO.compM τ a (StableAttractors.pd i b)) := /-impl-/ by
  simpa using ha.pd_compRemM hb τ 0 i

lemma S.pd_rebaseM (ha : P.S m s a) (τ : ℝ) (i : Letter d) :
    Ev (StableAttractors.pd i (PDO.rebaseM τ a) = PDO.rebaseM τ (StableAttractors.pd i a)) := /-impl-/ by
  simpa using ha.pd_rebaseRemM τ 0 i

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
