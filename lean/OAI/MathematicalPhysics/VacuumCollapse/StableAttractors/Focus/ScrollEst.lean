module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Foundation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit

/-!
# Scroll plot joint estimates

Summing symbols even at growing degree. Powers in a unit ball and
circle modulation are harmless as long as degree indices are
gauge-bounded; so is the cardinality of the support. Thus symbol
bounds on coefficients pass to actual evaluations, jointly in fields,
plot variables and angles. Also basic Scroll evaluation laws.

`sym_hsum` retained as a local API name; also available as
`Sym.hsum_one`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER Gauge

local notation "Pair" => (ℝ × ℝ)

variable {K : Scale}

section

variable {P : Gauge} {E F ι α : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Hyperfinite sum of symbols, with no loss when the cardinal is bounded
in the gauge. -/
theorem sym_hsum {k : ℕ∞} {m : Mask ι} {x : ℋ E} {c : ℋ (ι → ℝ)} {b : ℋ ℝ}
    {s : ℋ (Finset α)} {f : ℋ (α → E → F)}
    (hs : P.Dom (s.card : ℋ ℝ) 1)
    (hf : ∀ i : ℋ α, Ev (i ∈ s) → P.Sym k (f i) x c b m) :
    P.Sym k (fun y => ∑ i ∈ s, f i y) x c b m :=
  Sym.hsum_one hs hf

/-- Uniform calculus of monomials. -/
theorem sym_power {n : ℋ ℕ} {x : ℋ ℝ}
    (hn : P.Dom (n : ℋ ℝ) 1) (hx : Ev (‖x‖ ≤ 1)) :
    P.Sym ⊤ (fun y => y ^ n) x 1 1 := by
  have hc [Cur] (k : ℕ∞) : CAt k (fun y => y ^ n) x := contDiffAt_id.pow _
  refine ⟨fun _ _ => Ev.all (hc _), fun w _ _ => ?_⟩
  have hd : P.Dom (fun [Cur] => (n : ℝ) ^ w.length) 1 := by simpa using hn.pow w.length
  simp only [Pi.one_def, List.map_const', List.prod_replicate, one_pow, mul_one]
  refine hd.mono_left ?_
  evt [hx]
  rw [pds_eq_iter _ (hc _)]
  change ‖(iteratedFDeriv ℝ _ _ _) (fun _ => (1 : ℝ))‖ ≤ _
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_pow, norm_mul, norm_pow, norm_pow,
    Real.norm_natCast, Real.norm_natCast]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans ?_
  exact_mod_cast n.descFactorial_le_pow w.length

theorem Tick.mono_est {t : ℋ Tick} {e : ℋ Pair}
    (ht : P.Dom (t.n : ℋ ℝ) 1) (he : Ev (‖e‖ ≤ 1)) :
    P.Sym ⊤ t.mono e 1 1 := by
  have hδ : P.Dom (t.δ.toNat : ℋ ℝ) 1 := Dom.of_le (Ev.all (by intro; cases t.δ <;> simp))
  have h : P.Fits ⊤ (fun y => y) e (Sum.elim 1 1) (Sum.elim 1 1) := Fits.id
  have h₁ := h.fst.postSym (sym_power ht (he.mono fun hh => (norm_fst_le _).trans hh))
  have h₂ := h.snd.postSym (sym_power hδ (he.mono fun hh => (norm_snd_le _).trans hh))
  simpa only [Sum.elim_one_one, one_mul] using! h₁.mul h₂

theorem Tone.cis_est {i : ℋ Tone} (hi : P.Dom (i.n : ℋ ℝ) 1) (θ : ℋ ℝ) :
    P.Sym ⊤ i.cis θ 1 1 := by
  have h : P.Drift ⊤ (fun y => (i.k : ℝ) * y) θ 1 1 := by
    refine Drift.of_linear (fun [Cur] => (i.k : ℝ) • ContinuousLinearMap.id ℝ ℝ) ?_
    rintro ⟨⟩
    simpa using hi.mono_left (x := (i.k : ℋ ℝ)) (Ev.all (by
      intro
      have hh : |i.k| ≤ (i.n : ℤ) := abs_le.mpr ⟨i.admits.1, i.admits.2.1⟩
      rw [Real.norm_eq_abs, Real.norm_natCast]
      exact_mod_cast hh))
  exact h.phase.congr (Ev.all (Filter.Eventually.of_forall fun y => by
    simp [Tone.cis]; congr 1; ring))

private theorem card_est {s : ℋ (Finset α)} {n : α → ℕ}
    (h : ∀ i : ℋ α, Ev (i ∈ s) → P.Dom (n i : ℋ ℝ) 1)
    (f : α → ℕ × ℕ × Bool) (hf : Function.Injective f)
    (hle : ∀ i, (f i).1 ≤ n i ∧ (f i).2.1 ≤ n i) :
    P.Dom (s.card : ℋ ℝ) 1 := by
  by_cases he : Ev s.Nonempty
  · obtain ⟨i, hi⟩ := Ev.exists_iff.mp (he.mono fun hh => s.exists_mem_eq_sup hh n)
    have hn := (h i (hi.mono fun hi => hi.1)).add (Dom.const 1)
    have hc : P.Dom (fun [Cur] => ((n i : ℝ) + 1) * ((n i + 1 : ℝ) * 2)) 1 := by
      simpa using hn.mul (hn.mul (Dom.const 2))
    apply hc.mono_left
    evt [hi]
    let r := Finset.range (n i + 1)
    have hc : s.card ≤ (r ×ˢ (r ×ˢ (Finset.univ : Finset Bool))).card := by
      refine Finset.card_le_card_of_injOn f (fun j hj => ?_) hf.injOn
      have hi' : n j ≤ n i := hi.2 ▸ Finset.le_sup (show j ∈ s from hj)
      simp only [r, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨(hle j).1.trans hi', (hle j).2.trans hi'⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    simpa [r] using (Nat.cast_le (α := ℝ)).mpr hc
  · exact Dom.zero.congr ((Ev.not_iff.mpr he).mono fun he => by
      simp [Finset.not_nonempty_iff_eq_empty.mp he])

private theorem finite_supp {β : Type} [Zero β] {a : ℋ (α → β)}
    (ha : Ev (Function.support a).Finite) :
    ∃ s : ℋ (Finset α), Ev (∀ i ∈ s, a i ≠ 0) ∧ Ev (∀ i ∉ s, a i = 0) := by
  have e : Ev (∃ s : Finset α, (∀ i ∈ s, a i ≠ 0) ∧ ∀ i ∉ s, a i = 0) := by
    evt [ha]
    exact ⟨ha.toFinset, by simp, by simp⟩
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp e
  exact ⟨s, Ev.and_iff.mp hs⟩

theorem Tick.card_est {s : ℋ (Finset Tick)}
    (h : ∀ i : ℋ Tick, Ev (i ∈ s) → P.Dom (i.n : ℋ ℝ) 1) :
    P.Dom (s.card : ℋ ℝ) 1 :=
  Focus.card_est h (fun i => (i.n, 0, i.δ))
    (fun _ _ he => Tick.ext (congrArg Prod.fst he) (congrArg (·.2.2) he))
    (fun _ => ⟨le_rfl, Nat.zero_le _⟩)

theorem Tone.card_est {s : ℋ (Finset Tone)}
    (h : ∀ i : ℋ Tone, Ev (i ∈ s) → P.Dom (i.n : ℋ ℝ) 1) :
    P.Dom (s.card : ℋ ℝ) 1 :=
  Focus.card_est h (fun i => (i.p, i.m, i.δ))
    (by rintro ⟨⟩ ⟨⟩; simp)
    (fun _ => ⟨Nat.le_add_right .., Nat.le_add_left ..⟩)

variable {e : ℋ Pair} {b : ℋ ℝ}

theorem Book.eval_est [Fintype ι] {x : ℋ E} {c : ℋ (ι → ℝ)}
    {a : ℋ (Book (E → F))} (ha : Ev a.OK)
    (hd : ∀ t : ℋ Tick, Ev (a t ≠ 0) → P.Dom (t.n : ℋ ℝ) 1)
    (hf : ∀ t : ℋ Tick, P.Sym ⊤ (a t) x c b)
    (he : Ev (‖e‖ ≤ 1)) :
    P.Sym ⊤ (fun y : Pair × E => a.eval y.1 y.2) (e, x) (Sum.elim 1 c) b := by
  obtain ⟨s, hn, hz⟩ := finite_supp (ha.mono fun ha => ha.1)
  have h t ht := hd t ((hn.and ht).mono fun h => h.1 _ h.2)
  refine (sym_hsum (f := fun t (y : Pair × E) => t.mono y.1 • a t y.2)
    (Tick.card_est h) ?_).congr ?_
  · intro t ht
    have hi : P.Fits ⊤ (fun y => y) (e, x) (Sum.elim 1 c) (Sum.elim 1 c) := Fits.id
    simpa only [one_mul] using
      (hi.fst.postSym (Tick.mono_est (h t ht) he)).smul (hi.snd.postSym (hf t))
  · evt [hz]
    exact Filter.Eventually.of_forall fun _ => by
      simp only [eval_sum s hz, Finset.sum_apply, Pi.smul_apply]

theorem Sheet.eval_est {x : ℋ (X 4)} {c : ℋ (Fin 4 → ℝ)}
    {a : ℋ Sheet} (ha : Ev (Rows.Finite a))
    (hd : ∀ i : ℋ Tone, Ev (Rows.coef i a ≠ 0) → P.Dom (i.n : ℋ ℝ) 1)
    (hf : ∀ i : ℋ Tone, P.Sym ⊤ (Rows.coef i a) x c b)
    (he : Ev (‖e‖ ≤ 1)) (θ : ℋ ℝ) :
    P.Sym ⊤ (fun y : Pair × X 4 × ℝ => eval y.1 y.2.2 a y.2.1)
      (e, x, θ) (Sum.elim 1 (Sum.elim c 1)) b := by
  obtain ⟨s, hn, hz⟩ := finite_supp ha
  have h i hi := hd i ((hn.and hi).mono fun h => h.1 _ h.2)
  refine (sym_hsum (f := fun (i : Tone) (y : Pair × X 4 × ℝ) =>
    i.tick.mono y.1 * (i.cis y.2.2 * Rows.coef i a y.2.1).re)
    (Tone.card_est h) ?_).congr ?_
  · intro i hi
    have idf := Fits.id (P := P) (k := ⊤) (m := ⊤) (x := (e, x, θ)) (c := Sum.elim 1 (Sum.elim c 1))
    simpa only [one_mul] using! (idf.fst.postSym (Tick.mono_est (t := i.tick) (h i hi) he)).mul
      (((idf.snd.snd.postSym (Tone.cis_est (h i hi) θ)).mul (idf.snd.fst.postSym (hf i))).clm Complex.reCLM)
  · evt [hz]
    exact Filter.Eventually.of_forall fun y => eval_sum s hz _ _ _
end

/-!
### Reading an exterior scroll amplitude

Elementary regularity, identification of plot Taylor coefficients
with real harmonic evaluations (under `OK`, no spacetime regularity
needed), and locality of vanishing.
-/

namespace Scroll

open Rows Filter Topology

variable {c : Source.Config} {s : Scroll c}

theorem V_periodic (s : Scroll c) (e : ℝ × ℝ) (x : X 4) :
    Function.Periodic (fun θ => s.V e θ x) (2 * Real.pi) :=
  fun _ => funext fun _ => Sheet.eval_periodic _ _ _ _

namespace OK
variable (hs : s.OK)
include hs

theorem V_through (l : IdS) (x : X 4) (t : Tick) :
    Through t (atPt x (s.amp l)) (fun θ e => s.V e θ x l) :=
  Sheet.through_eval (hs.finite l) x ((hs.reality l).atPt x) t

theorem V_plot (θ : ℝ) (x : X 4) :
    CAt ⊤ (fun e => s.V e θ x) 0 :=
  contDiffAt_pi.mpr fun l => (hs.V_through l x 0).reg θ

theorem V_tc (θ : ℝ) (x : X 4) (t : Tick) :
    plotCoeff t (fun e => s.V e θ x) = fun l => (harmonic t θ (atPt x (s.amp l))).re := by
  funext l
  rw [plotCoeff_apply t (hs.V_plot θ x)]
  exact congrArg Complex.re ((hs.V_through l x t).eq t le_rfl θ)

theorem V_tc_sum (θ : ℝ) (x : X 4) (t : Tick) :
    plotCoeff t (fun e => s.V e θ x) =
      ∑ i ∈ t.tones, fun l => (i.cis θ * s.A i x l).re := by
  funext l
  simp only [hs.V_tc, harmonic, Complex.re_sum, Finset.sum_apply]
  rfl

theorem V_joint {x : X 4} (ha : ∀ i, CAt ⊤ (s.A i) x) (e : ℝ × ℝ) (θ : ℝ) :
    CAt ⊤ (fun y => s.V y.1 y.2.2 y.2.1) (e, x, θ) :=
  contDiffAt_pi.mpr fun l =>
    Sheet.eval_c (hs.finite l) contDiffAt_fst contDiffAt_snd.snd
      (fun i => (contDiffAt_pi.mp (ha i) l).comp _ contDiffAt_snd.fst)

/-- If all coefficients vanish as germs, the amplitude vanishes
on a common neighborhood, by finite support. -/
theorem blackout {x : X 4} (ha : ∀ i, s.A i =ᶠ[𝓝 x] 0) :
    ∀ᶠ y in 𝓝 x, ∀ e θ, s.V e θ y = 0 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ l, atPt y (s.amp l) = 0 := by
    refine eventually_all.mpr fun l => ?_
    have : ∀ᶠ y in 𝓝 x, ∀ i ∈ Function.support (s.amp l).data, s.A i y = 0 :=
      (eventually_all_finite (hs.finite l)).mpr fun i _ => ha i
    filter_upwards [this] with y hy
    refine Rows.ext fun i => ?_
    change coef i (s.amp l) y = 0
    by_cases h : coef i (s.amp l) = 0
    · rewrite [h]; rfl
    exact congrFun (hy i h) l
  filter_upwards [h] with y hy e θ
  funext l
  rewrite [V, Sheet.eval_eq (hs.finite l), hy, evalC_zero]
  rfl

end OK
end Scroll

/-! ### Scroll joints -/

namespace Scroll
variable {c : Source.Config} {j : Job c} {v : j.Venue}

namespace Neat

variable {s : Scroll c} {x : Veil.Pt}

theorem metric_c (h : Neat v s) (e : Pair) (hx : x ∈ j.arena) :
    CAt ⊤ (fun y => (s.plot y.1).metric y.2) (e, x) :=
  Book.eval_c_joint h.metric contDiffAt_fst (fun t => (h.smetric t _ hx).chain contDiffAt_snd)

theorem slots_c (h : Neat v s) (e : Pair) (x : ℝ) :
    CAt ⊤ (fun y => (s.plot y.1).slots y.2) (e, x) :=
  Book.eval_c_joint h.slots contDiffAt_fst (fun t => (h.sslots t _ trivial).chain contDiffAt_snd)

theorem profile_c (h : Neat v s) (e : Pair) (x : X 3) :
    CAt ⊤ (fun y => (s.plot y.1).profile y.2) (e, x) :=
  Book.eval_c_joint h.profile contDiffAt_fst (fun t => (h.sprofile t _ trivial).chain contDiffAt_snd)

theorem phi_c (h : Neat v s) (e : Pair) (hx : x ∈ v.exterior) :
    CAt ⊤ (fun y => s.phi y.1 y.2) (e, x) :=
  Book.eval_c_joint h.phase contDiffAt_fst (fun t => (h.sphase t _ hx).chain contDiffAt_snd)

theorem V_c (h : Neat v s) (e : Pair) (hx : x ∈ v.exterior) (θ : ℝ) :
    CAt ⊤ (fun y => s.V y.1 y.2.2 y.2.1) (e, x, θ) :=
  h.ok.V_joint (fun i => h.samp i x hx) e θ

end Neat
namespace Packed

variable {s : ℋ (Scroll c)} {x : ℋ Veil.Pt} {e : ℋ Pair}

theorem dom_depth (h : Packed v K s) (t : ℋ Tick) (ht : Ev (s.Touched t)) :
    K.g.Dom (t.n : ℋ ℝ) 1 :=
  Scale.Bd.zero_iff.mp (h.depth t ht)

theorem metric_est [c.Ready] (h : Packed v K s) (hg : Ground j)
    (he : Ev (‖e‖ ≤ 1)) (hx : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (fun y => (s.plot y.1).metric y.2) (e, x) (Sum.elim 1 (j.cost x)) 1 :=
  Book.eval_est (h.neat.mono fun hh => hh.metric)
    (fun t ht => h.dom_depth t (ht.mono fun hn => Or.inl fun hz => hn (congrArg Chord.metric hz)))
    (h.metric_coeff hg hx) he

theorem slots_est (h : Packed v K s) (he : Ev (‖e‖ ≤ 1)) (x : ℋ ℝ) :
    K.g.Sym ⊤ (fun y => (s.plot y.1).slots y.2) (e, x) 1 1 := by
  simp only [← Sum.elim_one_one (α := Unit ⊕ Unit)]
  exact Book.eval_est (h.neat.mono fun hh => hh.slots)
    (fun t ht => h.dom_depth t (ht.mono fun hn => Or.inl fun hz => hn (congrArg Chord.slots hz)))
    (fun t => (h.chord t).now.slots x (Ev.all trivial)) he

theorem profile_est (h : Packed v K s) (he : Ev (‖e‖ ≤ 1)) (x : ℋ (X 3)) :
    K.g.Sym ⊤ (fun y => (s.plot y.1).profile y.2) (e, x) 1 1 := by
  simp only [← Sum.elim_one_one (α := Unit ⊕ Unit)]
  exact Book.eval_est (h.neat.mono fun hh => hh.profile)
    (fun t ht => h.dom_depth t (ht.mono fun hn => Or.inl fun hz => hn (congrArg Chord.profile hz)))
    (fun t => (h.chord t).now.profile x) he

theorem phi_est (h : Packed v K s) (he : Ev (‖e‖ ≤ 1)) (hx : Ev (x ∈ v.exterior)) :
    K.g.Sym ⊤ (fun y => s.phi y.1 y.2) (e, x) (Sum.elim 1 (j.cost x)) 1 :=
  Book.eval_est (h.neat.mono fun hh => hh.phase)
    (fun t ht => h.dom_depth t (ht.mono fun hn => Or.inr (Or.inl hn)))
    (fun t => (h.phase t).now x (hx.and (Ev.all trivial))) he

theorem V_est (h : Packed v K s) (he : Ev (‖e‖ ≤ 1)) (hx : Ev (x ∈ v.exterior)) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun y => s.V y.1 y.2.2 y.2.1) (e, x, θ) (Sum.elim 1 (j.fees x)) (j.ρ x ^ j.m) :=
  Sym.pi fun l => Sheet.eval_est (h.neat.mono fun hh => hh.finite l)
    (fun i hi => h.dom_depth i.tick (hi.mono fun hn =>
      Or.inr (Or.inr ⟨i, rfl, fun hz => hn (funext fun y => congrArg (· y l) hz)⟩)))
    (fun i => ((h.amp i).now x (hx.and (Ev.all trivial))).apply l) he θ

end Packed
end Scroll

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
