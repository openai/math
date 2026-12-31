module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination

/-! Rated tariffs. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory

variable {L Ω : Type} [Lattice L] [Ranked L] [MeasurableSpace Ω]
  {μ : Measure Ω} {cell : Set Ω → L}
  {a b : L → ℝ} {s q : Ω → ℝ} {E F : Set Ω}

namespace Span

variable (h : Span E F) {B : Set Ω}

include h

theorem lower (b : MeasurableSet B) : Span E (E ∪ (F ∩ B)) :=
  ⟨h.lo,h.lo.union (h.hi.inter b), Set.subset_union_left⟩

theorem upper (b : MeasurableSet B) : Span (E ∪ (F ∩ B)) F :=
  ⟨(lower h b).hi,h.hi,Set.union_subset h.le Set.inter_subset_left⟩

theorem meas : MeasurableSet (F \ E) := h.hi.diff h.lo

end Span


namespace Rated

variable [IsFiniteMeasure μ] (p : Rated μ cell a s)

include p

theorem gain_cell (h : Span E F) (t : ℝ) :
    gain a t (cell E) (cell F) = ∫ x in F \ E, s x - t ∂μ := by
  rw [gain_eq, p.size h, p.due h, integral_sub p.int.integrableOn (integrable_const t),
    setIntegral_const, smul_eq_mul, mul_comm t]

private theorem threshold (h : Span E F) (t : ℝ) :
    gain a t (cell E) (cell (E ∪ (F ∩ {x | t ≤ s x}))) =
      ∫ x in F \ E, max (s x - t) 0 ∂μ := by
  let B := {x | t ≤ s x}
  have b : MeasurableSet B := measurableSet_le measurable_const p.meas
  have e : (E ∪ (F ∩ B)) \ E = (F \ E) ∩ B := by
    ext
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [p.gain_cell (h.lower b), e, ← setIntegral_indicator b]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · exact (Set.indicator_of_mem hx _).trans (max_eq_left (sub_nonneg.mpr hx)).symm
  · exact (Set.indicator_of_notMem hx _).trans
      (max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))).symm

theorem wins (h : Span E F) (t : ℝ) :
    win a (cell E) (cell F) t = ∫ x in F \ E, max (s x - t) 0 ∂μ := by
  refine le_antisymm (p.dom h t) ?_
  rw [← p.threshold h t]
  have b : MeasurableSet {x | t ≤ s x} := measurableSet_le measurable_const p.meas
  exact p.toTariff.le_win (p.order (h.lower b)) (p.order (h.upper b)) t

theorem backs (h : Span E F) (t : ℝ) :
    back a (cell E) (cell F) t = ∫ x in F \ E, max (t - s x) 0 ∂μ := by
  have i : Integrable (fun x => s x - t) μ := p.int.sub (integrable_const t)
  have j : Integrable (fun x => max (s x - t) 0) μ := i.sup (integrable_const 0)
  rw [back, p.wins h t, p.gain_cell h, ← integral_sub j.integrableOn i.integrableOn]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [← max_sub_sub_right, sub_self, zero_sub, neg_sub, max_comm]

open Filter
open scoped Topology

theorem tip (h : Span E F) (t : ℝ) :
    Tip a (cell E) (cell F) t (cell (E ∪ (F ∩ {x | t ≤ s x}))) := by
  let X := fun v => E ∪ (F ∩ {x | v ≤ s x})
  have b (v) : MeasurableSet {x | v ≤ s x} := measurableSet_le measurable_const p.meas
  have g (v) := (p.threshold h v).trans (p.wins h v).symm
  refine ⟨p.order (h.lower (b t)), p.order (h.upper (b t)), g t, ?_⟩
  intro r below
  rw [p.size (h.lower (b t))]
  obtain ⟨v,m,l,lim⟩ := exists_seq_strictMono_tendsto t
  have eq : (⋂ n, X (v n) \ E) = X t \ E := by
    ext x
    simp only [X,Set.mem_iInter,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hh
      obtain ⟨e,n⟩ := hh 0
      exact ⟨Or.inr ⟨(e.resolve_left n).1,
        le_of_tendsto' lim (fun k => ((hh k).1.resolve_left n).2)⟩, n⟩
    · rintro ⟨hx,n⟩ k
      exact ⟨hx.imp_right (fun ⟨f,q⟩ => ⟨f,(l k).le.trans q⟩),n⟩
  have lc : Tendsto (fun n => μ.real (X (v n) \ E)) atTop (𝓝 (μ.real (X t \ E))) := by
    rw [← eq]
    refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop
      (fun n => (h.lower (b (v n))).meas.nullMeasurableSet) ?_ ⟨0,measure_ne_top _ _⟩)
    rintro i j ij x ⟨hx,n⟩
    exact ⟨Or.imp_right (fun ⟨f,q⟩ => ⟨f,(m.monotone ij).trans q⟩) hx,n⟩
  refine ge_of_tendsto' lc (fun n => ?_)
  have a := below (v n)
  rw [← g (v n), gain_eq] at a
  have u := p.toTariff.le_win (p.order (h.lower (b (v n)))) (p.order (h.upper (b (v n)))) t
  rw [gain_eq] at u
  change _ ≤ μ.real ((E ∪ _) \ E)
  rw [← p.size (h.lower (b (v n)))]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (l n))
  linear_combination a + u

end Rated


omit [Ranked L] in
theorem Tariff.add (ha : Tariff a) (hb : Tariff b) : Tariff (a+b) where
  bdd := by
    obtain ⟨x,hx⟩ := ha.bdd
    obtain ⟨y,hy⟩ := hb.bdd
    exact ⟨x+y,fun z => add_le_add (hx z) (hy z)⟩
  super x y := by
    simp only [Pi.add_apply]
    linear_combination ha.super x y + hb.super x y

namespace Rated

open Filter
open scoped Topology

private structure Accept (μ : Measure Ω) (cell : Set Ω → L) (a : L → ℝ) (t : ℝ)
    (s : Ω → ℝ) : Prop where
  meas : Measurable s
  int : Integrable s μ
  val {E F : Set Ω} (h : Span E F) :
    win a (cell E) (cell F) t ≤ ∫ x in F \ E, s x ∂μ

section
variable {t : ℝ} (d : Counts μ cell) (ha : Tariff a)
include d ha

private theorem Accept.min (p : Accept μ cell a t s) (r : Accept μ cell a t q) :
    Accept μ cell a t (s ⊓ q) where
  meas := p.meas.min r.meas
  int := p.int.inf r.int
  val {E F} h := by
    classical
    let B := {x | s x ≤ q x}
    have b : MeasurableSet B := measurableSet_le p.meas r.meas
    have eq : s ⊓ q = B.piecewise s q := by
      funext x
      by_cases hx : x ∈ B
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
        exact min_eq_left hx
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        exact min_eq_right (le_of_not_ge hx)
    rw [eq, integral_piecewise b (Integrable.integrableOn p.int.integrableOn)
      (Integrable.integrableOn r.int.integrableOn),
      Measure.restrict_restrict b, Measure.restrict_restrict b.compl]
    have e : B ∩ (F \ E) = (E ∪ (F ∩ B)) \ E := by
      ext; simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff]; tauto
    have f : Bᶜ ∩ (F \ E) = F \ (E ∪ (F ∩ B)) := by
      ext; simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff,Set.mem_compl_iff]; tauto
    rw [e,f]
    exact (ha.split (d.order (h.lower b)) (d.order (h.upper b)) t).trans
      (add_le_add (p.val (h.lower b)) (r.val (h.upper b)))

omit d ha in
private def mince (f : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => f 0
  | n+1 => mince f n ⊓ f (n+1)

private theorem accept_lim {f : ℕ → Ω → ℝ} (p : ∀ n, Accept μ cell a t (f n))
    {g : Ω → ℝ} (nn : 0 ≤ g) (lo : ∀ n, g ≤ f n)
    (hit : ∀ x c, g x < c → ∃ n, f n x < c)
    (h : Span E F) : win a (cell E) (cell F) t ≤ ∫ x in F \ E, g x ∂μ := by
  have ac (n) : Accept μ cell a t (mince f n) := by
    induction n with
    | zero => exact p 0
    | succ n ih => exact Accept.min d ha ih (p _)
  have l (n) : g ≤ mince f n := by
    induction n with
    | zero => exact lo 0
    | succ n ih => exact le_inf ih (lo _)
  have u (n) : mince f n ≤ f n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact inf_le_right
  have anti : Antitone (mince f) :=
    antitone_nat_of_succ_le fun _ => inf_le_left
  have lim (x) : Tendsto (fun n => mince f n x) atTop (𝓝 (g x)) := by
    refine tendsto_order.mpr ⟨fun c hc => .of_forall (fun n => hc.trans_le (l n x)), ?_⟩
    intro c hc
    obtain ⟨n,hn⟩ := hit x c hc
    exact (eventually_ge_atTop n).mono fun _ h => (anti h x).trans_lt ((u n x).trans_lt hn)
  refine ge_of_tendsto' (x := atTop) ?_ (fun n => (ac n).val h)
  refine tendsto_integral_of_dominated_convergence (mince f 0)
    (fun n => (ac n).meas.aestronglyMeasurable) (ac 0).int.integrableOn
    (fun n => .of_forall (fun x => ?_)) (.of_forall lim)
  rw [Real.norm_eq_abs, abs_of_nonneg ((nn x).trans (l n x))]
  exact anti (Nat.zero_le n) x
end

variable [IsFiniteMeasure μ] (p : Rated μ cell a s)

include p

private theorem accept_add (r : Rated μ cell b q) (t u : ℝ) :
    Accept μ cell (a+b) t (fun x => max (s x - u) 0 + max (q x - (t-u)) 0) := by
  have i : Integrable (fun x => max (s x - u) 0) μ :=
    (p.int.sub (integrable_const u)).sup (integrable_const 0)
  have j : Integrable (fun x => max (q x - (t-u)) 0) μ :=
    (r.int.sub (integrable_const _)).sup (integrable_const 0)
  refine ⟨((p.meas.sub measurable_const).max measurable_const).add
    ((r.meas.sub measurable_const).max measurable_const), i.add j, ?_⟩
  intro E F h
  rw [integral_add i.integrableOn j.integrableOn, ← p.wins h, ← r.wins h]
  refine win_le (p.order h) (fun x l g => ?_)
  refine le_trans ?_ (add_le_add (p.toTariff.le_win l g u) (r.toTariff.le_win l g (t-u)))
  simp only [gain_eq, Pi.add_apply]
  exact le_of_eq (by ring)

open TopologicalSpace

/-- Add scores by adapting strikes on event partitions. -/
theorem add (r : Rated μ cell b q) : Rated μ cell (a+b) (s+q) where
  toCounts := p.toCounts
  toTariff := p.toTariff.add r.toTariff
  meas := p.meas.add r.meas
  int := p.int.add r.int
  due h := by
    simp only [Pi.add_apply,
      integral_add p.int.integrableOn r.int.integrableOn,
      ← p.due h, ← r.due h]
    ring
  dom h t := by
    refine accept_lim p.toCounts (p.toTariff.add r.toTariff)
      (fun n => accept_add p r t (denseSeq ℝ n)) (fun _ => le_max_right ..) ?_ ?_ h
    · intro n x
      apply max_le _ (add_nonneg (le_max_right ..) (le_max_right ..))
      refine le_trans ?_ (add_le_add (le_max_left ..) (le_max_left ..))
      simp only [Pi.add_apply]
      exact le_of_eq (by ring)
    · intro x c hc
      by_contra! fail
      have lower (u : ℝ) : c ≤ max (s x - u) 0 + max (q x - (t-u)) 0 := by
        refine (denseRange_denseSeq ℝ).induction_on u
          (isClosed_le continuous_const ?_) fail
        exact ((continuous_const.sub continuous_id).max continuous_const).add
          ((continuous_const.sub (continuous_const.sub continuous_id)).max continuous_const)
      have := lower (s x)
      rw [sub_self,max_self,zero_add,show q x - (t-s x) = s x + q x - t by ring] at this
      exact hc.not_ge this

omit [IsFiniteMeasure μ] in
theorem congr (eq : s =ᵐ[μ] q) (mq : Measurable q) : Rated μ cell a q where
  toCounts := p.toCounts
  toTariff := p.toTariff
  meas := mq
  int := p.int.congr eq
  due h := (p.due h).trans (integral_congr_ae (ae_restrict_of_ae eq))
  dom h t := (p.dom h t).trans_eq (integral_congr_ae (ae_restrict_of_ae
    (eq.mono fun _ e => congrArg (fun x => max (x-t) 0) e)))

end Rated

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
