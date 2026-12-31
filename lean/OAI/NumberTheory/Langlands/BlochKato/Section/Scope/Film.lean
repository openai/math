module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.MeasAPI
public import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coded sections and sequential closure in a field of rooms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

open MeasureTheory Filter Topology Set

variable {L W Ω : Type} [CompleteLattice L] [Ranked L] [Lattice W] [MeasurableSpace Ω]
variable (R : Ω → Scope L W) (μ : Measure Ω)

structure Film extends Recorded R μ where
  c : Ω → ℕ
  s : Set Ω
  num : AEMeasurable c μ
  ae : ∀ᵐ ω ∂μ, ω ∈ s
  same : ∀ ω ∈ s, ∀ v ∈ s, c ω = c v →
    (R ω).base = (R v).base ∧ (R ω).slide = (R v).slide ∧ (R ω).strip = (R v).strip

variable {R μ}

theorem Recorded.film (h : Recorded R μ) : Nonempty (Film R μ) := by
  obtain ⟨c,m,s,a,eq⟩ := h.split
  exact ⟨⟨h,c,s,m,a,eq⟩⟩

namespace Film

variable (f : Film R μ)

/-- A fixed raw point on each piece. -/
def Coded (p : (ω : Ω) → (R ω).Room) : Prop :=
  ∃ u : Ω → W, (∀ ω, (R ω).Sees (u ω)) ∧ (∀ ω, (R ω).pt (u ω) = p ω) ∧
    ∀ ω ∈ f.s, ∀ v ∈ f.s, f.c ω = f.c v → u ω = u v

inductive Visible : ((ω : Ω) → (R ω).Room) → Prop where
  | coded {p} : f.Coded p → Visible p
  | lim {p} {u : ℕ → (ω : Ω) → (R ω).Room} : (∀ n, Visible (u n)) →
      Tendsto u atTop (𝓝 p) → Visible p

variable {f} {p q : (ω : Ω) → (R ω).Room}

theorem Visible.map₂ (g : ∀ ω, (R ω).Room × (R ω).Room → (R ω).Room)
    (c : ∀ ω, Continuous (g ω))
    (m : ∀ {p q}, f.Coded p → f.Coded q → f.Coded (fun ω => g ω (p ω, q ω)))
    (hp : f.Visible p) (hq : f.Visible q) :
    f.Visible (fun ω => g ω (p ω, q ω)) := by
  induction hp with
  | lim _ t ih => exact .lim ih (tendsto_pi_nhds.mpr fun ω =>
      ((c ω).tendsto _).comp ((tendsto_pi_nhds.mp t ω).prodMk_nhds tendsto_const_nhds))
  | coded hp =>
    induction hq with
    | lim _ t ih => exact .lim ih (tendsto_pi_nhds.mpr fun ω =>
        ((c ω).tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mp t ω)))
    | coded hq => exact .coded (m hp hq)

variable [RoomAPI]

theorem Visible.sup (hp : f.Visible p) (hq : f.Visible q) : f.Visible (p ⊔ q) := by
  refine Visible.map₂ _ (fun _ => BTMetric.lipschitz_sup.continuous) ?_ hp hq
  rintro _ _ ⟨u,vu,eu,su⟩ ⟨v,vv,ev,sv⟩
  exact ⟨fun ω => u ω ⊔ v ω, fun ω => (f.valid ω).sees_sup (vu ω) (vv ω),
    fun ω => ((f.valid ω).fm.pt_sup (vu ω) (vv ω)).trans
      (congrArg₂ (· ⊔ ·) (eu ω) (ev ω)),
    fun ω h ν k e => congrArg₂ (· ⊔ ·) (su ω h ν k e) (sv ω h ν k e)⟩

theorem Visible.inf (hp : f.Visible p) (hq : f.Visible q) : f.Visible (p ⊓ q) := by
  refine Visible.map₂ _ (fun _ => BTMetric.lipschitz_inf.continuous) ?_ hp hq
  rintro _ _ ⟨u,vu,eu,su⟩ ⟨v,vv,ev,sv⟩
  exact ⟨fun ω => u ω ⊓ v ω, fun ω => (f.valid ω).sees_inf (vu ω) (vv ω),
    fun ω => ((f.valid ω).fm.pt_inf (vu ω) (vv ω)).trans
      (congrArg₂ (· ⊓ ·) (eu ω) (ev ω)),
    fun ω h ν k e => congrArg₂ (· ⊓ ·) (su ω h ν k e) (sv ω h ν k e)⟩

theorem Visible.slide (hp : f.Visible p) {t : ℝ} (ht : 0 ≤ t) :
    f.Visible (fun ω => shift (p ω) t) := by
  refine Visible.map₂ (fun _ x => shift x.1 t) (fun _ =>
    BTMetric.continuous_shift.comp (continuous_fst.prodMk continuous_const)) ?_ hp hp
  rintro _ _ ⟨u,v,e,s⟩ -
  refine ⟨_, fun ω => (f.valid ω).sees_slide (v ω) ht,
    fun ω => ((f.valid ω).fm.pt_slide (v ω) ht).trans
      (congrArg (shift · t) (e ω)), fun ω h ν k eq => ?_⟩
  rw [(f.same ω h ν k eq).2.1, s ω h ν k eq]

theorem base (f : Film R μ) (t : ℝ) :
    f.Visible (fun _ => shift 0 t) :=
  .coded ⟨_, fun ω => (f.valid ω).sees_base t, fun ω => (f.valid ω).fm.pt_base t,
    fun ω h ν k e => congrFun (f.same ω h ν k e).1 t⟩

theorem pt (f : Film R μ) (u : W) :
    f.Visible (fun ω => (R ω).pt u) := by
  by_cases h : ∀ ω, (R ω).Sees u
  · exact .coded ⟨_, h, fun _ => rfl, by intros; rfl⟩
  obtain ⟨ν,hn⟩ := not_forall.mp h
  have e ω : (R ω).pt u = shift 0 0 := by
    rw [shift_zero]
    exact (f.valid ω).fm.pt_else (by rwa [f.sees ω ν])
  simp_rw [e]
  exact f.base 0

theorem Coded.meas (hp : f.Coded p) :
    AEMeasurable (fun ω => rk (p ω)) μ := by
  obtain ⟨u,v,e,k⟩ := hp
  apply NullMeasurable.aemeasurable
  intro A hA
  let E := (fun ω => rk (p ω)) ⁻¹' A
  show NullMeasurableSet E μ
  have dec : E = ⋃ n, (f.c ⁻¹' {n}) ∩ E := by ext; simp
  rw [dec]
  apply NullMeasurableSet.iUnion
  intro n
  by_cases h : ∃ ν ∈ f.s, f.c ν = n
  · obtain ⟨ν,hn,rfl⟩ := h
    have vis ω : (R ω).Sees (u ν) := by rw [f.sees ω ν]; exact v ν
    refine ((f.num.nullMeasurable (measurableSet_singleton (f.c ν))).inter
      ((f.meas (u ν) vis).nullMeasurable hA)).congr ?_
    filter_upwards [f.ae] with ω hw
    change (f.c ω = f.c ν ∧ (R ω).height (u ν) ∈ A) =
      (f.c ω = f.c ν ∧ rk (p ω) ∈ A)
    apply propext
    refine and_congr_right fun eq => ?_
    rw [← e, (f.valid ω).fm.rk_pt (v ω), k ω hw ν hn eq]
  · refine MeasurableSet.empty.nullMeasurableSet.congr ?_
    filter_upwards [f.ae] with ω hw
    change False = (f.c ω = n ∧ _)
    exact propext ⟨False.elim, fun eq => h ⟨_, hw, eq.1⟩⟩

theorem Visible.rank (hp : f.Visible p) :
    AEMeasurable (fun ω => rk (p ω)) μ := by
  induction hp with
  | coded h => exact h.meas
  | lim _ t ih =>
    exact aemeasurable_of_tendsto_metrizable_ae atTop ih (Eventually.of_forall fun ω =>
      (BTMetric.continuous_rk.tendsto _).comp (tendsto_pi_nhds.mp t ω))

theorem Visible.gap (hp : f.Visible p) (hq : f.Visible q) :
    AEMeasurable (fun ω => gap (p ω) (q ω)) μ :=
  hp.rank.sub (hp.inf hq).rank

omit [RoomAPI] in
private theorem int {g : ℝ → Ω → ℝ} (hg : ∀ t, AEMeasurable (g t) μ)
    (c : ∀ ω, Continuous (fun t => g t ω)) :
    AEMeasurable (fun ω => ∫ t in Ici 0, g t ω) μ := by
  have aux {A : Type} [MeasurableSpace A] (u : ℝ → A → ℝ)
      (h : ∀ t, Measurable (u t)) (hc : ∀ a, Continuous (fun t => u t a)) :
      Measurable (fun a => ∫ t in Ici 0, u t a) :=
    ((measurable_uncurry_of_continuous_of_measurable hc h).comp
      measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  apply NullMeasurable.aemeasurable
  exact @aux (NullMeasurableSpace Ω μ) _ g (fun t => (hg t).nullMeasurable) c

private theorem half (hp : f.Visible p) (hq : f.Visible q) :
    AEMeasurable (fun ω => ∫ t in Ici 0, gap (p ω) (shift (q ω) t)) μ := by
  refine int (g := fun t ω => gap (p ω) (shift (q ω) t))
    (fun t => ?_) (fun _ => continuous_gap_shift ..)
  rcases le_total 0 t with h | h
  · exact hp.gap (hq.slide h)
  · simp_rw [gap_shift_right]
    exact (hp.slide (neg_nonneg.mpr h)).gap hq

theorem Visible.dist (hp : f.Visible p) (hq : f.Visible q) :
    AEMeasurable (fun ω => dist (p ω) (q ω)) μ := by
  simp_rw [dist_eq_d₂]
  exact (((half hq hp).add (half hp hq)).const_mul 2).sqrt

end Film
end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
