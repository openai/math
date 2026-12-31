module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Film
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
public import OAI.NumberTheory.Langlands.Prism.PrismFlag
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunFlag
import OAI.NumberTheory.Langlands.Score2.IndicatorDense
import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.FlagSlice
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunRay

/-!
# Solar images are visible
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

open Langlands

open MeasureTheory _root_.Filter Topology Set

variable {L W Ω : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  [RoomAPI] [SunAPI]

theorem Valid.cont_strip [MetricSpace L] [RankMetric L] {R : Scope L W}
    (h : R.Valid) {a b} (hab : a < b) :
    Continuous (h.prism.strip a b) := by
  change Continuous (fun x => h.prism.strip a b x)
  simp_rw [h.strip_sun hab.le, h.sf.sun_add, ← Score2.dilate_eq]
  exact BTMetric.continuous_shift.comp ((h.sf.lip_sun.continuous.comp
    (continuous_const.dilate Score2.cont_ind)).prodMk continuous_const)

namespace Film

variable [MeasurableSpace Ω] {R : Ω → Scope L W} {μ : Measure Ω} (f : Film R μ)

private theorem strip_good {a b} (hab : a < b) {x} (hx : ∀ ω, (R ω).Good x) :
    f.Visible (fun ω => (f.valid ω).prism.strip a b x) :=
  .coded ⟨_, fun ω => (f.valid ω).sees_strip hab.le (hx ω),
    fun ω => by
      dsimp only
      rw [(f.valid ω).strip_sun hab.le, (f.valid ω).sf.sun_strip (hx ω) hab.le],
    fun ω h ν k e => by rw [(f.same ω h ν k e).2.2]⟩

theorem strip (a b) (x) :
    f.Visible (fun ω => (f.valid ω).prism.strip a b x) := by
  rcases lt_or_ge a b with h | h
  · cases isEmpty_or_nonempty Ω with
    | inl _ => exact (congrArg f.Visible (Subsingleton.elim _ _)).mp (f.base 0)
    | inr ne =>
      obtain ⟨ω⟩ := ne
      let := Ranked.metricSpace L
      obtain ⟨u,v,t⟩ := mem_closure_iff_seq_limit.mp ((f.valid ω).dense x)
      exact .lim (fun n => strip_good f h (x := u n)
        (fun ν => by rw [f.good ν ω]; exact v n))
        (tendsto_pi_nhds.mpr fun ν => (((f.valid ν).cont_strip h).tendsto _).comp t)
  · simp_rw [Prism.strip_le_case _ h]
    exact f.base a

theorem sun_point {n : ℕ} (C : FlagChain L n) (s : Fin n → ℝ) :
    f.Visible (fun ω => (R ω).sun (C.point s)) := by
  obtain ⟨a,ha⟩ := (finite_range s).bddBelow
  simp_rw [← Valid.send_prism (f.valid _),
    Prism.send_point _ C s (fun i => ha (mem_range_self i)), Prism.display]
  induction List.finRange n with
  | nil => exact f.base a
  | cons i l ih => exact (f.strip a (s i) (C.hi i)).sup ih

theorem sun_step {x : Score2 L} (hx : x.FiniteStep) :
    f.Visible (fun ω => (R ω).sun x) := by
  obtain ⟨n,C,s,_,_,e,_⟩ := hx.exists_point
  have : C.point s = x := Score2.ext (congrArg _ e)
  rw [← this]
  exact f.sun_point ..

theorem sun (x : Score2 L) : f.Visible (fun ω => (R ω).sun x) :=
  .lim (fun n => f.sun_step (x := x.binApprox n) (x.finiteStep_binStep n))
    (tendsto_pi_nhds.mpr fun ω =>
      ((f.valid ω).sf.lip_sun.continuous.tendsto _).comp x.tendsto_binApprox)

theorem color (w) (x : L) :
    f.Visible (fun ω => ((R ω).color w x).val.val) := by
  have eq ω : (f.valid ω).prism.strip 0 w.val x = ((R ω).color w x).val.val := by
    rw [Prism.strip_eq_shift _ (w := w) (by simp), shift_zero]
    rfl
  simp_rw [← eq]
  exact f.strip _ _ _

theorem Visible.charge {f : Film R μ} {p} (hp : f.Visible p) (x : Score2 L) :
    AEMeasurable (fun ω => (R ω).J x (p ω)) μ := by
  simp_rw [(f.valid _).sf.J_eq]
  apply AEMeasurable.neg
  refine aemeasurable_of_tendsto_metrizable_ae (atTop (α := ℝ))
    (f := fun t ω => ((R ω).dir x).Q 0 (p ω) t) ?_ (Eventually.of_forall fun ω =>
      ((R ω).dir x).tendsto_Q _ _)
  intro t
  simp_rw [Tits.Q, (f.valid _).sf.dir_norm, (f.valid _).sf.dir_ray]
  exact (((hp.dist (f.sun _)).pow_const _).sub aemeasurable_const).div_const _

variable (w : PosReal)
include f

private theorem pair_ind (a : L) (x : Score2 L) :
    AEMeasurable (fun ω => ((R ω).view w x).pair (Score.ind ((R ω).color w a))) μ := by
  refine (((f.color w a).charge x).div_const w.val).congr (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [((f.valid ω).vf w).J_view, mul_div_cancel_left₀ _ w.prop.ne', Score2.pairing_eq]
  rfl

private theorem pair_step {x : Score2 L} (hx : x.FiniteStep) (y : Score2 L) :
    AEMeasurable (fun ω => pairing ((R ω).view w x) ((R ω).view w y)) μ := by
  obtain ⟨n,C,s,_,hs,e,_⟩ := hx.exists_point
  have : C.point s = x := Score2.ext (congrArg _ e)
  rw [← this]
  simp_rw [(f.valid _).view_point w C, Score2.pairing_eq,
    FlagChain.pair_point_left _ _ hs.antitone,
    Score.mean_slice (Score2.l2 _).l1]
  exact Finset.aemeasurable_fun_sum _ fun i _ => aemeasurable_const.mul
    ((pair_ind f w (C.hi i) y).sub (pair_ind f w (C.lo i) y))

theorem view_pair (x y : Score2 L) :
    AEMeasurable (fun ω => pairing ((R ω).view w x) ((R ω).view w y)) μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun n =>
    pair_step f w (x := x.binApprox n) (x.finiteStep_binStep n) y)
    (Eventually.of_forall fun ω =>
      ((((f.valid ω).vf w).lipschitz.continuous.tendsto _).comp x.tendsto_binApprox).pairing
        tendsto_const_nhds)

theorem view_dist (x y : Score2 L) :
    AEMeasurable (fun ω => dist ((R ω).view w x) ((R ω).view w y)) μ := by
  refine ((aemeasurable_const (b := dist x 0 ^ 2 + dist y 0 ^ 2)).sub
    ((f.view_pair w x y).const_mul 2)).sqrt.congr (Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.sub_apply]
  rw [← ((f.valid ω).vf w).norm x, ← ((f.valid ω).vf w).norm y,
    ← dist_sq_eq, Real.sqrt_sq dist_nonneg]

theorem observable : Observable R μ where
  dist_pt u v := (f.pt u).dist (f.pt v)
  dist_sun_pt x u := (f.sun x).dist (f.pt u)
  dist_sun x y := (f.sun x).dist (f.sun y)
  J_pt x u := (f.pt u).charge x
  J_sun x y := (f.sun y).charge x
  dist_view := f.view_dist

end Film

theorem measAPI : MeasAPI := ⟨fun h => h.film.some.observable⟩

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
