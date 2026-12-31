module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.ArcBeam.Beam
public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusPath
public import OAI.NumberTheory.Langlands.FundamentalCurve.RollFlow.Strong.RollTide
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Opening a screen via a focusing path

The basic arrival predicate Drop allows approximation jointly
in cut, goal, and date, latter in integrated distance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Path

open MeasureTheory

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {T : NNReal → C} {ι : Type} (P : Path S T ι)

open scoped Ac

structure Lit (μ : Measure Ω) (ν : Measure Ψ) (addr : Ψ → Ω)
    (w : NNReal) (d : Ω → ℝ) (q : Ψ → WinRead S) : Prop where
  date : Arc.EndDate μ w d
  screen : Screen μ ν addr d
  opened : P.Open ν q (fun z => d (addr z))
  layered (z) : (q z).Layered (d (addr z))

namespace Lit

section

variable {P} {μ : Measure Ω} {ν : Measure Ψ} {addr : Ψ → Ω}
    {w : NNReal} {d c : Ω → ℝ} {q : Ψ → WinRead S}
    (h : P.Lit μ ν addr w d q)
    {b : S.pred (X ⊗ₒ T w)} {x : S.pred X}

def Drop (_ : P.Lit μ ν addr w d q) (b : S.pred (X ⊗ₒ T w)) (c : Ω → ℝ) (x : S.pred X) : Prop :=
  (P.flow w ν q (fun z => d (addr z))).Arrives b
    (fun z => (q z).thru (c (addr z)) x)

def Complete : Prop := ∀ X, ∃ b, h.Drop b d (⊥ : S.pred X)

variable {h}

theorem Complete.strong (g : h.Complete) :
    (P.flow w ν q (fun z => d (addr z))).Strong := by
  apply (h.opened.safe w).strong
  intro X
  obtain ⟨b,hb⟩ := g X
  refine ⟨b, ?_⟩
  unfold Drop at hb
  have eq (z) : (q z).thru (d (addr z)) (⊥ : S.pred X) = ⊥ :=
    ((h.opened.good z).thru_end _).trans (h.opened.good z).sp_bot
  simpa only [eq] using hb

def Complete.beam (g : h.Complete) :
    ArcBeam S (T w) μ ν addr P.r w d q where
  date := h.date
  screen := h.screen
  good := h.opened.good
  layered := h.layered
  tide := g.strong.tide
  factor := rfl
  base X := by rw [← h.screen.date h.date.integrable]; rfl

theorem Drop.lands (hb : h.Drop b c x) (g : h.Complete) :
    g.beam.Lands b c x :=
  RollFlow.Arrives.travels hb

variable (h)

theorem approx (ha : ∀ ε > 0, ∃ b' c' x', h.Drop b' c' x' ∧
    dist b' b ≤ ε ∧ dist x' x ≤ ε ∧ Integrable (c' - c) μ ∧
    (∫ z, |c' z - c z| ∂μ) ≤ ε) :
    h.Drop b c x := by
  apply (h.opened.safe w).thru_approx h.opened.good h.opened.hd h.opened.i
  intro ε he
  obtain ⟨b',c',x',g,v,u,i,j⟩ := ha ε he
  refine ⟨b',fun z => c' (addr z),x',g,(gap_le_rdist ..).trans ((dist_comm _ _).trans_le v),
    (gap_le_rdist ..).trans u,h.screen.integrable i,?_⟩
  obtain ⟨B,m,_⟩ := h.screen
  have eq := integral_map (f := fun z => |c' z - c z|) m.measurable.aemeasurable (by
    rw [m.map_eq]
    exact i.abs.restrict.aestronglyMeasurable)
  rw [m.map_eq] at eq
  exact eq.symm.trans_le ((integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) i.abs).trans j)

open Filter Topology in
theorem drop_limit {b' : ℕ → S.pred (X ⊗ₒ T w)} {c' : ℕ → Ω → ℝ}
    {x' : ℕ → S.pred X}
    (g : ∀ n, h.Drop (b' n) (c' n) (x' n))
    (hb : Tendsto b' atTop (𝓝 b)) (hx : Tendsto x' atTop (𝓝 x))
    (hi : ∀ n, Integrable (c' n - c) μ)
    (hc : Tendsto (fun n => ∫ z, |c' n z - c z| ∂μ) atTop (𝓝 0)) :
    h.Drop b c x := by
  apply h.approx
  intro ε he
  obtain ⟨n,v,u,a⟩ := ((Metric.tendsto_nhds.mp hb ε he).and
    ((Metric.tendsto_nhds.mp hx ε he).and (hc.eventually (ge_mem_nhds he)))).exists
  exact ⟨_,_,_,g n,v.le,u.le,hi n,a⟩

open Filter Topology in
theorem drop_point {b' : ℕ → S.pred (X ⊗ₒ T w)} {x' : ℕ → S.pred X}
    (g : ∀ n, h.Drop (b' n) c (x' n))
    (hb : Tendsto b' atTop (𝓝 b)) (hx : Tendsto x' atTop (𝓝 x)) :
    h.Drop b c x :=
  h.drop_limit g hb hx (by simp) (by simp)

end

variable {E : Ledger S} {P : Path S E.T ι}
    {μ : Measure Ω} {ν : Measure Ψ} {addr : Ψ → Ω}
    {w : NNReal} {d c : Ω → ℝ} {q : Ψ → WinRead S}
    (h : P.Lit μ ν addr w d q)
    {a : E.Page} {s : ℝ} {p : Nat.Primes}
    (ha : a.Holds s) (ht : a.Travels s id p) (hw : s ≤ w)
    (rad : P.rad = E.rad p)
    (lo : P.Low ν q (fun z => c (addr z)) a.K)

include ha ht hw

private theorem fills {u} (hu : w ≤ u) : S.map (E.rad p w u) ⊤ ⊔ a.K u = ⊤ := by
  have := Ledger.Page.Travels.fills (σ := Obs.id _) ht ha hw hu (tUnit C)
  apply top_unique ((S.lcyl_le_lcyl_iff (by rw [S.mass_unit]; exact zero_lt_one) ..).mp _)
  rw [TensorPP.lcyl_sup, TensorPP.lcyl_map, TensorPP.lcyl_top, TensorPP.lcyl_top]
  exact this.ge

open Filter
variable [S.Independent]

include rad lo

theorem drop_generated {x y : S.pred X} {k} (hx : E.lower x k)
    (thin : P.Thin y (fun u => E.sections u x)) :
    h.Drop (a.jet w x) c y := by
  apply h.opened.arrives thin lo
  · rw [rad]
    exact (eventually_ge_atTop w).mono fun _ => fills ha ht hw
  have up : Tendsto (fun u : NNReal => (u:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  rw [rad]
  filter_upwards [eventually_ge_atTop w, up.eventually (eventually_ge_atTop (s-k))] with u hu he
  have j : a.jet u x = _ := ha.generated_eq (hw.trans hu) hx (sub_le_iff_le_add.mp he)
  exact (S.map_le_iff ..).mpr ((ht hw hu x).symm.trans_le (S.pre_mono _ j.le))

theorem drop_all (thin : ∀ x : S.pred X, P.Thin x (fun u => E.sections u x))
    (x : S.pred X) :
    h.Drop (a.jet w x) c x := by
  obtain ⟨y,hy,lower⟩ := ha.dense x
  refine h.drop_point (fun n => ?_) ((ha.continuous hw).tendsto _ |>.comp hy) hy
  exact h.drop_generated ha ht hw rad lo (lower n).choose_spec (thin _)

end Lit
end OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Path
