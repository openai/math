module

public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Pages
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.SandwichSpec
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Cloud
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Weak
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeExist

/-!
# Projections to residual pages

A hatch is a way to project the initial tape to a tape at a positive index.
The geometric matrix input gives hatches for every residual frame. The
first tape engine's projection law turns the matrices into projections at the
ultralimit, despite small shift errors in their sizes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Jet FA First Filter Topology OAI.NumberTheory.HeckeWeil.AR

attribute [scoped instance] Scene.valid


/-- Outer limit of first tapes at a given triple. -/
structure Study extends Scene where
  Ω : Type
  U : Ultrafilter Ω
  k : Ω → ℕ
  n : Ω → ℕ
  k_top : Tendsto k U atTop
  late (f : ℕ → ℕ) : ∀ᶠ i in U, f (k i) ≤ n i
  X : World U (fun i => T (n i)) (fun i => (toScene.source (n i)).dim) p.W
  plans : ℕ → Spray E p.g
  geo : SprayPlan E.adapt p.R plans

namespace Study

variable (s : Study)

abbrev tape (i : s.Ω) := s.T (s.n i)
abbrev sourceAt (i : s.Ω) := s.source (s.n i)

abbrev L := s.X.L

abbrev Ax := Fin s.p.g
abbrev Pt := s.E.Point KB

/-- Tuners for recognition. -/
abbrev tuner (n : ℕ) := (s.source n).tuner s.p.W s.p.R

abbrev Z := Listed s.tuner s.p.W s.k s.n s.X.cone

/-- Spray grid at scale index `j`. -/
def spray (j : ℕ) := s.plans (j + 1)

lemma closed (j : ℕ) : (s.spray j).Closed :=
  s.geo.closed _ (Nat.succ_pos _)

lemma late_event {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ m in atTop, P j m) :
    ∀ᶠ i in s.U, P (s.k i) (s.n i) := by
  choose f hf using fun j => eventually_atTop.mp (h j)
  exact (s.late f).mono fun _ e => hf _ _ e

lemma n_top : Tendsto s.n s.U atTop :=
  tendsto_atTop.2 fun b => s.late (fun _ => b)

lemma tall (f : ℕ → ℕ) :
    ∀ᶠ i in s.U, s.E.packetField (f (s.k i)) ≤ (s.tape i).K := by
  apply s.late_event (P := fun j n => s.E.packetField (f j) ≤ (s.T n).K)
  intro j
  filter_upwards [s.stage_top.eventually (eventually_ge_atTop (f j))] with n hn
  rw [s.field]
  exact s.E.packetField_mono hn

lemma field_const (j : ℕ) :
    ∀ᶠ i in s.U, s.E.packetField j ≤ (s.tape i).K :=
  s.tall (fun _ => j)

lemma badges_over :
    ∀ᶠ i in s.U, ∀ l, badge s.E (s.k i) l ∈ s.E.rational (s.tape i).K :=
  (s.tall Nat.succ).mono fun _ h _ => s.E.rational_mono h (badge_field ..)

lemma broad (F : NF) : ∀ᶠ i in s.U, F ≤ (s.tape i).big :=
  (s.big_top.comp s.n_top).eventually (eventually_ge_atTop F)

lemma spread_grows :
    Tendsto (fun i => (spread (s.k i) : ℝ)) s.U atTop :=
  spread_top_real.comp s.k_top

lemma total_one : OAI.NumberTheory.HeckeWeil.AR.total s.L = 1 := by
  apply tendsto_nhds_unique s.X.cone.tendsto_total'
  refine tendsto_const_nhds.congr fun i => ?_
  rw [total_L, max_eq_left s.Wpos.le]
  change 1 = (s.source _).rho * _
  rw [s.source_rho, inv_mul_cancel₀ s.Wpos.ne']

end Study

/-- Density dictated by the frame. -/
def density (p : Triple) (r : Frame p.g) : ℝ :=
  p.scale * r.b * ∏ j, r.a j

/-- A projection through a chosen frame. -/
structure Hatch (s : Study) (x : TI) where
  live : s.p.Live s.E x
  r : Frame s.p.g
  ready : Ready s.p.R x.1 r
  page (i : s.Ω) : Page (s.tape i) s.E s.Ax
  valid (i) : (page i).Valid
  span (i) : (page i).span = r.a
  rho' (i) : (page i).rho = density s.p r
  Y : World s.U s.tape (fun i => (page i).dim) (s.p.w x)
  M (i : s.Ω) : IMat (s.sourceAt i).dim (page i).dim
  ε : s.Ω → ℝ
  nonneg (i) : 0 ≤ ε i
  tendsto : Tendsto ε s.U (𝓝 0)
  stable (i) : ∀ᶠ k in Tape.limFilter,
    (s.spray (s.k i)).Stable s.E.adapt ((s.sourceAt i).slot k) ((page i).slot k)
      (spread (s.k i)) (badge s.E (s.k i)) x.1 r (Tape.n k * ε i) (M i k)

namespace Hatch

variable {s : Study} {x : TI} (h : Hatch s x)

lemma full (i) : (h.M i).Full :=
  (h.stable i).mono fun _ hs => hs.full

lemma small : ∀ᶠ i in s.U, (h.M i).Small (s.tape i).K (h.ε i) := by
  filter_upwards [s.badges_over] with i hi
  exact {
    «over» := (h.stable i).mono fun _ hs => hs.over_field _ hi
    integ := (h.stable i).mono fun _ hs => hs.integral
    bound := fun _ ht => (h.stable i).mono fun _ hs σ _ _ =>
      (hs.arch σ ..).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht.le) (Nat.cast_nonneg _)))
  }

include h

lemma digit_nonneg : 0 ≤ x.2 := h.live.index.di.nonneg

omit h in
lemma budget_eq : s.p.w x + DI.wt x.2 = s.p.W := sub_add_cancel ..

lemma width_le : s.p.w x ≤ s.p.W :=
  sub_le_self _ (DI.wt_nonneg h.digit_nonneg)

lemma total_residual :
    OAI.NumberTheory.HeckeWeil.AR.total h.Y.L = density s.p h.r * s.p.w x := by
  apply tendsto_nhds_unique h.Y.cone.tendsto_total'
  refine tendsto_const_nhds.congr fun i => ?_
  rw [total_L, max_eq_left h.live.pos.le]
  exact congrArg (· * _) (h.rho' i).symm

/-- Projection arrow. -/
abbrev p := s.X.proj h.Y h.M x.2

/-- Temporary width for smallness. -/
def wide (i : s.Ω) : ℝ := s.p.W + h.ε i

lemma le_wide (i : s.Ω) : s.p.W ≤ h.wide i :=
  le_add_of_nonneg_right (h.nonneg i)

abbrev drop (i) :=
  (s.tape i).drop (s.sourceAt i).dim (h.wide i) s.p.W

abbrev down (i) :=
  (s.tape i).mat ((h.M i).thenDig x.2) (h.wide i) (s.p.w x)

variable [ProjectionAPI]

lemma law : s.X.Projection h.Y h.M x.2 h.ε :=
  ProjectionAPI.projection _ _ h.live.pos.le h.digit_nonneg budget_eq
    (.of_forall fun _ => inferInstance) h.tendsto (.of_forall h.nonneg)
    h.small (.of_forall h.full)

lemma epi : h.p.Epi := h.law.epi

lemma expand (z : ∀ i, (s.sourceAt i).L (h.wide i)) :
    h.p.map (s.X.cone.lim (fun i => (h.drop i).map (z i))) =
      h.Y.cone.lim (fun i => (h.down i).map (z i)) :=
  h.law.expand z

lemma digit (d : DI) (hd : 0 ≤ d) :
    h.p.map (s.X.dcut (x.2 + d)) = h.Y.dcut d :=
  h.law.dcut d hd

lemma delta_comap {F : NF} {q} (v : Sector F (some q))
    {t} (ht : 0 ≤ t) (y z : h.Y.L) :
    s.X.delta q F v t (h.p.comap y) (h.p.comap z) =
      t * len h.p.ker + h.Y.delta q F v t y z :=
  ProjectionAPI.delta_comap _ _ h.epi (s.broad F) v ht y z

end Hatch

namespace Study

variable (s : Study)

private lemma exists_world (page : ∀ i : s.Ω, Page (s.tape i) s.E s.Ax)
    (w d : ℝ) (hd : ∀ i, (page i).rho = d) :
    Nonempty (World s.U s.tape (fun i => (page i).dim) w) := by
  have : FreeUl s.U := ⟨s.k, s.k_top⟩
  have hb : ∃ C, ∀ᶠ i in s.U, OAI.NumberTheory.HeckeWeil.AR.total ((page i).L w) ≤ C := by
    refine ⟨d * max w 0, .of_forall fun i => ?_⟩
    change OAI.NumberTheory.HeckeWeil.AR.total ((s.tape i).L _ w) ≤ _
    rw [total_L, ← hd i]
  obtain ⟨L, rank, cone, onto⟩ := RankCone.exists_surjective' hb
  exact ⟨⟨L, cone, onto⟩⟩

private lemma choose_IMat {w : Tape.WeightPlan} {d e : Tape.Dim w}
    {P : (k : ℕ) → Matrix (d.idx k) (e.idx k) KB → Prop}
    (h : ∀ᶠ k in Tape.limFilter, ∃ m, P k m) :
    ∃ M : IMat d e, ∀ᶠ k in Tape.limFilter, P k (M k) :=
  ⟨fun k => Classical.epsilon (P k), h.mono fun _ => Classical.epsilon_spec⟩

/-- Hatch in every frame. -/
lemma exists_hatch {x : TI} (hx : s.p.Live s.E x) {r : Frame s.p.g}
    (hr : Ready s.p.R x.1 r) : ∃ h : Hatch s x, h.r = r := by
  obtain ⟨m, C, hc, matrices⟩ := s.geo.matrix _ _ hr
  let page : ∀ i : s.Ω, Page (s.tape i) s.E s.Ax :=
    fun i => s.target hr.toValid m (s.n i)
  have hd (i) : (page i).rho = density s.p r := s.target_rho hr.toValid m _
  obtain ⟨Y⟩ := s.exists_world page (s.p.w x) _ hd
  let ε (i : s.Ω) := C / (spread (s.k i) : ℝ)^2
  have hm (i : s.Ω) :
      ∃ M : IMat (s.sourceAt i).dim (page i).dim, ∀ᶠ k in Tape.limFilter,
        (s.spray (s.k i)).Stable s.E.adapt ((s.sourceAt i).slot k) ((page i).slot k)
          (spread (s.k i)) (badge s.E (s.k i)) x.1 r (Tape.n k * ε i) (M k) := by
    apply choose_IMat
    refine ((matrices _ (Nat.succ_pos (s.k i)) _ (badge_grid s.E (s.k i))).filter_mono
      Tape.limFilter_le).mono fun k hk => ?_
    exact hk (s.copies (s.n i))
  choose M stable using hm
  exact ⟨{
    live := hx
    r := r
    ready := hr
    page := page
    valid i := s.target_valid hr.toValid m _
    span _ := rfl
    rho' := hd
    Y := Y
    M := M
    ε := ε
    nonneg _ := div_nonneg hc.le (sq_nonneg _)
    tendsto := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp s.spread_grows)
    stable := stable
  }, rfl⟩

end Study

namespace Study

variable (s : Study)

/-- Scale in a component. -/
abbrev Lk (i : s.Ω) := spread (s.k i)

lemma Lpos (i) : 0 < (s.Lk i : ℝ) :=
  Nat.cast_pos.mpr (spread_pos _)

lemma tendsto_sq : Tendsto (fun i => (s.Lk i : ℝ)^2) s.U atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp s.spread_grows

lemma tendsto_div_sq (a : ℝ) :
    Tendsto (fun i => a / (s.Lk i : ℝ)^2) s.U (𝓝 0) :=
  tendsto_const_nhds.div_atTop s.tendsto_sq

lemma tendsto_slack :
    Tendsto (fun i => slack (s.Lk i)) s.U (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp s.spread_grows)

lemma tendsto_sq_slack :
    Tendsto (fun i => (s.Lk i : ℝ)^2 * slack (s.Lk i)) s.U (𝓝 0) := by
  refine ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop s.spread_grows).congr fun i => ?_
  change 2 / (s.Lk i : ℝ) = _
  unfold slack
  field_simp [(s.Lpos i).ne']

lemma offset_nonneg {w : WI} (hw : 0 ≤ w) (q : Query s.p.g s.Pt) (i : s.Ω) :
    0 ≤ offset (s.Lk i) (badge s.E (s.k i)) w q :=
  div_nonneg (through_nonneg hw) (sq_nonneg _)

lemma tendsto_offset {w : WI} (hw : 0 ≤ w) (q : Query s.p.g s.Pt) :
    Tendsto (fun i => offset (s.Lk i) (badge s.E (s.k i)) w q) s.U (𝓝 0) := by
  refine squeeze_zero (s.offset_nonneg hw q) (fun i => ?_) (s.tendsto_div_sq (total w))
  exact div_le_div_of_nonneg_right (through_le_total hw) (sq_nonneg _)

lemma source_pair (i : s.Ω) : ∀ᶠ j in Tape.limFilter,
    (s.spray (s.k i)).Pair s.E.adapt ((s.sourceAt i).slot j) (s.Lk i) :=
  ((s.geo.pair _ (Nat.succ_pos (s.k i))).filter_mono Tape.limFilter_le).mono
    fun _ h => h (s.copies (s.n i))

end Study
end OAI.NumberTheory.BSD.RADCOM.C04.Raster
