module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.Plane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Modal input for quadratic division (V.D1)

We combine two incoming half-wave slots into a quadratic symbol.
For each choice of output branch, the resulting spatial trilinear
symbol and three evolutions meet the hypotheses of the modal lemma.

* A `Stage` bundles the frequencies and slots. `Stage.Sound` are the
  analytic conditions (polarizations on the active set, etc.).
* Main lemma `Stage.Sound.good`.
* In particular, in `Stage.Regular.cancels` we verify angular double
  cancellation of the modal input symbol. We lift to unwrapped points
  and apply `quadTop_null`, using the wave polarizations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Micro EAlg Matrix Angular Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] Wave.makePolarBase

/-- A terrain, frequencies, and two slots. Put the larger input first.
Both slots use the larger frequency for jet normalization. -/
structure Stage where
  t : Terrain
  p : ℝ
  q : ℝ
  r : ℝ
  u : Slot
  v : Slot

namespace Stage

structure Sound [Freq] (b : Budget) (σ τ : Bool) (s : Hy Stage) : Prop where
  budget : b ≤ subpow
  land : Terrain.Region b s.t
  hp : High s.p
  hq : High s.q
  hr : High s.r
  order : Ev (s.q ≤ s.p)
  tunedU : Slot.Tuned b s.t s.p s.p σ s.u
  tunedV : Slot.Tuned b s.t s.q s.p τ s.v

end Stage

/-! ## Leading vertex coefficient -/

def crest (s : Setting) := quadTop s.arg.g0

namespace Terrain

/-- Physical principal coefficient on the innermost cut. -/
def top (t : Terrain) := t.inner.wrap crest

theorem top_per (t : Terrain) : TPer t.top := t.inner.per_wrap _

theorem top_eq (t : Terrain) (y : V 4) :
    t.top y = t.m₀ (Cyl.wrap y) • quadTop (t.form.val (Cyl.wrap y)).arg.g0 := rfl

attribute [irreducible] top

theorem top_zero {t : Terrain} {y : V 4} (h : t.m₀ (Cyl.wrap y) = 0) :
    t.top y = 0 := by rw [top_eq, h, zero_smul]

theorem crest_cd (s : Setting) (h : s.Valid) :
    ContDiffAt ℝ ∞ crest s :=
  ((quadTop_cd h.adm.regular).of_le le_top).comp (f := fun z : Setting => z.arg.g0) s (Setting.g0_cd contDiffAt_id)

variable [Freq] {b : Budget} {t : Hy Terrain}

theorem Region.top (h : Region b t) (y : Hy (V 4)) : Jt b t.top y := by
  unfold Terrain.top
  exact h.inner.wrapJ (Var.id (x := y)) _ fun _ hs => hs.smooth crest_cd

theorem Near.top {u : Hy Terrain} (h : Near t u) (r : Region subpow t) :
    t.top ≋ u.top := by
  unfold Terrain.top
  exact r.inner.near_wrap h.inner (fun s _ => crest s)
    (fun _ hs => (hs.allJetAt crest_cd).mono_budget r.budget)

end Terrain

/-! ## Trilinear symbol -/

def view {Y : Type} (m : ℝ → PS 3 → Y) (y : V 4) (ξ : V 3) : Y :=
  m (y 0) (sp y, ξ)

theorem view_tx {Y : Type} (m : ℝ → PS 3 → Y) (a : ℝ) (x ξ : V 3) :
    view m (tx a x) ξ = m a (x, ξ) := by simp [view]

def Repeats {Y : Type} (m : ℝ → PS 3 → Y) : Prop :=
  ∀ ξ, TPer (fun y => view m y ξ)

theorem Repeats.at_wrap {Y : Type} {m : ℝ → PS 3 → Y} (h : Repeats m) (y : V 4) (ξ : V 3) :
    view m (Cyl.wrap y) ξ = view m y ξ :=
  Cyl.tPer_wrap (h ξ) _

theorem Mark.repeat {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Budget} {p A : Hy ℝ} {m : Hy (ℝ → PS 3 → Y)} (h : Mark b p A m) :
    Ev (Repeats m) := h.per_joint

namespace Stage

abbrev Grid := TriMatrix SymIx SymIx SymIx

/-- Incoming slots, then stress. -/
def strike (s : Stage) (y : V 4) (ξ η : V 3) (i j : SymIx) : Ten ℂ :=
  act₂ (s.t.top y) ((view s.u.J y ξ).col i) ((view s.v.J y η).col j)

/-- Output pull at scale `r`. -/
abbrev pull (s : Stage) (ρ : Bool) := s.t.pull s.r ρ

def panel (s : Stage) (ρ : Bool) (y : V 4) (ξ η ζ : V 3) : Grid :=
  of fun k ij => (view (s.pull ρ) y ζ *ᵥ s.strike y ξ η ij.1 ij.2) k

def trio (s : Stage) (ρ : Bool) : Triad SymIx SymIx SymIx where
  p := s.p
  q := s.q
  r := s.r
  f := s.u.g
  g := s.v.g
  h := s.t.clock s.r ρ
  m a x := s.panel ρ (tx a x)

variable {σ τ ρ : Bool}

theorem panel_col (s : Stage) (y : V 4) (ξ η ζ : V 3) (i j : SymIx) :
    (s.panel ρ y ξ η ζ).col (i, j) =
      view (s.pull ρ) y ζ *ᵥ s.strike y ξ η i j := rfl

theorem strike_eq (s : Stage) (y : V 4) (ξ η : V 3) (i j : SymIx) :
    s.strike y ξ η i j =
      act₂ (s.t.top y) ((view s.u.J y ξ).col i) ((view s.v.J y η).col j) := rfl

attribute [irreducible] strike panel

abbrev vectors (s : Stage) (ρ : Bool) := s.t.vectors s.r ρ

theorem pull_eq (s : Stage) (y : V 4) (ρ : Bool) (ζ : V 3) :
    view (s.pull ρ) y ζ = (cm (view (s.vectors ρ) y ζ))ᵀ := rfl

def COne {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : ℝ → PS 3 → Y) :=
  ∀ y : V 4, ContDiff ℝ 1 (view m y)

/-- Internal facts used in checking the hypotheses of the modal lemma. -/
structure Regular (σ τ ρ : Bool) (s : Stage) : Prop where
  land : s.t.Ready
  hp : 0 < s.p
  hr : 0 < s.r
  u : s.u.Phase s.t σ s.p
  v : s.v.Phase s.t τ s.p
  ju : Repeats s.u.J
  gu : Repeats s.u.g
  jv : Repeats s.v.J
  gv : Repeats s.v.g
  vectors : Repeats (s.vectors ρ)
  clock : Repeats (s.t.clock s.r ρ)
  c₁ : COne s.u.J
  c₂ : COne s.v.J
  c₃ : COne (s.vectors ρ)

structure Site (s : Stage) (ρ : Bool) (y : V 4) (ξ η ζ : V 3) : Prop where
  here : y ∈ tsupport s.t.m₀
  u : Active s.u.J y ξ
  v : Active s.v.J y η
  vectors : Active (s.vectors ρ) y ζ

variable {s : Stage} {y : V 4} {ξ η ζ : V 3}

private theorem act_zero (u v : Jets ℂ) : act₂ 0 u v = 0 := by
  simpa only [zero_smul] using smul_act₂ 0 0 u v

theorem panel_ext {A : Grid}
    (h : ∀ i j, A.col (i, j) = (s.panel ρ y ξ η ζ).col (i, j)) :
    A = s.panel ρ y ξ η ζ :=
  Matrix.ext fun k (i, j) => congrFun (h i j) k

theorem panel_zero (h : ∀ i j, s.strike y ξ η i j = 0) :
    s.panel ρ y ξ η ζ = 0 := by
  refine (panel_ext fun i j => ?_).symm
  rw [panel_col, h, mulVec_zero]; rfl

theorem strike_zero (h : s.t.m₀ (Cyl.wrap y) = 0) (i j : SymIx) :
    s.strike y ξ η i j = 0 := by rw [strike_eq, Terrain.top_zero h, act_zero]

theorem panel_u_zero (h : view s.u.J y ξ = 0) : s.panel ρ y ξ η ζ = 0 := by
  refine panel_zero fun i j => ?_
  rw [strike_eq, h]; exact act₂_zero_left ..

theorem panel_v_zero (h : view s.v.J y η = 0) : s.panel ρ y ξ η ζ = 0 := by
  refine panel_zero fun i j => ?_
  rw [strike_eq, h]; exact act₂_zero_right ..

theorem panel_vectors_zero (h : view (s.vectors ρ) y ζ = 0) : s.panel ρ y ξ η ζ = 0 := by
  refine (panel_ext fun i j => ?_).symm
  rw [panel_col, pull_eq, h, map_zero, transpose_zero, zero_mulVec]; rfl

namespace Regular
variable (h : Regular σ τ ρ s)
include h

theorem per (ξ η ζ : V 3) : TPer (fun y => s.panel ρ y ξ η ζ) := by
  intro y k
  refine panel_ext fun i j => ?_
  simp only [panel_col, pull_eq, strike_eq]
  simp only [h.vectors ζ y k, h.ju ξ y k, h.jv η y k, s.t.top_per y k]

theorem site_of_small (hy : ‖y‖ < 3/4) (he : s.panel ρ y ξ η ζ ≠ 0) :
    Site s ρ y ξ η ζ where
  here := subset_tsupport _ (show s.t.m₀ y ≠ 0 from fun w =>
    he (panel_zero (strike_zero ((h.land.short.wrap_eq hy).trans w))))
  u := subset_tsupport _ (show view s.u.J y ξ ≠ 0 from fun w => he (panel_u_zero w))
  v := subset_tsupport _ (show view s.v.J y η ≠ 0 from fun w => he (panel_v_zero w))
  vectors := subset_tsupport _ (show view (s.vectors ρ) y ζ ≠ 0 from fun w =>
    he (panel_vectors_zero w))

omit h in
private theorem active_of_freq {E : Type} [Zero E] {m : ℝ → PS 3 → E}
    {X : Type} {l : Filter X} {z : X → V 4} {k : X → V 3}
    (hz : Tendsto z l (𝓝 y)) (hk : Tendsto k l (𝓝 ξ)) (e : ∃ᶠ x in l, Active m (z x) (k x)) :
    Active m y ξ := by
  unfold Active at *
  exact (isClosed_tsupport _).mem_of_frequently_of_tendsto e
    ((tendsto_pi_nhds.mp hz 0).prodMk_nhds
      (((spCLM 3).continuous.continuousAt.tendsto.comp hz).prodMk_nhds hk))

theorem site {a : ℝ} {x : V 3} (hl : (a, x, ξ, η, ζ) ∈ locus (s.trio ρ).m) :
    Site s ρ (Cyl.wrap (tx a x)) ξ η ζ := by
  let l : Filter TriPoint := 𝓝 (a, x, ξ, η, ζ)
  let y (w : TriPoint) := tx w.1 w.2.1
  let z := repr (tx a x) ∘ y
  let base : TriPoint := (a, x, ξ, η, ζ)
  have c : Continuous y := (txCLE 3).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  have cz : Tendsto z l (𝓝 (Cyl.wrap (tx a x))) :=
    (repr_tendsto (tx a x)).comp (c.tendsto base)
  have sm : ∀ᶠ w in l, ‖z w‖ < 3/4 := (c.tendsto base).eventually (repr_near (tx a x))
  have e : ∃ᶠ w in l, Site s ρ (z w) w.2.2.1 w.2.2.2.1 w.2.2.2.2 := by
    refine ((mem_closure_iff_frequently.mp hl).and_eventually sm).mono fun w hw =>
      h.site_of_small hw.2 ?_
    exact fun he => hw.1 ((per_repr (h.per _ _ _) (tx a x) (y w)).trans he)
  exact ⟨(isClosed_tsupport _).mem_of_frequently_of_tendsto (e.mono fun _ => Site.here) cz,
    active_of_freq cz (continuous_snd.snd.fst.tendsto base) (e.mono fun _ => Site.u),
    active_of_freq cz (continuous_snd.snd.snd.fst.tendsto base) (e.mono fun _ => Site.v),
    active_of_freq cz (continuous_snd.snd.snd.snd.tendsto base) (e.mono fun _ => Site.vectors)⟩

end Regular

/-! ## Phase on active sets -/

def atlas (t : Terrain) (y : V 4) (w : ℝ × V 3) : Disp :=
  (t.form.val (repr y (tx w.1 w.2))).disp t.form.rate

def Matches (D : ℝ × V 3 → Disp) (f : Gen) (σ : Bool) (a : ℝ) (x ξ : V 3) : Prop :=
  ∀ᶠ z : ℝ × PS 3 in 𝓝 (a, x, ξ),
    f z.1 z.2 = Complex.I * phase (D (z.1, z.2.1)) σ z.2.2

namespace Regular

variable (h : Regular σ τ ρ s) {a : ℝ} {x : V 3}
include h

theorem matches_of {f : Gen} {c : Bool} (hf : Repeats f)
    (hy : Cyl.wrap (tx a x) ∈ tsupport s.t.m₀)
    (he : ∀ᶠ z : V 4 × V 3 in 𝓝 (Cyl.wrap (tx a x), ξ),
      view f z.1 z.2 = Complex.I * (s.t.form.val z.1).phase s.t.form.rate c z.2) :
    Matches (atlas s.t (tx a x)) f c a x ξ := by
  let F (z : ℝ × PS 3) := tx z.1 z.2.1
  have cf : Continuous F := (txCLE 3).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  have cr := (repr_tendsto (tx a x)).comp (cf.tendsto (a, x, ξ))
  have ce := cr.prodMk_nhds (continuous_snd.snd.tendsto (a, x, ξ))
  unfold Matches
  filter_upwards [ce.eventually he, cr.eventually (h.land.time_sq hy)] with z e hn
  rw [Setting.phase_disp _ h.land.pos hn] at e
  exact ((view_tx f _ _ _).symm.trans (per_repr (hf _) (tx a x) _)).trans e

theorem sync (g : Site s ρ (Cyl.wrap (tx a x)) ξ η ζ) :
    Matches (atlas s.t (tx a x)) (s.trio ρ).f σ a x ξ ∧
    Matches (atlas s.t (tx a x)) (s.trio ρ).g τ a x η ∧
    Matches (atlas s.t (tx a x)) (s.trio ρ).h ρ a x ζ :=
  ⟨h.matches_of h.gu g.here (h.u.phase _ g.here _ g.u),
   h.matches_of h.gv g.here (h.v.phase _ g.here _ g.v),
   h.matches_of h.clock g.here (h.land.clock_phase g.here g.vectors h.hr)⟩

end Regular

/-! ## The angular null cancellation -/

theorem direction_scale {a : ℝ} (ha : 0 < a) (ξ : V 3) :
    direction σ (a • ξ) = direction σ ξ := by
  rw [direction, direction, eucl_smul, abs_of_pos ha, ← mul_smul]
  congr 1
  rw [div_mul_eq_mul_div, mul_comm (sgn σ), mul_div_mul_left _ _ ha.ne']

def carrier (w : Setting) (σ : Bool) (r : ℝ) (ξ : V 3) :=
  w.key σ (r⁻¹ • ξ)

def pulse (u : Slot) (y : V 4) (i : SymIx) (ξ : V 3) :=
  body ((view u.J y ξ).col i)

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {k : X → V 3}
  {w : Setting} {p r : ℝ}

theorem nullWave (h : w.Valid) (hp : 0 < p) (hr : 0 < r)
    {l : X → V 3} (hl : l x ≠ 0) (hk : ContDiffAt ℝ 1 k x) (hn : k x ≠ 0)
    (he : direction τ (k x) = direction σ (l x))
    (v : V 3 → Ten ℝ) (hv : ContDiff ℝ 1 v)
    (hw : ∀ ξ, ξ ≠ 0 → lorenz w.arg.g0 (carrier w τ r ξ) *ᵥ v ξ = 0) :
    Quad.NullWave (fun _ => w.arg.g0) (fun z => carrier w σ p (l z))
      (fun z => carrier w τ r (k z)) (fun z => v (k z)) x := by
  have h₁ := smul_ne_zero (inv_ne_zero hp.ne') hl
  have h₂ := smul_ne_zero (inv_ne_zero hr.ne') hn
  refine ⟨Setting.key_cd τ contDiffAt_const ((contDiffAt_const (c := r⁻¹)).smul hk) h h₂,
    hv.contDiffAt.comp x hk,
    .of_forall fun _ => h.key_null _ _,
    (hk.continuousAt.eventually_ne hn).mono fun _ => hw _,
    w.direction_collinear h₂ h₁ ?_⟩
  rw [direction_scale (inv_pos.mpr hr), direction_scale (inv_pos.mpr hp), he]

end

theorem col_cd {X I J Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I] [Fintype J]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Matrix I J Y} (h : ContDiff ℝ 1 f) (j : J) :
    ContDiff ℝ 1 (fun x => (f x).col j) :=
  contDiff_pi.mpr fun i => contDiff_pi.mp (contDiff_pi.mp h i) j

theorem pulse_cd {u : Slot} (h : COne u.J) (y : V 4) (i : SymIx) :
    ContDiff ℝ 1 (pulse u y i) :=
  body.toContinuousLinearMap.contDiff.comp (col_cd (h y) i)

def ray (s : Stage) (σ τ : Bool) (y : V 4) (ξ η : V 3) (i j : SymIx) : Ten ℝ :=
  act₂ (quadTop (s.t.form.val y).arg.g0)
    (Jets.plane (carrier (s.t.form.val y) σ s.p ξ) (pulse s.u y i ξ))
    (Jets.plane (carrier (s.t.form.val y) τ s.p η) (pulse s.v y j η))

def echo (s : Stage) (σ τ ρ : Bool) (y : V 4) (ξ η : V 3) (i j k : SymIx) : ℝ :=
  (view (s.vectors ρ) y (ξ+η)).col k ⬝ᵥ s.ray σ τ y ξ η i j

namespace Regular

variable (h : Regular σ τ ρ s) (hy : y ∈ tsupport s.t.m₀)
include h hy

theorem strike_ray (hξ : ξ ≠ 0) (hη : η ≠ 0) (i j : SymIx) :
    s.strike y ξ η i j = -s.t.m₀ y • injectVec ℂ (s.ray σ τ y ξ η i j) := by
  rw [strike_eq, view, view, Terrain.top_eq, (h.land.wraps hy).self_of_nhds,
    (h.u.polar y hy ξ hξ i).plane, (h.v.polar y hy η hη j).plane,
    smul_act₂, Wave.quad_osc, smul_neg, neg_smul]
  rfl

theorem panel_echo (hξ : ξ ≠ 0) (hη : η ≠ 0) (i j k : SymIx) :
    s.panel ρ y ξ η (ξ+η) k (i, j) =
      -s.t.m₀ y • (s.echo σ τ ρ y ξ η i j k : ℂ) := by
  change ((s.panel ρ y ξ η (ξ+η)).col (i, j)) k = _
  rw [panel_col, pull_eq, h.strike_ray hy hξ hη, mulVec_smul, ← cm_transpose, ← cm_vec]
  rfl

theorem vectors_lor (k : SymIx) (ζ : V 3) (hz : ζ ≠ 0) :
    lorenz (s.t.form.val y).arg.g0 (carrier (s.t.form.val y) ρ s.r ζ) *ᵥ
      (view (s.vectors ρ) y ζ).col k = 0 := by
  rw [view, Stage.vectors, h.land.vectors_eq hy]
  exact (h.land.setting hy).U_lorenz ρ (smul_ne_zero (inv_ne_zero h.hr.ne') hz) _ _

theorem echo_null (hξ : ξ ≠ 0) (hη : η ≠ 0) (hs : ξ + η ≠ 0)
    (he₁ : direction σ ξ = direction ρ (ξ+η))
    (he₂ : direction τ η = direction ρ (ξ+η))
    (i j k : SymIx) :
    Quad.Vanishes (fun z : V 3 × V 3 => s.echo σ τ ρ y z.1 z.2 i j k) (ξ, η) := by
  have vw := h.land.setting hy
  have hu := nullWave (σ := σ) (x := (ξ, η)) vw h.hp h.hp (l := Prod.fst) hξ
    contDiffAt_fst hξ rfl _ (pulse_cd h.c₁ y i)
    (fun ξ hx => (h.u.polar y hy ξ hx i).lor)
  have hv := nullWave (σ := σ) (x := (ξ, η)) vw h.hp h.hp (l := Prod.fst) hξ
    contDiffAt_snd hη (he₂.trans he₁.symm) _ (pulse_cd h.c₂ y j)
    (fun η hx => (h.v.polar y hy η hx j).lor)
  have ho := nullWave (σ := σ) (x := (ξ, η)) vw h.hp h.hr (l := Prod.fst) hξ
    (contDiffAt_fst.add contDiffAt_snd) hs he₁.symm _
    (col_cd (h.c₃ y) k) (h.vectors_lor hy k)
  exact quadTop_null contDiffAt_const vw.adm.regular hu hv ho

omit h hy in
private theorem deriv_matrix {I J : Type} [Fintype I] [Fintype J]
    {f : V 3 × V 3 → Matrix I J ℂ} {x : V 3 × V 3}
    (hf : ∀ i j, HasFDerivAt (𝕜 := ℝ) (fun z => f z i j) 0 x) :
    HasFDerivAt (𝕜 := ℝ) f 0 x :=
  hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr (hf i)

theorem null_here (hξ : ξ ≠ 0) (hη : η ≠ 0) (hs : ξ + η ≠ 0)
    (he₁ : direction σ ξ = direction ρ (ξ+η))
    (he₂ : direction τ η = direction ρ (ξ+η)) :
    s.panel ρ y ξ η (ξ+η) = 0 ∧
    HasFDerivAt (𝕜 := ℝ) (fun z : V 3 × V 3 => s.panel ρ y z.1 z.2 (z.1+z.2)) 0 (ξ, η) := by
  have hn := h.echo_null hy hξ hη hs he₁ he₂
  constructor
  · apply Matrix.ext
    rintro k ⟨i, j⟩
    have e : s.echo σ τ ρ y ξ η i j k = 0 := (hn i j k).value
    rw [h.panel_echo hy hξ hη, e, Complex.ofReal_zero, smul_zero, Matrix.zero_apply]
  · refine deriv_matrix ?_
    rintro k ⟨i, j⟩
    let L := -s.t.m₀ y • Complex.ofRealCLM
    have hd := L.hasFDerivAt.comp (ξ, η) (hn i j k).deriv
    rw [ContinuousLinearMap.comp_zero] at hd
    refine hd.congr_of_eventuallyEq ?_
    exact ((continuousAt_fst.eventually_ne hξ).and (continuousAt_snd.eventually_ne hη)).mono
      fun _ e => h.panel_echo hy e.1 e.2 i j k

omit hy in
theorem cancels : Cancels σ τ ρ (s.trio ρ).m := by
  intro a x ξ η hn hm hs ha hb
  let y := tx a x
  change s.panel ρ y _ _ _ = _ ∧ HasFDerivAt (𝕜 := ℝ)
    (fun z : V 3 × V 3 => s.panel ρ y z.1 z.2 (z.1+z.2)) _ _
  by_cases e : s.t.m₀ (Cyl.wrap y) = 0
  · have hp (i j k) : s.panel ρ y i j k = 0 :=
      panel_zero (strike_zero e)
    simp only [hp]
    exact ⟨trivial, hasFDerivAt_const _ _⟩
  have hp : s.panel ρ y = s.panel ρ (Cyl.wrap y) :=
    funext fun _ => funext fun _ => funext fun _ => (Cyl.tPer_wrap (h.per _ _ _) y).symm
  rw [hp]
  exact h.null_here (subset_tsupport _ e) hn hm hs ha hb

end Regular

/-! ## Estimates -/

end Stage

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {b : Budget} {x : Hy X}

theorem colJ {I J : Type} [Fintype I] [Fintype J] {f : Hy (X → Matrix I J Y)}
    (hf : Jt b f x) (j : J) :
    Jt b (fun z => (f z).col j) x :=
  .pi fun i => (hf.apply i).apply j

namespace Mark

variable {p A : Hy ℝ} {a : Hy (ℝ → PS 3 → Y)} (h : Mark b p A a)
include h

theorem cOne (hp : 1 ≲[b] p) : Ev (Stage.COne a) :=
  (h.cd_freq hp 1).mono fun e y => by simpa only [Nat.cast_one] using! e (y 0) (sp y)

theorem viewJ (hp : Ev (p ≠ 0)) {y : Hy (X → V 4)} {ξ : Hy (X → V 3)}
    (hy : Var b 1 y x) (hx : Var b p ξ x) :
    AllJetAt b A (fun z => view a (y z) (ξ z)) x :=
  h.plot hp (hy.clm (ContinuousLinearMap.proj 0)) hy.sp hx

theorem active {y : Hy (V 4)} {ξ : Hy (V 3)} (ha : Ev (Active a y ξ)) :
    ‖ξ‖ ≐[b] p :=
  h.supp (t := y 0) (x := sp y) ha

end Mark

section
open scoped Ultra.Grow
variable [Freq]

theorem high_bound {p : Hy ℝ} (hp : High p) : 1 ≲[b] p := by ugrow [hp.large]
theorem high_ne {p : Hy ℝ} (hp : High p) : Ev (p ≠ 0) := hp.pos.mono ne_of_gt

namespace Stage.Sound
open scoped FilterAll

variable {s : Hy Stage} {σ τ : Bool} (h : Sound b σ τ s)
include h

variable (ρ : Bool)

theorem vectors : Mark b s.r 1 (s.vectors ρ) := h.land.vectors ρ (high_bound h.hr)
theorem pull : Mark b s.r 1 (s.pull ρ) := h.land.pull ρ (high_bound h.hr)
theorem clock : Mark b s.r s.r (s.t.clock s.r ρ) := h.land.clock ρ (high_bound h.hr)

theorem regular : Ev (Regular σ τ ρ s) :=
  filter_all _ =>
    ⟨¡h.land.ready, ¡h.hp.pos, ¡h.hr.pos,
     ¡h.tunedU.phase, ¡h.tunedV.phase,
     ¡h.tunedU.markJ.repeat, ¡h.tunedU.markG.repeat,
     ¡h.tunedV.markJ.repeat, ¡h.tunedV.markG.repeat,
     ¡(h.vectors ρ).repeat, ¡(h.clock ρ).repeat,
     ¡(h.tunedU.markJ.cOne (high_bound h.hp)),
     ¡(h.tunedV.markJ.cOne (high_bound h.hq)),
     ¡((h.vectors ρ).cOne (high_bound h.hr))⟩

variable {y : Hy (X → V 4)} {ξ η ζ : Hy (X → V 3)}
  (hy : Var b 1 y x) (hξ : Var b s.p ξ x) (hη : Var b s.q η x)

section
include hy hξ hη

theorem strikeJ (i j : SymIx) :
    Jt b (fun z => s.strike (y z) (ξ z) (η z) i j) x := by
  simp only [strike_eq]
  simpa only [one_mul] using
    allJetAt_act₂ ((h.land.top (y x)).comp_centered hy.center)
      (colJ (h.tunedU.markJ.viewJ (high_ne h.hp) hy hξ) i)
      (colJ (h.tunedV.markJ.viewJ (high_ne h.hq) hy hη) j)

theorem panelJ (hz : Var b s.r ζ x) :
    Jt b (fun z => s.panel ρ (y z) (ξ z) (η z) (ζ z)) x := by
  unfold panel
  have e := (h.pull ρ).viewJ (high_ne h.hr) hy hz
  exact .pi fun k => .pi fun (i, j) => (mvJ e (h.strikeJ hy hξ hη i j)).apply k

end

theorem vertex :
    TriGood b s.p s.q s.r 1 (s.trio ρ).m where
  per := (h.regular ρ).mono fun g t ξ η ζ => slicePer (g.per ξ η ζ) t
  good a z i j k := by
    simp only [trio]
    have v := Var.id (b := b) (X := TriPoint) (x := 0)
    exact h.panelJ ρ
      ((v.fst.const_add a).tx (v.snd.fst.const_add z))
      ((v.snd.snd.fst.grow s.p).const_add i)
      ((v.snd.snd.snd.fst.grow s.q).const_add j)
      ((v.snd.snd.snd.snd.grow s.r).const_add k)
  supp {a z i j k} hl := by
    have e := ((h.regular ρ).and hl).mono fun ⟨g, m⟩ => g.site m
    let y : Hy (V 4) := Cyl.wrap (tx a z)
    exact ⟨h.tunedU.markJ.active (y := y) (e.mono Site.u),
      h.tunedV.markJ.active (y := y) (e.mono Site.v),
      (h.vectors ρ).active (y := y) (e.mono Site.vectors)⟩

theorem agrees {a : Hy ℝ} {z i j : Hy (V 3)}
    (hl : Ev ((a, z, i, j, i+j) ∈ locus (s.trio ρ).m)) :
    Triad.Agrees b (.wave σ) (.wave τ) ρ (s.trio ρ) a z i j := by
  let y : Hy (V 4) := tx a z
  let zz : Hy (ℝ × V 3 → V 4) := fun w => repr y (tx w.1 w.2)
  have v := Var.id (b := b) (x := (a, z))
  have vz : Var b 1 zz (a, z) := (v.fst.tx v.snd).add_const _
  have hm : Ev (zz (a, z) ∈ tsupport s.t.form.cut) :=
    ((h.regular ρ).and hl).mono fun ⟨g, m⟩ => by
      change repr y y ∈ _
      rw [repr_self]
      exact g.land.here (g.site m).here
  have hp := h.land.outer.patch vz hm
  have e := ((h.regular ρ).and hl).mono fun ⟨g, m⟩ => g.sync (g.site m)
  exact ⟨atlas s.t y, hp.disp_jet, hp.rho_bound h.land.outer.good.screen.pos,
    e.mono And.left, e.mono (fun t => t.2.1), e.mono (fun t => t.2.2)⟩

theorem good :
    Triad.Good b (.wave σ) (.wave τ) ρ (s.trio ρ) 1 where
  budget := h.budget
  hp := h.hp
  hq := h.hq
  hr := h.hr.scale
  large := fun e => h.hr.large (e.mono h.budget)
  order := h.order
  tame := .one
  fst := h.tunedU.markG.gen
  snd := h.tunedV.markG.gen
  out := (h.clock ρ).gen
  vertex := h.vertex ρ
  agrees _ _ _ _ := h.agrees ρ
  cancels _ _ a c := by cases a; cases c; exact (h.regular ρ).mono Regular.cancels

theorem estimates [ModalAPI] : Triad.Estimates b τ ρ (s.trio ρ) 1 :=
  (h.good ρ).estimates

theorem support {a : Hy ℝ} {z i j k : Hy (V 3)} (hz : Ev ((s.trio ρ).m a z i j k ≠ 0)) :
    ‖i‖ ≐[b] s.p ∧ ‖j‖ ≐[b] s.q ∧ ‖k‖ ≐[b] s.r :=
  (h.vertex ρ).supp (t := a) (x := z) (hz.mono fun g => subset_tsupport _ g)

theorem support_core {a : Hy ℝ} {z j k : Hy (V 3)} (hz : Ev ((s.trio ρ).core a z j k ≠ 0)) :
    ‖k-j‖ ≐[b] s.p ∧ ‖j‖ ≐[b] s.q ∧ ‖k‖ ≐[b] s.r :=
  h.support ρ (a := a) (z := z) (hz.mono fun g e => g (by rw [Triad.core, e, smul_zero]))

theorem core_zero (hl : s.p ≺ₛ s.r) :
    Ev ((s.trio ρ).core = 0) := by
  suffices Ev (∀ a z j k, (s.trio ρ).core a z j k = 0) from
    this.mono fun g => funext fun _ => funext fun _ => funext fun _ => funext fun _ => g _ _ _ _
  refine ev_forall.mpr fun a => ev_forall.mpr fun z => ev_forall.mpr fun j => ev_forall.mpr fun k => ?_
  by_contra hz
  obtain ⟨hi, hj, hk⟩ := h.support_core ρ (ev_not.mpr hz)
  refine hl (hk.2.mono h.budget |>.trans ?_)
  have t : Ev (‖k‖ ≤ ‖k-j‖ + ‖j‖) := .of_forall (norm_le_norm_sub_add ..)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) t).trans
    ((hi.1.mono h.budget).add ((hj.1.mono h.budget).trans
      (.of_le (h.hq.pos.mono le_of_lt) h.order)))

theorem normal_zero (hl : s.p ≺ₛ s.r) :
    Ev ((s.trio ρ).normal = 0) := by
  refine (h.core_zero ρ hl).mono fun g => ?_
  rw [Triad.normal, g]
  funext a
  unfold emit
  simp
  have az : analyze (fun _ : V 3 => (0:ℂ)) = 0 := map_zero analyze
  simp only [az, Pi.zero_apply, mul_zero]
  exact map_zero liftK

end Stage.Sound

namespace Stage

/-- Output support. -/
def seats (s : Stage) (ρ : Bool) : Set (Port SymIx) :=
  {k | ∃ a x i j, (s.trio ρ).m a x i j (freq k.1) ≠ 0}

namespace Sound

variable {s : Hy Stage} {σ τ : Bool} (h : Sound b σ τ s) (ρ : Bool)
include h

theorem seat_size {k : Hy (Port SymIx)} (hk : Ev (k ∈ s.seats ρ)) :
    ‖freq k.1‖ ≐[b] s.r :=
  let ⟨_, hw⟩ := ev_exists.mp hk
  let ⟨_, hw⟩ := ev_exists.mp hw
  let ⟨_, hw⟩ := ev_exists.mp hw
  let ⟨_, hw⟩ := ev_exists.mp hw
  (h.support ρ hw).2.2

private theorem seated {p : Hy ℝ} (hp : High p) {k : Hy (Port SymIx)} (hk : ‖freq k.1‖ ≲[b] p) :
    Ev (k ∈ portBox capFreq) := by
  change Ev (‖freq k.1‖ ≤ capFreq)
  ugrow [hk.mono h.budget, hp.cap, capFreq_pos]

theorem seats_cap : Ev (s.seats ρ ⊆ portBox capFreq) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hk => h.seated h.hr (h.seat_size ρ hk).1

theorem vertex_seated (a : Hy ℝ) :
    Ev (Box (portBox capFreq ×ˢ portBox capFreq) (s.seats ρ) ((s.trio ρ).vertex a)) := by
  refine Ev.mp ?_ (.of_forall (Triad.box_vertex (t := a)))
  refine ev_forall.mpr fun i => ev_forall.mpr fun j => ev_forall.mpr fun k =>
    ev_forall.mpr fun x => ev_imp.mpr fun g => ?_
  obtain ⟨hi, hj, _⟩ := h.support ρ g
  exact (h.seated h.hp hi.1).and ((h.seated h.hq hj.1).and (g.mono fun e => ⟨_, _, _, _, e⟩))

theorem normal_seated (a : Hy ℝ) :
    Ev (Box (portBox capFreq ×ˢ portBox capFreq) (s.seats ρ) ((s.trio ρ).normal a)) := by
  refine Ev.mp ?_ (.of_forall (Triad.box_normal (t := a)))
  refine ev_forall.mpr fun i => ev_forall.mpr fun j => ev_forall.mpr fun k =>
    ev_forall.mpr fun x => ev_imp.mpr fun v => ev_imp.mpr fun g => ?_
  obtain ⟨hi, hj, _⟩ := h.support ρ g
  refine (h.seated h.hp ?_).and ((h.seated h.hq hj.1).and (g.mono fun e => ⟨_, _, _, _, e⟩))
  have t : Ev (‖freq i.1‖ ≤ ‖freq k.1 - freq j.1‖ + √s.p) :=
    v.mono fun e => by
      rw [freq_sub, freq_sub, sub_right_comm, norm_sub_rev] at e
      exact (norm_le_norm_add_norm_sub' ..).trans (add_le_add le_rfl e)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) t).trans
    (hi.1.add (by ugrow [high_bound (b := b) h.hp]))

theorem vertex_box :
    Ev (∀ a, Box (portBox capFreq ×ˢ portBox capFreq) (portBox capFreq) ((s.trio ρ).vertex a)) :=
  ev_forall.mpr fun a => ((h.vertex_seated ρ a).and (h.seats_cap ρ)).mono fun ⟨b, g⟩ =>
    b.mono (Set.Subset.refl _) g

theorem normal_box :
    Ev (∀ a, Box (portBox capFreq ×ˢ portBox capFreq) (portBox capFreq) ((s.trio ρ).normal a)) :=
  ev_forall.mpr fun a => ((h.normal_seated ρ a).and (h.seats_cap ρ)).mono fun ⟨b, g⟩ =>
    b.mono (Set.Subset.refl _) g

end Sound
end Stage

end

/-! ## Additional internal identities -/

namespace Stage.Regular

open scoped ComplexConjugate

variable {s : Stage} {σ τ ρ : Bool} (h : Regular σ τ ρ s)
include h

theorem strike_bounce (ξ η : V 3) (i j : SymIx) :
    TPer (fun y => s.strike y ξ η i j) := by
  intro y k
  simp only [strike_eq, h.ju ξ y k, h.jv η y k, s.t.top_per y k]

theorem strike_cont (y : V 4) (i j : SymIx) :
    Continuous (fun z : V 3 × V 3 => s.strike y z.1 z.2 i j) := by
  simp only [strike_eq]
  exact continuous_iff_continuousAt.mpr fun _ =>
    (contDiffAt_act₂ contDiffAt_const
      ((col_cd (h.c₁ y) i).comp contDiff_fst).contDiffAt
      ((col_cd (h.c₂ y) j).comp contDiff_snd).contDiffAt).continuousAt

theorem strike_star (y : V 4) (ξ η : V 3) (i j : SymIx) :
    star (s.strike y ξ η i j) = s.strike y ξ η i j := by
  by_cases e : s.t.m₀ (Cyl.wrap y) = 0
  · rw [strike_zero e, star_zero]
  have w : s.strike (Cyl.wrap y) ξ η i j = _ := Cyl.tPer_wrap (h.strike_bounce ξ η i j) y
  rw [← w]
  have hc := h.strike_cont (Cyl.wrap y) i j
  have d : Dense ({0}ᶜ : Set (V 3)) := dense_compl_singleton _
  refine Set.EqOn.closure ?_ hc.star hc (d.prod d (ξ, η))
  rintro ⟨ξ, η⟩ ⟨hx, hy⟩
  change star (s.strike _ ξ η i j) = s.strike _ ξ η i j
  rw [h.strike_ray (subset_tsupport _ e) hx hy, star_smul, star_injectVec, star_trivial]

theorem m_real (a : ℝ) (x ξ η ζ : V 3) (k : SymIx) (i : SymIx × SymIx) :
    conj ((s.trio ρ).m a x ξ η ζ k i) = (s.trio ρ).m a x ξ η ζ k i := by
  rcases i with ⟨i, j⟩
  let y := tx a x
  change conj ((s.panel ρ y ξ η ζ).col (i, j) k) = (s.panel ρ y ξ η ζ).col (i, j) k
  rw [panel_col, pull_eq]
  have g (l) : conj (s.strike y ξ η i j l) = s.strike y ξ η i j l :=
    congrFun (h.strike_star y ξ η i j) l
  simp only [mulVec, dotProduct, transpose_apply, cm_apply, map_sum, map_mul, g, Complex.conj_ofReal]

omit h in
private theorem imaginary {D : ℝ × V 3 → Disp} {f : Gen} {a : ℝ} {x ξ : V 3}
    (g : Matches D f σ a x ξ) :
    conj (f a (x, ξ)) = -f a (x, ξ) := by
  have e : f a (x, ξ) = Complex.I * phase (D (a, x)) σ ξ :=
    by unfold Matches at g; have e := g.self_of_nhds; exact e
  rw [e, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

omit h in
private theorem imaginary_regularize (z : ℂ) (hz : conj z = -z) :
    conj (Triad.regularize z) = -Triad.regularize z := by
  rw [Triad.regularize, map_div₀, Complex.conj_ofReal, ← neg_div, Complex.conj_conj, hz, neg_neg]

theorem core_imaginary (a : ℝ) (x u v : V 3) (k : SymIx) (i : SymIx × SymIx) :
    conj ((s.trio ρ).core a x u v k i) = -(s.trio ρ).core a x u v k i := by
  rw [Triad.core]
  by_cases e : (s.trio ρ).m a x (v-u) u v = 0
  · rw [e, smul_zero, Matrix.zero_apply, map_zero, neg_zero]
  obtain ⟨f, g, w⟩ := h.sync (h.site (subset_tsupport _ e))
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, h.m_real, imaginary_regularize, neg_mul]
  rw [Triad.gap, map_sub, map_add, imaginary f, imaginary g, imaginary w, ← neg_add, ← neg_sub']

theorem m_time : Function.Periodic (s.trio ρ).m 1 :=
  fun a => funext fun x => funext fun ξ => funext fun η => funext fun ζ =>
    time_per (h.per ξ η ζ) x a

theorem core_per (u v : V 3) :
    TPer (fun y : V 4 => (s.trio ρ).core (y 0) (sp y) u v) := by
  let f (y : V 4) :=
    view s.u.g y (v-u) + view s.v.g y u - view (s.t.clock s.r ρ) y v
  have hf : TPer f := ((h.gu _).add (h.gv _)).sub (h.clock _)
  have hg (y : V 4) :
      (s.trio ρ).core (y 0) (sp y) u v =
        Triad.regularize (f y) • s.panel ρ y (v-u) u v := by
    rw [Triad.core, Triad.gap]
    simp only [trio, tx_sp]
    rfl
  intro y k
  beta_reduce
  rw [hg (y + grid k), hg y, hf y k]
  exact congrArg _ (h.per _ _ _ y k)

theorem core_time : Function.Periodic (s.trio ρ).core 1 := by
  intro a
  funext x u v
  simpa using time_per (h.core_per u v) x a

theorem vertex_time : Function.Periodic (s.trio ρ).vertex 1 := by
  intro a
  unfold Triad.vertex emit
  rw [h.m_time a]

theorem normal_time : Function.Periodic (s.trio ρ).normal 1 := by
  intro a
  unfold Triad.normal emit
  beta_reduce
  rw [h.core_time a]

end Stage.Regular

/-! ## Cases used below -/

namespace Terrain

abbrev bandPair (t : Terrain) (p q r : ℝ) (σ τ : Bool) : Stage :=
  ⟨t, p, q, r, t.slot p σ (p/p), t.slot q τ (q/p)⟩

abbrev diagPair (t : Terrain) (s : Slot) (p r : ℝ) : Stage :=
  ⟨t, p, p, r, s, s.mirror⟩

variable [Freq] {t : Hy Terrain} {p q r : Hy ℝ}

theorem Region.band_sound (h : Region b t) (hb : b ≤ subpow)
    (hp : High p) (hq : High q) (hr : High r) (ho : Ev (q ≤ p)) (σ τ : Bool) :
    Stage.Sound b σ τ (t.bandPair p q r σ τ) :=
  ⟨hb, h, hp, hq, hr, ho,
   h.tuned (high_bound hp) .rfl hp.pos hp.pos σ,
   h.tuned (high_bound hq) (.of_le (hq.pos.mono le_of_lt) ho) hq.pos hp.pos τ⟩

theorem Good.diag_sound [Later] (h : Good t) {s : Hy Slot} (hs : Slot.Good s t)
    (hr : High r) :
    Stage.Sound subpow true false (t.diagPair s Freq.N r) :=
  ⟨le_rfl, h.region, Freq.high, Freq.high, hr, .of_forall le_rfl, hs.tuned,
    hs.tuned.mirror (high_ne Freq.high)⟩

end Terrain

theorem Stage.Sound.soft [Freq] [Later] {s : Hy Stage} {σ τ : Bool} (h : Sound b σ τ s) :
    Sound subpow σ τ s :=
  ⟨le_rfl, h.land.good.region, h.hp, h.hq, h.hr, h.order, h.tunedU.mono h.budget, h.tunedV.mono h.budget⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division
