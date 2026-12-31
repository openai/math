module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit.OrbitReads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Saving periodic symbols

We use continuation by filtering (cf. ADS) for the annual checkpoint coat.
The filter, at the new widths with increasing moment order, is
part of the decoder; we need not ensure smooth representatives in
the state itself. We can use balanced continuous representatives
for lattice symmetry. We protect also against arbitrary data already
in the state: check continuity and periods and clamp values.

* First treat one complex signal as used in this coat. At **any**
  zoom with the stated readings, decoding gives fresh width control,
  accuracy on symbols with room to spare and preservation of
  periodicity.
* Lift to the whole coat and place in the compact iteration.
  No hypothesis on checks or derivative orders needed here:
  this works for the entire symbol (holomorphy in the sense of
  `Hol`), both upon saving it and upon restarting.
* In particular we give the encoder, decoder and state contribution,
  `Later`, `ClaspOut` and `ClaspSeal`. The input from programming
  *to this file* is `Scarf` — the allowance the encoder needs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Ultra Rotate

namespace Codec

structure Scale where
  time : ℝ
  mz : ℝ
  T : ℝ
  σ : ℝ
  cap : ℝ

/-- Readings needed to justify decoding. -/
structure Aligned [Zoom] (r : Hy Scale) (τ θ : K) (w p : ℝ) : Prop where
  time : Reads τ r.time
  mz : Reads θ r.mz
  time_pos : 0 < τ
  mz_pos : 0 < θ
  whole : Ev (∃ n : ℕ, (r.mz : ℝ) = n)
  unlim (c : ℝ) : Ev (c < r.T)
  moderate : Moderate r.T
  width : Ev (r.σ = stepR w)
  cost : Ev (r.cap = stepR p)

private def clamp (c : ℝ) (z : ℂ) := (|c| / max |c| ‖z‖) • z

private theorem continuous_clamp (c : ℝ) : Continuous (clamp c) := by
  by_cases hc : c = 0
  · have e : clamp c = fun _ => 0 := funext fun _ => by simp [clamp, hc]
    rw [e]
    exact continuous_const
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (lt_of_lt_of_le (abs_pos.mpr hc) (le_max_left ..)).ne')).smul continuous_id

private theorem clamp_bound (c : ℝ) (z : ℂ) : ‖clamp c z‖ ≤ |c| := by
  by_cases hc : c = 0
  · simp [clamp, hc]
  have h : 0 < max |c| ‖z‖ := lt_of_lt_of_le (abs_pos.mpr hc) (le_max_left ..)
  rw [clamp, norm_smul, Real.norm_of_nonneg (div_nonneg (abs_nonneg _) h.le)]
  refine le_trans (mul_le_mul_of_nonneg_left (le_max_right |c| _)
    (div_nonneg (abs_nonneg _) h.le)) ?_
  rw [div_mul_cancel₀ _ h.ne']

private theorem clamp_eq {c : ℝ} {z : ℂ} (h : ‖z‖ < |c|) : clamp c z = z := by
  rw [clamp, max_eq_left h.le, div_self (lt_of_le_of_lt (norm_nonneg _) h).ne', one_smul]

abbrev Payload := V 4 → ℂ

namespace Scale

private def lap (s t : ℝ) := ∃ n : ℤ, s * t / (2 * Real.pi) = n

variable (r : Scale)

private def Stable (f : Payload) :=
  ∀ t z, lap r.time t → lap r.mz z → ∀ x, f (Ax.shiftT t (Ax.rot z x)) = f x

open Classical in
private def screened (f : Payload) : Payload :=
  if Continuous f ∧ r.Stable f then clamp r.cap ∘ f else 0

private theorem screen (f : Payload) :
    Continuous (r.screened f) ∧ r.Stable (r.screened f) ∧
      ∀ x, ‖r.screened f x‖ ≤ |r.cap| := by
  rw [screened]
  split
  · rename_i h
    exact ⟨(continuous_clamp _).comp h.1, fun t z ht hz x =>
      congrArg (clamp r.cap) (h.2 t z ht hz x), fun _ => clamp_bound ..⟩
  · exact ⟨continuous_const, fun _ _ _ _ _ => rfl, fun _ => by simp⟩

def decode (f : Payload) : Payload :=
  filterRaw r.T (fun _ => r.σ) (r.screened f)

open scoped Matrix

private theorem stable [FilterTheory] (f : Payload) : r.Stable (r.decode f) := by
  intro t z ht hz x
  let Q : V 4 ≃ₗ[ℝ] V 4 := {
    (Ax.rotM z).mulVecLin with
    invFun := (Ax.rotM (-z)).mulVec
    left_inv := fun u => by
      change _ *ᵥ Ax.rotM z *ᵥ u = u
      rw [Matrix.mulVec_mulVec, ← Ax.rotM_add, neg_add_cancel, Ax.rotM_zero, Matrix.one_mulVec]
    right_inv := fun u => by
      change Ax.rotM z *ᵥ _ *ᵥ u = u
      rw [Matrix.mulVec_mulVec, ← Ax.rotM_add, add_neg_cancel, Ax.rotM_zero, Matrix.one_mulVec] }
  have h := r.screen f
  refine filterRaw_covariant r.T Q (LinearMap.id (R := ℝ) (M := ℂ)) ?_ h.1 h.1 ?_
  · intro u
    simp only [sq]
    change (Ax.rotM z *ᵥ u) ⬝ᵥ Ax.rotM z *ᵥ u = u ⬝ᵥ u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Ax.transpose_rotM, ← Ax.rotM_add, neg_add_cancel, Ax.rotM_zero, Matrix.one_mulVec]
  · intro u _
    change r.screened f (_ + r.σ • (Ax.rotM z *ᵥ u)) = r.screened f (x + r.σ • u)
    refine Eq.trans (congrArg (r.screened f) ?_) (h.2.1 t z ht hz _)
    rw [Ax.shiftT_eq_add_smul, Ax.shiftT_eq_add_smul, ← Ax.rotM_mulVec z (_ + _),
      Matrix.mulVec_add, Matrix.mulVec_smul, ← Ax.rotM_mulVec z x, add_right_comm]

end Scale

structure Signal [Zoom] (τ θ : K) (w p : ℝ) (g : K4 → KC) : Prop where
  uniform : UniformZ w g
  price (x) : Price p (g x)
  periodic (t z) : IntK (τ*t / (2*K.pi)) → IntK (θ*z / (2*K.pi)) → ∀ x,
    g ((Iso.az t z).pos x) = g x

variable [Zoom] {r : Hy Scale} {τ θ : K} {w p : ℝ}

private theorem decode_rate [FilterTheory] [TransferTheory]
    (a : Aligned r τ θ w p) (f : Hy Payload) :
    RateZ (r.decode f) (Set.univ : Set K4) p w := by
  apply boxRateZ_const_iff.mp
  refine filterRaw_boxRate a.moderate (a.width.mono fun h _ => h.symm ▸ stepR_pos _)
    (.of_forall (r.screen f).1) (fun _ => .of_ev_eq (a.width.mono Eq.symm)) ?_
  intro _ _ _ _ _ _
  refine Budget.Bound.trans (.of_abs_le ?_) (.of_ev_eq a.cost)
  exact .of_forall (by intro; rw [abs_norm]; exact (r.screen f).2.2 _)

variable {w₀ p₀ : ℝ} {g : K4 → KC}

private theorem accurate [FilterTheory]
    (a : Aligned r τ θ w p) (hw : w₀ < w) (hp : p < p₀)
    (s : Signal τ θ w₀ p₀ g)
    {f : Hy Payload} (m : ModelsOn g f Set.univ)
    (good : Ev (Continuous (f : Payload) ∧ r.Stable f)) :
    ModelsOn g (r.decode f) Set.univ := by
  have h : ModelsOn g (r.screened f) Set.univ := by
    intro x hx y hy
    have rd := m hx hy
    refine rd.congr ?_
    have hc : ‖f y‖ ≺[thin] r.cap := fun h =>
      stepR_thin_strict_iff.mpr hp <| (Budget.Bound.of_ev_eq (a.cost.mono Eq.symm)).trans <|
        h.trans (rd.price_norm_iff.mp (s.price _))
    filter_upwards [good, hc.strict.lt] with i hi hi'
    rw [abs_norm] at hi'
    rw [Scale.screened, ite_eq_left hi]
    exact (clamp_eq hi').symm
  have hw' : r.σ ≺[thin] stepR w₀ :=
    fun he => stepR_thin_strict_iff.mpr hw (he.trans (.of_ev_eq a.width))
  intro x _
  have hb : Hol g (box (fun _ => w₀) x) := by
    rw [box_const]
    exact s.uniform.hol x
  exact (h.mono (Set.subset_univ _)).filtered hb (.of_forall (r.screen f).1)
    a.unlim (σ := fun _ => r.σ) (fun _ => hw') mem_box_self

private theorem position (t z : K) (x : K4) :
    (Iso.az t z).pos x = AxK.shiftT t (AxK.rot z x) := by
  rw [Iso.pos_az]
  funext i
  fin_cases i <;> rfl

variable [AxK.Theory]
open Silo.Warden

/-- Any payload produces a signal. -/
theorem Aligned.decoded [FilterTheory] [TransferTheory]
    (a : Aligned r τ θ w p) (f : Hy Payload) :
    ∃ g, Signal τ θ w p g ∧ Models g (r.decode f) := by
  have h := decode_rate a f
  have m := h.tame.models_shadowZ (A := K4) (B := KC)
  refine ⟨_, ⟨?_, fun x => h.price_shadowZ (Set.mem_univ x), ?_⟩, m⟩
  · exact ⟨⟨_, m⟩, fun x => (h.mono (Set.subset_univ _)).hol_shadowZ⟩
  · intro t z ht hz x
    obtain ⟨tr, rt, et⟩ := Orbit.period_read a.time_pos.ne' a.time ht
    obtain ⟨zr, rz, ez⟩ := Orbit.period_read a.mz_pos.ne' a.mz hz
    rw [position]
    have hr := AxK.model_rot (Set.mem_univ _) (rz.pair (Reads.rep x))
    have hl := m (Set.mem_univ _) (AxK.model_shiftT (Set.mem_univ _) (rt.pair hr))
    refine (hl.congr ?_).uniq (m (Set.mem_univ _) (Reads.rep x))
    exact (et.and ez).mono fun e => r.stable f tr zr e.1 e.2 (rep x)

/-- With room on price and width, there is a payload for a given signal. -/
theorem Aligned.encoded [BalanceTheory] [FilterTheory]
    (a : Aligned r τ θ w p) (hw : w₀ < w) (hp : p < p₀)
    (s : Signal τ θ w₀ p₀ g) :
    ∃ f : Hy Payload, Models g (r.decode f) := by
  have shift (t) (ht : IntK (τ*t / (2*K.pi))) (x) : g (AxK.shiftT t x) = g x := by
    have h := s.periodic t 0 ht (by simp) x
    rwa [position, AxK.rot_zero] at h
  have rot (z) (hz : IntK (θ*z / (2*K.pi))) (x) : g (AxK.rot z x) = g x := by
    have h := s.periodic 0 z (by simp) hz x
    rwa [position, AxK.shiftT_zero] at h
  obtain ⟨u, mu, eu⟩ := BalanceTheory.scalar a.time_pos a.mz_pos a.time a.mz a.whole
    s.uniform.lifts.re (fun t ht x => congrArg KC.re (shift t ht x))
    (fun z hz x => congrArg KC.re (rot z hz x))
  obtain ⟨v, mv, ev⟩ := BalanceTheory.scalar a.time_pos a.mz_pos a.time a.mz a.whole
    s.uniform.lifts.im (fun t ht x => congrArg KC.im (shift t ht x))
    (fun z hz x => congrArg KC.im (rot z hz x))
  refine ⟨fun x => ⟨u x, v x⟩, accurate a hw hp s ?_ ?_⟩
  · exact fun _ hx _ hy => reads_kc_iff.mpr ⟨mu hx hy, mv hx hy⟩
  · filter_upwards [eu, ev] with i hu hv
    refine ⟨Complex.equivRealProdCLM.symm.continuous.comp (hu.1.prodMk hv.1), ?_⟩
    intro t z ht hz x
    exact congrArg₂ Complex.mk ((hu.2.1 t ht _).trans (hu.2.2 z hz x))
      ((hv.2.1 t ht _).trans (hv.2.2 z hz x))

end Codec

/-! ## Many independent fields -/

open Codec Silo Stage

section
variable [Zoom] {τ θ : K} {w p : ℝ}

private theorem zero_signal : Signal τ θ w p 0 :=
  ⟨⟨LiftsOn.const _, fun _ => Hol.const _⟩, fun _ => Price.zero, fun _ _ _ _ _ => rfl⟩

private theorem star_signal {g : K4 → KC} (h : Signal τ θ w p g) :
    Signal τ θ w p (fun x => star (g x)) :=
  ⟨⟨h.uniform.lifts.conj, fun x _ ha hm =>
    let k := h.uniform.hol x ha hm
    by simpa only [arc_kc_iff, ← starRingEnd_apply, KC.conj_re, KC.conj_im] using
       And.intro k.re k.im.neg⟩, fun x => (h.price x).conj,
    fun t z ht hz x => congrArg star (h.periodic t z ht hz x)⟩

end

variable [Request] [Design] [Forecast]

/-- Store only the positive sign. -/
abbrev Filet := Year.Cell → ℕ → Bool → Payload

private def twin (σ : Bool) {B : Type} [Star B] (x : B) :=
  if σ then star x else x

omit [Request] [Design] [Forecast] in
private theorem twin_toggle {B : Type} [InvolutiveStar B] (σ : Bool) (x : B) :
    star (twin σ x) = twin (!σ) x := by
  cases σ
  · rfl
  exact star_star _

open Classical in
private def base (m : Menu) (r : Scale) (f : Filet) (a : Year.Cell) (l : ℕ) (e : Bool) :
    Payload :=
  if Used m a l then r.decode (f a l e) else 0

private def recover (m : Menu) (r : Scale) (f : Filet) : Silo.Coat ℝ ℂ :=
  fun a l e σ q => twin σ (base m r f a l e q.2)

section
variable [Zoom] {m : Hy Menu} {r : Hy Scale} {s : Slip} {θ : K}

private abbrev Renders (k : Silo.Coat K KC) (g : Hy (Silo.Coat ℝ ℂ)) :=
  ∀ a, Pen.Ink.Renders (k a) (g a)

private theorem records {f : Hy Filet} {k : Silo.Coat K KC}
    (h : Silk s θ k)
    (b : ∀ a l e, Models (sample k a l e false) (base m r f a l e)) :
    Renders k (recover m r f) := by
  intro a l e σ q _ _ hq
  have hp := b a l e (Set.mem_univ _) hq.snd
  rw [h.flat _ _ _ _ q.1 q.2]
  cases σ
  · exact hp
  · have eq : sample k a l e true q.2 = _ := (h.conj a l e false q.2).symm
    rw [eq]
    exact hp.conj

private abbrev Calibrate (r : Hy Scale) (s : Slip) (θ : K) :=
  Aligned r s.time.inherited θ (s.x * c 90) (15.9 * s.year.p 0)

private abbrev Fires (s : Slip) (θ : K) :=
  Signal s.time.inherited θ (s.x * c 90) (15.9 * s.year.p 0)

private theorem base_model (menu : Ev (s.page = (m : Menu))) {f : Hy Filet}
    {a : Year.Cell} {l : ℕ} {e : Bool} {g : K4 → KC}
    (on : Used s.page a l → Models g (r.decode (f a l e)))
    (off : ¬ Used s.page a l → g = 0) :
    Models g (base m r f a l e) := by
  by_cases u : Used s.page a l
  · exact (on u).congr_raw (menu.mono (by intro i hi; rw [base, ← hi, ite_eq_left u]))
  · rw [off u]
    exact (ModelsOn.const Reads.zero).congr_raw (menu.mono (by
      intro i hi
      rw [base, ← hi, ite_eq_right u]
      rfl))

variable [AxK.Theory] [FilterTheory]

private theorem ingress [TransferTheory] (c : Calibrate r s θ)
    (menu : Ev (s.page = (m : Menu))) (f : Hy Filet) :
    ∃ k, Silk s θ k ∧ Renders k (recover m r f) := by
  have key (a l e) :
      ∃ g, Fires s θ g ∧ (¬ Used s.page a l → g = 0) ∧ Models g (base m r f a l e) := by
    by_cases u : Used s.page a l
    · obtain ⟨g, h, b⟩ := c.decoded (f a l e)
      have off (h : ¬ Used s.page a l) : g = 0 := (h u).elim
      exact ⟨g, h, off, base_model menu (fun _ => b) off⟩
    exact ⟨0, zero_signal, fun _ => rfl, base_model menu (fun h => (u h).elim) (fun _ => rfl)⟩
  choose g h off b using key
  let k : Silo.Coat K KC := fun a l e σ q => twin σ (g a l e q.2)
  have f' (a l e σ) : Fires s θ (sample k a l e σ) := by
    cases σ
    · exact h a l e
    exact star_signal (h a l e)
  have sp : Sparse s.year k := by
    intro a l nu
    funext e σ q
    change twin σ (g a l e q.2) = 0
    rw [off a l e nu]
    cases σ
    · rfl
    exact star_zero _
  have silk : Silk s θ k :=
    ⟨sp, by intros; rfl, fun a l e σ => (f' a l e σ).uniform,
      fun a l e σ => (f' a l e σ).price,
      fun _ _ _ _ _ => twin_toggle .., fun a l e σ => (f' a l e σ).periodic⟩
  exact ⟨k, silk, records silk b⟩

private theorem egress [Warden.BalanceTheory] (c : Calibrate r s θ)
    (menu : Ev (s.page = (m : Menu))) {k : Silo.Coat K KC} (satin : Satin s θ k) :
    ∃ f : Hy Filet, Renders k (recover m r f) := by
  have key (a l e) := c.encoded (width_margin s) (price_margin s) (g := sample k a l e false)
    ⟨satin.uniform .., satin.price a l e false, satin.periodic a l e false⟩
  choose f model using key
  refine ⟨fun a l e => f a l e, records satin.toSilk ?_⟩
  intro a l e
  refine base_model menu (fun _ => model a l e) ?_
  intro nu
  funext x
  unfold sample
  rw [satin.sparse a l nu]
  rfl

end

/-! ## Setting the scales -/

variable [Block] [Aperture] [Vista]

attribute [local instance] Scenario.calendar

theorem mz_spec [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Reads Scenario.hall.mz Scenario.point.hall.mz ∧ 0 < Scenario.hall.mz ∧
      Ev (∃ n : ℕ, Scenario.point.hall.mz = n) := by
  let x : Hy ℝ := Calendar.visit (h ^ (-3/2 : ℝ))
  let y : Hy ℝ := if Scenario.lane = .main then 1 else (⌈x⌉₊ : ℝ)
  change Reads (if Scenario.lane = .main then 1 else K.of y) y ∧
    0 < (if Scenario.lane = .main then 1 else K.of y) ∧ Ev (∃ n : ℕ, y = n)
  unfold y
  by_cases l : Scenario.lane = .main
  · simp only [l, ite_true]
    exact ⟨Reads.one, zero_lt_one, .of_forall ⟨1, (Nat.cast_one).symm⟩⟩
  simp only [ite_eq_right l]
  obtain ⟨r, t⟩ := (Calendar.read_power (s 400)).2.read_rpow
    (Calendar.read_power (s 400)).1 (-3/2)
  change Reads (K.of x) x at r
  have m : Moderate (fun [_] => (⌈x⌉₊ : ℝ)) := by
    apply (r.moderate.add (Moderate.const 1)).of_bound
    apply Budget.Bound.of_abs_le
    filter_upwards [Reads.zero.ev_lt r t.pos] with _ p
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans (Nat.ceil_lt_add_one p.le).le (le_abs_self _)
  exact ⟨m.reads, t.pos.trans_le (r.le m.reads (.of_forall (Nat.le_ceil _))), .of_forall ⟨_, rfl⟩⟩

variable [Bell] [AlmanacTables]

private def scaleAt (p : Input) : Scale where
  time := p.almanac.time.inherited
  mz := p.hall.mz
  T := p.mark.X
  σ := (p.mark.X⁻¹) ^ c 90
  cap := (p.mark.F⁻¹ ^ p.mark.page.v 234.5) ^ (15.9 : ℝ)

private abbrev Sane [Zoom] (p : Hy Input) (s : Slip) (θ : K) :=
  Calibrate (scaleAt p) s θ ∧ Ev (s.page = p.mark.page)

section
open Calendar

variable [Forecast.Ready] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

private theorem sane {i : ℤ} (hi : Run i) :
    Sane (Scenario.point.shift i) (slip i) Scenario.hall.mz := by
  let z : Hy Mark := Desk.here.shift i
  have X : Ev (z.X = stepR (-(slip i).x)) := Desk.X_shift i
  have F : Ev (z.F = stepR (-(slip i).f)) := by rw [f_eq]; exact Desk.F_shift i
  have e : Ev (z.page = (slip i).page) := Desk.page_shift i
  have eq [UIdx] (q : ℝ) (n : ℕ) : (stepR (-q))⁻¹ ^ n = stepR (q * n) := by
    rw [stepR_neg, inv_inv, stepR_eq, stepR_eq, Real.rpow_mul_natCast Zoom.pos.le]
  refine ⟨⟨(link i).time.inherited, mz_spec.1, (train hi).inherited_pos, mz_spec.2.1,
    mz_spec.2.2, ?_, (moderate_stepR _).congr (X.mono Eq.symm), ?_, ?_⟩, e.mono Eq.symm⟩
  · intro c
    have h : c ≺[thin] stepR (-(slip i).x) :=
      fun b => stepR_thin_strict_iff.mpr (neg_neg_of_pos (slip i).pos)
        ((b.trans (.const _)).trans (.of_ev_eq (.of_forall stepR_zero.symm)))
    change Ev (c < z.X)
    filter_upwards [X, h.strict.lt] with _ x l
    rw [abs_of_pos (stepR_pos _)] at l
    rw [x]
    exact (le_abs_self c).trans_lt l
  · change Ev (z.X⁻¹ ^ c 90 = _)
    filter_upwards [X] with _ x
    rw [x, eq]
  · change Ev ((z.F⁻¹ ^ z.page.v 234.5) ^ (15.9 : ℝ) = _)
    filter_upwards [F, e] with _ f p
    rw [f, p, eq, mul_comm 15.9, value_p, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le]

private theorem sane_today :
    Sane Scenario.point (slip 0) Scenario.hall.mz := by
  simpa only [Input.shift, Mark.shift_zero] using sane today
end

/-! ## Checkpoint decoder -/

/-- Bus port on the checkpoint state. -/
abbrev port := 5960000

private def fetch (p : Input) (b : Bus) :=
  recover p.mark.page (scaleAt p) (b.get port)

@[instance_reducible] def makeStore : CoatStore :=
  ⟨fetch⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Coat.makeStore

variable [Script] [Cast]

section
attribute [local instance] makeStore

private theorem can_open [AxK.Theory] [FilterTheory] [TransferTheory] [Forecast.Ready]
    [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ k, Silk (Calendar.slip 0) Scenario.hall.mz k ∧
      Renders k (CoatStore.coat Scenario.point Hand.old) :=
  ingress sane_today.1 sane_today.2 (Hand.old.get port)

@[instance_reducible] def makeLater
    [AxK.Theory] [FilterTheory] [TransferTheory] [Forecast.Ready] : Later where
  f := can_open.choose
  silk := can_open.choose_spec.1
  renders := can_open.choose_spec.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Coat.makeLater

end

/-! ## Checkpoint encoder -/

variable [OutCoat]

/-- Preparing a payload for next year. -/
class Wrap [CoatStore] where
  data [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Hy Filet
  save [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (b : Hy Bus)
    (h : ∀ [UIdx], b.port port = Bus.Packet.of (data : Filet)) (a : Year.Cell) :
    Pen.Ink.Renders (OutCoat.f a) (CoatStore.coat Scenario.point.next b a)

section
attribute [local instance] makeStore
variable [AxK.Theory] [FilterTheory] [Warden.BalanceTheory] [Forecast.Ready] [Scarf]

private theorem can_save [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ f : Hy Filet, ∀ b : Hy Bus, (∀ [UIdx], b.port port = Bus.Packet.of (f : Filet)) →
      Renders OutCoat.f (CoatStore.coat Scenario.point.next b) := by
  have s := sane Calendar.today.next
  obtain ⟨f, hf⟩ := egress s.1 s.2 Scarf.satin
  refine ⟨f, fun b hb => ?_⟩
  have eq : @f = (fun [UIdx] => b.get port) := by
    funext i
    exact (Bus.get_eq hb).symm
  rw [eq] at hf
  exact hf

@[instance_reducible] def makeWrap : Wrap where
  data := can_save.choose
  save := can_save.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Coat.makeWrap

end

theorem makeClaspOut [Geo.Widget] [Relay.Press] [T.Disk.Engine] [RSky.Lamp] [NomNext] [Scarf] :
    ClaspOut where
  pre := Silk.pre Scarf.satin.toSilk _

variable [CoatStore] [Wrap]
stage_state 5960000 Wrap.data

omit [Bell] [AlmanacTables] in
theorem makeClaspSeal [Relay.Press] [T.Disk.Engine] [Written] [Wrap.data.Packed] :
    ClaspSeal where
  ink i _ := Wrap.save _ Wrap.data.Packed.eqn i

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Coat.makeClaspOut SmoothBranching.ADS.Ext.D.Coat.makeClaspSeal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat
