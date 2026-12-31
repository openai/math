module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.Scores
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.MessageCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.ParaQuiet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Mode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestAPI

-- internal

/-!
# Spatial smoothing of the cusp para residual [V] F3

Proof strategy: use suppression for the *local differential* operator,
through a number of positive derivatives. At these levels the
para-minus-true operator is a smoothing error. At a much higher level,
crude estimates are available on the para operator.

To interpolate the suppression to high order we organize by output
frequency rather than shell: at frequency ν, split the profile
schedule into deep and shallow parts, cutting at a depth slightly above
1/ν. On deep parts the local suppression and para-minus-true estimate
suffice; on shallow the cusp is simply very smooth compared to ν.

Final theorems: `Score.has`, `Score.cAt`, `Bounds.sym`. All estimates
include fixed finite numbers of derivatives in time and parameters.
Here we do the interpolation, using
field estimates (ParaBase) and local suppression (ParaQuiet).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Torus ER Filter Topology Gauge

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

-- begin internal

section
open scoped Dominance Price

open Set Cyl Wedge Wave
open scoped Real

variable {c : Config} {lab : Bool} {G : Gauge} {k : ℕ∞} {M : Mask ι} {s : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℋ P} {cap : ℋ (ι → ℝ)} {t : ℋ ℝ} {a : ℋ ℝ}

/-! ## Data for para residuals on a slice -/

/-- Periodic Sobolev representatives for `(u, ∂₀u, ∂₀²u)` on a slice. -/
abbrev Board (s : ℝ) :=
  Fld 3 s (Ten ℝ) × Fld 3 s (Ten ℝ) × Fld 3 s (Ten ℝ)

/-- Agreeing with the field on a neighborhood of the cell. -/
def FitsBoard (y : Board s) (f : TenF) (t : ℝ) : Prop :=
  ∀ x : X 3, ‖x‖ ≤ π + 1 →
    y.1.val x = f (X.cons t x) ∧
    y.2.1.val x = pd 0 f (X.cons t x) ∧
    y.2.2.val x = pds [0, 0] f (X.cons t x)

/-- Differentiate in time; identify representatives on that same neighborhood
using spatial evaluation CLM. -/
lemma Facet.time {f : ℋ (P → TenF)} (hs : 5 ≤ s)
    (hd : Ev (∀ᶠ q in 𝓝 (p, t), ∀ x, DifferentiableAt ℝ (f q.1) (X.cons q.2 x)))
    (hf : Facet G (k + 1) s (fun q => slice (f q.1) q.2) (p, t) (Sum.elim cap 1) a M.left) :
    Facet G k s (fun q => slice (pd 0 (f q.1)) q.2) (p, t) (Sum.elim cap 1) a M.left := by
  obtain ⟨u, hu, e⟩ := hf
  have hr := hu.pd_fiber () le_rfl
  simp only [Pi.one_apply, mul_one] at hr
  refine ⟨_, hr, ?_⟩
  evt [e, hd, hu.uc.ev_one le_add_self] with e hd g
  filter_upwards [e.eventually_nhds, hd, g.ev_nat] with q e d g x hx
  have hg : DifferentiableAt ℝ (fun z => u (q.1, z)) q.2 :=
    g.diff1.comp q.2 ((differentiableAt_const q.1).prodMk differentiableAt_id)
  rw [← Fld.eval_apply (by push_cast; linarith only [hs]), ← pd_clm _ _ hg, pd_real]
  refine ((hasDerivAt_slice (d x)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually e] with z hz
  exact hz x hx

lemma Facet.board {f : ℋ (P → TenF)} (hs : 5 ≤ s)
    (hd : Ev (∀ᶠ q in 𝓝 (p, t), ∀ x, CAt 2 (f q.1) (X.cons q.2 x)))
    (hf : Facet G (k + 1 + 1) s (fun q => slice (f q.1) q.2) (p, t) (Sum.elim cap 1) a M.left) :
    ∃ y : ℋ (P × ℝ → Board s), G.Sym k y (p, t) (Sum.elim cap 1) a M.left ∧
      Ev (∀ᶠ q in 𝓝 (p, t), FitsBoard (y q) (f q.1) q.2) := by
  have h₁ := hf.time hs (hd.mono fun g => g.mono fun _ h x => (h x).diff (by decide))
  have h₂ := h₁.time (f := fun q => pd 0 (f q)) hs
    (hd.mono fun g => g.mono fun _ h x => ((h x).pd _ (by decide)).diff1)
  obtain ⟨u, hu, a⟩ := hf
  obtain ⟨v, hv, b⟩ := h₁
  obtain ⟨w, hw, c⟩ := h₂
  refine ⟨_, (hu.lower (le_self_add.trans le_self_add)).prodMk ((hv.lower le_self_add).prodMk hw), ?_⟩
  evt [a, b, c] with a b c
  filter_upwards [a, b, c] with q a b c x hx using ⟨a x hx, b x hx, c x hx⟩

lemma fcr_cell {f g : X 3 → Ten ℝ} (h : ∀ x, ‖x‖ ≤ π → f x = g x) :
    fcrPi f = fcrPi g := by
  funext i
  apply fc_congr
  exact ae_μ_iff.mpr (Eventually.of_forall fun x hx => by simp only [h x (norm_le_of_mem_cube hx)])

/-- State in Fourier space (allow for one-order loss on velocity). -/
def onset : Board s →L[ℝ] (Y IdS).Space s :=
  (Y.pair (t := s) (by linarith)).restrictScalars ℝ ∘L
    (fcrPiCLM ∘L .fst _ _ _).prod (fcrPiCLM ∘L .fst _ _ _ ∘L .snd _ _ _)

/-- Acceleration in Fourier space. -/
def accel : Board s →L[ℝ] (Wave.Acc IdS).Space (s - 2) :=
  fcrPiCLM ∘L Fld.lower (by linarith) ∘L .snd _ _ _ ∘L .snd _ _ _

lemma margin {x : X 3} (hx : ‖x‖ ≤ π) : ‖x‖ < π + 1 := lt_add_of_le_of_pos hx zero_lt_one

namespace FitsBoard

variable {y : Board s} {f : TenF} {t : ℝ} (h : FitsBoard y f t)
include h

lemma onset_val : (onset y).val = ofRealFields (slice f t) (slice (pd 0 f) t) :=
  Prod.ext (fcr_cell fun x hx => (h x (margin hx).le).1)
    (fcr_cell fun x hx => (h x (margin hx).le).2.1)

lemma accel_val : (accel y).val = fcrPi (slice (pds [0, 0] f) t) :=
  fcr_cell fun x hx => (h x (margin hx).le).2.2

lemma add {w : Board s} {g : TenF} (hg : FitsBoard w g t)
    (hf : ∀ x, CAt 2 f (X.cons t x)) (hg' : ∀ x, CAt 2 g (X.cons t x)) :
    FitsBoard (y + w) (f + g) t := by
  intro x hx
  obtain ⟨a, b, c⟩ := h x hx
  obtain ⟨a', b', c'⟩ := hg x hx
  simp only [Prod.fst_add, Prod.snd_add, Fld.add_apply, a, b, c, a', b', c']
  exact ⟨rfl, (pd_add _ ((hf x).diff (by decide)) ((hg' x).diff (by decide))).symm,
    (pds_add [0, 0] (hf x) (hg' x)).symm⟩

end FitsBoard

/-- On the cube the spatialized acceleration is the local acceleration. -/
lemma FitsBoard.acc_cell {f : TenF} {y : Board s} {t : ℝ} {x : X 3}
    (h : FitsBoard y f t) (hx : ‖x‖ ≤ π)
    (hf : CAt 2 f (X.cons t x)) (A : Coeff IdS) :
    let u : YData (Ten ℝ) := (y.1.val, y.2.1.val)
    A.rhs (u.slots x) = A.acc f (X.cons t x) := by
  intro u
  have e : ∀ᶠ z in 𝓝 x, ‖z‖ ≤ π + 1 := continuous_norm.continuousAt.eventually (ge_mem_nhds (margin hx))
  have hv : u.1 =ᶠ[𝓝 x] (ydata f t).1 := e.mono fun z hz => (h z hz).1
  have hw : u.2 =ᶠ[𝓝 x] (ydata f t).2 := e.mono fun z hz => (h z hz).2.1
  change A.spatial u x = _
  rw [← Coeff.spatial_ydata _ hf]
  unfold Coeff.spatial
  rw [WP.spatial_congr _ hv hw, YData.jet_congr hv hw.self_of_nhds]

/-- The acceleration RHS with no paraproduct (`raw` mode) recovers the
actual acceleration minus the local differential residual. -/
lemma FitsBoard.raw {f : TenF} {y : Board 5} {t : ℝ} {A : LinearEq IdS} {r : Fld 3 s (Ten ℝ)}
    (h : FitsBoard y f t) (hs : 5 ≤ s) (ha : Has 5 (slice A t))
    (hf : ∀ x, CAt 2 f (X.cons t x))
    (hr : ∀ x, ‖x‖ ≤ π + 1 → r.val x = op A f (X.cons t x)) :
    Mode.raw.acc (slice A t) (onset y).val = (accel y).val - (fcrPiCLM r).val := by
  let u : YData (Ten ℝ) := (y.1.val, y.2.1.val)
  have hy := (onset y).property
  have e : (onset y).val.phys = u :=
    YData.phys_realState (p := u) y.1.has (y.2.1.has.lower (by norm_num)) (by norm_num)
  have he := Mode.raw_acc ha hy
  rw [← State.realState_phys hy (by norm_num), e] at he
  refine he.trans ?_
  change _ = (fcrPiCLM y.2.2).val - (fcrPiCLM (Fld.lower hs r)).val
  rw [← HScale.Space.val_sub, ← map_sub]
  refine fcr_cell (g := (y.2.2 - Fld.lower hs r).val) fun x hx => ?_
  have hx' := (margin hx).le
  rw [h.acc_cell hx (hf x), Fld.sub_apply, (h x hx').2.2]
  change _ = _ - r.val x
  rw [hr x hx', op, sub_sub_cancel]
  rfl

variable {co : ℋ (ConeCover 3)} {j : ℋ ℕ}

/-! ## Sobolev estimates for residuals -/

section

variable {F H : Type} [NormedAddCommGroup F] [NormedAddCommGroup H]
  [NormedSpace ℝ F] [NormedSpace ℝ H]

/-- Apply either of the bilinear estimates: the family of operations
acts between Sobolev spaces, with cost-controlled norm. -/
lemma sym_cross {cost : ConeCover 3 → ℕ → ℕ → ℝ}
    {V : Type} {val : H → V} {op : ConeCover 3 → ℕ → E → F → V}
    (h : ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ c j, ∃ D : E →L[ℝ] F →L[ℝ] H,
      ‖D‖ ≤ C * cost c j n ^ n ∧ ∀ u y, val (D u y) = op c j u y)
    (hc : ∀ n, G.Dom (cost co j n) 1)
    {u : ℋ (P → E)} {y : ℋ (P → F)}
    (hu : G.Sym k u p cap 1 M) (hy : G.Sym k y p cap a M) :
    ∃ z : ℋ (P → H), G.Sym k z p cap a M ∧
      Ev (∀ q, val (z q) = op co j (u q) (y q)) := by
  obtain ⟨n, C, _, h⟩ := h
  obtain ⟨D, hd⟩ := Ev.exists_iff.mp (Ev.all (h co j))
  refine ⟨fun q => D (u q) (y q), ?_, hd.mono fun h q => h.2 _ _⟩
  have h₀ : G.Sym k (fun _ => D) p cap 1 M :=
    Sym.const (by dominance only [hc n, hd.mono And.left])
  simpa only [one_mul] using (h₀.eval hu).eval hy

end

/-- Bounded paraproduct costs. -/
def Modest (G : Gauge) (co : ℋ (ConeCover 3)) (j : ℋ ℕ) : Prop :=
  ∀ n, G.Dom ((Mode.para co j).cost n) 1

lemma Modest.cover (h : Modest G co j) (n : ℕ) : G.Dom (co.cost n) 1 := by
  refine (h n).mono_left ?_
  evt []
  simp only [Mode.cost, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _)
    ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_abs_self _))

/-- Direct representation of the residual. -/
lemma FitsBoard.ps {b : Chorus c} {t L : ℝ} {co : ConeCover 3} {j : ℕ}
    {y : Board s} {u : Fld 3 5 (Coeff IdS)} {z : (Wave.Acc IdS).Space (s - 2)}
    (h : FitsBoard y (b.field lab L) t) (hu : u.val = slice b.A t)
    (hd : z.val = (Mode.para co j).acc u.val (onset y).val) :
    b.PS lab L co j t = (accel y - z).val := by
  rw [HScale.Space.val_sub, h.accel_val, hd, h.onset_val, hu]
  rfl

/-- Deep schedule representation: `PS` is local differential
residual minus para defect of acceleration. -/
lemma FitsBoard.ps_error {b : Chorus c} {L t : ℝ} {co : ConeCover 3} {j : ℕ}
    {y : Board 5} {u : Fld 3 1000000 (Coeff IdS)} {z : (Wave.Acc IdS).Space 500000}
    {r : Fld 3 500000 (Ten ℝ)}
    (h : FitsBoard y (b.field lab L) t) (hu : u.val = slice b.A t)
    (hd : z.val = (Mode.para co j).acc u.val (onset y).val -
      Mode.raw.acc u.val (onset y).val)
    (hf : ∀ x, CAt 2 (b.field lab L) (X.cons t x))
    (hr : ∀ x, ‖x‖ ≤ π + 1 → r.val x = op b.A (b.field lab L) (X.cons t x)) :
    b.PS lab L co j t = (fcrPiCLM r - z).val := by
  rw [HScale.Space.val_sub, hd, hu, h.raw (by norm_num)
    (hu ▸ u.has.lower (by norm_num)) hf hr, h.accel_val, h.onset_val]
  simp only [PS]
  abel

omit [Axes P ι] in
/-- Additivity, for splitting into deep and shallow schedules. -/
lemma Score.split_ps {b : P → Chorus c} {L t : ℝ} {p : P}
    (g : Score lab L b p t) (co : ConeCover 3) (j : ℕ) (I : Set ℤ)
    {u : Fld 3 5 (Coeff IdS)} (eu : u.val = slice (b p).A t)
    {x y : Board 5}
    (hx : FitsBoard x ((mute I (b p)).field lab L) t)
    (hy : FitsBoard y ((mute Iᶜ (b p)).field lab L) t) :
    (b p).PS lab L co j t =
      (mute I (b p)).PS lab L co j t + (mute Iᶜ (b p)).PS lab L co j t := by
  have hz : FitsBoard (x + y) ((b p).field lab L) t := by
    rw [g.split I]
    exact hx.add hy (fun _ => (g.muted I).field_reg rfl lab)
      (fun _ => (g.muted Iᶜ).field_reg rfl lab)
  obtain ⟨d, hd⟩ : ∃ d : (Y IdS).Space 5 →L[ℝ] (Wave.Acc IdS).Space (5 - 2),
      ∀ v, (d v).val = (Mode.para co j).acc u.val v.val := by
    obtain ⟨_, _, _, h⟩ := Mode.clm_para IdS 5
    obtain ⟨D, _, ed⟩ := h co j
    exact ⟨_, ed u⟩
  rw [hz.ps eu (hd _), hx.ps eu (hd _), hy.ps eu (hd _), map_add, map_add, map_add,
    add_sub_add_comm, HScale.Space.val_add]

/-- Residual estimate on some Sobolev level (to be used to
estimate a Fourier mode). -/
def Record (G : Gauge) (lab : Bool) (L : ℋ ℝ) (b : ℋ (P → Chorus c)) (co : ℋ (ConeCover 3)) (j : ℋ ℕ)
    (p : ℋ P) (t : ℋ ℝ) (cap : ℋ (ι → ℝ)) (M : Mask ι) (s : ℝ) (a : ℋ ℝ) : Prop :=
  ∃ f : ℋ (P × ℝ → (Wave.Acc IdS).Space s), G.Sym 1000 f (p, t) (Sum.elim cap 1) a M.left ∧
    Ev (∀ᶠ q in 𝓝 (p, t), (b q.1).PS lab L co j q.2 = (f q).val)

namespace Bounds

variable [Fintype ι]
  {b : ℋ (P → Chorus c)} {L : ℋ ℝ} {B : ℋ (Set (X 3))} {S S' μ : ℋ ℝ}
  (h : Bounds G lab L b p t B cap M a S)
include h

omit [Fintype ι] in
lemma field_reg :
    Ev (∀ᶠ q in 𝓝 (p, t), ∀ x, CAt 2 ((b q.1).field lab L) (X.cons q.2 x)) := by
  evt [h.score] with g
  exact g.near.mono fun _ g x => g.field_reg rfl lab

/-- Message estimates give Sobolev estimates including acceleration. -/
lemma board {l : ℕ} (hs : 5 ≤ s) (hl : s ≤ l)
    (hh : Heard G (1002 + l : ℕ) L b p t cap S' M) :
    ∃ y : ℋ (P × ℝ → Board s), G.Sym 1000 y (p, t) (Sum.elim cap 1) (a * S') M.left ∧
      Ev (∀ᶠ q in 𝓝 (p, t), FitsBoard (y q) ((b q.1).field lab L) q.2) := by
  push_cast at hh
  refine Facet.board (f := fun q : P => (b q).field lab L) hs h.field_reg
    (h.field_facet (by price only [hs, hl]) hl ?_ hh)
  norm_cast; price only [h.room]

variable (hc : Modest G co j)
include hc

/-- Direct estimate in terms of messages (used at low regularity unrestrictedly;
also at very high regularity for shallow schedules). `clm_para` only needs
coefficients at level 5. -/
lemma record {l : ℕ} (hs : 5 ≤ s) (hl : s ≤ l)
    (hh : Heard G (1002 + l : ℕ) L b p t cap S' M) :
    Record G lab L b co j p t cap M (s - 2) (a * S') := by
  obtain ⟨y, hy, ey⟩ := h.board hs hl hh
  obtain ⟨u, hu, eu⟩ := h.coeff_facet (s := 5) (by norm_num)
  obtain ⟨z, hz, ed⟩ := sym_cross (Mode.clm_para IdS s) hc hu (hy.clm onset)
  refine ⟨_, (hy.clm accel).sub hz, ?_⟩
  evt [ey, eu, ed] with ey eu ed
  filter_upwards [ey, eu] with q ey eu using ey.ps eu (ed q)

/-- Here pay a lot for coefficients, to use the smoothing on the para defect.
Level 5 on the field is enough, besides local suppression. -/
lemma deep (hb : Deep b L p t μ) (hm : ¬ G.Dom (1 : ℋ ℝ) μ) :
    Record G lab L b co j p t cap M 500000 (a * (S * μ ^ ((c.r : ℝ) - 10000))) := by
  obtain ⟨y, hy, ey⟩ := h.board le_rfl (l := 5) (by norm_num) (h.heard_deep hb (by decide))
  obtain ⟨u, hu, eu⟩ := h.coeff_facet le_rfl
  obtain ⟨z, hz, ed⟩ := sym_cross (co := co) (j := j)
    (Mode.clm_rem IdS 1000000 5 500000 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    hc.cover hu (hy.clm onset)
  obtain ⟨r, hr, er⟩ := h.quiet_facet hb hm
  refine ⟨_, (hr.clm fcrPiCLM).sub hz, ?_⟩
  evt [ey, eu, ed, er, h.field_reg] with ey eu ed er g
  filter_upwards [ey, eu, g, er] with q ey eu g er using ey.ps_error eu (ed q) g er

omit hc in
lemma heard_low : Heard G (1002 + 5 : ℕ) L b p t cap S M :=
  h.heard (by price only [h.room])

lemma low : Record G lab L b co j p t cap M (5 - 2) (a * S) :=
  h.record hc le_rfl (l := 5) (by norm_num) h.heard_low

lemma shallow (hb : Shallow b L p t μ) :
    Record G lab L b co j p t cap M (2 * c.r) (a * (S * μ ^ (-(c.r : ℝ) - 3000))) := by
  rw [← add_sub_cancel_right (2 * (c.r : ℝ)) 2]
  exact h.record hc (l := 2 * c.r + 2) (by price only [h.room]) (by simp)
    (h.heard_shallow hb (by omega))

omit hc in
lemma split (I : ℋ (Set ℤ)) :
    Ev (∀ᶠ q in 𝓝 (p, t), (b q.1).PS lab L co j q.2 =
      (mute I (b q.1)).PS lab L co j q.2 + (mute Iᶜ (b q.1)).PS lab L co j q.2) := by
  obtain ⟨u, _, eu⟩ := h.coeff_facet (s := 5) (by norm_num)
  have part (I : ℋ (Set ℤ)) := (h.muted I).board le_rfl (l := 5) (by norm_num) (h.muted I).heard_low
  obtain ⟨x, _, hx⟩ := part I
  obtain ⟨y, _, hy⟩ := part Iᶜ
  evt [h.score, eu, hx, hy] with g eu hx hy
  filter_upwards [g.near, eu, hx, hy] with q g eu hx hy using g.split_ps co j I eu hx hy

end Bounds

/-! ## Single frequencies -/

abbrev Shelf := Wave.Acc IdS

lemma sym_coord {f : ℋ (P → Shelf.Space s)} (hf : G.Sym k f p cap a M)
    (i : ℋ Shelf.Idx) :
    G.Sym k (fun q => Shelf.read (f q).val i) p cap (Shelf.w i ^ (-s) * a) M := by
  let D : ℋ (Shelf.Space s →L[ℝ] ℂ) := (Shelf.coord s i).restrictScalars ℝ
  have hd : G.Dom D (Shelf.w i ^ (-s)) := by
    refine Dom.of_le ?_
    evt []
    have hw := Real.rpow_pos_of_pos (Shelf.w_pos i) (-s)
    rw [abs_of_pos hw]
    exact D.opNorm_le_bound hw.le (fun x => x.bd.coord_le i)
  have g : G.Sym k (fun _ => D) p cap (Shelf.w i ^ (-s)) M := Sym.const hd
  exact g.eval hf

variable {b : ℋ (P → Chorus c)} {L : ℋ ℝ}

lemma Record.note (h : Record G lab L b co j p t cap M s a) (i : ℋ Shelf.Idx) :
    G.Sym 1000 (fun q => Shelf.read ((b q.1).PS lab L co j q.2) i) (p, t)
      (Sum.elim cap 1) (Shelf.w i ^ (-s) * a) M.left := by
  obtain ⟨f, hf, e⟩ := h
  refine (sym_coord hf i).congr ?_
  evt [e] with e
  filter_upwards [e] with q e; rw [e]

namespace Bounds

variable [Fintype ι] {B : ℋ (Set (X 3))} {S : ℋ ℝ}
  (h : Bounds G lab L b p t B cap M a S)
  (hc : Modest G co j)
include h hc

/-- Decay at each frequency: for high frequencies, split at depth μ a
little above inverse frequency. The two terms use complementary Sobolev estimates
(`deep`, `shallow`) and both estimates yield the desired decay. -/
lemma note (i : ℋ Shelf.Idx) :
    G.Sym 1000 (fun q => Shelf.read ((b q.1).PS lab L co j q.2) i) (p, t)
      (Sum.elim cap 1) (a * S * Shelf.w i ^ (-(c.r : ℝ) - 30000)) M.left := by
  have hν : Ev (1 ≤ Shelf.w i) := Ev.all (Shelf.one_le i)
  by_cases lo : G.Dom (Shelf.w i) 1
  · refine ((h.low hc).note i).mono ?_
    dominance only [lo, hν]
  obtain ⟨r, rpos, rs, req⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * c.r = c.r - 100000 :=
    ⟨(c.r - 100000) / c.r, by price only [h.room]⟩
  let μ : ℋ ℝ := Shelf.w i ^ (-r)
  have hp : Ev (0 < μ) := Ev.all (Real.rpow_pos_of_pos (Shelf.w_pos i) _)
  have hs : Ev (μ ≤ 1) :=
    Ev.all (Real.rpow_le_one_of_one_le_of_nonpos (Shelf.one_le i) (neg_nonpos.mpr rpos.le))
  have hm : ¬ G.Dom (1 : ℋ ℝ) μ := by unfold μ; dominance only [lo, rpos, hν]
  obtain ⟨I, d, s⟩ := separate b L p t hp hs
  have hd := ((h.muted I).deep hc d hm).note i
  have hs := ((h.muted Iᶜ).shallow hc s).note i
  refine ((hd.mono ?_).add (hs.mono ?_)).congr ?_
  · unfold μ; dominance only [req, rs, hν]
  · unfold μ; dominance only [req, rs, hν]
  · evt [h.split I (co := co) (j := j)] with e
    filter_upwards [e] with q e; rw [e, Shelf.read_add]; rfl

end Bounds

/-! ## Summing modes -/

/-- Spend some decay on absolute summability. -/
def taper (i : Shelf.Idx) := Shelf.w i ^ (-(10000 : ℝ))

lemma taper_pos (i : Shelf.Idx) : 0 < taper i := Real.rpow_pos_of_pos (Shelf.w_pos i) _

lemma taper_sum : Summable taper :=
  (summable_prod_of_nonneg (f := fun i : IdS × Z 3 => taper i) (fun i => (taper_pos i).le)).mpr
    ⟨fun _ => summable_wt (by norm_num), (hasSum_fintype _).summable⟩

def layer (s : ℝ) (i : Shelf.Idx) (x : IdS → D 3) : Shelf.Space s :=
  Shelf.read x i • Shelf.basisSpace s i

set_option backward.isDefEq.respectTransparency.types false in
lemma Bounds.layer_sym [Fintype ι] {B : ℋ (Set (X 3))} {S : ℋ ℝ}
    (h : Bounds G lab L b p t B cap M a S) (hc : Modest G co j)
    (hs : s ≤ c.r + 20000) (i : ℋ Shelf.Idx) :
    G.Sym 1000 (fun q => layer s i ((b q.1).PS lab L co j q.2)) (p, t)
      (Sum.elim cap 1) (a * S * taper i) M.left := by
  have hd : G.Dom (Shelf.basisSpace s i) (Shelf.w i ^ s) := Dom.of_le (Ev.all
    ((Shelf.solid_basis s i).norm_le.trans (le_abs_self _)))
  refine ((h.note hc i).smul (Sym.const hd)).mono ?_
  unfold taper
  dominance only [hs, show Ev (1 ≤ Shelf.w i) from Ev.all (Shelf.one_le i)]

set_option backward.isDefEq.respectTransparency.types false in
/-- A sum, if it exists, represents the target. -/
lemma sum_layers {x : IdS → D 3} {y : Shelf.Space s}
    (h : HasSum (fun i => layer s i x) y) :
    Shelf.Has s x ∧ Shelf.pack s x = y := by
  have he : y.val = x := by
    refine Shelf.read_injective (funext fun i => ?_)
    have hh := h.mapL (Shelf.coord s i)
    have hr (j) : Shelf.coord s i (layer s j x) =
        Shelf.read x j * HScale.unitSeq j i := by
      rw [layer, map_smul, HScale.coord_apply]
      change _ • Shelf.read (Shelf.basis j) i = _
      rw [Shelf.read_basis, smul_eq_mul]
    rw [← Shelf.coord_apply, ← hh.tsum_eq, tsum_eq_single i, hr, HScale.unitSeq_self, mul_one]
    intro j e
    rw [hr, HScale.unitSeq_ne e.symm, mul_zero]
  subst x
  exact ⟨y.property, HScale.Space.ext y.property.pack_val⟩

lemma taper_dom (a : ℋ ℝ) : G.SumDom (fun i => a * taper i) a := by
  constructor
  · exact Ev.all (taper_sum.mul_left _).norm
  · simp only [norm_mul, tsum_mul_left]
    dominance only

namespace Score

variable [Fintype ι] {b : P → Chorus c} {L t : ℝ} {p : P}
    (h : Score lab L b p t) (co : ConeCover 3) (j : ℕ) (hs : s ≤ c.r + 20000)
include h hs

/-- Ordinary points: the mode estimates on the monad ensure
summability with regularity. Now at quantitative points the bounds on the sum
follow from the bounds per mode, summing absolutely. -/
lemma series :
    SumJet 1000 (fun q i => layer s i ((b q.1).PS lab L co j q.2)) (p, t) := by
  refine Radio.smooth_series (N := 1000) taper_sum fun q hq i => ?_
  obtain ⟨_, hh⟩ := h.bounded (p' := q.1) (t' := q.2) hq
  have hm : Modest ordinary co j := fun _ => Dom.const _
  have he : Sum.elim (fun _ : ι => (1 : ℝ)) (1 : Unit → ℝ) = fun _ => 1 := Sum.elim_const_const _
  simpa [he, Mask.left] using! hh.layer_sym hm hs i

include ι in
lemma pack :
    let x := (b p).PS lab L co j t
    Shelf.Has s x ∧ Shelf.pack s x = ∑' i, layer s i x :=
  sum_layers (((h.series co j hs).abs [] (by simp)).of_norm.hasSum)

include ι in
lemma equal :
    (fun q => Shelf.pack s ((b q.1).PS lab L co j q.2)) =ᶠ[𝓝 (p, t)]
      (fun q => ∑' i, layer s i ((b q.1).PS lab L co j q.2)) :=
  h.near.mono fun _ g => (g.pack co j hs).2

end Score

end

-- end internal

/-! ## Results -/

variable [Fintype ι] {c : Config} {lab : Bool} {s : ℝ}

include ι

/-- Cusp para residual belongs to high spatial Sobolev. -/
public theorem Score.has {L : ℝ} {b : P → Chorus c} {p : P} {t : ℝ}
    (h : Score lab L b p t) (cover : ConeCover 3) (j : ℕ)
    (hs : s ≤ c.r + 20000) :
    (Wave.Acc IdS).Has s ((b p).PS lab L cover j t) := /-impl-/
  (h.pack cover j hs).1

/-- Regularity in time and parameters to order 1000 in that space. -/
public theorem Score.cAt {L : ℝ} {b : P → Chorus c} {p : P} {t : ℝ}
    (h : Score lab L b p t) (cover : ConeCover 3) (j : ℕ)
    (hs : s ≤ c.r + 20000) :
    CAt 1000 (fun q => (Wave.Acc IdS).pack s ((b q.1).PS lab L cover j q.2)) (p, t) := /-impl-/
  (h.series cover j hs).reg.congr (h.equal cover j hs)

/-- Symbol bounds in that space. -/
public theorem Bounds.sym {G : Gauge} {L : ℋ ℝ} {b : ℋ (P → Chorus c)} {p : ℋ P} {t : ℋ ℝ}
    {B : ℋ (Set (X 3))} {cost : ℋ (ι → ℝ)} {M : Mask ι} {a S : ℋ ℝ}
    (h : Bounds G lab L b p t B cost M a S)
    {cover : ℋ (ConeCover 3)} {j : ℋ ℕ}
    (hc : ∀ n, G.Dom ((Wave.Mode.para cover j).cost n) 1)
    (hs : s ≤ c.r + 20000) :
    G.Sym 1000 (fun q => (Wave.Acc IdS).pack s ((b q.1).PS lab L cover j q.2))
      (p, t) (Sum.elim cost (fun _ => 1)) (a * S) M.left := /-impl-/ by
  refine Sym.congr ?_ (h.score.mono fun g => g.equal cover j hs)
  refine sym_tsum_of_jet (E := P × ℝ) (F := Shelf.Space s)
    (f := fun q i => layer s i ((b q.1).PS lab L cover j q.2))
    (fun _ hn => h.score.mono fun g => (g.series cover j hs).lower hn)
    (taper_dom _) (h.layer_sym hc hs)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus
