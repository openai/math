module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeStill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trace

/-!
# First beat: trace, strong alignment, and correction estimates

ESlow.4, apply the retraction estimates (`TrimAPI`) to the still-plus-small
plots. Notation in `Shuttle`, reference facts in `Still`.

* Input estimates from affinity, at reserve i ppm. In particular `raw_close`
  at the base parameter and `near_frame`, `near_part` near that parameter.
* Arm a swatch. At 1 ppm we control the ray trace for nearby parameters
  (`trace`), including past regularity on a possibly microscopic neighborhood
  (via `bd_box`). At 10 ppm, `sharpen` this analysis to get voice
  stability and small residual: `armed`.
* Hence slot, correction and remainder estimates; also `still_facts`.
  Cusp subtraction estimates come later (`Shot`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped EvRW

open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

variable [Epoch]

attribute [local instance] Setup.ready Setup.ladder Setup.stock

variable [Setup]

/-! ## Germs in the past

A possibly minute neighborhood of base parameters works throughout the past:
past prices are bounded (no need for controlled size relative to now).
-/

section
omit [Epoch] [Setup]
variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
  (d : Dial E α)

/-- A parameter in the priced box at time t (ignoring end-time and mask). -/
def InBox (q : ℋ E) (t : ℋ ℝ) : Prop :=
  ∀ i, d.G.Dom ((Axes.coord i q - Axes.coord i d.p) * d.pc t i) 1

theorem base_box (t : ℋ ℝ) : InBox d d.p t :=
  fun _ ↦ by simpa using Dom.zero

variable {d} (hd : d.Ok)
include hd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α] in
private theorem past_cost [Finite α] (T : ℋ ℝ) :
    Ev (∃ a, 1 ≤ a ∧ ∀ t ≤ T, ∀ i, |d.cost t i| ≤ a) := by
  have h : Ev (∀ i, ∃ b, ∀ t ≤ T, |d.cost t i| ≤ b) := by
    apply eventually_all.mpr
    rintro (i|_)
    · change Ev _
      evt [(hd.prices i).bounded, (hd.prices i).pos] with h p
      simpa [Dial.cost, abs_of_pos (p _)] using h T
    · change Ev _
      exact Ev.all ⟨|d.R|, fun _ _ ↦ le_rfl⟩
  evt [h]
  choose b hb using h
  obtain ⟨c, hc⟩ := (finite_range b).bddAbove
  exact ⟨max 1 c, le_max_left .., fun t ht i ↦
    le_max_of_le_right ((hb i t ht).trans (hc ⟨i, rfl⟩))⟩

/-- If a predicate holds in the box throughout the past, it holds near the base
parameter throughout the past. -/
theorem past_box [Finite α] {T : ℋ ℝ} {P : ℋ (E → ℝ → Prop)}
    (h : ∀ (q : ℋ E) (t : ℋ ℝ), Ev (t ≤ T) → InBox d q t → Ev (P q t)) :
    Ev (∀ᶠ q in 𝓝 d.p, ∀ t ≤ T, P q t) := by
  obtain ⟨a, ha⟩ := Ev.exists_iff.mp (past_cost hd T)
  let U : ℋ (E → Prop) := fun q ↦ ∀ i, |Axes.coord i q - Axes.coord i d.p| * a < 1
  have hp : Ev (∀ q, U q → ∀ t ≤ T, P q t) := by
    refine Ev.forall_iff.mpr fun q ↦ Ev.imp_iff.mpr fun hq ↦ Ev.forall_iff.mpr fun t ↦
      Ev.imp_iff.mpr fun ht ↦ h q t ht (fun i ↦ Dom.of_le ?_)
    evt [ha, hq, ht]
    rw [Real.norm_eq_abs, abs_mul, abs_one]
    exact (mul_le_mul_of_nonneg_left (ha.2 _ ht (.inl i)) (abs_nonneg _)).trans (hq i).le
  evt [hp]
  have e : ∀ᶠ q in 𝓝 d.p, U q :=
    eventually_all.mpr fun i ↦
      (((Axes.coord i).continuous.continuousAt.sub continuousAt_const).abs.mul
        continuousAt_const).eventually (gt_mem_nhds (by simp))
  exact e.mono hp

/-- Joint estimate in boxes implies `Bd`: in addition to the joint estimate at
the base, we automatically get the past regularity, with some finite bound (as
prices are bounded above on the past). -/
theorem bd_box [Fintype α] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → ℝ → F)} {s : ℋ ℝ}
    (h : ∀ (q : ℋ E) (t : ℋ ℝ), InBox d q t →
      d.G.Sym ⊤ (uncurry f) (q, t) (d.cost t) s) :
    d.Bd f s := by
  refine ⟨?_, fun t _ ↦ (h _ t (base_box _ _)).mask le_top⟩
  intro n _
  obtain ⟨a, ha⟩ := Ev.exists_iff.mp (past_cost hd d.endTime)
  obtain ⟨C, hC, _⟩ := Dom.exists_big d.G
  let b : ℋ ℝ := |C| * |s * a ^ n|
  let P : ℋ (E → ℝ → Prop) := fun q t ↦
    CAt n (uncurry f) (q, t) ∧ ‖tape n (uncurry f) (q, t)‖ ≤ b
  have bound (q : ℋ E) (t : ℋ ℝ) (ht : Ev (t ≤ d.endTime)) (hq : InBox d q t) :
      Ev (P q t) := by
    have hs := (h q t hq).cost (c' := fun _ ↦ a) (fun i ↦ Dom.of_le (by
      evt [ha, ht]
      exact (ha.2 _ ht i).trans (le_abs_self _)))
    refine (hs.uc _ le_top).and (Dom.factor_big (Dom.pi (fun w ↦ ?_)) hC)
    apply (hs.bound w.val le_top).mono
    evt [ha]
    simp only [List.map_const', List.prod_replicate, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (ha.1.trans (le_abs_self _)) w.property) (abs_nonneg _)
  evt [past_box hd bound] with e
  intro j hj
  refine ⟨b, e.mono fun q hq t ht ↦ ⟨(hq t ht).1.lower hj, fun w hw ↦ le_trans ?_ (hq t ht).2⟩⟩
  exact norm_le_pi_norm (tape n (uncurry f) (q, t)) ⟨w, hw.trans (by exact_mod_cast hj)⟩

end

/-! ## Raw plot estimates -/

omit [Epoch] [Setup] in
/-- Fund a linear slope in direction j: in the box, the corresponding displacement
is itself estimated at size inverse price. -/
theorem sym_slope {E α F β H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F β]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p s : ℋ ℝ} {q : ℋ E} {y : ℋ F} {c : ℋ (α → ℝ)} {d : ℋ (β → ℝ)}
    {g : ℋ (F → H)} (j : α) (hp : Ev (c j ≠ 0))
    (hq : K.g.Dom ((Axes.coord j q - p) * c j) 1)
    (hg : K.g.Sym ⊤ g y d (s * c j)) :
    K.g.Sym ⊤ (fun z : E × F ↦ (Axes.coord j z.1 - p) • g z.2) (q, y) (Sum.elim c d) s := by
  have one := (Dom.refl (G := K.g)).congr_right (hp.mono fun h ↦ (inv_mul_cancel₀ h).symm)
  have hj : K.g.Sym ⊤ (fun a ↦ Axes.coord j a - p) q c (c j)⁻¹ :=
    ((Drift.coord_self j one).sub (Drift.const _)).sym ((hq.trans one).mul_cancel_right hp)
  refine (hj.liftLeft.smul hg.liftRight).mono (Dom.refl.congr_right ?_)
  evt [hp]
  rw [mul_left_comm, inv_mul_cancel₀ hp, mul_one]

namespace Swatch
variable {S : Spool} (P : Swatch S)

/-- Configuration before trimming. -/
def raw : ℋ (X P.n → Cfg cfg) := fun q ↦ (P.x q).conf

/-- Parameters for the trimming estimate through time T. -/
def dial (T : ℋ ℝ) : Dial (X P.n) (Fin P.n) := ⟨K.g, P.p, T, S.R, P.pc, ⊤⟩

/-- Ray trace before trimming: raw frame and *reference* voices,
and tapes at the raw ray of the remainder (in lab) and frozen data. -/
def trace : ℋ (X P.n → ℝ → Cfg.Trace cfg) :=
  fun q ↦ (P.raw q).trace f₀ voices₀

/-- Slot-equation residual there. -/
def residual : ℋ (X P.n → ℝ → Source.Slots cfg) :=
  fun q ↦ (P.raw q).residual rates f₀ voices₀

/-- Local parameter budget at a time. -/
abbrev Near (q : ℋ (X P.n)) (t : ℋ ℝ) : Prop := InBox (P.dial t) q t

omit [Setup] in
theorem near (t : ℋ ℝ) : P.Near P.p t :=
  base_box _ _

private def change : ℋ (X P.n → Draft × TenF) :=
  fun q ↦ (P.x q - still, P.B q - stillPart)

namespace Body
variable {P} {i : ℝ} (h : P.Body i)
include h

omit [Setup] in
theorem coverR : K.g.Dom (1 : ℋ ℝ) S.R :=
  Meter.to_R h.ok.one_le

omit [Setup] in
theorem coverR_pow (n : ℕ) : K.g.Dom (1 : ℋ ℝ) (S.R ^ n) := by
  simpa using! h.coverR.pow n

omit [Setup] in
theorem dial_ok (T : ℋ ℝ) : (P.dial T).Ok :=
  ⟨h.ok.one_le, h.weight⟩

omit [Setup] in
private theorem changes :
    ∃ d : ℋ (Fin P.n → Draft × TenF),
      Ev (∀ q, P.change q = P.change P.p + ∑ j, (q j - P.p j) • d j) ∧
      ∀ j, S.Tiny (fun t ↦ chip i * P.pc t j) (d j).1 (d j).2 := by
  obtain ⟨dx, dB, hx, hB, hd⟩ := h.affine
  refine ⟨fun j ↦ (dx j, dB j), ?_, hd⟩
  evt [hx, hB]
  intro q
  unfold change
  rw [hx q, hB q]
  apply Prod.ext <;> simp only [add_sub_right_comm, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
    Prod.fst_sum, Prod.snd_sum]

/-- Throughout the plot, have input structure (at *some* size) by linearity. -/
private theorem some_size (q : ℋ (X P.n)) :
    ∃ w : ℋ (ℝ → ℝ), S.Tiny w (P.x q) (P.B q) := by
  obtain ⟨d, e, hd⟩ := h.changes
  let Sized (x : ℋ (Draft × TenF)) := ∃ w : ℋ (ℝ → ℝ), S.Tiny w x.1 x.2
  have add (x y : ℋ (Draft × TenF)) : Sized x → Sized y → Sized (x + y) := by
    rintro ⟨u, hx⟩ ⟨v, hy⟩
    exact ⟨fun t ↦ max |u t| |v t|, (hx.mono fun _ ↦ Dom.refl.mono_sup_left _).add
      (hy.mono fun _ ↦ Dom.refl.mono_sup_right _)⟩
  suffices a : Sized (P.change q) by
    have b := station_split.1.cost (h.ok.plain_le Setup.rims)
    simpa [Sized, change] using add _ (still, stillPart) a ⟨_, b⟩
  evrw [e.mono fun h ↦ h q]
  refine add _ _ ⟨_, h.base⟩ ?_
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ Sized add ⟨1, .zero⟩ fun j _ ↦ ⟨_, (hd j).const_smul _⟩

section
variable {E α F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {y : ℋ E}
omit [Setup]

/-- For any linear test L with an estimate, obtain the joint estimate on
the perturbation `P.change`. Expand in slopes, each funded by `sym_slope`.
Factor r here allows accounting for test weights; `joint_sym` for the
most frequent case r = 1. `joint_uc` is the qualitative counterpart. -/
private theorem joint_sym_aux [Axes E α] {c : ℋ (α → ℝ)} {t r : ℋ ℝ} {q : ℋ (X P.n)}
    (L : ℋ (E → Draft × TenF →ₗ[ℝ] F)) (hq : P.Near q t)
    (hs : ∀ {v : ℋ (Draft × TenF)} {w : ℋ (ℝ → ℝ)}, S.Tiny w v.1 v.2 →
      K.g.Sym ⊤ (fun a ↦ L a v) y c (w t * r)) :
    K.g.Sym ⊤ (fun z : X P.n × E ↦ L z.2 (P.change z.1))
      (q, y) (Sum.elim (P.pc t) c) (chip i * r) := by
  obtain ⟨d, e, hd⟩ := h.changes
  refine ((hs (v := P.change P.p) h.base).liftRight.add (Sym.sum Finset.univ
    (f := fun j z ↦ (z.1 j - P.p j) • L z.2 (d j)) ?_)).congr ?_
  · intro j _
    have hp := (h.weight j).pos.mono fun he ↦ (he t).ne'
    have hj := hs (v := d j) (hd j)
    exact sym_slope (g := fun a ↦ L a (d j)) j hp (hq j)
      (hj.mono (Dom.refl.congr_right (Ev.all (mul_right_comm ..))))
  · evt [e]
    exact .of_forall fun z ↦ by simp only [e z.1, map_add, map_sum, map_smul]

private theorem joint_sym [Axes E α] {c : ℋ (α → ℝ)} {t : ℋ ℝ} {q : ℋ (X P.n)}
    (L : ℋ (E → Draft × TenF →ₗ[ℝ] F)) (hq : P.Near q t)
    (hs : ∀ {v : ℋ (Draft × TenF)} {w : ℋ (ℝ → ℝ)}, S.Tiny w v.1 v.2 →
      K.g.Sym ⊤ (fun a ↦ L a v) y c (w t)) :
    K.g.Sym ⊤ (fun z : X P.n × E ↦ L z.2 (P.change z.1))
      (q, y) (Sum.elim (P.pc t) c) (chip i) := by
  simpa using h.joint_sym_aux (y := y) (c := c) (r := 1) L hq (fun hv ↦ by simpa using hs hv)

private theorem joint_uc {k : ℕ∞}
    (L : ℋ (E → Draft × TenF →ₗ[ℝ] F))
    (hs : ∀ {v : ℋ (Draft × TenF)} {w : ℋ (ℝ → ℝ)}, S.Tiny w v.1 v.2 →
      UCAt k (fun a ↦ L a v) y) :
    UCAt k (fun z : X P.n × E ↦ L z.2 (P.change z.1)) (P.p, y) := by
  obtain ⟨d, e, hd⟩ := h.changes
  intro n hn
  have hj : Ev (∀ j, CAt n (fun a ↦ L a (d j)) y) :=
    eventually_all.mpr fun j ↦ hs (hd j) n hn
  evt [e, hs (v := P.change P.p) h.base n hn, hj] with e hb hj
  refine ((hb.chain (f := Prod.snd) contDiffAt_snd).add (ContDiffAt.sum (s := Finset.univ)
    (f := fun j z ↦ (z.1 j - P.p j) • L z.2 (d j)) ?_)).congr_of_eventuallyEq ?_
  · intro j _
    exact ContDiffAt.smul (by fun_prop)
      ((hj j).chain (x := (P.p, y)) (g := fun a ↦ L a (d j)) (f := Prod.snd) contDiffAt_snd)
  · exact .of_forall fun z ↦ by simp only [e z.1, map_add, map_sum, map_smul]

end

theorem fits : Ev (∀ q, Tail.FitsLow (drum 100) (P.mail q)) := by
  rw [Ev.forall_iff]
  intro q
  obtain ⟨_, a⟩ := h.some_size q
  exact a.msg.fits

theorem contained (q : ℋ (X P.n)) : Tail.Contained K.g (P.mail q) :=
  let ⟨_, a⟩ := h.some_size q
  a.msg.support

/-- One stage for playing every message on the plot (use uniform support control). -/
theorem stage :
    ∃ A : ℋ (Set (X 3)), Source.StageScale K.g cfg rates Δ A ∧
      Ev (∀ q, tsupport (P.mail q) ⊆ A) := by
  let p : ℋ (X P.n × X 3 → Prop) := fun z ↦ z.2 ∈ tsupport (P.mail z.1)
  obtain ⟨a, ha, ba⟩ := Dom.uniform (p := p) (x := Prod.snd) (a := 1)
    (fun z ↦ (h.contained z.1).bounded z.2)
  obtain ⟨b, hb, bb⟩ := Dom.uniform (p := p) (x := fun _ ↦ (1 : ℝ))
    (a := fun z : X P.n × X 3 ↦ ‖X.tail z.2‖)
    (fun z ↦ (h.contained z.1).off z.2)
  have hΔ : 0 < Δ := Ev.const_iff.mp (Setup.anchored.mono fun an ↦ an.period ▸ an.host.stage.pos)
  have lower (c : ℝ) (hc : 0 < c) : ordinary.Dom (1 : ℋ ℝ) c :=
    ⟨c⁻¹, Ev.all (by simp [abs_of_pos hc, hc.ne'])⟩
  refine ⟨Metric.closedBall 0 a ∩ {x | 1 ≤ b * ‖X.tail x‖},
    ⟨⟨Ev.all Setup.good, Dom.const _, lower _ Setup.good.pos⟩, Ev.all hΔ,
      (lower _ hΔ).of_ordinary, ?_, ?_, ?_⟩, ?_⟩
  · evt []
    refine ⟨(isCompact_closedBall ..).inter_right (isClosed_le continuous_const
      (continuous_const.mul (X.tailL 2).continuous.norm)), fun x hx e ↦ ?_⟩
    have ho : 1 ≤ b * ‖X.tail x‖ := hx.2
    rw [e, norm_zero, mul_zero] at ho
    linarith only [ho]
  · intro y hy
    apply ha.mono_left
    evt [hy]
    exact (by simpa using hy.1 : ‖y‖ ≤ a).trans (le_abs_self _)
  · intro y hy
    have ht := hb.mul_right ‖X.tail y‖
    simp only [one_mul] at ht
    apply ht.mono_left
    evt [hy]
    rw [norm_one]
    exact le_trans hy.2 (le_abs_self _)
  · evt [ba, bb]
    intro q x hx
    exact ⟨by simpa using ba.2 (q, x) hx, by simpa using bb.2 (q, x) hx⟩

omit [Setup] in
theorem mail_close (t : ℋ ℝ) (a : ℋ (X 3)) :
    P.Joint t (fun _ ↦ S.R) (fun q ↦ P.mail q - still.msg) a (chip i) :=
  h.joint_sym (fun y ↦ ⟨⟨fun v ↦ v.1.msg y, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
    (P.near t) (fun hv ↦ hv.msg.bound a t)

theorem under : Ev (∀ q y, y ∈ S.slow.under → (P.raw q).rem y = P.B q y) := by
  rw [Ev.forall_iff]
  intro q
  obtain ⟨_, a⟩ := h.some_size q
  exact a.rem.agrees.mono fun h _ hy ↦ h hy

/-- Joint split for the perturbation of the remainder. Test weights enter for the tail. -/
theorem raw_close :
    P.Spl kRem nTail (fun _ ↦ chip i)
      (fun q ↦ (P.raw q).rem - still.rem) (fun q ↦ P.B q - stillPart) := by
  intro y
  let L : X 4 → Draft × TenF →ₗ[ℝ] Ten ℝ :=
    fun a ↦ ⟨⟨fun v ↦ v.1.rem a, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let B : X 4 → Draft × TenF →ₗ[ℝ] Ten ℝ :=
    fun a ↦ ⟨⟨fun v ↦ v.2 a, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hq := P.near (y 0)
  exact {
    uc := fun hy ↦ h.joint_uc L fun hv ↦ (hv.rem _).uc hy
    smooth := fun hy ↦ h.joint_uc L fun hv ↦ (hv.rem _).smooth hy
    ordinary := fun hy ↦ h.joint_sym L hq fun hv ↦ (hv.rem _).ordinary hy
    regular := fun hy ↦ h.joint_sym B hq fun hv ↦ (hv.rem _).regular hy
    agrees := by
      evt [h.under, station_split.1.rem.agrees] with e a
      exact fun _ ↦ .of_forall fun _ hy ↦ congrArg₂ (· - ·) (e _ _ hy) (a hy)
    tail := fun hy ↦ h.joint_sym_aux ((L-B) ∘ S.slow.boxMap y) hq fun hv ↦ (hv.rem _).tail hy
  }

theorem raw_axial :
    Ev (∀ q t, CAt kRem (P.raw q).rem (X.cons t focus) ∧
      CAt kRem (P.B q) (X.cons t focus)) := by
  rw [Ev.forall_iff]
  intro q
  obtain ⟨_, a⟩ := h.some_size q
  exact Ev.forall_iff.mpr fun t ↦
    ((a.rem _).uc (wedge_axis t) _ le_rfl).and (((a.rem _).regular (zone_axis t)).uc _ le_top)

omit [Setup] in
theorem near_frame {q : ℋ (X P.n)} {t : ℋ ℝ} (hq : P.Near q t) :
    K.g.Sym ⊤ (uncurry fun a ↦ (P.raw a).frame - still.frame)
      (q, t) (P.cost t) (chip i) :=
  h.joint_sym (fun y ↦ ⟨⟨fun v ↦ v.1.frame y, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩) hq
    (fun hv ↦ hv.frame t)

theorem near_part {q : ℋ (X P.n)} {t : ℋ ℝ} (hq : P.Near q t) :
    K.g.Sym ⊤ (uncurry fun a ↦ P.B a - stillPart)
      (q, X.cons t focus) (P.cost t) (chip i) :=
  h.joint_sym (fun y ↦ ⟨⟨fun v ↦ v.2 y, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩) hq
    (fun hv ↦ (hv.rem _).regular (zone_axis t))

end Body

end Swatch

/-! ## Arming -/

omit [Setup] in
theorem safe_little {E : Type} [NormedAddCommGroup E] [LocallyCompactSpace E]
    {x y : ℋ E} {s : Set E} {i : ℝ}
    (hx : ordinary.Safe s x) (hs : IsOpen s) (hd : K.g.Dom (y-x) (chip i)) (hi : 0 < i) :
    ordinary.Safe s y := by
  apply hx.perturb hs
  simp only [dist_eq_norm_sub]
  exact fun h ↦ chip.tiny hi (h.of_ordinary.trans hd.norm)

omit [Setup] in
theorem safe_arena {u : ℋ (Cfg.Trace cfg)}
    (hu : ordinary.Safe univ u)
    (hz : ordinary.Safe {z : Source.Pose cfg | z.Valid} u.1.pose)
    (hg : ordinary.Safe {g | Temporal (unpack g)} u.2.1.value) :
    ordinary.Safe (Cfg.arena cfg) u :=
  Safe.preimage (f := fun a : Cfg.Trace cfg ↦ (a.1.pose, a.2.1.value)) hu
    (continuous_fst.fst.fst.prodMk ((continuous_apply _).comp continuous_snd.fst))
    (hz.prod hg)

theorem chip.arity {S : Spool} {i : ℝ} (hs : S.Ok) (hi : 1 ≤ i) :
    ¬ K.g.Dom (1 : ℋ ℝ) (chip i * S.R ^ (cfg.arity + 1)) :=
  chip.small hs (by room) hi

namespace Swatch

variable {S : Spool} (P : Swatch S)

namespace Body
section
variable {P} (h : P.Body 1)
include h

/-! ### Reading the raw plot

Estimate trace in the parameter box at a single time. We can do this
through **all** orders despite the low regularity on the axis. Indeed,
we can compute the tape from the regular witness (`bridge`) and even
get no power loss. We check `Meter`'s hypotheses for the witness and
coordinate changes: both tame at the axis with many jets in stock,
so the same holds after passing back to lab and following the moving
event. (The pose is from the raw frame — particularly simple as a
function of parameters.)
-/

theorem trace (q : ℋ (X P.n)) (t : ℋ ℝ) (hq : P.Near q t) :
    Ev (Source.Usable cfg.arity f₀ (P.raw q).lab rates t ((P.raw q).tune voices₀ t)) ∧
    ordinary.Safe (Cfg.arena cfg) (P.trace q t) ∧
    K.g.Sym ⊤ (uncurry P.trace) (q, t) (P.cost t) 1 := by
  -- First the frame, voices, and the moving event in lab
  let m : Meter P.n := ⟨⊤, q, P.pc t, S.R⟩
  let d : ℋ (X P.n → Wedge.Desk cfg) := fun a ↦ ⟨f₀, (P.raw a).tune voices₀⟩
  have cap : Ev (1 ≤ m.R) := h.ok.one_le
  have small := chip.arity h.ok (le_refl 1)
  have hf := h.near_frame hq
  have hm : m.Pace cfg.arity (fun a ↦ (P.raw a).frame) t :=
    .perturb cap ((Setup.clear.slots t).fst.lower le_top)
      ((StationBounds.slots t).fst.lower arity_rem) (hf.lower le_top) small
  have hv : m.Pace cfg.arity (fun _ ↦ voices₀) t :=
    .slow cap ((Setup.clear.slots t).snd.lower le_top)
      ((StationBounds.slots t).snd.lower arity_rem)
  have hp : m.Posed cfg.arity d t :=
    ⟨hm.clm (ContinuousLinearMap.fst ..),
      safe_little (StationBounds.pose_safe t) Source.Pose.isOpen_valid hf.fst.val one_pos⟩
  let event : ℋ (X P.n → ℝ → X 4) := fun a u ↦ ((d a).pose u).event u
  have step : m.Stride cfg.arity event t :=
    Meter.event (t := ContinuousLinearMap.id ..) hp.pose hp.safe
  let x : ℋ (X 4) := event q t
  let y : ℋ (X 4) := X.cons t focus
  have hx : Ev (x ∈ tube 1) := hp.safe.mem.mono fun he ↦ interior_subset (he.event_inside _)
  have inv : Ev ((d q).psi x = y) :=
    hp.safe.mem.mono fun he ↦ Source.unchart_chart (x := y) (z := (d q).pose) he

  -- Stocks in lab coordinates, then taken along the event
  have hb := h.near_part hq
  have hw : m.Pace cfg.arity P.B y :=
    .perturb cap (((station_split.2 y).regular (zone_axis t)).lower le_top)
      ((still_regular y).lower (by room))
      (hb.lower le_top) small
  let g : ℋ (X P.n → TenF) := fun a ↦ P.B a ∘ (d a).psi
  have safe : ordinary.Safe {g | Temporal (unpack g)} (g q x) :=
    (safe_little (still_safe (zone_axis t)) Desk.open_temporal hb.val one_pos).congr
      (inv.mono fun he ↦ congrArg (P.B q) he.symm)
  have back : m.Stride cfg.arity (fun a ↦ (d a).psi) x :=
    Meter.Posed.psi hp (tube_dom hx)
  have hg := step.pull_stock (g := g) (back.stock hw.stock inv)
  have data := data_low hx
  have hd : m.Pace cfg.arity (fun _ ↦ f₀.data) x :=
    .slow cap (data.of_ordinary.lower le_top) (data.lower le_top)
  have hd' := step.pull_stock hd.stock

  -- Bridge to the actual remainder and read out its tape
  have same : Ev (∀ᶠ z in 𝓝 (q, t),
      Bridge (P.raw z.1).lab (g z.1) (event z.1 z.2)) := by
    evt [thick, hp.pose.stock.reg, hp.pose.stock.val.view.uc.continuous,
      hp.safe.mem, h.raw_axial, h.under] with thick reg cont valid axial under
    have e : ∀ᶠ z in 𝓝 (q, t), ((d z.1).pose z.2).Valid :=
      cont.eventually (Source.Pose.Valid.eventually valid)
    filter_upwards [reg, e] with z hz hv
    exact bridge thick hz hv ((axial _ _).1.lower arity_rem)
      ((axial _ _).2.lower arity_rem) (under _)
  have at_pt := same.mono fun h ↦ h.self_of_nhds
  have gt : (m.watch t).Clean
      (fun z ↦ tape cfg.arity (P.raw z.1).lab (event z.1 z.2)) := by
    have c : (m.watch t).Clean (fun z ↦ tape cfg.arity (g z.1) (event z.1 z.2)) :=
      .pi (fun w ↦ hg.clean w.val w.property)
    exact c.congr (same.mono fun e ↦ e.mono fun _ he ↦ he.tape le_rfl)

  -- Assemble trace
  have dt : (m.watch t).Clean (fun z ↦ tape cfg.arity f₀.data (event z.1 z.2)) :=
    .pi (fun w ↦ hd'.clean w.val w.property)
  have clean : (m.watch t).Clean (uncurry P.trace) :=
    (hm.prodMk hv).stock.val.prodMk (gt.prodMk dt)
  have sa := safe.congr (at_pt.mono fun he ↦ he.value.symm)
  refine ⟨?_, safe_arena clean.safe hp.safe sa, clean.view⟩
  evt [at_pt, sa.mem, hp.safe.mem, data.uc cfg.arity le_top] with b ht hz hd
  exact ⟨Setup.good, hz, ht, b.left, hd⟩

theorem germ (t : ℋ ℝ) :
    Ev (∀ᶠ z in 𝓝 (P.p, t), ∀ r ≤ z.2,
      Source.Usable cfg.arity f₀ (P.raw z.1).lab rates r ((P.raw z.1).tune voices₀ r)) := by
  have hr : Ev (∀ᶠ q in 𝓝 P.p, ∀ r ≤ t + 1, Source.Usable cfg.arity f₀
      (P.raw q).lab rates r ((P.raw q).tune voices₀ r)) :=
    past_box (h.dial_ok t) (fun q t _ hq ↦ (h.trace q t hq).1)
  evt [hr]
  filter_upwards [continuousAt_fst.eventually hr,
    continuousAt_snd.eventually (gt_mem_nhds (lt_add_one t))] with z h e r le
  exact h r (le.trans e.le)

/-- Coarse estimates: read out the system matrix and residual from the trace,
using germ identities. R pays for a time derivative in the residual. -/
theorem readings (t : ℋ ℝ) :
    P.AtT (fun q ↦ (P.raw q).system rates f₀) t 1 ∧ P.AtT P.residual t S.R := by
  obtain ⟨_, hs, ht⟩ := h.trace _ t (P.near t)
  have safe := hs.liftFromOrdinary (G := K.g)
  constructor
  · exact (ht.smooth (Cfg.Trace.linear_reg Setup.good) safe).congr ((h.germ t).mono fun e ↦
      e.mono fun _ hz ↦ Cfg.Trace.sys (hz _ le_rfl))
  · have dt := ht.fst.pd_fiber (M := ⊤) () (l := ⊤) le_top
    simp only [one_mul] at dt
    exact dt.sub (((ht.smooth (Cfg.Trace.rate_reg Setup.good) safe).mono h.coverR).congr
      ((h.germ t).mono fun e ↦ e.mono fun _ hz ↦ Source.velocity_eq (hz _ le_rfl)))

end

/-! ### Sharpen

Therefore at stronger reserve: system matrix close to that on still
(so still stable) and small residual, even jointly with the parameters.
-/

variable {P} (h : P.Body 10)
include h

theorem stable (T : ℋ ℝ) :
    Ode.UStable K.g ((P.raw P.p).system rates f₀) T := by
  have hi : (1 : ℝ) ≤ 10 := by norm_num
  refine (ref_stable T).perturb ?_ (fun t _ b ↦ ?_)
  · have hu (t : ℋ ℝ) := ((h.lower hi).readings t).1.uc 0 le_top
    unfold COn
    refine Ev.forall_iff.mpr fun t ↦ ?_
    evt [hu t] with hc
    exact fun _ ↦ hc.chain (f := fun r ↦ (P.p, r)) (contDiffAt_const.prodMk contDiffAt_id)
  · have he := (h.sharpen hi (fun x _ ↦ x.conf.system rates f₀)
      (fun h ↦ (h.readings t).1)).val.norm
    simp only [one_mul] at he
    exact chip.tiny (by norm_num) (b.trans he)

/-- Ready to apply `TrimAPI`. -/
theorem armed (T : ℋ ℝ) :
    (P.dial T).Armed rates P.raw (fun _ ↦ f₀) (fun _ ↦ voices₀) (chip 8) := by
  have hi : (1 : ℝ) ≤ 10 := by norm_num
  have h₁ := h.lower hi
  have hr (t : ℋ ℝ) := h.sharpen hi
    (fun x _ ↦ x.conf.residual rates f₀ voices₀) (fun h ↦ (h.readings t).2)
  have tiny := chip.small h.ok (n := cfg.W) (by room)
    (show (1 : ℝ) ≤ 8 by norm_num)
  refine ⟨⟨h.dial_ok T, Setup.good, h₁.germ T, bd_box (h.dial_ok T)
    (fun q t hq ↦ (h₁.trace q t hq).2.2),
    fun t _ ↦ (h₁.trace _ t (P.near t)).2.1, h.stable T⟩,
    (Dom.total _ _).resolve_right tiny, fun t _ ↦ ?_, .inl tiny⟩
  refine ((hr t).mono ?_).congr ?_
  · simpa [mul_comm] using chip.pay h.ok (n := 1) (by room)
      (show (8 : ℝ) + 1/2 ≤ 10-1 by norm_num)
  · evt [ref_exact] with he
    rw [he]
    unfold uncurry
    simp only [sub_zero]
    exact EventuallyEq.rfl

/-- Also allow a slope in the trial voices here (for `Rest`). -/
theorem trial (T : ℋ ℝ) (j : Fin P.n) (v : ℋ (ℝ → Source.Voices cfg))
    (hv : ∀ t : ℋ ℝ, K.g.Sym ⊤ v t (fun _ ↦ S.R) (P.pc t j)) :
    Dial.Primed { P.dial T with mask := .simple } rates P.raw (fun _ ↦ f₀)
      (fun q t ↦ voices₀ t + (q j - P.p j) • v t) := by
  have ha := h.armed T
  have ok : Dial.Ok { P.dial T with mask := .simple } := ⟨h.ok.one_le, h.weight⟩
  refine ⟨ok, Setup.good, ?_, bd_box ok ?_, ?_, ha.stable⟩
  · evt [ha.germ] with e
    exact e.mono fun _ hg _ le ↦ (hg _ le).change _
  · intro q t hq
    have hp := (h.weight j).pos.mono fun h ↦ (h t).ne'
    have ht := sym_slope j hp (hq j) (s := 1) (g := v) (y := t) (d := fun _ ↦ S.R)
      (by simpa using hv t)
    have a := ((h.lower (show (1 : ℝ) ≤ 10 by norm_num)).trace q t hq).2.2
    exact (a.fst.fst.prodMk (a.fst.snd.add ht)).prodMk a.snd
  · intro t le
    apply (ha.safe t le).congr
    exact Ev.all (by intro; simp [dial])

/-! ### After trimming -/

private theorem pay : K.g.Dom (chip 8 * S.R ^ cfg.W) (chip 5) :=
  chip.pay h.ok (by room) (by norm_num)

theorem slots_close (t : ℋ ℝ) :
    P.AtT (fun q ↦ P.slots q - deck.slots) t (chip 5) := by
  have hf := (h.near_frame (P.near t)).mono (chip.mono (show (5 : ℝ) ≤ 10 by norm_num))
  have hs : P.AtT (fun q ↦ P.slots q - (P.raw q).tune voices₀) t (chip 5) :=
    ((h.armed t).trim.change.sym t (Ev.all le_rfl)).fst.mono h.pay
  exact (hs.fst.add hf).prodMk hs.snd |>.congr (Ev.all <| .of_forall fun z ↦
    Prod.ext (sub_add_sub_cancel _ ((P.raw z.1).frame z.2) _).symm rfl)

theorem slots (t : ℋ ℝ) : P.AtT P.slots t 1 := by
  have hb : P.AtT (fun _ ↦ deck.slots) t 1 :=
    ((Setup.clear.slots t).cost (fun _ ↦ h.coverR)).liftRight
  have ha := ((h.slots_close t).mono (chip.one (by norm_num))).add hb
  simpa [uncurry] using! ha

theorem correction_small (y : ℋ (X 4)) :
    P.At4 (fun q ↦ ((P.raw q).correction rates).rem) y (chip 5) := by
  exact ((h.armed (y 0)).trim.correction y (Ev.all le_rfl)).mono h.pay

theorem correction (y : ℋ (X 4)) :
    P.At4 (fun q ↦ ((P.raw q).correction rates).rem) y 1 :=
  (h.correction_small y).mono (chip.one (by norm_num))

/-- Joint split for the perturbation of the trimmed remainder, adding
a regular correction to both field and witness in `raw_close`. -/
theorem rem_close :
    P.Spl kRem nTail (fun _ ↦ chip 5)
      (fun q ↦ P.rem q - still.rem)
      (fun q ↦ P.part q - stillPart) := by
  let c : ℋ (X P.n → TenF) := fun q ↦ ((P.raw q).correction rates).rem
  have e : P.Spl kRem nTail (fun _ ↦ chip 5) c c :=
    fun y ↦ .of_sym (fun _ ↦ h.correction_small y)
  have ht := ((h.lower (show (5 : ℝ) ≤ 10 by norm_num)).raw_close).add e
  change P.Spl _ _ _ (fun q ↦ (P.raw q).rem + c q - _) (fun q ↦ P.B q + c q - _)
  simpa [add_sub_right_comm] using! ht

theorem rem : P.Spl kRem nTail 1 P.rem P.part := by
  have hb : P.Spl kRem nTail 1 (fun _ ↦ still.rem) (fun _ ↦ stillPart) :=
    (station_split.1.rem.cost (h.ok.plain_le Setup.rims)).plot_const
  have ha := (h.rem_close.mono (w' := 1) fun _ ↦ chip.one (by norm_num)).add hb
  change P.Spl _ _ _ (fun q ↦ P.rem q - _ + still.rem) (fun q ↦ P.part q - _ + stillPart) at ha
  simpa using ha

theorem fixed : Ev ((P.x P.p).Aligned → P.d P.p = P.x P.p) := by
  let c : ℋ (Cfg cfg) := (P.raw P.p).correction rates
  have hf : Ev (∀ T, (P.x P.p).Aligned → c.frame T = 0 ∧ ∀ z, z 0 = T → c.rem z = 0) :=
    Ev.forall_iff.mpr fun T ↦ (h.armed T).fixed
  evt [hf]
  intro ha
  have he : c = 0 :=
    Prod.ext (funext fun t ↦ (hf t ha).1) (funext fun z ↦ (hf _ ha).2 _ rfl)
  exact Prod.ext (show (P.x P.p).conf + c = _ by rw [he, add_zero]) rfl

end Body
end Swatch

/-! ## Station facts -/

theorem still_slots :
    Ev (still.trim = still ∧ still.slots = deck.slots) := by
  -- At a station swatch the change in trace in fact has size zero.
  let P := Swatch.single .plain still stillPart
  have h : P.Body 10 :=
    Swatch.Body.single Spool.plain_ok (by simpa using Spool.Tiny.zero)
  have e : Ev (∀ t, still.trim.slots t = deck.slots t) := by
    refine Ev.forall_iff.mpr ?_
    intro t
    have ha : (P.dial t).Armed rates P.raw (fun _ ↦ f₀) (fun _ ↦ voices₀) 0 := by
      refine ⟨(h.armed t).toPrimed, by simpa using Dom.zero, fun _ _ ↦ Sym.zero.congr ?_,
        .inr (ref_exact.mono fun h t _ ↦ congrFun h t)⟩
      exact ref_exact.mono fun h ↦ .of_forall fun z ↦ congrFun h z.2
    obtain ⟨_, _, hb⟩ := (ha.trim.change.sym t (Ev.all le_rfl)).fst.val.factor
    evt [hb]
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa using! hb.2
  evt [e, h.fixed, still_aligned] with e hf ha
  have eq : still.trim = still := hf ha
  rw [eq] at e
  exact ⟨eq, funext e⟩

theorem still_host : Ev (still.host = deck.G) := by
  evt [still_slots, plain_good.under_axis, station_split.1.rem.agrees,
    station_split.2.agrees] with h hu hr hg
  funext y
  have he : still.conf.axis (y 0) = deck.G (X.cons (y 0) focus) :=
    (hr (hu _)).trans (hg (hu _)).symm
  change deck.G y - _ + Source.cusp (still.conf.axis (y 0)) (still.slots (y 0))
    rates Δ _ _ _ = _
  rw [he, h.2]
  exact sub_add_cancel _ _

theorem still_lab : Ev (still.lab = deck.g) := by
  evt [still_host, Setup.anchored] with h ha
  unfold Draft.lab
  rw [h]
  exact funext fun x ↦ congrArg deck.g (ha.host.solves.charts.phi_psi x)

theorem still_facts : StillFacts := by
  refine ⟨Spool.plain_ok, station_split.1, ?_, still_aligned,
    still_periodic.1, still_periodic.2, still_regular,
    still_slots.mono (fun h ↦ h.1), still_slots.mono (fun h ↦ h.2), still_lab, ?_⟩
  · evrw [still_host]
    exact station_split.2
  · evt [still_lab, Setup.nominal.solves] with e h
    intro y hy
    unfold Draft.acc
    rw [e]
    exact (h.1.sol.wave (show deck.phi y ∈ deck.lab univ from ⟨_, ⟨hy, trivial⟩, rfl⟩)).trans
      (congrFun h.2.2.2 _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
