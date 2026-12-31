module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.Apron


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

open Filter Set
open scoped Topology ContDiff FastVector

open Purify Purify.Executive Metric LP LocalizedVorticity.Lens

variable {K : Type} [RCLike K] {d : Rigging} {r : Slot d}

abbrev pilotCharge (p : TierBudgets) := p.D ^ (-0.074 : ℝ)
abbrev pilotDust (p : TierBudgets) := (p.bond 155950)⁻¹
abbrev amp (r : Slot d) := charge d.p r.c

/-- Red for momentum, blue for vorticity, pale for tails of either. -/
abbrev red (d : Rigging) (a : ℝ) := d.p.tierBudget 200000 * a * d.p.a * d.h ^ 2
abbrev blue (d : Rigging) (a : ℝ) := d.p.tierBudget 200000 * a * d.p.a * d.h
abbrev pale (d : Rigging) (e : ℝ) := d.p.tierBudget 253000 * e

abbrev absField (f : VF K) (t : ℝ) (x : R3) := ‖f t x‖
abbrev redEye (r : Slot d) (c : Cargo K) (t : ℝ) (x : R3) :=
  ‖ofRealMat K (transp (r.fwd t x)) (c.m t x)‖
abbrev blueEye (r : Slot d) (c : Cargo K) (t : ℝ) (x : R3) :=
  ‖ofRealMat K (r.bwd t x) (c.w t x)‖

structure Guard (f χ : LP.Field ℝ) (c e θ t : ℝ) : Prop where
  live (x : R3) : f t x ≤ c
  chill (x : R3) : χ t x ≤ θ → f t x ≤ e

/-- Strict (`true`) and loose (`false`) versions of one diagnostic. -/
def Alarm (f χ : LP.Field ℝ) (c e θ : ℝ) : Bool → ℝ → Prop
  | true => Guard f χ c e θ
  | false => Guard f χ (2 * c) (2 * e) (θ - 0.01)

/-- Replay diagnostic pair (for Active or Pilot). -/
structure Signal (r : Slot d) (c : Cargo K) (χ : LP.Field ℝ) (a e : ℝ)
    (tight : Bool) (t : ℝ) : Prop where
  m : Alarm (r.redEye c) χ (red d a) (pale d e) 0.5 tight t
  w : Alarm (r.blueEye c) χ (blue d a) (pale d e) 0.8 tight t

/-- All diagnostics; spectator in physical lab frame. -/
structure Alert (r : Slot d) (f : Lamps r) (s : Stack K) (tight : Bool) (t : ℝ) : Prop where
  m : Alarm (absField s.S.m) d.sfire (Ms d.p) (frost d.p) 0.985 tight t
  w : Alarm (absField s.S.w) d.sfire (Ws d.p) (frost d.p) 0.985 tight t
  active : r.Signal s.A f.active r.amp r.ε tight t
  pilot : r.Signal s.P f.pilot (pilotCharge d.p) (pilotDust d.p) tight t

structure Trial (r : Slot d) (s : Stack K) (ν : K) (q v : VF K) (b : ℝ) : Prop
    extends r.Good where
  enter : r.Enter s v
  runs : r.Runs s ν q v b

/-- Loose diagnostics on a prefix. -/
structure Test (r : Slot d) (f : Lamps r) (s : Stack K) (ν : K) (q v : VF K)
    (b t : ℝ) : Prop extends r.Trial s ν q v b where
  time : t ∈ Icc r.a b
  prefix_good : ∀ u ∈ Icc r.a t, r.Alert f s false u

variable {f : Lamps r} {s : Stack K} {ν : K} {q v : VF K} {b t : ℝ}

namespace Prices

open Trop (Trigger)

@[scoped trop_rule] lemma charge_range (p : TierBudgets) (c : Card) :
    Trop.Trigger (charge p c) (1 ≤ charge p c ∧ charge p c ≤ p.E ^ 2) := by
  unfold Trop.Trigger charge
  split <;> constructor <;> payfund []

section

attribute [local trop_rule] TierBudgets.strength.eq_2 TierBudgets.hb.eq_1 TierBudgets.Tb.eq_2

@[scoped trop_rule] lemma Ms_range (p : TierBudgets) : Trop.Trigger (Ms p)
    (p.V ^ (-1.45 : ℝ) ≤ Ms p ∧ Ms p ≤ p.V ^ (-1.43 : ℝ)) := by
  unfold Trop.Trigger Ms
  constructor <;> payfund []

@[scoped trop_rule] lemma Ws_range (p : TierBudgets) : Trop.Trigger (Ws p)
    (p.V ^ (-0.80 : ℝ) ≤ Ws p ∧ Ws p ≤ p.V ^ (-0.75 : ℝ)) := by
  unfold Trop.Trigger Ws
  constructor <;> payfund []

end

attribute [scoped trop_rule] bleach.eq_1
end Prices
open scoped Prices

lemma Good.dust (h : r.Good) :
    (d.p.bond 19900)⁻¹ ≤ r.ε ∧ r.ε ≤ (d.p.bond 15000)⁻¹ := h.floor

namespace Trial
variable (h : r.Trial s ν q v b)
include h

lemma first : r.a ∈ Icc r.a b := left_mem_Icc.mpr h.runs.time.1

lemma part : Icc r.a b ⊆ r.c.I := Icc_subset_Icc le_rfl h.runs.time.2

lemma span : Icc start b ⊆ Icc start release :=
  Icc_subset_Icc le_rfl (h.sub h.runs.time).2

end Trial

namespace Test
variable (h : r.Test f s ν q v b t)
include h

lemma now : t ∈ r.c.I := h.part h.time
lemma past : t ∈ Icc start b := ⟨(h.sub h.now).1, h.time.2⟩
lemma alert : r.Alert f s false t := h.prefix_good t ⟨h.time.1, le_rfl⟩
lemma back {u} (hu : u ∈ Icc r.a t) : r.Test f s ν q v b u :=
  ⟨h.toTrial, ⟨hu.1, hu.2.trans h.time.2⟩,
    fun z hz => h.prefix_good z ⟨hz.1, hz.2.trans hu.2⟩⟩
lemma eye : ∃ q, r.Focus t q := h.focus h.now

end Test

abbrev session (r : Slot d) : Segment := ⟨r.a, r.b⟩
abbrev full : Segment := ⟨start, release⟩

lemma Good.torch (h : r.Good) :
    Torch d d.specBase d.spec full :=
  h.ok.torchSpec le_rfl h.ok.rf

lemma Good.tape (h : r.Good) :
    r.reed.Good d.p (arena d) r.session := by
  refine replay_good h.card.per h.velocity ?_
  intro t ht x
  obtain ⟨l, n, w, hl, hn⟩ := h.warp ht x
  exact ⟨_, l, n, w, by payfund [], by payfund [w.one_le_l, w.one_le_n, hl, hn]⟩

structure Visible (L : ℝ) (I : Set ℝ) (f : LP.Field ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry f) (I ×ˢ univ)
  per : ∀ t ∈ I, IsPer L (f t)

namespace Visible

variable {I : Set ℝ} {L : ℝ} {k : ℕ∞ω}

lemma scalar {g : LP.Field ℝ} (hg : CxPer k L g I) : Visible L I g :=
  ⟨hg.toSpatialContDiffOn.continuousOn, hg.per⟩

lemma size {g : VF K} (hg : CxPer k L g I) : Visible L I (absField g) :=
  ⟨hg.toSpatialContDiffOn.continuousOn.norm, fun t ht i x => congrArg norm (hg.per t ht i x)⟩

lemma lens {m : LP.Field (Mat 3 3)} {g : VF K} (hm : CxPer 1 L m I)
    (hg : CxPer k L g I) (A : Mat 3 3 →L[ℝ] Mat 3 3 K) :
    Visible L I (fun t x => ‖A (m t x) (g t x)‖) := by
  refine ⟨?_, fun t ht i x => ?_⟩
  · exact ((A.continuous.comp_continuousOn
      hm.toSpatialContDiffOn.continuousOn).clm_apply hg.toSpatialContDiffOn.continuousOn).norm
  · simp only [hm.per t ht i x, hg.per t ht i x]

lemma buffered (hL : 0 < L) {u χ : LP.Field ℝ} (hu : Visible L I u) (hχ : Visible L I χ)
    {c e θ : ℝ} (hc : 0 < c) (he : 0 < e) :
    Buffer I (Alarm u χ c e θ true) (Alarm u χ c e θ false) := by
  let test (c e θ t : ℝ) (x : R3) :=
    u t x ≤ c ∧ (χ t x ≤ θ → u t x ≤ e)
  refine Buffer.mono (Buffer.torus (p := test c e θ) (q := test (2 * c) (2 * e) (θ - 0.01))
    hL ?_ ?_) (fun _ _ h x => ⟨h.live x, h.chill x⟩)
    (fun _ _ h => ⟨fun x => (h x).1, fun x => (h x).2⟩)
  · exact Buffer.and (Buffer.less hu.cont (by linarith))
      (Buffer.conditional (Buffer.less hu.cont (by linarith)) (Buffer.less hχ.cont (by linarith)))
  · intro t ht i x
    unfold test
    rw [hu.per t ht i x, hχ.per t ht i x]

end Visible

namespace Trial
variable (h : r.Trial s ν q v b)
include h

lemma eyes {c : Cargo K} (hc : c.Reg 4 d.L (Icc r.a b)) :
    Visible d.L (Icc r.a b) (r.redEye c) ∧ Visible d.L (Icc r.a b) (r.blueEye c) :=
  ⟨Visible.lens (h.tape.regB.mono h.part) hc.m ((ofRealMatCLM K).comp (transpCLM ℝ)),
    Visible.lens (h.tape.regC.mono h.part) hc.w (ofRealMatCLM K)⟩

lemma wick_visible {χ} (hc : r.Wick χ) : Visible d.L (Icc r.a b) χ :=
  Visible.scalar (hc.mask.reg.mono h.part)

lemma signal {c : Cargo K} (hc : c.Reg 4 d.L (Icc r.a b)) {χ} (fw : r.Wick χ)
    {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    Buffer (Icc r.a b) (r.Signal c χ a e true) (r.Signal c χ a e false) := by
  refine Buffer.mono (Buffer.and ?_ ?_) (fun _ _ s => ⟨s.m, s.w⟩) (fun _ _ s => ⟨s.1, s.2⟩)
  · exact Visible.buffered h.Lpos (h.eyes hc).1 (h.wick_visible fw)
      (by payfund [h.hpos, ha]) (by payfund [he])
  · exact Visible.buffered h.Lpos (h.eyes hc).2 (h.wick_visible fw)
      (by payfund [h.hpos, ha]) (by payfund [he])

/-- Buffer between strict and loose, by continuity and periodicity. -/
lemma buffer :
    Buffer (Icc r.a b) (r.Alert f s true) (r.Alert f s false) := by
  have w : Visible d.L (Icc r.a b) d.sfire :=
    Visible.scalar (h.torch.mask.reg.mono (h.part.trans h.sub))
  refine Buffer.mono ((Buffer.and ?_ ?_).and (Buffer.and ?_ ?_))
    (fun _ _ g => ⟨⟨g.m, g.w⟩, g.active, g.pilot⟩) (fun _ _ g => ⟨g.1.1, g.1.2, g.2.1, g.2.2⟩)
  · exact Visible.buffered h.Lpos (Visible.size h.runs.reg.S.m) w
      (by payfund []) (by payfund [])
  · exact Visible.buffered h.Lpos (Visible.size h.runs.reg.S.w) w
      (by payfund []) (by payfund [])
  · exact h.signal h.runs.reg.A f.wick_active (by payfund []) (by payfund [h.dust])
  · exact h.signal h.runs.reg.P f.wick_pilot (by payfund []) (by payfund [])

end Trial

/-! ## Comparing prices with lab or cell coordinates -/

lemma act_cost (A : Mat 3 3) (x : V 3 K) : ‖ofRealMat K A x‖ ≤ ‖A‖ * ‖x‖ :=
  (ofRealMat K A).le_of_opNorm_le (norm_ofRealMat ..).le x

lemma dual_cost (A : Mat 3 3) (x : V 3 K) :
    ‖ofRealMat K (transp A) x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa using act_cost (transp A) x

private lemma compare {q : ℝ} {A B C : Mat 3 3} (h : A = C * B) (hq : ‖C‖ ≤ q)
    (x : V 3 K) :
    ‖ofRealMat K A x‖ ≤ q * ‖ofRealMat K B x‖ := by
  rw [h, ofRealMat_mul, mul_apply_eq_comp]
  exact (act_cost ..).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

lemma eye_cost (r : Slot d) (c : Cargo K) (t x) :
    r.redEye c t x ≤ ‖r.fwd t x‖ * ‖c.m t x‖ ∧
    r.blueEye c t x ≤ ‖r.bwd t x‖ * ‖c.w t x‖ :=
  ⟨dual_cost .., act_cost ..⟩

lemma lab_cost (r : Slot d) (c : Cargo K) (t x) :
    ‖c.m t x‖ ≤ ‖r.bwd t x‖ * r.redEye c t x ∧
    ‖c.w t x‖ ≤ ‖r.fwd t x‖ * r.blueEye c t x := by
  have e : 1 = transp (r.bwd t x) * transp (r.fwd t x) := by
    rw [← transp_mul, fwd_mul_bwd, transp_one]
  have hm := compare e (norm_transp _).le (c.m t x)
  have hw := compare (r.fwd_mul_bwd t x).symm le_rfl (c.w t x)
  rw [ofRealMat_one] at hm hw
  exact ⟨hm, hw⟩

lemma fwd_inv (r : Slot d) (t x) : (r.fwd t x).inverse = r.bwd t x :=
  r.F.inverse_D ..

lemma rest (h : r.F t = id) (x) : r.fwd t x = 1 ∧ r.bwd t x = 1 := by
  have hd : r.fwd t x = 1 := by
    change fderiv ℝ (r.F t) _ = _
    rw [h, fderiv_id]; rfl
  exact ⟨hd, by simpa only [hd, one_mul] using r.fwd_mul_bwd t x⟩

abbrev cellRed (r : Slot d) (c : Cargo K) (t X) :=
  ‖ofRealMat K (transp (r.D t X)) (c.m t (r.place t X))‖
abbrev cellBlue (r : Slot d) (c : Cargo K) (t X) :=
  ‖ofRealMat K (r.D t X).inverse (c.w t (r.place t X))‖

lemma Good.cell_cost (h : r.Good) (c : Cargo K) (t) {X} (hX : X ∈ r.S.dom) :
    r.cellRed c t X ≤ geo d.p * d.h * r.redEye c t (r.place t X) ∧
    r.cellBlue c t X ≤ geo d.p / d.h * r.blueEye c t (r.place t X) := by
  constructor
  · apply compare _ ((norm_transp _).le.trans (h.stage.jac hX))
    rw [h.D_place t hX, transp_mul]
  · apply compare _ (h.stage.inv hX)
    rw [h.D_place t hX, mat_inverse_mul_rev, fwd_inv]

lemma Good.eye_cell (h : r.Good) (c : Cargo K) (t) {X} (hX : X ∈ r.S.dom) :
    r.redEye c t (r.place t X) ≤ geo d.p / d.h * r.cellRed c t X ∧
    r.blueEye c t (r.place t X) ≤ geo d.p * d.h * r.cellBlue c t X := by
  have hd : (fderiv ℝ r.S.label X).det ≠ 0 :=
    h.stage.det hX ▸ pow_ne_zero _ h.hpos.ne'
  constructor
  · apply compare _ ((norm_transp _).le.trans (h.stage.inv hX))
    rw [← transp_mul, h.D_place t hX, mul_assoc, mat_mul_inverse hd, mul_one]
  · apply compare _ (h.stage.jac hX)
    rw [h.D_place t hX, mat_inverse_mul_rev, ← mul_assoc, mat_mul_inverse hd, one_mul, fwd_inv]

/-! ## Entrance data -/

/-- Entrance budget (allows LP losses). -/
abbrev bid (p : TierBudgets) (u : ℝ) := u / p.tierBudget 150000

structure Primed (p : TierBudgets) (u χ : LP.Field ℝ) (c e t : ℝ) : Prop where
  live (x) : u t x ≤ bid p c
  chill (x) : χ t x < 1 → u t x ≤ bid p e
  scale : (p.bond 155990)⁻¹ ≤ e ∧ e ≤ c

lemma Primed.guard {p : TierBudgets} {u χ : LP.Field ℝ} {c e θ t : ℝ} (h : Primed p u χ c e t)
    (ht : θ < 1) : Alarm u χ c e θ true t :=
  ⟨fun x => (h.live x).trans (by payfund [h.scale]),
    fun x hx => (h.chill x (hx.trans_lt ht)).trans (by payfund [h.scale])⟩

structure Seeded (r : Slot d) (c : Cargo K) (χ : LP.Field ℝ) (a e : ℝ) : Prop where
  m : Primed d.p (r.redEye c) χ (red d a) (pale d e) r.a
  w : Primed d.p (r.blueEye c) χ (blue d a) (pale d e) r.a

lemma Seeded.signal {c : Cargo K} {χ a e} (h : r.Seeded c χ a e) :
    r.Signal c χ a e true r.a :=
  ⟨h.m.guard (by norm_num), h.w.guard (by norm_num)⟩

namespace Trial

variable (h : r.Trial s ν q v b)
include h

-- Site prices plus tail on the rest of the box suffice
-- to prime both replay diagnostics.
private lemma seed {c : Cargo K} (hc : c.Reg 4 d.L (Icc r.a b)) {χ} (fw : r.Wick χ)
    {a e : ℝ} (ha : 1 ≤ a) (he : e ∈ Icc (d.p.bond 155960)⁻¹ (d.p.bond 15000)⁻¹)
    (H : ∀ x ∈ perBox d.L, c.Box r.a x e e ∨
      χ r.a x = 1 ∧ r.redEye c r.a x ≤ bid d.p (red d a) ∧
        r.blueEye c r.a x ≤ bid d.p (blue d a)) :
    r.Seeded c χ a e := by
  have sm : pale d e ≤ red d a := by payfund [ha, he.1, he.2, h.ok.pitch]
  have sw : pale d e ≤ blue d a := by payfund [ha, he.1, he.2, h.ok.pitch]
  have se : (d.p.bond 155990)⁻¹ ≤ pale d e := by payfund [he.1]
  have aux x : r.redEye c r.a x ≤ bid d.p (red d a) ∧
      r.blueEye c r.a x ≤ bid d.p (blue d a) ∧
      (χ r.a x < 1 →
        r.redEye c r.a x ≤ bid d.p (pale d e) ∧ r.blueEye c r.a x ≤ bid d.p (pale d e)) := by
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.Lpos x
    rw [← ((h.eyes hc).1.per _ h.first).perShift x k,
      ← ((h.eyes hc).2.per _ h.first).perShift x k,
      ← ((h.wick_visible fw).per _ h.first).perShift x k]
    generalize x + perShift d.L k = y at hk ⊢
    rcases H y hk with (box | ⟨hh, hm, hw⟩)
    · obtain ⟨q, g⟩ := h.focus h.left
      have cost := r.eye_cost c r.a y
      have m : r.redEye c r.a y ≤ bid d.p (pale d e) := by
        payfund [cost.1, box.1, g.norms y, g.crude, g.ord]
      have w : r.blueEye c r.a y ≤ bid d.p (pale d e) := by
        payfund [cost.2, box.2, g.norms y, g.crude, g.ord]
      have nn := (d.p.pos 150000).le
      exact ⟨m.trans (div_le_div_of_nonneg_right sm nn),
        w.trans (div_le_div_of_nonneg_right sw nn), fun _ => ⟨m, w⟩⟩
    · exact ⟨hm, hw, fun hx => (hx.ne hh).elim⟩
  exact ⟨⟨fun x => (aux x).1, fun x hx => ((aux x).2.2 hx).1, se, sm⟩,
    ⟨fun x => (aux x).2.1, fun x hx => ((aux x).2.2 hx).2, se, sw⟩⟩

lemma seed_active (f : Lamps r) : r.Seeded s.A f.active r.amp r.ε := by
  refine h.seed h.runs.reg.A f.wick_active (by payfund [])
    ⟨by payfund [h.dust], h.dust.2⟩ ?_
  intro x hx
  by_cases good : x ∈ r.place r.a '' r.A
  · obtain ⟨X, hX, rfl⟩ := good
    have hm : r.cellRed s.A r.a X ≤ _ := h.enter.active.m X hX
    have hw : r.cellBlue s.A r.a X ≤ _ := h.enter.active.w X hX
    have cost := h.eye_cell s.A r.a (h.inside hX)
    exact .inr ⟨f.enter_active X hX, by payfund [hm, cost.1, h.hpos], by payfund [hw, cost.2, h.hpos]⟩
  · exact .inl (h.enter.active.tail x hx good)

lemma seed_pilot (f : Lamps r) : r.Seeded s.P f.pilot (pilotCharge d.p) (pilotDust d.p) := by
  refine h.seed h.runs.reg.P f.wick_pilot (by payfund []) ⟨by payfund [], by payfund []⟩ ?_
  intro x hx
  by_cases ho : r.c.o = .finish
  · have sp := h.enter.pilot ho
    by_cases good : x ∈ pen d.p
    · have cost := r.eye_cost s.P r.a x
      obtain ⟨hd, hd'⟩ := rest (h.last ho) x
      rw [hd, hd', norm_one] at cost
      exact .inr ⟨f.enter_pilot ho x good, by payfund [cost.1, (sp.tray x).1, h.hpos],
        by payfund [cost.2, (sp.tray x).2, h.hpos]⟩
    · exact .inl ((sp.exact x hx good).relax (by payfund []) (by payfund []))
  · exact .inl ((h.runs.none ho r.a h.first x).relax (by payfund []) (by payfund []))

lemma seeded (f : Lamps r) : r.Alert f s true r.a := by
  have spec x : s.S.Box r.a x (Ms d.p) (Ws d.p) ∧
      (d.sfire r.a x ≤ 0.985 → s.S.Box r.a x (frost d.p) (frost d.p)) := by
    rcases h.enter.prior with (e | prior)
    · rw [e]
      exact ⟨(h.enter.origin.box x).relax (by payfund []) (by payfund []), fun hx =>
        (h.enter.origin.exact x (hx.trans (by norm_num))).relax (by payfund []) (by payfund [])⟩
    · have s := prior r.a ⟨h.card.start_le, le_rfl⟩
      exact ⟨s.box x, s.tail x⟩
  exact ⟨⟨fun x => (spec x).1.1, fun x hx => ((spec x).2 hx).1⟩,
    ⟨fun x => (spec x).1.2, fun x hx => ((spec x).2 hx).2⟩,
    (h.seed_active f).signal, (h.seed_pilot f).signal⟩

end Trial

end VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

end

end OAI.MathematicalPhysics.NavierStokes
