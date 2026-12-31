module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionProofsPara

-- internal

/-!
# Projection and domain descent

Reference V A5.3. Forward evolution respects restriction on outflow
domains. Applying this on the outside gives preservation of support.
We assume valid cone covers exist slice by slice.

Time-dependent domains via `d : ℝ → Set (X 3)`; actual open slice
`Torus.cell (d t)`. Coefficients and Cauchy evolutions on the full torus
throughout, even for support spaces.

* First do the raw problem at level 5 with classical uniqueness on
  domains (`raw`).
* For para, use Picard iteration as bounded perturbation of raw, at
  the same high level. The kernel (zero restriction) is invariant
  through every step (`high`).
* Arbitrary levels follow by density in the kernel (`dense_zero`,
  `same`). Use a cone-cover extension to get this density;
  no dependence of extensions on time needs to be controlled here.
* To change coefficients off the domain, it again suffices to work
  with data at level 5. The induced forcing is supported off the domain;
  use the previous result one level lower (`both`).
* For support-type independence of extension (only the raw equation),
  level-5 solutions supported on the domain also solve the new equation,
  by locality to both sides. Use density once more.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Torus MeasureTheory Set

variable {ι : Type} [Fintype ι] {x y : State ι}

namespace State.EqIn
omit [Fintype ι]
variable {d : Set (X 3)}

theorem refl (x : State ι) (d) : x.EqIn x d := /-impl-/
  ⟨fun _ => .refl _ _, fun _ => .refl _ _⟩

theorem symm (h : x.EqIn y d) : y.EqIn x d := /-impl-/
  ⟨fun i => (h.1 i).symm, fun i => (h.2 i).symm⟩

theorem trans {z} (h : x.EqIn y d) (k : y.EqIn z d) : x.EqIn z d := /-impl-/
  ⟨fun i => (h.1 i).trans (k.1 i), fun i => (h.2 i).trans (k.2 i)⟩

end State.EqIn

namespace Boundary

theorem op_proj (ι : Type) [Fintype ι] (s : ℝ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (bc : Boundary) {c : ConeCover 3} {d}, c.Valid d →
      (Y ι).Op s (Y ι) s (bc.proj c d) (C * c.cost n ^ n) := /-impl-/ by
  obtain ⟨k, hk⟩ := exists_nat_ge (max |s| |s-1|)
  obtain ⟨h1, h2⟩ := max_le_iff.mp hk
  have hC := zero_lt_one.trans_le (ConeCover.one_le_extConst 3 k)
  let n := 1000 * (k+3+10)
  refine ⟨n, _, hC, fun bc c d _ => ?_⟩
  have hle : c.loss k ≤ c.cost n ^ n :=
    pow_le_pow_left₀ (zero_le_one.trans (c.one_le_cost _)) (c.cost_mono (by unfold n; omega)) n
  apply HScale.Op.mono _ (mul_le_mul_of_nonneg_left hle hC.le)
  cases bc with
  | out => exact Y.op_map (c.extend_op _ k h1) (c.extend_op _ k h2)
  | supp => exact Y.op_map (c.trim_op _ k h1) (c.trim_op _ k h2)

variable {c : ConeCover 3} {d : Set (X 3)}

theorem isProj (ι : Type) [Fintype ι] (bc : Boundary) (hc : c.Valid d) :
    (Y ι).IsProj (bc.proj c d) := /-impl-/ by
  have hb : ∀ s, ∃ C, (Y ι).Op s (Y ι) s (bc.proj c d) C := by
    intro s
    obtain ⟨_, _, _, h⟩ := op_proj ι s
    exact ⟨_, h bc hc⟩
  suffices ∀ T, (tor 3).IsProj T → bc.proj c d = State.map (ι := ι) T →
      (Y ι).IsProj (bc.proj c d) by
    cases bc with
    | out => exact this _ hc.extend_isProj rfl
    | supp => exact this _ hc.trim_isProj rfl
  intro T h e
  refine ⟨hb, fun hx => ?_, fun hx => ?_⟩
  · rw [e]
    exact Prod.ext (funext fun i => h.fixed (hx.y1 i)) (funext fun i => h.fixed (hx.y2 i))
  · rw [e]
    exact Prod.ext (funext fun i => h.real (hx.y1 i)) (funext fun i => h.real (hx.y2 i))

theorem eqIn_out (hc : c.Valid d) (hx : (Y ι).Reg x) :
    (out.proj c d x).EqIn x d := /-impl-/
  ⟨fun i => hc.eqIn_extend (hx.y1 i).slow, fun i => hc.eqIn_extend (hx.y2 i).slow⟩

theorem out_eq_iff (hc : c.Valid d) (hx : (Y ι).Reg x) (hy : (Y ι).Reg y) :
    out.proj c d x = out.proj c d y ↔ x.EqIn y d := /-impl-/ by
  constructor
  · intro e
    refine (eqIn_out hc hx).symm.trans ?_
    rw [e]
    exact eqIn_out hc hy
  · intro h
    exact Prod.ext
      (funext fun i => hc.extend_congr (hx.y1 i).slow (hy.y1 i).slow (h.1 i))
      (funext fun i => hc.extend_congr (hx.y2 i).slow (hy.y2 i).slow (h.2 i))

theorem supp_supp (hc : c.Valid d) (hx : (Y ι).Reg x) :
    (supp.proj c d x).SuppIn d := /-impl-/
  ⟨fun i => hc.suppIn_trim (hx.y1 i).slow, fun i => hc.suppIn_trim (hx.y2 i).slow⟩

theorem supp_eq_iff (hc : c.Valid d) (hx : (Y ι).Reg x) :
    supp.proj c d x = x ↔ x.SuppIn d := /-impl-/ by
  refine ⟨fun e => e ▸ supp_supp hc hx, fun h => ?_⟩
  exact Prod.ext (funext fun i => hc.trim_eq (hx.y1 i).slow (h.1 i))
    (funext fun i => hc.trim_eq (hx.y2 i).slow (h.2 i))

end Boundary

open Filter HScale

-- begin internal

namespace State.EqIn
variable {d : Set (X 3)}

private lemma add {x' y' : State ι} (h : x.EqIn y d) (h' : x'.EqIn y' d)
    (hx : (Y ι).Reg x) (hy : (Y ι).Reg y) (hx' : (Y ι).Reg x') (hy' : (Y ι).Reg y') :
    (x+x').EqIn (y+y') d :=
  ⟨fun i => (h.1 i).add (h'.1 i) (hx.y1 i).slow (hy.y1 i).slow (hx'.y1 i).slow (hy'.y1 i).slow,
   fun i => (h.2 i).add (h'.2 i) (hx.y2 i).slow (hy.y2 i).slow (hx'.y2 i).slow (hy'.y2 i).slow⟩

private lemma sub (hx : (Y ι).Reg x) (hy : (Y ι).Reg y) :
    (x-y).EqIn 0 d ↔ x.EqIn y d :=
  and_congr (forall_congr' fun i => eqIn_sub_zero (hx.y1 i).slow (hy.y1 i).slow)
    (forall_congr' fun i => eqIn_sub_zero (hx.y2 i).slow (hy.y2 i).slow)

private lemma lim (hc : ∃ c : ConeCover 3, c.Valid d) {s : ℝ} {u v : ℕ → State ι}
    (hx : (Y ι).Lim s u atTop x) (hy : (Y ι).Lim s v atTop y)
    (he : ∀ i, (u i).EqIn (v i) d) : x.EqIn y d := by
  obtain ⟨_, hc⟩ := hc
  obtain ⟨_, p⟩ := (Boundary.isProj ι .out hc).bounded s
  apply (Boundary.out_eq_iff hc hx.has.reg hy.has.reg).mp
  refine (p.lim hx).unique ((p.lim hy).congr ?_)
  filter_upwards [hx.ev, hy.ev] with i hu hv
  exact ((Boundary.out_eq_iff hc hu.reg hv.reg).mpr (he i)).symm

private lemma intv (hc : ∃ c : ConeCover 3, c.Valid d) {s r t : ℝ} {u v : ℝ → State ι}
    (hx : (Y ι).Intble s u (volume.restrict (uIcc r t)))
    (hy : (Y ι).Intble s v (volume.restrict (uIcc r t)))
    (he : ∀ᵐ i ∂volume.restrict (uIcc r t), (u i).EqIn (v i) d) :
    ((Y ι).intv r t u).EqIn ((Y ι).intv r t v) d := by
  obtain ⟨_, hc⟩ := hc
  obtain ⟨_, p⟩ := (Boundary.isProj ι .out hc).bounded s
  rw [← Boundary.out_eq_iff hc hx.intv_has.reg hy.intv_has.reg, p.intv hx, p.intv hy]
  apply intv_congr
  filter_upwards [he, hx.ae, hy.ae] with i e hu hv
  exact (Boundary.out_eq_iff hc hu.reg hv.reg).mpr e

/-! ## Bridge to finite propagation -/

private lemma field_aux {s} {u : X 3 → ι → ℂ} (h : Torus.Has s u) :
    (∀ i, Torus.EqIn (fc fun x => u x i) (fc fun _ => 0) d) ↔ EqOn u 0 (cell d) := by
  have e := eqIn_fc_pi_iff (s := cell d) h.per h.cont
    (show Per 0 from fun _ _ => rfl) continuous_const
  simpa only [Pi.zero_apply, eqIn_cell, (isOpen_cell _).interior_eq] using e

private lemma fields {n} {u : YData (ι → ℂ)} (h : YHas n u) :
    u.state.EqIn 0 d ↔ EqOn u.1 0 (cell d) ∧ EqOn u.2 0 (cell d) := by
  rw [← YData.state_zero]
  exact and_congr (field_aux h.1) (field_aux h.2)

end State.EqIn

-- end internal

namespace LinearEq.Valid

variable {a b : LinearEq ι} {m : Mode} {I : Set ℝ} {d : ℝ → Set (X 3)} {s r t : ℝ}
variable {f g : ℝ → State ι}

-- begin internal

private lemma slice_has (h : a.Valid m I s) (ht : t ∈ I) : Torus.Has 5 (slice a t) := by
  obtain ⟨_, hl⟩ := h.low
  exact (hl.bd t ht).1

private theorem raw (h : a.Valid .raw I 5) (ho : Outflow a.wp I d)
    (hr : r ∈ I) (ht : t ∈ I) (hle : r ≤ t)
    (hx : (Y ι).Has 5 x) (he : x.EqIn 0 (d r)) :
    (a.U .raw t r x).EqIn 0 (d t) := by
  rcases hle.eq_or_lt with rfl | lt
  · rwa [h.U_self hr hx]
  have sub := h.interval.out hr ht
  have h' := h.subset sub ordConnected_Icc isCompact_Icc
  have hz := homogeneous_complex lt (left_mem_Icc.mpr hle) (by decide : 4 ≤ 5) (A := a)
  norm_num only [Nat.cast_ofNat] at hz
  obtain ⟨u, hu, eq⟩ := hz h' hx
  obtain ⟨_, hl⟩ := h'.low
  have hp : Energy.Regular a.prin (slab (Icc r t)) := ⟨hl.c1, hl.good⟩
  have q := Energy.Quiet.of_linear hp hl.cont.snd hu.smooth
    (fun x hx => (hu.eqn x hx).trans (add_zero _))
  have hc : IsClosed (slab (Icc r t)) := isClosed_Icc.preimage (continuous_apply 0)
  obtain ⟨M, hM⟩ := (compact_image_slab isCompact_Icc hl.cont
    (fun _ hp => (h'.slice_has hp).per)).exists_bound_of_continuousOn continuous_fst.continuousOn
  have r0 := left_mem_Icc.mpr hle
  have e0 : (ydata u r).state = x := (eq r r0).trans (h.U_self hr hx)
  have hz' := (State.EqIn.fields (hu.path.has r r0)).mp (e0.symm ▸ he)
  have endzero := Energy.zero_outflow hle (ho.mono sub) hp
    ⟨M, fun _ hx => hM _ ⟨_, hx, rfl⟩⟩ (q.mono (closure_minimal inter_subset_left hc))
    (fun _ hy => ⟨hz'.1 hy, hz'.2 hy⟩)
  have t1 := right_mem_Icc.mpr hle
  rw [← eq t t1, State.EqIn.fields (hu.path.has t t1)]
  have z {y} (hy : y ∈ cell (d t)) : jet u (pd 0 u) (X.cons t y) = 0 :=
    endzero (subset_closure (by simp [slab, tube, hy, hle]))
  exact ⟨fun _ hy => congrFun (z hy) none, fun _ hy => congrFun (z hy) (some 0)⟩

/-! ## Propagation -/

/-- Forward propagation of equality of data (with possibly different coefficients). -/
private def Carries (a b : LinearEq ι) (m : Mode) (I : Set ℝ) (s : ℝ)
    (d : ℝ → Set (X 3)) : Prop :=
  ∀ ⦃r t⦄, r ∈ I → t ∈ I → r ≤ t → ∀ ⦃x y⦄, (Y ι).Has s x → (Y ι).Has s y →
    x.EqIn y (d r) → (a.U m t r x).EqIn (b.U m t r y) (d t)

private lemma self (h : a.Valid m I s)
    (he : ∀ ⦃r t⦄, r ∈ I → t ∈ I → r ≤ t → ∀ ⦃x⦄, (Y ι).Has s x →
      x.EqIn 0 (d r) → (a.U m t r x).EqIn 0 (d t)) :
    Carries a a m I s d := by
  intro r t hr ht hle x y hx hy eq
  obtain ⟨_, op⟩ := h.evol.op ht hr
  rw [← State.EqIn.sub (op.has hx).reg (op.has hy).reg, ← op.sub hx hy]
  exact he hr ht hle (hx.sub hy) ((State.EqIn.sub hx.reg hy.reg).mpr eq)

private lemma ae_seg {P : ℝ → Prop} (ho : OrdConnected I)
    (hr : r ∈ I) (ht : t ∈ I) (hle : r ≤ t)
    (h : ∀ᵐ p ∂volume.restrict I, P p) :
    ∀ᵐ p ∂volume.restrict (Set.uIcc r t), p ∈ I ∧ r ≤ p ∧ p ≤ t ∧ P p := by
  rw [uIcc_of_le hle]
  have s := ho.out hr ht
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae_restrict_of_subset s h]
    with p hp h
  exact ⟨s hp, hp.1, hp.2, h⟩

private lemma Carries.run (e : Carries a b m I s d)
    (ha : a.Valid m I s) (hb : b.Valid m I s)
    (hc : ∀ t ∈ I, ∃ c : ConeCover 3, c.Valid (d t))
    (hr : r ∈ I) (ht : t ∈ I) (hle : r ≤ t)
    (hx : (Y ι).Has s x) (hy : (Y ι).Has s y) (he : x.EqIn y (d r))
    (hf : (Y ι).Intble s f (volume.restrict I))
    (hg : (Y ι).Intble s g (volume.restrict I))
    (heg : ∀ᵐ p ∂volume.restrict I, p ∈ I → r ≤ p → (f p).EqIn (g p) (d p)) :
    (a.run m r x f t).EqIn (b.run m r y g t) (d t) := by
  have sub := ha.interval.uIcc_subset hr ht
  have h1 := (ha.intble_U ht hf).subset sub
  have h2 := (hb.intble_U ht hg).subset sub
  apply (e hr ht hle hx hy he).add _ (ha.evol.has ht hr hx).reg
    (hb.evol.has ht hr hy).reg h1.intv_has.reg h2.intv_has.reg
  apply State.EqIn.intv (hc _ ht) h1 h2
  filter_upwards [ae_seg ha.interval hr ht hle (hf.ae.and (hg.ae.and heg))]
    with p ⟨hp, l, u, hf, hg, h⟩
  exact e hp ht u hf hg (h hp l)

private lemma run_zeros (h : a.Valid m I s) (hr : r ∈ I) (ht : t ∈ I) :
    a.run m r 0 0 t = 0 := by
  obtain ⟨_, op⟩ := h.evol.op ht hr
  rw [run_zero h hr ht, op.zero]

private lemma gen_has (h : a.Valid m I s) (ht : t ∈ I) (hx : (Y ι).Has s x) :
    (Y ι).Has (s-1) (a.gen m t x) := by
  obtain ⟨_, op⟩ := h.op_gen
  exact (op _ ht).has hx

private lemma gen_zero (h : a.Valid m I s) (ht : t ∈ I) (hx : (Y ι).Has s x)
    {D} (he : x.EqIn 0 D) (ml : m.Local D) :
    (a.gen m t x).EqIn 0 D := by
  obtain ⟨_, op⟩ := h.op_gen
  rw [← (op _ ht).zero]
  exact local_gen h.level (h.slice_has ht) (h.slice_has ht) (fun _ _ => rfl) hx
    ((Y ι).has_zero _) he ml

private lemma dense (hx : (Y ι).Has s x) :
    ∃ u : ℕ → State ι, (∀ n, (Y ι).Has 5 (u n)) ∧ (Y ι).Lim s u atTop x := by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp ((Y ι).dense_fast s ⟨x, hx⟩)
  exact ⟨_, fun n => hu n 5, lim_val_iff.mpr hl⟩

private lemma dense_zero {D : Set (X 3)} (hc : ∃ c : ConeCover 3, c.Valid D)
    (hx : (Y ι).Has s x) (he : x.EqIn 0 D) :
    ∃ u : ℕ → State ι, (∀ n, (Y ι).Has 5 (u n)) ∧ (∀ n, (u n).EqIn 0 D) ∧
      (Y ι).Lim s u atTop x := by
  obtain ⟨u, hu, hl⟩ := dense hx
  obtain ⟨c, hc⟩ := hc
  have p := Boundary.isProj ι .out hc
  obtain ⟨_, ps⟩ := p.bounded s
  obtain ⟨_, ph⟩ := p.bounded 5
  have h := hl.sub (ps.lim hl)
  rw [(Boundary.out_eq_iff hc hx.reg (Y ι).reg_zero).mpr he, ps.zero, sub_zero] at h
  exact ⟨_, fun n => (hu n).sub (ph.has (hu n)), fun n =>
    (State.EqIn.sub (hu n).reg (ph.has (hu n)).reg).mpr
      (Boundary.eqIn_out hc (hu n).reg).symm, h⟩

private lemma five (h : a.Valid m I s) : a.Valid m I 5 :=
  h.of_low m (by norm_num) (by norm_num)

private lemma change_eq (h : a.Valid m I 5) (hb : b.Valid m I 5)
    (hr : r ∈ I) (ht : t ∈ I) (hx : (Y ι).Has 5 x) :
    let f := force (a.gen m) (b.gen m) (fun p => b.U m p r x)
    (Y ι).Intble (5-1) f (volume.restrict I) ∧ b.U m t r x = a.run m r x f t := by
  have c := hb.cont_U hr hx
  have hf := ((hb.cont_gen c).sub (h.cont_gen c)).intble h.compact (μ := volume)
  refine ⟨hf, ?_⟩
  have le := sub_le_self (5 : ℝ) zero_le_one
  exact (h.lower le (by intro; norm_num)).evol.duhamel hr hf
    (((force_iff _).mp (hb.evol.sol hr hx)).lower le) (hb.U_self hr hx) ht

-- end internal

/-! ## Restriction -/

section Out

variable (h : a.Valid m I s) (ho : Outflow a.wp I d)
  (hl : ∀ t ∈ I, m.Local (d t))
  (hc : ∀ t ∈ I, ∃ c : ConeCover 3, c.Valid (d t))
include h ho hl hc

-- begin internal

/-- Propagation for one operator, at level 5. For para, run Picard relative
to raw; `step` checks kernel invariance. -/
private lemma high : Carries a a m I 5 d := by
  have r0 : a.Valid .raw I 5 := h.of_low _ (by norm_num) (by norm_num)
  have e : Carries a a .raw I 5 d := r0.self (fun _ _ hr ht le _ hx he => r0.raw ho hr ht le hx he)
  cases m with
  | raw => exact e
  | para c k =>
    have p := h.para c k 5
    obtain ⟨C, hC, gap⟩ := r0.gap c k
    have q : (Y ι).Perturbation I 5 (a.gen .raw) (a.gen (.para c k)) (a.U .raw) C := by
      refine ⟨r0.evol, p.generator, hC, fun t ht => ?_⟩
      suffices ∀ {f : State ι → State ι}, (Y ι).Op 5 (Y ι) 5 f C →
          (Y ι).Op 5 (Y ι) 5 (fun x => -f x) C by simpa only [neg_sub] using this (gap ht)
      intro f op
      exact ⟨fun hx hy => by rw [op.add hx hy, neg_add],
        fun z _ hx => by rw [op.smul z hx, smul_neg], fun hx => (op.bd hx).neg⟩
    apply p.self
    intro r t hr ht hle x hx he
    obtain ⟨u, hu, ur, v, v0, vstep, hv, hlim⟩ := q.picard hr hx
    have step (n) : ∀ t ∈ I, r ≤ t → (v n t).EqIn 0 (d t) := by
      induction n with
      | zero => intro t ht _; rw [v0 ht]; exact .refl _ _
      | succ n ih =>
        intro t ht hle
        rw [vstep _ ht, ← r0.run_zeros hr ht]
        apply Carries.run e r0 r0 hc hr ht hle hx ((Y ι).has_zero _) he (q.intble (hv n))
          ((Y ι).intble_zero _ _)
        refine Eventually.of_forall fun j hj hj' => ?_
        have xj := (hv n).has hj
        exact (State.EqIn.sub (p.gen_has hj xj).reg (r0.gen_has hj xj).reg).mpr
          ((p.gen_zero hj xj (ih j hj hj') (hl j hj)).trans
            (r0.gen_zero hj xj (ih j hj hj') trivial).symm)
    rw [← p.evol.eq hr hu ur ht]
    exact State.EqIn.lim (hc _ ht) (hlim t ht) ((Y ι).has_zero _).lim_const
      (fun n => step n t ht hle)

/-- Arbitrary level by density in the kernel. -/
private lemma same : Carries a a m I s d := by
  apply h.self
  intro r t hr ht hle x hx he
  obtain ⟨u, hu, he, hlm⟩ := dense_zero (hc r hr) hx he
  obtain ⟨_, op⟩ := h.evol.op ht hr
  rw [← op.zero]
  exact State.EqIn.lim (hc _ ht) (op.lim hlm) (op.lim ((Y ι).has_zero _).lim_const)
    (fun n => h.high ho hl hc hr ht hle (hu n) ((Y ι).has_zero _) (he n))

/-- To change operator, by density consider data at level 5. By `change_eq`,
this reduces to `same` at level 4 with a forcing vanishing locally. -/
private lemma both (hb : b.Valid m I s)
    (hab : ∀ t ∈ I, EqOn (slice a t) (slice b t) (cell (d t))) :
    Carries a b m I s d := by
  intro r t hr ht hle x y hx hy he
  apply (h.same ho hl hc hr ht hle hx hy he).trans
  obtain ⟨u, hu, lim⟩ := dense hy
  obtain ⟨_, oa⟩ := h.evol.op ht hr
  obtain ⟨_, ob⟩ := hb.evol.op ht hr
  refine State.EqIn.lim (hc _ ht) (oa.lim lim) (ob.lim lim) ?_
  intro n
  obtain ⟨hf, eq⟩ := h.five.change_eq hb.five hr ht (hu n)
  rw [eq, ← run_zero h hr ht]
  have le : (5 : ℝ)-1 ≤ 5 := by norm_num
  have h4 := h.five.lower le (by intro; norm_num)
  apply Carries.run (h4.same ho hl hc) h4 h4 hc hr ht hle ((hu n).lower le)
    ((hu n).lower le) (.refl _ _) ((Y ι).intble_zero _ _) hf
  refine Eventually.of_forall fun p hp _ => ?_
  have reg := hb.five.evol.has hp hr (hu n)
  have e := local_gen h.five.level (h.slice_has hp) (hb.slice_has hp)
    (hab p hp) reg reg (.refl _ _) (hl p hp)
  exact ((State.EqIn.sub (hb.five.gen_has hp reg).reg (h.five.gen_has hp reg).reg).mpr e.symm).symm

-- end internal

variable
  (hr : r ∈ I) (ht : t ∈ I) (hle : r ≤ t)
  (hx : (Y ι).Has s x) (hy : (Y ι).Has s y)
  (he : x.EqIn y (d r))
include hr ht hle hx hy he

theorem U_out :
    (a.U m t r x).EqIn (a.U m t r y) (d t) := /-impl-/
  h.same ho hl hc hr ht hle hx hy he

theorem U_out_congr (hb : b.Valid m I s)
    (hab : ∀ t ∈ I, EqOn (slice a t) (slice b t) (cell (d t))) :
    (a.U m t r x).EqIn (b.U m t r y) (d t) := /-impl-/
  h.both ho hl hc hb hab hr ht hle hx hy he

variable (hf : (Y ι).Intble s f (volume.restrict I))
  (hg : (Y ι).Intble s g (volume.restrict I))
  (heg : ∀ᵐ t ∂volume.restrict I, (f t).EqIn (g t) (d t))
include hf hg heg

theorem run_out :
    (a.run m r x f t).EqIn (a.run m r y g t) (d t) := /-impl-/
  Carries.run (h.same ho hl hc) h h hc hr ht hle hx hy he hf hg
    (heg.mono fun _ e _ _ => e)

theorem run_out_congr (hb : b.Valid m I s)
    (hab : ∀ t ∈ I, EqOn (slice a t) (slice b t) (cell (d t))) :
    (a.run m r x f t).EqIn (b.run m r y g t) (d t) := /-impl-/
  Carries.run (h.both ho hl hc hb hab) h hb hc hr ht hle hx hy he hf hg
    (heg.mono fun _ e _ _ => e)

end Out

/-! ## Support -/

section Supp

-- begin internal

private lemma exterior (hc : ∀ t ∈ I, ∃ c : ConeCover 3, c.Valid (d t)) :
    ∀ t ∈ I, ∃ c : ConeCover 3, c.Valid (outside (d t)) := by
  intro t ht; obtain ⟨_, h⟩ := hc t ht
  exact ⟨_, h.neg⟩

private lemma sides {D} (hx : (Y ι).Has (5-1) x) (hy : (Y ι).Has (5-1) y)
    (h : x.EqIn y D) (k : x.EqIn y (outside D)) : x = y := by
  have aux {s} {u v : Torus.D 3} (hu : (tor 3).Has s u) (hv : (tor 3).Has s v)
      (hs : (3 : ℕ) / (2 : ℝ) < s) (h : EqIn u v D) (k : EqIn u v (outside D)) : u = v := by
    have su := hu.tor_summable hs
    have sv := hv.tor_summable hs
    rw [← eqIn_cell, eqIn_syn_iff su sv, (isOpen_cell _).interior_eq] at h k
    rw [cell_outside] at k
    rw [← fc_syn su, ← fc_syn sv]
    congr 1
    funext z
    by_cases hz : z ∈ closure (cell D)
    · exact h.closure (continuous_syn su) (continuous_syn sv) hz
    · exact k hz
  exact Prod.ext (funext fun i => aux (hx.y1 i) (hy.y1 i) (by norm_num) (h.1 i) (k.1 i))
    (funext fun i => aux (hx.y2 i) (hy.y2 i) (by norm_num) (h.2 i) (k.2 i))

-- end internal

variable (h : a.Valid m I s)
  (ho : Outflow a.wp I (fun t => outside (d t)))
  (hl : ∀ t ∈ I, m.Local (outside (d t)))
  (hc : ∀ t ∈ I, ∃ c : ConeCover 3, c.Valid (d t))
  (hr : r ∈ I) (ht : t ∈ I) (hle : r ≤ t)
  (hx : (Y ι).Has s x) (he : x.SuppIn (d r))
include h ho hl hc hr ht hle hx he

theorem U_supp :
    (a.U m t r x).SuppIn (d t) := /-impl-/ by
  obtain ⟨_, op⟩ := h.evol.op ht hr
  have e := h.U_out ho hl (exterior hc) hr ht hle hx ((Y ι).has_zero _) he
  rwa [op.zero] at e

omit hl in
/-- For true waves only: independence of coefficient extension.
(In the para case even on supported inputs the operator can
sample coefficients from outside the domain.) -/
theorem U_supp_congr (hb : b.Valid m I s) (hm : m = .raw)
    (hab : ∀ t ∈ I, EqOn (slice a t) (slice b t) (cell (d t))) :
    a.U m t r x = b.U m t r x := /-impl-/ by
  subst m
  obtain ⟨_, oa⟩ := h.evol.op ht hr
  obtain ⟨_, ob⟩ := hb.evol.op ht hr
  obtain ⟨u, hu, he, lim⟩ := dense_zero (exterior hc r hr) hx he
  refine (ob.lim lim).unique ((oa.lim lim).congr ?_) |>.symm
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [(hb.five.change_eq h.five hr ht (hu n)).2, ← run_zero hb hr ht]
  apply run_congr
  rw [Set.uIcc_of_le hle]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  have hp' := h.interval.out hr ht hp
  have hy := h.five.evol.has hp' hr (hu n)
  have hs := h.five.U_supp ho (fun _ _ => trivial) hc hr hp' hp.1 (hu n) (he n)
  exact sub_eq_zero.mpr (sides (h.five.gen_has hp' hy) (hb.five.gen_has hp' hy)
    (local_gen h.five.level (h.slice_has hp') (hb.slice_has hp')
      (hab _ hp') hy hy (.refl _ _) trivial)
    ((h.five.gen_zero hp' hy hs trivial).trans (hb.five.gen_zero hp' hy hs trivial).symm))

variable (hf : (Y ι).Intble s f (volume.restrict I))
  (hef : ∀ᵐ t ∂volume.restrict I, (f t).SuppIn (d t))
include hf hef

theorem run_supp :
    (a.run m r x f t).SuppIn (d t) := /-impl-/ by
  have e := h.run_out ho hl (exterior hc) hr ht hle hx ((Y ι).has_zero _) he hf
    ((Y ι).intble_zero _ _) hef
  rwa [h.run_zeros hr ht] at e

omit hl in
theorem run_supp_congr (hb : b.Valid m I s) (hm : m = .raw)
    (hab : ∀ t ∈ I, EqOn (slice a t) (slice b t) (cell (d t))) :
    a.run m r x f t = b.run m r x f t := /-impl-/ by
  exact congrArg₂ (· + ·) (h.U_supp_congr ho hc hr ht hle hx he hb hm hab)
    ((Y ι).intv_congr ((ae_seg h.interval hr ht hle (hf.ae.and hef)).mono
      (fun _ ⟨hp, _, le, hx, he⟩ => h.U_supp_congr ho hc hp ht le hx he hb hm hab)))

end Supp

end LinearEq.Valid

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
