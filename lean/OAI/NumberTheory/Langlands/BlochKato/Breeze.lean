module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Voice
public import OAI.NumberTheory.Langlands.BlochKato.Weighs
public import OAI.NumberTheory.Langlands.PhaseUnfold
public import OAI.NumberTheory.Langlands.BlochKato.Cutting
public import OAI.NumberTheory.Langlands.BlochKato.Echo
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.Energy
import OAI.NumberTheory.Langlands.BlochKato.Radar.Projection
import OAI.NumberTheory.Langlands.BlochKato.Float
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-!
## Ordinary pull-channel voices
-/

section

namespace Radar

variable {R : Radar F} {i : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → Gauge F}
  {P : Type} [MeasurableSpace P] {ν : Measure P}

lemma GaugeLaws.qmp (h : R.GaugeLaws i μ g) {f : P → Ω}
    (hf : Measure.QuasiMeasurePreserving f ν μ) :
    R.GaugeLaws i ν (g ∘ f) where
  reads z := h.reads (f z)
  dominates z := h.dominates (f z)
  invariant z := h.invariant (f z)
  meas M := (h.meas M).comp_quasiMeasurePreserving hf
  unit := by
    obtain ⟨u,k,hk,h⟩ := h.unit
    exact ⟨u, k ∘ f, hk.comp hf.measurable, hf.ae h⟩

variable [F.Sound] [Fam.OrdinaryAPI] [Fam.BasicAPI] [Fam.PaintAPI]
  [Scope.RoomAPI] [Scope.MeasAPI] [Scope.SunAPI]

lemma GaugeLaws.voice (h : R.GaugeLaws i μ g) (M : F.Model)
    (hi : ∀ d, Integrable (fun z => (g z).val d) μ) :
    F.Voice μ (fun x z => (g z).J x M) (fun x z => (g z).Jpt x M) := by
  have a : Weighs g μ (fun _ => 1) := ⟨aemeasurable_const, fun d => by simpa using hi d⟩
  have v x : Integrable (fun z => (g z).Jpt x M) μ := by
    simpa using a.integrable_Jpt h x M
  refine ⟨fun {y} _ => v (.ind y), v, fun {w} hw => ?_⟩
  have b : Weighs g μ w := ⟨hw.aestronglyMeasurable.aemeasurable, fun d => by
    simpa only [mul_comm _ (w _)] using (int_mul_top (hi d) hw)⟩
  simpa only [mul_comm (w _)] using b.response_Jpt h M

variable {p : Nat.Primes}

lemma Core.voice_axis (h : R.Core) (hp : p ∈ B.good) (i)
    {f} (hf : Measure.QuasiMeasurePreserving f (legMeasure G p) (phaseMeasure G p))
    (M : F.Model) :
    F.Voice (legMeasure G p)
      (fun x z => (R.axis i p (f z)).J x M) (fun x z => (R.axis i p (f z)).Jpt x M) := by
  refine ((h.axis_laws i hp).qmp hf).voice M (fun d => ?_)

  let m := B.depth p (B.side i d)
  obtain ⟨D,-,hD⟩ := m.bounded
  have a := (m.measurable.mono (B.m_le p) le_rfl).comp hf.measurable
  exact (Integrable.of_bound a.aestronglyMeasurable D (.of_forall fun z => hD _)).congr
    (hf.ae (Filter.EventuallyEq.symm (h.axis_val i hp d)))

variable [SecondCountableTopology G]

lemma Core.voice_leg (h : R.Core) (p : Nat.Primes) (n) (M : F.Model) :
    F.Voice (legMeasure G p)
      (fun x z => (R.rel (phaseLeg (B.phi p) n z)).J x M)
      (fun x z => (R.rel (phaseLeg (B.phi p) n z)).Jpt x M) := by
  have hf := quasiMeasurePreserving_phaseLeg p (B.phi p) n
  refine (h.rel_laws.qmp hf).voice M (fun d => ?_)
  obtain ⟨D,hD⟩ := (B.age d).bounded
  have a := (B.age d).measurable.comp hf.measurable
  exact (Integrable.of_bound a.aestronglyMeasurable D (.of_forall fun z => hD _)).congr
    (hf.ae (Filter.EventuallyEq.symm (h.rel_val d)))

end Radar
end

/-!
## Ordinary readings pulled to rays
-/

section

namespace Radar

@[expose]
noncomputable def pullPt (R : Radar F) (p : Nat.Primes) (s : ℝ) (z : PhasePair G p)
    (x : Score2 F.Generic) (M : F.Model) : ℝ :=
  B.rayPull z s (fun w => (R.axis false p w).Jpt x M)
    (fun w => (R.axis true p w).Jpt x M) (fun y => (R.rel y).Jpt x M)

namespace Core

variable [F.Sound] [SecondCountableTopology G]
  [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.RoomAPI] [Scope.SunAPI]
  {R : Radar F} (h : R.Core)
include h

lemma rel_set (p : Nat.Primes) {M : F.Model} (hm : M.Boxed) :
    ∃ t : Finset ℤ, ∀ᵐ z ∂legMeasure G p, ∀ x n, n ∉ t →
      (R.rel (phaseLeg (B.phi p) n z)).Jpt x M = 0 := by
  obtain ⟨d,-,⟨_,hd⟩,hn⟩ := hm
  obtain ⟨t,ht⟩ := B.exists_finset_of_inPitch (p := p) hd
  use t
  filter_upwards [ae_all_iff.mpr (fun n =>
    (quasiMeasurePreserving_phaseLeg p (B.phi p) n).ae (h.rel_val d))] with z hz x n he
  have hg := h.rel_laws.reads (phaseLeg (B.phi p) n z)
  have e := F.pf.global_null hg ((hz n).trans (ht z n he)) hn
  erw [Gauge.Jpt, ← e, hg.pt_free, hg.valid.sf.J_zero_right]

variable [Fam.BasicAPI] [Scope.MeasAPI]

lemma voice_pull {p} (hp : p ∈ B.good) {s} (hs : 0 ≤ s) {M : F.Model} (hm : M.Boxed) :
    F.Voice (legMeasure G p) (fun y z => R.pull p s z y M) (fun x z => R.pullPt p s z x M) := by
  obtain ⟨t,ht⟩ := h.rel_set p hm
  have hb (n) : MemLp (fun z => Surface.rayFactor s (phaseLeg (B.phi p) n z))
      ⊤ (legMeasure G p) := by
    refine MemLp.of_bound ?_ 1 (.of_forall fun z => ?_)
    · unfold Surface.rayFactor; fun_prop
    · rw [Real.norm_of_nonneg (Surface.rayFactor_nonneg hs _)]
      exact min_le_left ..
  have hu := h.voice_axis hp false Measure.quasiMeasurePreserving_fst M
  have hv := h.voice_axis hp true Measure.quasiMeasurePreserving_snd M
  have ha := hu.add (hv.mul (memLp_const s))
  have hl := Fam.Voice.sum (s := t) fun n _ => (h.voice_leg p n M).mul (hb n)
  refine (ha.add hl).congr (fun {y} _ => ?_) (fun x => ?_)
  · filter_upwards [ht] with z hz
    symm
    exact B.rayPull_eq_sum z _ _ _ (hz (.ind y))
  · filter_upwards [ht] with z hz
    symm
    exact B.rayPull_eq_sum z _ _ _ (hz x)

end Core
end Radar
end

/-!
## Accuracy of ordinary pulled readings
-/

section

variable [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}
  {p : Nat.Primes} {m : Mesh} {C : Script.Chart B A}

namespace Surface

private lemma pull_error (B : Surface G) (z : PhasePair G p) {s} (hs : 0 ≤ s)
    {d} (hd : (B.age d).Compact) {h v f h' v' f'} (hf : B.FiniteLegs z f)
    {k : ℝ} (hh : |h z.1 - h' z.1| ≤ k * B.depth p (B.side false d) z.1)
    (hv : |v z.2 - v' z.2| ≤ k * B.depth p (B.side true d) z.2)
    (hb : ∀ n, |f (phaseLeg (B.phi p) n z) - f' (phaseLeg (B.phi p) n z)| ≤
      k * B.age d (phaseLeg (B.phi p) n z)) :
    |B.rayPull z s h v f - B.rayPull z s h' v' f'| ≤ k * B.foot z s d := by
  have a := (B.finiteLegs_of_compact z hd).smul k
  have b : B.FiniteLegs z (f - f') :=
    a.of_vanish fun n hn => abs_nonpos_iff.mp ((hb n).trans hn.le)
  have c : B.FiniteLegs z f' := by simpa using hf.sub b
  rw [← B.rayPull_sub _ _ _ _ _ _ hf c, foot, ← B.rayPull_smul]

  apply abs_le.mpr
  rw [← B.rayPull_neg]
  exact ⟨B.rayPull_mono _ hs a.neg b (abs_le.mp hh).1 (abs_le.mp hv).1
      (fun n => (abs_le.mp (hb n)).1),
    B.rayPull_mono _ hs b a (abs_le.mp hh).2 (abs_le.mp hv).2 (fun n => (abs_le.mp (hb n)).2)⟩

end Surface

namespace Kit.Snap.Valid

variable [Fam.OrdinaryAPI] [Fam.BasicAPI] [Fam.PaintAPI]
  [Scope.RoomAPI] [Scope.SunAPI]
  [Fam.SweepAPI] [StabilizeAPI] {S : K.Snap A} {w : Place A} {ε : ℝ}
  (h : S.Valid) (k : K.Valid) (hc : C.Good) (a : S.Accurate w C ε)
  (y : K.remote.Refs A) (x : State K.X A)
include h k hc a

private lemma margin {g : Gauge F} (hg : g.Reads)
    (hd : g.val K.deepSlot = 0) (v : LHom B.D ℝ)
    (hv : ∀ j, g.val (C.d j) = v (C.d j)) :
    |g.Jpt (K.draw w x) (S.cast C y) -
      g.scope.J (K.draw w x) (g.scope.sun (K.draw w ((C.script.see v).state K.X)))| ≤
      dist x 0 * ε * v C.total := by
  have := k.cart.sound
  have pt : g.scope.pt (S.cast C y) = g.scope.pt (S.close C) :=
    (F.pf.global_null hg hd (h.glue_close hc y).1).symm
  apply (hg.valid.sf.abs_J_right ..).trans
  rw [pt, ← k.cart.draw_zero w, k.cart.dist_draw, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.accurate_local k hg hc a v hv) dist_nonneg

variable (e : K.Eyes)
include e

private lemma margin_rel :
    ∀ᵐ z ∂kappa G,
      |(K.radar.rel z).Jpt (K.draw w x) (S.cast C y) - K.engine.Jrel C.script x z| ≤
      dist x 0 * ε * B.age C.total z := by
  filter_upwards [k.radar.rel_val K.deepSlot,
    ae_all_iff.mpr (fun j => k.radar.rel_val (C.d j))] with z hd hv
  have hh := h.margin k hc a y x (k.radar.rel_laws.reads z) (by simpa using hd) (B.readRel z) hv
  rw [e.sees_rel.J] at hh
  exact hh

private lemma margin_axis (hp : p ∈ B.good) (i) :
    ∀ᵐ z ∂phaseMeasure G p,
      |(K.radar.axis i p z).Jpt (K.draw w x) (S.cast C y) -
        K.engine.Jaxis i C.script x p z| ≤
      dist x 0 * ε * B.depth p (B.side i C.total) z := by
  filter_upwards [k.radar.axis_val i hp K.deepSlot,
    ae_all_iff.mpr (fun j => k.radar.axis_val i hp (C.d j))] with z hd hv
  have hh := h.margin k hc a y x ((k.radar.axis_laws i hp).reads z)
    (by simpa [K.depth_deep hp] using hd) (B.readAxis i p z) hv
  rw [(e.sees_axis _ hp).J] at hh
  exact hh

lemma margin_pull [SecondCountableTopology G] (hp : p ∈ B.good) {s} (hs : 0 ≤ s)
    (hy : (S.cast C y).Boxed) :
    ∀ᵐ z ∂legMeasure G p,
      |K.radar.pullPt p s z (K.draw w x) (S.cast C y) - K.engine.pull C.script x p s z| ≤
      dist x 0 * ε * B.foot z s C.total := by
  have := k.cart.sound
  obtain ⟨t,ht⟩ := k.radar.toCore.rel_set p hy
  filter_upwards [
    ht,
    Measure.quasiMeasurePreserving_fst.ae (h.margin_axis k hc a y x e hp false),
    Measure.quasiMeasurePreserving_snd.ae (h.margin_axis k hc a y x e hp true),
    ae_all_iff.mpr (fun n => (quasiMeasurePreserving_phaseLeg p (B.phi p) n).ae
      (h.margin_rel k hc a y x e))] with z hz hh hv hb
  change |_ - B.rayPull z s (fun w => K.engine.Jaxis false C.script x p w)
    (fun w => K.engine.Jaxis true C.script x p w) (K.engine.Jrel C.script x)| ≤ _
  rw [Radar.pullPt]
  refine Surface.pull_error B z hs hc.total_age_compact ?_ hh hv hb
  exact t.finite_toSet.subset (fun n hn => not_not.mp (fun h => hn (hz _ n h)))

end Kit.Snap.Valid
end

end OAI.NumberTheory.Langlands.BlochKato
