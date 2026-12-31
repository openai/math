module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Run

/-!
# Simultaneously for all swings, by pointwise lifting

No countability of the possible swings is needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M : F.Model} {x : F.Generic} {s : ℝ}

variable {m : Mesh} {E J : Type} [CompleteLattice E] [Ranked E] [Fintype J]
  {e : RankHom E F.Generic} {d : J → B.D} {a : B.D} {S : Swing m E J}


open _root_.Topology

namespace Current

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [SecondCountableTopology G]
variable (k : Current R p L)
include k

section

omit [AxisAPI] [BasicAPI]

lemma incr_meas (hs : 0 < s) {N} (h : Move M N) (hx : F.Regular x) :
    AEMeasurable (fun z => R.incr z s x M N) (legMeasure G p) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun t z => s/t * (loss (R.j p z) (M.tip x) (N.tip x) (cone p s N t)).toReal)
    (fun t => ?_) ?_
  · exact aemeasurable_const.mul (k.jet.meas k.good _ _).ennreal_toReal
  · filter_upwards [k.move_slope hs h hx] with z hz
    simpa using (hz Inside.cone).limit

lemma pull_meas (hs : 0 < s) (hm : M.Tame) (hx : F.Regular x) :
    AEMeasurable (fun z => R.pull p s z x M) (legMeasure G p) := by
  have a : Move (M ⊓ F.free) M := ⟨hm.inf k.adm k.free,hm,inf_le_left⟩
  have b : Move (M ⊓ F.free) F.free := ⟨a.left,k.free,inf_le_right⟩
  simpa [Radar.incr, k.cal.pull_free k.good] using
    (k.incr_meas hs a hx).fun_sub (k.incr_meas hs b hx)

end

end Current

lemma mcont : Continuous (Curve.valueEquiv (M:=m)).symm :=
  (Curve.valueEquiv (M:=m)).symm.toLinearMap.continuous_of_finiteDimensional

lemma foot_reached [SecondCountableTopology G] (ha : Cap a) :
    ∀ᵐ z ∂legMeasure G p,
      Tendsto (fun w : PhasePair G p => B.footCurve m w a) (L z) (𝓝 (B.footCurve m z a)) ∧
      (B.footCurve m z a = 0 → ∀ᶠ w : PhasePair G p in L z, B.footCurve m w a = 0) := by
  have h := AEMeasurable.of_eval (μ := legMeasure G p) (f := fun z s => B.foot z (s : m.Index).val a)
    (fun s : m.Index => B.aemeasurable_foot s.val ha.compact)
  filter_upwards [L.ae_tendsto h,
    L.respects' (h.nullMeasurableSet_preimage (measurableSet_singleton 0))] with z hz hs
  refine ⟨(mcont.tendsto _).comp hz, ?_⟩
  simp only [Surface.footCurve, EmbeddingLike.map_eq_zero_iff]
  exact hs.mpr

namespace Current
variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [SecondCountableTopology G]
variable (k : Current R p L)
variable [CutOK E]

include k

omit [AxisAPI] [Fintype J] in
lemma swing_reached (he : Suspends e) (hm : M.Tame) (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, ∀ S : Swing m E J,
      Tendsto (fun w => R.wind M p w (e.mapScore2 ∘ S.final) x) (L z)
        (𝓝 (R.wind M p z (e.mapScore2 ∘ S.final) x)) := by
  filter_upwards [ae_all_iff.mpr (fun s : m.Index => (k.day s.pos).shade_reached hx),
    ae_all_iff.mpr (fun s : m.Index => L.ae_tendsto (k.pull_meas s.pos hm hx))] with z hs hp S
  unfold Radar.wind
  refine Tendsto.comp (mcont.tendsto _) (tendsto_pi_nhds.mpr fun s => Tendsto.sub ?_ (hp s))
  simp only [Function.comp_apply, Swing.final]
  split <;> simpa only [he.point, ← (he.good _).solar (k.day s.pos)]
    using hs s ((he.liftFrame _).beam_track _ _ _)

lemma pays (he : Suspends e) {y : J → Score2 E} (h : Hosts M e d a y)
    {n} (C : FlagChain F.Generic n) (hc : ∀ i, F.Regular (C.cut i)) :
    ∀ᵐ z ∂legMeasure G p, B.footCurve m z a = 0 →
      Pays (weights m z d) y
        (fun g => Radar.strain C (R.wind M p z (e.mapScore2 ∘ g)) - 2 * R.defect M C p z) := by
  filter_upwards [ae_all_iff.mpr (fun i => k.swing_reached (J:=J) (m:=m) he h.tame (hc i)),
    ae_all_iff.mpr (fun j => foot_reached (L:=L) (m:=m) (h.caps j)),
    foot_reached (L:=L) (m:=m) h.absent,
    L.ae_tendsto (k.jet.defect_integrable k.good h.tame.adm hc).aemeasurable]
      with z hs hw ha hd hab S eq
  have hcst := (S.continuous_cost.tendsto (weights m z d)).comp
    (tendsto_pi_nhds.mpr (fun j => (hw j).1))
  have ht : Tendsto (fun w => Radar.strain C (R.wind M p w (e.mapScore2 ∘ S.final))) (L z)
      (𝓝 (Radar.strain C (R.wind M p z (e.mapScore2 ∘ S.final)))) :=
    tendsto_finsetSum _ (fun i _ => (((hs _ S).sub (hs _ S)).norm.pow 2).div_const _)
  rw [sub_le_iff_le_add']
  refine le_of_tendsto_of_tendsto ht ((hd.const_mul 2).add hcst) ?_
  filter_upwards [(L.le_ae z) (k.swing (S:=S) he (eq.symm ▸ h) C hc),
    ha.2 hab] with w h ha
  exact h ha

end Current
end OAI.NumberTheory.Langlands.BlochKato.Transverse
