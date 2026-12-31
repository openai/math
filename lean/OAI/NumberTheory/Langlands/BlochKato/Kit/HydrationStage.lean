module

public import OAI.NumberTheory.Langlands.BlochKato.Mechanical
public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
import OAI.NumberTheory.Langlands.BlochKato.Kit.Basic.Staff
import OAI.NumberTheory.Langlands.BlochKato.CastMint
import OAI.NumberTheory.Langlands.BlochKato.TankScale
import OAI.NumberTheory.Langlands.BlochKato.Wrapped
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Peak
import OAI.NumberTheory.Langlands.Mark.Exists

/-!
# Stage engine hydration

Take an empty-relative baseline through any valid clip job. Each wrapped
relative-only edit can be run through the same job. This recovers the
strength readout (uniformly, in units of the wrapping profile) and the
local J increment (even uniformly in the same units; only tested weakly).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Analysis.Langlands

open _root_.Filter _root_.MeasureTheory TimeGroup Mark Section Lab EN SR
open WeakMean (Weak)
open scoped _root_.Topology

private lemma tiny (C : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * C < ε := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * C < ε :=
    ((continuousAt_id.mul continuousAt_const).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using ep))
  have p : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have q : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  exact (p.and (q.and h)).exists

private lemma weak_of_uniform {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ultrafilter I} {b : I → Bill μ} {F : I → Ω → ℝ} {f : Ω → ℝ}
    (mf : AEMeasurable f μ) {C} (bf : ∀ ω, |f ω| ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter I), ∀ᵐ ω ∂μ, |F i ω - f ω| ≤ ε) :
    Weak U b F f := by
  have hi {t} (ht : Integrable t μ) : Integrable (f * t) μ :=
    ht.bdd_mul mf.aestronglyMeasurable (.of_forall bf)
  refine ⟨hi, ?_⟩
  intro t ht
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨δ,p,_,le⟩ := tiny (∫ ω, |t ω| ∂μ) ep
  filter_upwards [h δ p] with i he
  rw [Real.dist_eq, ← (b i).integral (hi ht), ← map_sub]
  have hd := ht.abs.const_mul δ
  apply lt_of_le_of_lt ((b i).abs_le (.of_integrable hd) ?_)
  · rw [(b i).integral hd, integral_const_mul]; exact le
  filter_upwards [he] with ω hω
  rw [Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F} {P : Plan K.remote A}

private lemma chart_bound {f : Age G} (hf : 0 ≤ f) {σ : Script B.D A}
    (hs : σ.Valid) (ho : σ.relOnly = σ) (hw : σ.Wrapped f) :
    ∃ (C : Script.Chart B A) (D : ℝ), C.Presents σ ∧ C.Relative ∧
      0 ≤ D ∧ B.age C.total ≤ D • f := by
  obtain ⟨C,g,q⟩ := hs.peak_chart
  obtain ⟨D,p,b⟩ := hw.uniform hf
  refine ⟨C.relOnly,D,ho ▸ g.relOnly,C.relOnly_relative,p, ?_⟩
  rw [C.relOnly_total,B.age_rel,q]
  intro z
  change B.readRel z σ.peak ≤ D * f z
  rw [Script.peak_see,Tone.amplitude_le]
  exact b z

noncomputable section

variable (mec : K.Mechanical) (w : Place A) (J : K.Job A) (L : P.Log)

@[instance_reducible]
private def fleet : Fleet B.score (kappa G) id (State K.X A) where
  I := ℕ
  U := UFrame.omega
  B n := ((J n).foundry L).mint
  path := K.run w (mec.isometry w)

private lemma sees {f : Age G} (hf : Paper B.score f) :
    (fleet mec w J L).Sees f (fun x y z => K.rel.δ x y (f z) z ^ 2) := by
  have : IsCone K.X := mec.core.cone
  intro x y
  obtain ⟨C,hC⟩ := f.bounded
  apply weak_of_uniform
    ((mec.eyes.rel.δ_aemeasurable aestronglyMeasurable_const aestronglyMeasurable_const
      hf.continuous.measurable.aemeasurable).pow_const _)
    (C := (C * dist x y)^2)
  · intro z
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mec.eyes.rel.δ_nonneg ..)
      ((mec.eyes.rel.δ_le _ _ (hf.nonneg z) _).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC _)) dist_nonneg)) _
  · exact fun ε ep => .of_forall fun _ => .of_forall fun z => by
      rw [← mec.eyes.sees_rel.δ w]
      exact (abs_sub_nonpos.mpr rfl).trans ep.le

private def target (K : Kit F) (σ : Script B.D A) (z) :=
  (K.radar.rel z).scope.sun (K.draw w ((σ.rel z).state K.X))

section
variable (σ : Script B.D A)
  (pool : ∀ z, (gaugePool (K.radar.rel z)).Law)
  (zero : K.draw w 0 = 0)
include mec pool

include zero in
private lemma norm_target (z) :
    dist (target w K σ z) 0 = dist ((σ.rel z).state K.X) 0 := by
  let x := (σ.rel z).state K.X
  have e := (pool z).speed zero_le_one (K.draw w x)
  change dist ((K.radar.rel z).scope.sun (dilate 1 (K.draw w x))) 0 = _ at e
  rw [one_dilate, one_mul] at e
  exact e.trans ((congrArg (dist _) zero.symm).trans ((mec.isometry w).dist_eq _ _))

private lemma inc_distance (n) (m : ((fleet mec w J L).B n).Edit)
    (x y : State K.X A) (z) :
    |((fleet mec w J L).B n).inc m (K.draw w x) (K.draw w y) z - K.engine.readInc σ x y z| ≤
      dist (m z) (target w K σ z) * dist x y := by
  let P := gaugePool (K.radar.rel z)
  have e (x) :
      K.engine.rel.J x (σ.rel z) z = P.J (target w K σ z) (K.draw w x) :=
    (mec.eyes.sees_rel.J w ..).symm
  rw [Engine.readInc, e, e, ← (mec.isometry w).dist_eq x y]
  change |P.J (m z) _ - P.J (m z) _ - _| ≤ _
  have h := (pool z).mixed (m z) (target w K σ z) (K.draw w y) (K.draw w x)
  rw [dist_comm (K.draw w y)] at h
  rw [abs_le]
  constructor
  · linear_combination (pool z).mixed (m z) (target w K σ z) (K.draw w x) (K.draw w y)
  · linear_combination h

include zero in
private lemma swims_of_uniform {f : Age G} (hf : Paper B.score f) (hw : σ.Wrapped f)
    (m : ∀ n : ℕ, ((fleet mec w J L).B n).Edit) (a : ℕ → ℝ) {c}
    (he : ∀ n, ((fleet mec w J L).B n).Earn f (m n)
      (a n - ((fleet mec w J L).B n).deduction f (m n)))
    (ha : Tendsto a atTop (𝓝 c))
    (unif : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ z ∂kappa G,
      dist (m n z) (target w K σ z) ≤ δ * f z) :
    (fleet mec w J L).Swims f (K.engine.strength σ) 0 c (K.engine.readInc σ) := by
  have : IsCone K.X := mec.core.cone
  obtain ⟨D,dp,b⟩ := hw.state hf.nonneg K.X
  have AT := UFrame.omega_le_atTop
  refine ⟨m,a,.of_forall he,Lower.of_tendsto (ha.mono_left AT),?_,?_⟩
  · intro δ pos
    obtain ⟨r,rp,le,lt⟩ := tiny (1 + 2*D) pos
    apply AT
    filter_upwards [unif r rp] with n hn
    filter_upwards [hn] with z hz
    have f0 : 0 ≤ f z := hf.nonneg z
    have eq := norm_target mec w σ pool zero z
    have d : |dist (m n z) 0 - dist (target w K σ z) 0| ≤ r * f z :=
      (dist_dist_dist_le_left ..).trans hz
    have v : dist (m n z) 0 + dist (target w K σ z) 0 ≤ (1 + 2*D) * f z := by
      rw [eq] at d ⊢
      linear_combination (abs_le.mp d).2 + 2 * b z + f z * le
    change |_ - dist ((σ.rel z).state K.X) 0 ^ 2| ≤ _
    rw [← eq, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg), zero_add,id_eq]
    apply (mul_le_mul v d (abs_nonneg _) (by positivity)).trans
    linear_combination f z ^ 2 * lt.le
  · intro x y
    obtain ⟨C,hC⟩ := f.bounded
    apply weak_of_uniform (C := dist y x * (D * C))
    · exact (mec.eyes.rel.J_aemeasurable aestronglyMeasurable_const
        σ.measurable_rel.aemeasurable).sub
        (mec.eyes.rel.J_aemeasurable aestronglyMeasurable_const σ.measurable_rel.aemeasurable)
    · exact fun z => (mec.eyes.rel.J_lip y x (σ.rel z) z).trans
        (mul_le_mul_of_nonneg_left
          ((b z).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC z)) dp))
          dist_nonneg)
    · intro ε ep
      obtain ⟨r,rp,_,lt⟩ := tiny (C * dist x y) ep
      apply AT
      filter_upwards [unif r rp] with n hn
      filter_upwards [hn] with z hz
      rw [← mul_assoc] at lt
      exact (inc_distance mec w J L σ pool n (m n) x y z).trans
        ((mul_le_mul_of_nonneg_right
          (hz.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC z)) rp.le))
          dist_nonneg).trans lt.le)

end

private lemma tank [Fam.BasicAPI] (v : K.Valid) (zero : K.draw w 0 = 0)
    (hj : J.Valid w) (g : L.Good) (n : L.rel = .nil)
    (licensed : ∀ i, ((J i).foundry L).Licensed) :
    K.engine.Tank P 1 (fleet mec w J L) where
  ready := {
    law i := (licensed i).law
    scale _ := (inv_one (G:=ℝ)).symm
    grades := ⟨_,_,mec.recovers hj g⟩
    intercept := by
      rw [one_pow,one_mul]
      exact Lower.of_tendsto ((mec.cost hj g).mono_left UFrame.omega_le_atTop)
  }
  sees hf := by
    simp only [one_mul]
    exact sees mec w J L hf
  swims {f} hf σ hs ho hw := by
    simp only [one_pow,one_mul]
    obtain ⟨C,D,pres,rel,dp,bd⟩ := chart_bound hf.nonneg hs ho hw
    have facts (i) := Snap.modifies_insert v mec.castable (hj.valid i) g n hf.nonneg pres rel dp bd
    choose m earned localValue using fun i => (licensed i).present hf (facts i).1
    refine swims_of_uniform mec w J L σ (licensed 0).law.pool zero hf hw m _ ?_
      (mec.cost hj (g.insert pres rel)) ?_
    · intro i
      have := earned i
      rw [(facts i).2] at this
      exact this
    · intro δ pos
      obtain ⟨ε,ep,_,lt⟩ := tiny D pos
      filter_upwards [mec.castable.rel hj pres.1 ep] with i hi
      rw [pres.2] at hi
      filter_upwards [hi,localValue i] with z hz eq
      rw [eq]
      exact hz.trans ((mul_le_mul_of_nonneg_left (bd z) ep.le).trans
        ((mul_assoc ε D (f z)).ge.trans (mul_le_mul_of_nonneg_right lt.le (hf.nonneg z))))

public theorem tank_stage [Fam.BasicAPI] [Fam.SweepAPI] [StabilizeAPI] [SiteAPI]
    (v : K.Valid) (mec : K.Mechanical)
    (licensed : ∀ {L} (S : Foundry F L), S.Valid → S.Licensed)
    (hp : P.Valid) (hz : P.rel = 0) :
    ∃ f, K.engine.Tank P 1 f ∧
      ∀ i, ∃ L, ∃ S : Foundry F L, S.Valid ∧ f.B i = S.mint := by
  obtain ⟨L,g,n⟩ := hp.blank_log hz
  obtain ⟨w⟩ := (inferInstance : Nonempty (Place A))
  obtain ⟨J,hj,_⟩ := v.exists_job w
  have valid := fun i => Snap.valid_foundry v mec.castable (hj.valid i) g n
  exact ⟨_, tank mec w J L v (v.cart.draw_zero w) hj g n
    (fun i => licensed _ (valid i)), fun i => ⟨_, _, valid i, rfl⟩⟩

public theorem hydrated [Fam.BasicAPI] [Fam.SweepAPI] [StabilizeAPI] [SiteAPI]
    (v : K.Valid) (mec : K.Mechanical)
    (licensed : ∀ {L} (S : Foundry F L), S.Valid → S.Licensed) :
    K.engine.Hydrated := by
  apply Engine.hydrated_of_tanks
  intro A P hp hz
  obtain ⟨_, t, -⟩ := tank_stage v mec licensed hp hz
  exact ⟨_, t⟩

end
end OAI.NumberTheory.Langlands.BlochKato.Kit
