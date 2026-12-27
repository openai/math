module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Photo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import Mathlib.MeasureTheory.Integral.Pi


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Spoke
open MeasureTheory P2

variable (w : Spoke)

def raysMeasure : Measure ℝ :=
  (volume.withDensity (fun z => ENNReal.ofReal (w.profile z))).map TimeType.t

lemma raysMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    w.raysMeasure s = ENNReal.ofReal (w.inMass s) := by
  have m := TimeType.measurePreserving_t (G := GQ) |>.measurable
  rw [raysMeasure, Measure.map_apply m hs, withDensity_apply _ (hs.preimage m),
    inMass, ofReal_integral_eq_lintegral_ofReal w.profile.integrable.integrableOn
      (.of_forall w.profile_nonneg)]

instance : IsFiniteMeasure w.raysMeasure :=
  ⟨by rw [raysMeasure_apply _ .univ]; exact ENNReal.ofReal_lt_top⟩

lemma raysMeasure_real {s : Set ℝ} (hs : MeasurableSet s) :
    w.raysMeasure.real s = w.inMass s := by
  rw [measureReal_def,raysMeasure_apply _ hs,ENNReal.toReal_ofReal (inMass_nonneg ..)]

@[simp] lemma raysMeasure_real_univ : w.raysMeasure.real Set.univ = w.mass := by
  rw [raysMeasure_real _ .univ, inMass_univ]

lemma raysMeasure_ac : w.raysMeasure ≪ volume := by
  have m := TimeType.measurePreserving_t (G := GQ)
  rw [raysMeasure, ← m.map_eq]
  exact (withDensity_absolutelyContinuous _ _).map m.measurable

end BSD.P4.Spoke

namespace BSD.P4.Ribbon
open MeasureTheory P2

variable (X : Ribbon)

abbrev LeafTimes := X.leaves → ℝ

def beams : Measure X.LeafTimes :=
  Measure.pi (fun i : X.leaves => (X.star.spoke i).raysMeasure)

instance : IsFiniteMeasure X.beams := by unfold beams; infer_instance

lemma beams_ac : X.beams ≪ volume := by
  let μ : X.leaves → Measure TimeAxis := fun _ => volume
  let f (z : X.leaves → TimeAxis) := fun i => (z i).t
  have m : MeasurePreserving f (Measure.pi μ) volume :=
    measurePreserving_pi μ _ (fun _ => TimeType.measurePreserving_t)
  let ρ (i : X.leaves) : TimeAxis → ℝ := (X.star.spoke i).profile
  have I : Integrable (fun z => ∏ i, ρ i (z i)) (Measure.pi μ) :=
    .fintype_prod_dep (fun i => (X.star.spoke i).profile.integrable)
  have e : X.beams =
      ((Measure.pi μ).withDensity (fun z => ENNReal.ofReal (∏ i, ρ i (z i)))).map f := by
    refine Measure.pi_eq (fun s hs => ?_)
    have a := MeasurableSet.univ_pi hs
    rw [Measure.map_apply m.measurable a, withDensity_apply _ (a.preimage m.measurable),
      ← ofReal_integral_eq_lintegral_ofReal I.integrableOn (.of_forall fun z =>
        Finset.prod_nonneg (fun i _ => (X.star.spoke i).profile_nonneg _))]
    rw [show f ⁻¹' _ = Set.univ.pi (fun i => TimeType.t ⁻¹' s i) from rfl,
      Measure.restrict_pi_pi, integral_fintype_prod_eq_prod ρ]
    change ENNReal.ofReal (∏ i : X.leaves, (X.star.spoke i).inMass (s i)) = _
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Spoke.inMass_nonneg ..)]
    exact Finset.prod_congr rfl (fun i _ => (Spoke.raysMeasure_apply _ (hs i)).symm)
  rw [e, ← m.map_eq]
  exact (withDensity_absolutelyContinuous _ _).map m.measurable

lemma beams_box {s : X.leaves → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    X.beams.real (Set.univ.pi s) =
      ∏ i, (X.star.spoke i.1).inMass (s i) := by
  rw [measureReal_def, beams, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => Spoke.raysMeasure_real _ (hs i))

lemma beams_univ : X.beams.real Set.univ =
    ∏ i ∈ X.leaves, (X.star.spoke i).mass := by
  have e := beams_box X (fun _ => .univ)
  rw [← Finset.prod_attach]
  simpa using e

/-- Send times to relative coordinates on the face. -/
def packTime (x : ℝ → ℝ) : X.LeafTimes := fun i => x i - x X.star.root

/-- Extend relative times by zero. -/
def layTime : X.LeafTimes →ₗ[ℝ] (ℝ → ℝ) where
  toFun t i := if h : i ∈ X.leaves then t ⟨i,h⟩ else 0
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

lemma lay_leaf (x : X.LeafTimes) (i : X.leaves) : X.layTime x i = x i := dite_eq_left i.2
lemma lay_out (x : X.LeafTimes) {i} (h : i ∉ X.leaves) : X.layTime x i = 0 := dite_eq_right h

lemma lay_root (x : X.LeafTimes) : X.layTime x X.star.root = 0 :=
  X.lay_out x (by simp [leaves])

lemma pack_lay (x) : X.packTime (X.layTime x) = x := by
  ext; rw [packTime,lay_leaf,lay_root,sub_zero]

lemma lay_sub (x : ℝ → ℝ) {i j} (hi : i ∈ X.star.face) (hj : j ∈ X.star.face) :
    X.layTime (X.packTime x) i - X.layTime (X.packTime x) j = x i - x j := by
  have f z (hz : z ∈ X.star.face) : X.layTime (X.packTime x) z = x z - x X.star.root := by
    rcases eq_or_ne z X.star.root with rfl|ne
    · rw [lay_root,sub_self]
    exact X.lay_leaf _ ⟨z,Finset.mem_erase.mpr ⟨ne,hz⟩⟩
  rw [f _ hi,f _ hj,sub_sub_sub_cancel_right]

lemma continuous_lay : Continuous X.layTime :=
  X.layTime.continuous_of_finiteDimensional

lemma continuous_pack : Continuous X.packTime :=
  continuous_pi fun _ => Continuous.sub (continuous_apply _) (continuous_apply _)

lemma measurable_lay : Measurable X.layTime :=
  Measurable.of_eval fun _ => ((continuous_apply _).comp X.continuous_lay).measurable

lemma measurable_pack : Measurable X.packTime :=
  Measurable.of_eval fun _ => Measurable.sub (measurable_pi_apply _) (measurable_pi_apply _)

private lemma slice_le {J : Type} [Fintype J] [DecidableEq J]
    (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (i : J)
    {s : Set (J → ℝ)} (hs : MeasurableSet s) {M : ℝ}
    (h : ∀ x : J → ℝ, (μ i).real { r | Function.update x i r ∈ s } ≤ M) :
    (Measure.pi μ).real s ≤ (∏ j : {j // j ≠ i}, (μ j).real Set.univ) * M := by
  have pos := measureReal_nonneg.trans (h 0)
  let ν := Measure.pi fun j : {j // j ≠ i} => μ j
  let f (z : ({j // j ≠ i} → ℝ) × ℝ) (j : J) :=
    if ne : j ≠ i then z.1 ⟨j,ne⟩ else z.2
  have m : Measurable f := Measurable.of_eval fun j => by
    dsimp [f]; split <;> fun_prop
  have push : Measure.pi μ = (ν.prod (μ i)).map f := by
    refine Measure.pi_eq (fun t ht => ?_)
    have pre : f ⁻¹' (Set.univ.pi t) =
        (Set.univ.pi (fun j : {j // j ≠ i} => t j.1)) ×ˢ t i := by
      ext z
      constructor
      · intro h
        refine ⟨fun j _ => ?_,?_⟩
        · simpa [f,j.2] using (Set.mem_preimage.mp h j.1 trivial)
        simpa [f] using (Set.mem_preimage.mp h i trivial)
      · rintro ⟨h,k⟩ j -
        by_cases e : j = i
        · subst j; simpa [f]
        simpa [f,e] using h ⟨j,e⟩ trivial
    rw [Measure.map_apply m (.univ_pi ht), pre, Measure.prod_prod, Measure.pi_pi, mul_comm]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun j => μ j (t j)) i).symm
  rw [measureReal_def,push,Measure.map_apply m hs,Measure.prod_apply (hs.preimage m),mul_comm]
  suffices e : ∫⁻ x, (μ i) ((Prod.mk x) ⁻¹' (f ⁻¹' s)) ∂ν ≤ ENNReal.ofReal M * ν Set.univ by
    have r := ENNReal.toReal_mono (by finiteness) e
    simpa [ν,Measure.pi_univ,ENNReal.toReal_ofReal pos,measureReal_def,ENNReal.toReal_prod] using r
  rw [← lintegral_const]
  refine lintegral_mono (fun x => ?_)
  have e r : Function.update (f (x,0)) i r = f (x,r) := by
    ext j
    rcases eq_or_ne j i with rfl|ne
    · simp [f]
    simp [f,ne]
  change μ i {r | f (x,r) ∈ s} ≤ _
  simpa [e,ofReal_measureReal] using ENNReal.ofReal_le_ofReal (h (f (x,0)))

lemma beams_slice_le {i} (hi : i ∈ X.leaves)
    {s : Set X.LeafTimes} (hs : MeasurableSet s) {M : ℝ}
    (h : ∀ x, (X.star.spoke i).raysMeasure.real
      {r | Function.update x ⟨i,hi⟩ r ∈ s} ≤ M) :
    X.beams.real s ≤ (∏ j ∈ X.leaves.erase i, (X.star.spoke j).mass) * M := by
  refine (slice_le _ ⟨i,hi⟩ hs h).trans_eq (congrArg (· * M) ?_)
  refine Finset.prod_bij (fun j _ => j.1.1)
    (fun j _ => Finset.mem_erase.mpr ⟨fun e => j.2 (Subtype.ext e),j.1.2⟩)
    (fun _ _ _ _ e => Subtype.ext (Subtype.ext e)) ?_ (fun _ _ => Spoke.raysMeasure_real_univ _)
  intro j hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  exact ⟨⟨⟨j,hj⟩,fun e => ne (Subtype.ext_iff.mp e)⟩,Finset.mem_univ _,rfl⟩

variable {X} {C : Context}

lemma Valid.beams_slab (hx : X.Valid C) {i} (hi : i ∈ X.leaves) {j : ℝ}
    (ne : i ≠ j) {a b M : ℝ} (le : a ≤ b) (m : ∀ g x, X.star.spoke i g x ≤ M) :
    X.beams.real {y | X.layTime y i - X.layTime y j ∈ Set.Icc a b} ≤
      (∏ j ∈ X.leaves.erase i, (X.star.spoke j).mass) * (M * (b-a)) := by
  have c k : Measurable (fun y => X.layTime y k) :=
    (measurable_pi_apply k).comp X.measurable_lay
  refine X.beams_slice_le hi (measurableSet_Icc.preimage ((c _).sub (c _))) (fun x => ?_)
  have e (r : ℝ) : X.layTime (Function.update x ⟨i,hi⟩ r) j = X.layTime x j := by
    by_cases h : j ∈ X.leaves
    · rw [X.lay_leaf _ ⟨j,h⟩, X.lay_leaf _ ⟨j,h⟩, Function.update_of_ne]
      exact fun h => ne (Subtype.ext_iff.mp h.symm)
    rw [lay_out _ _ h,lay_out _ _ h]
  have eq (r : ℝ) : X.layTime (Function.update x ⟨i,hi⟩ r) i = r := by
    rw [X.lay_leaf _ ⟨i,hi⟩,Function.update_self]
  simp only [eq,e,Set.mem_preimage,Pi.sub_apply,Set.mem_Icc,le_sub_iff_add_le,sub_le_iff_le_add]
  change (X.star.spoke i).raysMeasure.real (Set.Icc _ _) ≤ _
  rw [Spoke.raysMeasure_real _ measurableSet_Icc]
  simpa using (hx.arithmetic i (X.mem_leaves.mp hi)).inMass_Icc m
    (show a + X.layTime x j ≤ b + X.layTime x j by simpa)


structure Restores (X Y : Ribbon) (s : Rays.Times) : Prop extends X.Shrink Y where
  sector : IsSector X.star.face s
  plateau : ∀ᵐ x ∂volume, X.layTime x ∈ X.times ∩ s → ∀ i : X.leaves, ∀ g,
    Y.star.spoke i g (x i) = X.star.spoke i g (x i)

variable {Y Z : Ribbon} {s : Rays.Times}

lemma Clip.restores (p : X.Clip Y s) : X.Restores Y s :=
  ⟨p.toShrink,p.sector,.of_forall fun x h i g => by
    simpa [lay_leaf,lay_root] using p.plateau _ h i i.property g⟩

lemma positive_open (X : Ribbon) : IsOpen X.times := by
  rw [show X.times = ⋂ i : X.leaves, ⋃ g,
      {t | 0 < X.star.spoke i g (t i - t X.star.root)} by
    ext; simp [mem_times,Spoke.times,Subtype.forall]]
  refine isOpen_iInter_of_finite (fun i => isOpen_iUnion (fun g => isOpen_lt continuous_const ?_))
  exact (X.star.spoke i g).smooth.continuous.comp ((continuous_apply _).sub (continuous_apply _))


lemma Shrink.pack_mem (q : X.Shrink Y) {t} (h : t ∈ Y.times) :
    X.layTime (X.packTime t) ∈ Y.times :=
  (Y.star.mem_times_congr (fun i hi => X.lay_sub _ ((q.leaf i).mpr hi).1
    (by rw [← q.root]; exact X.star.root_mem))).mpr h

lemma Restores.further (p : X.Restores Y s) (q : X.Shrink Z)
    (k : Z.times ⊆ s) (ne : Z.times.Nonempty) : Y.Shrink Z := by
  refine .of_le ⟨p.face ▸ q.le.1,fun {b} hb => ?_⟩ (p.face.symm.trans q.face)
    (p.root.symm.trans q.root) (p.base.symm.trans q.base) (p.coeff.symm.trans q.coeff)
    (p.scale.symm.trans q.scale) ne
  have eq (i : X.leaves) (g) :
      Y.star.spoke i g (b.t i - b.t X.star.root) = X.star.spoke i g (b.t i - b.t X.star.root) := by
    by_contra h
    have o := (Z.positive_open.preimage X.continuous_lay).inter
      (isClosed_eq ((Y.star.spoke i g).smooth.continuous.comp (continuous_apply i))
        ((X.star.spoke i g).smooth.continuous.comp (continuous_apply i))).isOpen_compl
    refine (o.measure_pos volume ⟨X.packTime b.t,q.pack_mem (Z.star.mem_times_of_mem hb),h⟩).ne'
      (measure_mono_null ?_ (ae_iff.mp p.plateau))
    exact fun _ ⟨m,n⟩ r => n (r ⟨q.times m,k m⟩ i g)
  refine ⟨p.face ▸ (q.le.2 hb).1,fun i hi => ?_⟩
  have z := (p.leaf i).mpr hi
  rw [← p.root,eq ⟨i,X.mem_leaves.mpr z⟩]
  exact (q.le.2 hb).2 i z

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
