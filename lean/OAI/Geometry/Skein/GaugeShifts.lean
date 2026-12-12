import Mathlib.Algebra.Category.Grp.Injective
import OAI.Geometry.Skein.PhaseLifting
import OAI.Geometry.Skein.SewingOperations
import OAI.Geometry.Skein.SpatialAlgebra.Restriction
import OAI.LinearAlgebra.DirectSumPresentation

/-!
Gauge shifts, their compactly supported cohomology classes and lifting on the disk cylinder.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Filter
  _root_.Topology

variable {M : Manifold.Collars.CollaredPiece 2}

lemma EnhancedSewing.noCompactInteriorComponent_iff :
    NoCompactInteriorComponent M ↔ Subsingleton (Hc M.inside.X 0) := by
  classical
  constructor
  · intro v
    have aux (y : Hc M.inside.X 0) : y = 0 := by
      apply number_injective
      rw [map_zero]
      ext x
      obtain ⟨K, k, hK⟩ := mem_cocompact.mp (number_spec y).tail
      have : ¬ connectedComponent x ⊆ K :=
        fun h => v x (k.of_isClosed_subset isClosed_connectedComponent h)
      obtain ⟨z, hz, nz⟩ := Set.not_subset.mp this
      exact ((isPreconnected_connectedComponent.image _
            (number_spec y).continuous.continuousOn).subsingleton
        (Set.mem_image_of_mem _ mem_connectedComponent)
        (Set.mem_image_of_mem _ hz)).trans (hK nz)
    exact ⟨fun x y => (aux x).trans (aux y).symm⟩
  · intro hh x k
    have : LocallyConnectedSpace M.inside.X := by
      let : LocallyConnectedSpace M.inside.atlas.H :=
        M.inside.atlas.I.toHomeomorph.locallyConnectedSpace
      exact ChartedSpace.locallyConnectedSpace M.inside.atlas.H _
    let C := connectedComponent x
    let a : M.inside.X → ℤ := (Set.indicator C 1)
    have hc : Continuous a :=
      IsClopen.continuous_indicator ⟨isClosed_connectedComponent,
        isOpen_connectedComponent⟩ continuous_const
    obtain ⟨y, hy⟩ := exists_integer hc (mem_cocompact.mpr ⟨C, k,
      fun _ ht => Set.indicator_of_notMem ht _⟩)
    rw [hh.allEq y 0, map_zero] at hy
    exact zero_ne_one (α := ℤ) ((congrFun hy x).trans (Set.indicator_of_mem mem_connectedComponent
          _))

namespace PhasedTangle.GaugeShift

def cohomologyClass (r : GaugeShift M) : Hc M.inside.X 1 :=
  Hc.phase r.phase r.continuous r.compactlySupported

lemma cohomologyClass_rep (r : GaugeShift M) : IsPhase r.phase r.cohomologyClass :=
  phase_spec _ _ _

lemma cohomologyClass_one : cohomologyClass (1 : GaugeShift M) = 0 :=
  (cohomologyClass_rep 1).uniq IsPhase.one

lemma cohomologyClass_mul (r s : GaugeShift M) :
    cohomologyClass (r * s) = r.cohomologyClass + s.cohomologyClass :=
  (cohomologyClass_rep _).uniq (r.cohomologyClass_rep.mul s.cohomologyClass_rep)

lemma cohomologyClass_inv (r : GaugeShift M) :
    cohomologyClass r⁻¹ = -r.cohomologyClass :=
  (cohomologyClass_rep _).uniq r.cohomologyClass_rep.inv

lemma cohomologyClass_surj : Function.Surjective (cohomologyClass (M := M)) := by
  intro x
  obtain ⟨u, c, t, rfl⟩ := phase_surj x
  exact ⟨GaugeShift.mk u c t, rfl⟩

private def hom : Additive (GaugeShift M) →+ Hc M.inside.X 1 where
  toFun r := cohomologyClass r.toMul
  map_zero' := cohomologyClass_one
  map_add' _ _ := cohomologyClass_mul _ _

lemma zero_iff (r : GaugeShift M) :
    r.cohomologyClass = 0 ↔ ∃ a : M.inside.X → ℝ,
      Continuous a ∧ a =ᶠ[cocompact M.inside.X] 0 ∧ Circle.exp ∘ a = r.phase :=
  r.cohomologyClass_rep.eq_zero

/-- Continuous compact-support angles give shifts. -/
def exponential (a : M.inside.X → ℝ) (ca : Continuous a)
    (ta : a =ᶠ[cocompact M.inside.X] 0) : GaugeShift M :=
  .mk (Circle.exp ∘ a) (Circle.exp.continuous.comp ca)
    (ta.mono fun _ hx => (congrArg _ hx).trans Circle.exp_zero)

lemma exponential_cohomologyClass (a : M.inside.X → ℝ) (ca ta) :
    (exponential a ca ta).cohomologyClass = 0 :=
  (zero_iff _).mpr ⟨a, ca, ta, rfl⟩

@[implicit_reducible] private def divKer : DivisibleBy ↥(hom (M := M)).ker ℤ := by
  apply divisibleByOfSMulRightSurj
  rintro n hn ⟨r, z⟩
  obtain ⟨a, c, t, h⟩ := (zero_iff r.toMul).mp z
  let b (x : M.inside.X) := a x / n
  have cb : Continuous b := c.div_const _
  have tb : b =ᶠ[cocompact _] 0 := t.mono fun x hx => by simp [b,hx]
  refine ⟨⟨Additive.ofMul (exponential b cb tb), exponential_cohomologyClass b cb tb⟩,
      Subtype.ext ?_⟩
  change (exponential b cb tb) ^ n = r.toMul
  apply GaugeShift.ext
  funext x
  change Circle.exp (a x / n) ^ n = _
  rw [← h, ← Circle.exp_intCast_mul, mul_div_cancel₀]
  · rfl
  · exact_mod_cast hn

private lemma split {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) [DivisibleBy ↥f.ker ℤ] :
    ∃ s : B →+ A, ∀ b, f (s b) = b := by
  obtain ⟨p, h⟩ := (Module.Baer.of_divisible f.ker).extension_property_addMonoidHom
    f.ker.subtype Subtype.val_injective (AddMonoidHom.id _)
  let g := AddMonoidHom.id A - f.ker.subtype.comp p
  have kg : f.ker ≤ g.ker := by
    intro a ha
    exact sub_eq_zero.mpr (congrArg Subtype.val (DFunLike.congr_fun h ⟨a, ha⟩)).symm
  obtain ⟨t, ht⟩ := hf.hasRightInverse
  let s := f.liftOfRightInverse t ht ⟨g, kg⟩
  refine ⟨s, ?_⟩
  rintro b
  obtain ⟨a, rfl⟩ := hf b
  have e : s (f a) = a - (p a).val :=
    DFunLike.congr_fun (f.liftOfRightInverse_comp t ht ⟨g, kg⟩) a
  rw [e, map_sub, show f (p a).val = 0 from (p a).property, sub_zero]

private lemma splitHom :
    ∃ s : Hc M.inside.X 1 →+ Additive (GaugeShift M), ∀ b, hom (s b) = b :=
  letI := divKer (M := M)
  split hom cohomologyClass_surj

/-- An arbitrarily chosen group section of position, a convenient set of representatives. -/
def representative (p : Hc M.inside.X 1) : GaugeShift M :=
  (splitHom.choose p).toMul

lemma representative_cohomologyClass (p : Hc M.inside.X 1) :
    cohomologyClass (representative p) = p :=
  splitHom.choose_spec p

lemma representative_zero : representative (M := M) 0 = 1 :=
  congrArg Additive.toMul (map_zero splitHom.choose)

lemma representative_add (p q : Hc M.inside.X 1) :
    representative (p+q) = representative p * representative q :=
  congrArg Additive.toMul (map_add splitHom.choose p q)

def angle (r : GaugeShift M) (z : r.cohomologyClass = 0) : M.inside.X → ℝ :=
  ((zero_iff r).mp z).choose

lemma angle_ct (r : GaugeShift M) (z) : Continuous (r.angle z) :=
  ((zero_iff r).mp z).choose_spec.1

lemma angle_tail (r : GaugeShift M) (z) : r.angle z =ᶠ[cocompact _] 0 :=
  ((zero_iff r).mp z).choose_spec.2.1

lemma angle_exp (r : GaugeShift M) (z) : Circle.exp ∘ r.angle z = r.phase :=
  ((zero_iff r).mp z).choose_spec.2.2

lemma angle_unique (r : GaugeShift M) (z) (v : NoCompactInteriorComponent M)
    {a : M.inside.X → ℝ} (c : Continuous a) (t : a =ᶠ[cocompact _] 0)
    (e : Circle.exp ∘ a = r.phase) :
    r.angle z = a := by
  let A := realCochain _ (r.angle_ct z) (r.angle_tail z)
  let B := realCochain _ c t
  let U := unitCochain _ r.compactlySupported
  have h : d 1 (A-B) = 0 := by
    rw [map_sub, show d 1 A = U from (d_real_eq A U).mpr (r.angle_exp z),
      show d 1 B = U from (d_real_eq B U).mpr e, sub_self]
  have s : A-B = 0 := cl_inj_zero (h := h) (k := map_zero _)
    ((noCompactInteriorComponent_iff.mp v).allEq _ _)
  exact congrArg Hc.Cochain.real (sub_eq_zero.mp s)

/-- Contract a shift of position zero, from identity. -/
def interpolate (r : GaugeShift M) (z : r.cohomologyClass = 0) (t : ℝ) : GaugeShift M :=
  exponential (fun x => t * r.angle z x) (continuous_const.mul (r.angle_ct z))
    ((r.angle_tail z).mono fun _ h => by simp [h])

lemma interpolate_zero (r : GaugeShift M) (z) : interpolate r z 0 = 1 :=
  GaugeShift.ext (funext fun x => by
    change Circle.exp (0 * _) = 1
    rw [zero_mul, Circle.exp_zero])

lemma interpolate_one (r : GaugeShift M) (z) : interpolate r z 1 = r :=
  GaugeShift.ext (funext fun x => by
    change Circle.exp (1 * _) = _
    rw [one_mul]
    exact congrFun (r.angle_exp z) x)

end PhasedTangle.GaugeShift

namespace PhasedTangle.GaugeShiftPlot

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [SecondCountableTopology T] [ContractibleSpace T]
  {r : T → GaugeShift M}

lemma total (h : GaugeShiftPlot r) :
    ∃ w : Hc M.inside.X 1,
      IsPhase (fun z : T × M.inside.X => (r z.1).phase z.2)
        (pull isProperMap_snd_of_compactSpace 1 w) ∧
      ∀ t, (r t).cohomologyClass = w := by
  let := locallyCompact_interior M.inside
  have hr := phase_spec _ h.continuous
    (((Topology.AffinePlot.proper_tail isProperMap_snd_of_compactSpace).eventually h.tail).mono fun _ hy => hy _)
  obtain ⟨w, e⟩ := contractible_snd.surjective (phase _ h.continuous
    (((Topology.AffinePlot.proper_tail isProperMap_snd_of_compactSpace).eventually h.tail).mono fun _ hy => hy _))
  rw [← e] at hr
  exact ⟨w, hr, fun t => (r t).cohomologyClass_rep.uniq
    (by simpa only [slice_snd] using! hr.pull (proper_slice t))⟩

lemma cohomologyClass_constant (h : GaugeShiftPlot r) (s t : T) :
    (r s).cohomologyClass = (r t).cohomologyClass := by
  obtain ⟨_, _, e⟩ := h.total
  exact (e s).trans (e t).symm

lemma angle (h : GaugeShiftPlot r) (v : NoCompactInteriorComponent M)
    (z : ∀ t, (r t).cohomologyClass = 0) :
    Continuous (fun b : T × M.inside.X => (r b.1).angle (z b.1) b.2) ∧
    ∀ᶠ x in cocompact (M.inside.X), ∀ t, (r t).angle (z t) x = 0 := by
  obtain ⟨w, hw, ew⟩ := h.total
  obtain ⟨t⟩ : Nonempty T := inferInstance
  obtain ⟨a, c, d, e⟩ := hw.eq_zero.mp (by rw [← ew t, z, map_zero])
  have ha (t : T) : (r t).angle (z t) = a ∘ Prod.mk t :=
    (r t).angle_unique _ v (c.comp (proper_slice t).continuous)
      ((Topology.AffinePlot.proper_tail (proper_slice t)).eventually d) (funext fun x => congrFun e (t, x))
  refine ⟨c.congr fun _ => (congrFun (ha _) _).symm, ?_⟩
  obtain ⟨K, k, hk⟩ := mem_cocompact.mp d
  exact mem_cocompact.mpr ⟨_, k.image continuous_snd, fun x hx t =>
    (congrFun (ha t) x).trans (hk fun h => hx ⟨(t, x), h, rfl⟩)⟩

lemma interpolate (h : GaugeShiftPlot r) (v : NoCompactInteriorComponent M)
    (z : ∀ t, (r t).cohomologyClass = 0)
    {f : T → ℝ} (cf : Continuous f) :
    GaugeShiftPlot (fun t => (r t).interpolate (z t) (f t)) where
  continuous := Circle.exp.continuous.comp
    ((cf.comp continuous_fst).mul (h.angle v z).1)
  tail := (h.angle v z).2.mono fun _ hx t => by
    change Circle.exp (_ * _) = 1
    rw [hx t, mul_zero, Circle.exp_zero]

end PhasedTangle.GaugeShiftPlot

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.SpatialAlgebra.PhasePair

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle OAI.Topology.HermitianLine
  OAI.CategoryTheory.BigradedDG Function _root_.CategoryTheory

variable (S : PhasePair) {M : Manifold.Collars.CollaredPiece 2}

/-- Family of linear maps on erased cohomology with target pair fixed by literal identification. -/
abbrev forgetPhaseAt {h : PhaseMode} {b : Background h M} (x y : DecoratedTangle b)
    {u w : DecoratedTangle b.forget} (e : x.forget = u) (f : y.forget = w) :
    (S.on b).cohomHom x y →ₗ[ℂ] (S.on b.forget).cohomHom u w :=
  (mapH (DGCat.on (S.forgetPhaseBackground b) (a := x) (b := y) e f)).map

abbrev forgetPhaseH {h : PhaseMode} {b : Background h M} (x y : DecoratedTangle b) :
    (S.on b).cohomHom x y →ₗ[ℂ] (S.on b.forget).cohomHom x.forget y.forget :=
  S.forgetPhaseAt x y rfl rfl

/-- Erase with shifted target. -/
abbrev component {b : Background .lifted M} (x y : DecoratedTangle b) (r : GaugeShift M) :
    (S.on b).cohomHom x (gaugeShift r y) →ₗ[ℂ] (S.on b.forget).cohomHom x.forget y.forget :=
  S.forgetPhaseH x (gaugeShift r y)

def lifts (b : Background .lifted M) : Set (DecoratedTangle b.forget) :=
  Set.range DecoratedTangle.forget

structure PhaseDecomposition : Prop where
  orthogonal {M : Manifold.Collars.CollaredPiece 2} (b : Background .lifted M) (x y : DecoratedTangle b.forget) :
    (¬ (x ∈ lifts b ↔ y ∈ lifts b)) → Subsingleton ((S.on b.forget).cohomHom x y)
  orbit {M : Manifold.Collars.CollaredPiece 2} {b : Background .lifted M} (v : NoCompactInteriorComponent M) (x y : DecoratedTangle b)
      {I : Type} (r : I → GaugeShift M) (bij : Bijective (fun i => (r i).cohomologyClass)) :
    LinearAlgebra.DirectSumPresentation (fun i => S.component x y (r i))

namespace PhaseDecomposition
variable {S} (s : S.PhaseDecomposition) {b : Background .lifted M}
  (v : NoCompactInteriorComponent M)
include s v

lemma picked (x y : DecoratedTangle b) :
    LinearAlgebra.DirectSumPresentation (fun p => S.component x y (GaugeShift.representative p)) :=
  s.orbit v x y _ (by simp only [GaugeShift.representative_cohomologyClass]; exact bijective_id)

/-- Family variant, targets specified as lifts. -/
lemma lifts_orbit (x y : DecoratedTangle b) {I : Type} (u : I → DecoratedTangle b)
    (e : ∀ i, y.forget = (u i).forget)
    (bij : Bijective (fun i => (delta y (u i) (e i)).cohomologyClass)) :
    LinearAlgebra.DirectSumPresentation (fun i => S.forgetPhaseAt x (u i) rfl (e i).symm) := by
  let r i := delta y (u i) (e i)
  have h : (fun i => gaugeShift (r i) y) = u :=
    funext fun i => gaugeShift_delta y (u i) (e i)

  let P (a : I → DecoratedTangle b) := ∀ f : ∀ i, (a i).forget = y.forget,
    LinearAlgebra.DirectSumPresentation (fun i => S.forgetPhaseAt x (a i) rfl (f i))
  exact (congrArg P h).mp (fun _ => s.orbit v x y r bij) _

lemma faithful (x y : DecoratedTangle b) : Injective (S.forgetPhaseH x y) := by
  have : Injective (S.forgetPhaseH x (gaugeShift (GaugeShift.representative 0) y)) :=
    (s.picked v x y).injective 0
  rwa [GaugeShift.representative_zero, gaugeShift_one] at this

lemma ff_lit (b : Background .lifted M) [Subsingleton (Hc M.inside.X 1)] :
    DGCat.QuasiFullyFaithful (S.forgetPhaseBackground b) := by
  intro x y
  rw [quasi_iff_total]
  change Bijective (S.forgetPhaseH x y)
  have bij : Bijective (fun _ : Unit => GaugeShift.cohomologyClass (M := M) 1) :=
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨(), Subsingleton.elim ..⟩⟩
  have h :
      LinearAlgebra.DirectSumPresentation (fun _ : Unit => S.forgetPhaseH x (gaugeShift 1 y)) :=
    s.orbit v x y (fun _ => 1) bij
  rw [gaugeShift_one] at h
  refine ⟨h.injective (), fun z => ?_⟩
  obtain ⟨t, g, hg⟩ := h.spans z
  exact ⟨∑ i ∈ t, g i, by rwa [map_sum]⟩

attribute [local instance] DGCat.relativeDK

lemma ff {h : PhaseMode} (b : Background h M) [Subsingleton (Hc M.inside.X 1)] :
    DGCat.QuasiFullyFaithful (S.forgetPhaseBackground b) := by
  cases h with
  | lifted => exact s.ff_lit v b
  | bare => exact ((DGCat.weakEq_dk _).mp (WeakEq.iso (S.forgetPhaseBackground b))).1

end PhaseDecomposition

open CylinderMovie

lemma shiftOp_one (b : Background .lifted M) : gaugeShiftInsertion 1 b = selfOp b :=
  Insertion.ext (fun _ => rfl) rfl rfl (funext fun x => gaugeShift_one (x ()))

lemma shiftOp_mul (b : Background .lifted M) (r t : GaugeShift M) :
    gaugeShiftInsertion (r*t) b = nest (gaugeShiftInsertion r b) (gaugeShiftInsertion t b) := by
  refine Insertion.ext ?_ ?_ rfl (funext fun x => gaugeShift_mul r t (x ()))
  · rintro ⟨⟩; rw [nest_e]; rfl
  · funext ⟨⟩; rw [nest_g]; rfl

lemma shiftOp_forget (b : Background .lifted M) (r : GaugeShift M) :
    (gaugeShiftInsertion r b).forget = selfOp b.forget :=
  Insertion.unphased_ext (fun _ => rfl) rfl

def pushShift (b : Background .lifted M) (r : GaugeShift M) :
    (S.on b).toCategory ⟶ (S.on b).toCategory :=
  push (S.globalDiagram .lifted) (gaugeShiftInsertion r b)

@[reassoc]
lemma pushShift_one (b : Background .lifted M) :
    S.pushShift b 1 = 𝟙 _ := by
  unfold pushShift
  rw [shiftOp_one, push_self]

@[reassoc]
lemma pushShift_mul (b : Background .lifted M) (r t : GaugeShift M) :
    S.pushShift b (r*t) = S.pushShift b t ≫ S.pushShift b r := by
  unfold pushShift
  rw [shiftOp_mul, push_nest]

instance (b : Background .lifted M) (r : GaugeShift M) : IsIso (S.pushShift b r) :=
  ⟨S.pushShift b r⁻¹, by simp [← pushShift_mul, pushShift_one]⟩

@[reassoc]
lemma pushShift_forgetPhaseBackground (b : Background .lifted M) (r : GaugeShift M) :
    S.pushShift b r ≫ S.forgetPhaseBackground b = S.forgetPhaseBackground b := by
  unfold pushShift
  rw [S.forgetPhaseBackground_push, shiftOp_forget, push_self, Category.comp_id]

abbrev shiftH {b : Background .lifted M} (r : GaugeShift M) (x y : DecoratedTangle b) :
    (S.on b).cohomHom x y →ₗ[ℂ] (S.on b).cohomHom (gaugeShift r x) (gaugeShift r y) :=
  (mapH ((S.pushShift b r).map x y)).map

attribute [local instance] DGCat.relativeDK in
lemma shiftH_bijective {b : Background .lifted M} (r : GaugeShift M) (x y : DecoratedTangle b) :
    Bijective (S.shiftH r x y) :=
  (quasi_iff_total _).mp (((DGCat.weakEq_dk _).mp (WeakEq.iso (S.pushShift b r))).1 x y)

lemma shiftH_forgetPhaseH {b : Background .lifted M} (r : GaugeShift M) (x y : DecoratedTangle b)
    (z : (S.on b).cohomHom x y) :
    S.forgetPhaseH _ _ (S.shiftH r x y z) = S.forgetPhaseH x y z := by
  have h : ((S.forgetPhaseBackground b).map _ _).comp ((S.pushShift b r).map x y) =
      (S.forgetPhaseBackground b).map x y :=
    DGCat.on_congr (pushShift_forgetPhaseBackground S b r) (a := x) (b := y)
      (x := x.forget) (y := y.forget) rfl rfl rfl rfl
  exact DFunLike.congr_fun ((mapH_comp _ _).symm.trans (congrArg mapH h)) z

end

end OAI.Geometry.Skein.SpatialAlgebra.PhasePair

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle OAI.Topology.HermitianLine
  _root_.CategoryTheory
open Skein

theorem vacant (n : ℕ) : Subsingleton (Hc diskCylinder.inside.X n) := by
  by_cases h : n < 3
  · let a := Hc.ball (0 : Euclidean 2) 1 one_pos
    let b : ℝ ≃ₜ Manifold.Gluing.Band := by
      rw [show Manifold.Gluing.Band = Metric.ball 0 1 by
        rw [Real.ball_eq_Ioo, zero_sub, zero_add]]
      exact Hc.ball (0 : ℝ) 1 one_pos
    refine Hc.vanish_homeo (a.prodCongr b).symm (Hc.vanish_vector ?_)
    simpa [Euclidean, Module.finrank_prod] using h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact Hc.vanishes_above_two

theorem diskCylinder_vented : NoCompactInteriorComponent diskCylinder :=
  noCompactInteriorComponent_iff.mpr (vacant 0)

theorem diskCylinder_lifts (b : Background .lifted diskCylinder) :
    Function.Surjective (DecoratedTangle.forget (c := b)) := by
  intro y
  obtain ⟨x, e⟩ := lift_vanish (vacant 2) b y.tangle
  exact ⟨x, DecoratedTangle.unphased_ext e⟩

end

end OAI.Geometry.Skein.SpatialAlgebra
