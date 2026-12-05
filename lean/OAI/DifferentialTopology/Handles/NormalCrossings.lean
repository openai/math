module

public import OAI.DifferentialTopology.Handles.StableTransport

/-! Loop transport in the complement of two transverse coordinate planes has abelian holonomy. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

structure AbelianHolonomy (U : Set X) (H : (timeParameter → X) → G) : Prop where
 commute : ∀ {x a b}, a ∈ transportValues U H x x → b ∈ transportValues U H x x → Commute a b

variable {S V : Set X}

lemma AbelianHolonomy.restrict (m : AbelianHolonomy U H) (s : S ⊆ U) : AbelianHolonomy S H :=
 ⟨fun a b => m.commute (transportValues_mono s a) (transportValues_mono s b)⟩

lemma AbelianHolonomy.comp {L : Set Y} {J : (timeParameter → Y) → G} {f : X → Y}
  (m : AbelianHolonomy L J) (c : ContinuousOn f U) (d : MapsTo f U L) :
  AbelianHolonomy U (fun p => J (f ∘ p)) := ⟨fun a b => m.commute (transportValues_place c d a) (transportValues_place c d b)⟩

lemma AbelianHolonomy.hasChordRelation {f : timeParameter → X}
   (m : AbelianHolonomy (U ∩ S) H) (h : IsPathTransport U H) (i : IsOpen S)
   (w :∀ t, f t ∈ S) (b : ExteriorChord U f) : HasChordRelation U H f := by
 let a : timeParameter := ⟨1/2, by norm_num⟩
 have d : a ∈ interiorTimes := ⟨unitInterval.coe_pos.mp (by simp[a]), unitInterval.coe_lt_one.mp (by simp[a]; norm_num)⟩
 refine ⟨_, i.mem_nhds (w _), _, i.mem_nhds (w _), a, a, ⟨d, fun z _ => w z⟩,
    ⟨d, fun z _ => w z⟩, ⟨⟨fun {_ _} p q =>?_⟩⟩⟩
 simp only[comp_def, intervalSegment_self, h.const _ (b.interiorMapsTo d), conj_one_left]
 exact m.commute p q

abbrev complexPlanePair := ℂ × ℂ
def complexAxesComplement : Set complexPlanePair := {z | z.1 ≠ 0 ∧ z.2 ≠ 0}

variable {K : (timeParameter → complexPlanePair) → G}
lemma abelianHolonomy_complexAxesComplement (k : IsPathTransport complexAxesComplement K) :
    AbelianHolonomy complexAxesComplement K := by
  constructor
  rintro x a b ⟨p, i, m, n, rfl⟩ ⟨q, j, r, s, rfl⟩
  have z : x ∈ complexAxesComplement := m ▸ i.mapsInto 0
  let f : timeParameter×timeParameter → complexPlanePair := fun t => p t.1*x⁻¹*q t.2
  have cp := i.continuous
  have cq := j.continuous
  have u : ContinuousInto f complexAxesComplement := by
    constructor
    · unfold f; fun_prop
    exact fun _ => ⟨mul_ne_zero (mul_ne_zero (i.mapsInto _).1 (inv_ne_zero z.1)) (j.mapsInto _).1,
        mul_ne_zero (mul_ne_zero (i.mapsInto _).2 (inv_ne_zero z.2)) (j.mapsInto _).2⟩
  have d : x*x⁻¹ = (1 : complexPlanePair) := Prod.ext (mul_inv_cancel₀ z.1) (mul_inv_cancel₀ z.2)
  have e : x⁻¹*x = 1 := (mul_comm ..).trans d
  have v := k.squareLaw u
  simp only[f, m, n, r, s, d] at v
  simpa[mul_assoc, e, Commute, SemiconjBy] using! v

lemma AbelianHolonomy.recover {N : Set Y} {g : Y → X}
  {f : X → Y} (c : ContinuousOn f S) (u : MapsTo f S N)
  (e : EqOn (g ∘ f) id S)
  (h : AbelianHolonomy N (fun p => H (g ∘ p))) :
  AbelianHolonomy S H := by
  constructor
  rintro _ _ _ ⟨p, i, r, s, rfl⟩ ⟨q, j, l, m, rfl⟩
  have t := (h.comp c u).commute (x := _)
     (show H (g ∘ (f ∘ p)) ∈ _ from ⟨_, i, r, s, rfl⟩)
     (show H (g ∘ (f ∘ q)) ∈ _ from ⟨_, j, l, m, rfl⟩)
  rw[show g ∘ (f ∘ p) = p from funext fun x => e (i.mapsInto x), show g ∘ (f ∘ q) = q from funext fun x => e (j.mapsInto x)] at t
  exact t

abbrev coordinatePlanePair := coordinatePlane×coordinatePlane
def coordinateAxesComplement : Set coordinatePlanePair := {z|z.1 ≠ 0 ∧ z.2 ≠ 0}

variable {J : (timeParameter → coordinatePlanePair) → G}

lemma coordinateAxesComplement.abelianHolonomy
    (k : IsPathTransport coordinateAxesComplement J) : AbelianHolonomy coordinateAxesComplement J := by
  let e := Complex.equivRealProdCLM
  let g : complexPlanePair → coordinatePlanePair := Prod.map e e
  let f : coordinatePlanePair → complexPlanePair := Prod.map e.symm e.symm
  have l := k.pullback (U := complexAxesComplement) (f := g)
    (show ContinuousOn g complexAxesComplement by exact Continuous.continuousOn (by unfold g; fun_prop))
    (fun x i => ⟨(e.map_ne_zero_iff).mpr i.1, e.map_ne_zero_iff.mpr i.2⟩)
  exact AbelianHolonomy.recover (N := complexAxesComplement) (g := g) (f := f) (Continuous.continuousOn (by unfold f; fun_prop))
   (fun x i => ⟨e.symm.map_ne_zero_iff.mpr i.1, e.symm.map_ne_zero_iff.mpr i.2⟩)
   (fun x _ => show g (f x) = x by simp [g, f, Prod.map]) (abelianHolonomy_complexAxesComplement l)

/-- Radial retraction onto a box. -/
def retractBall (r : ℝ) (x : coordinatePlanePair) := (r/max r ‖x‖) • x
lemma rescaling_mapsTo {r : ℝ} (v : 0<r) :
  Continuous (retractBall r) ∧ (∀ x, retractBall r x ∈ closedBall 0 r) ∧
  EqOn (retractBall r) id (closedBall 0 r) ∧ MapsTo (retractBall r) coordinateAxesComplement coordinateAxesComplement := by
  have z (x : coordinatePlanePair) : 0<max r ‖x‖ := lt_max_of_lt_left v
  refine ⟨by unfold retractBall; fun_prop (disch := intro x; exact (z x).ne'),?_,?_,?_⟩
  · intro x
    rw [mem_closedBall_zero_iff, retractBall, norm_smul, Real.norm_of_nonneg (div_pos v (z x)).le,
       div_mul_eq_mul_div, div_le_iff₀ (z x)]
    gcongr; exact le_max_right ..
  · intro x i
    rw[retractBall, max_eq_left (mem_closedBall_zero_iff.mp i), div_self v.ne', one_smul, id]
  exact fun x i =>
   ⟨smul_ne_zero (div_pos v (z x)).ne' i.1, smul_ne_zero (div_pos v (z x)).ne' i.2⟩

variable [SmoothRetract X]
theorem transverse_abelianHolonomy {x : X} {f : X → coordinatePlanePair}
 (h : IsPathTransport U H)
 (n:LocalDiffeoAt f x)(e:f x=0)(l:∀ᶠy in 𝓝 x,y∈U ↔f y∈coordinateAxesComplement):
   ∃ W, IsOpen W ∧ x ∈ W ∧ AbelianHolonomy (U ∩ W) H := by
  obtain ⟨g, i⟩ := n.inverseGerms
  obtain ⟨t, v, d⟩ := nhds_basis_closedBall.mem_iff.mp (show
   {z|SmoothAt g z ∧ (z ∈ coordinateAxesComplement → g z ∈ U)} ∈ 𝓝 (0 : coordinatePlanePair) from by
    rw [←e]
    filter_upwards [i.inverseSmoothAt.eventually, i.inverseSmoothAt.continuousAt.eventually (i.toLeftInverseGerm.leftInverse_apply.symm ▸ l), i.rightInverseNear]
        with z m r s
    exact ⟨m, fun u => r.mpr (by rwa[show f (g z) = z from s])⟩)
  obtain ⟨a, b, c, r⟩ := rescaling_mapsTo v
  have j := coordinateAxesComplement.abelianHolonomy (h.pullback
    (show ContinuousOn (g ∘ retractBall t) coordinateAxesComplement from fun y m =>
     ((d (b y)).1.continuousAt.comp (a.continuousAt)).continuousWithinAt)
    fun y m => (d (b y)).2 (r m))
  have k : {z|SmoothAt f z ∧ (z ∈ U → f z ∈ coordinateAxesComplement) ∧ g (retractBall t (f z)) = z} ∈ 𝓝 x := by
    filter_upwards[n.smoothAt.eventually, l, n.smoothAt.continuousAt.eventually
     (show closedBall (0 : coordinatePlanePair) t ∈ 𝓝 (f x) by rw [e]; exact closedBall_mem_nhds _ v), i.leftInverseNear] with y k l a b
    exact ⟨k, l.mp, by rw[c a]; exact b⟩
  obtain ⟨T, p, m, u⟩ := mem_nhds_iff.mp k
  refine ⟨T, m, u,
    AbelianHolonomy.recover (f := f) (N := coordinateAxesComplement) (g := g ∘ retractBall t)
      (fun z i => (p i.2).1.continuousAt.continuousWithinAt) (fun z i => (p i.2).2.1 i.1)
       (fun z i => (p i.2).2.2) j⟩

end DifferentialTopology.Handles

end

end

end OAI
