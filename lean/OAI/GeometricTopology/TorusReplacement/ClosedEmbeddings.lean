module

public import OAI.GeometricTopology.LocalCharts

namespace OAI

@[expose] public section

/-!
Disjoint embeddings of closed solid tori and restriction to tori of half the radius.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open TorusSubdivision InvarianceOfDomain

structure TorusReplacement (ι : Type) where
  e : ι → OpenSolidTorus → OpenSolidTorus
  mapsTo_interior (i) : MapsTo (e i) solid (interior solid)
  inj (i) : InjOn (e i) solid
  cont (i) : ContinuousOn (e i) solid
  disjoint_images : Pairwise (Disjoint on fun i => e i '' solid)

def solidImage (f : OpenSolidTorus → OpenSolidTorus) := f '' solid
def interiorImage (f : OpenSolidTorus → OpenSolidTorus) := f '' interior solid

variable {ι : Type} [Finite ι]
namespace TorusReplacement
variable (p : TorusReplacement ι) (i : ι)

omit [Finite ι] in
lemma interior_solidImage : interior (solidImage (p.e i)) = interiorImage (p.e i) :=
    interior_image_of_injOn euclideanAt_openSolidTorus euclideanAt_openSolidTorus solid_compact (p.cont i) (p.inj i)

def drilledTorus := solid \ ⋃i, interiorImage (p.e i)
omit [Finite ι] in
lemma drilledTorus_compact : IsCompact p.drilledTorus :=
    solid_compact.inter_right (isOpen_iUnion fun i =>
   (p.interior_solidImage i) ▸ isOpen_interior).isClosed_compl
omit [Finite ι] in
lemma boundary_subset_drilledTorus : boundaryTorus ⊆ p.drilledTorus := by
 rw [←boundaryTorus_ring]
 intro x h
 refine ⟨h.1, ?_⟩
 intro k
 obtain ⟨j, _, u, rfl⟩ := mem_iUnion.mp k
 exact h.2 (p.mapsTo_interior _ (interior_subset u))

omit [Finite ι] in
lemma index_eq_of_common_point {x : OpenSolidTorus} (u : x ∈ solid) {j}
    (v : p.e i x ∈ solidImage (p.e j)) : i = j :=
 Classical.byContradiction fun n => disjoint_left.mp (p.disjoint_images n) (mem_image_of_mem _ u) v

omit [Finite ι] in
lemma jointly_injective {x y : OpenSolidTorus} (u : x ∈ solid) (v : y ∈ solid) {j}
    (h : p.e i x = p.e j y) : i = j ∧ x = y := by
 obtain rfl := p.index_eq_of_common_point (j := j) i u ⟨y, v, h.symm⟩
 exact ⟨rfl, p.inj i u v h⟩

omit [Finite ι] in
lemma mem_drilledTorus_iff {x : OpenSolidTorus} (u : x ∈ solid) :
    p.e i x ∈ p.drilledTorus ↔ x ∈ boundaryTorus := by
 rw [← boundaryTorus_ring]
 constructor
 · intro h
   exact ⟨u, fun t => h.2 (mem_iUnion.mpr ⟨i, _, t, rfl⟩)⟩
 intro h; refine ⟨interior_subset (p.mapsTo_interior _ u), fun j =>?_⟩
 obtain ⟨_, _, v, e⟩ := mem_iUnion.mp j
 obtain ⟨-, rfl⟩ := p.jointly_injective i u (interior_subset v) e.symm
 exact h.2 v

omit [Finite ι] in
lemma mapsTo_drilledTorus : MapsTo (p.e i) boundaryTorus p.drilledTorus := fun _ b => (p.mem_drilledTorus_iff i (boundaryTorus_sub b)).mpr b

end TorusReplacement

/-- Radial function, multiplies norm by 1/2 on ball. -/
def halveRadius (x : Plane) : Plane := (max 2 (1+‖x‖))⁻¹ • x

@[fun_prop] lemma halveRadius_cont : Continuous halveRadius := by unfold halveRadius; fun_prop (disch := intros; positivity)
lemma halveRadius_solid (x) : ‖halveRadius x‖<1 := by
 rw [halveRadius, norm_smul_of_nonneg (by positivity)]
 rw [← div_eq_inv_mul]
 exact (div_lt_one (by positivity)).mpr (lt_max_of_lt_right (by linarith))

lemma halveRadius_apply {x} (h :‖x‖ ≤ 1) : halveRadius x = (1/2 : ℝ) • x := by
 rw [halveRadius, max_eq_left (by linarith), one_div]

lemma halveRadius_inj : Injective halveRadius := by
 intro x y u
 have e := congrArg Norm.norm u
 rw [halveRadius, halveRadius, norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity),
   ←div_eq_inv_mul,←div_eq_inv_mul,
   div_eq_div_iff (by positivity) (by positivity)] at e
 have h :‖x‖=‖y‖ := by
   rcases le_total 2 (1+‖x‖) with h|h
   · rw[max_eq_right h] at e
     rcases le_total 2 (1+‖y‖) with k|k
     · rw[max_eq_right k] at e; linarith
     rw[max_eq_left k] at e
     nlinarith
   cases le_total 2 (1+‖y‖) <;>simp_all; nlinarith
 rw [halveRadius, halveRadius, h] at u
 exact smul_right_injective _ (by positivity : (max 2 (1+‖y‖))⁻¹ ≠ 0) u

namespace TorusReplacement

def radialContraction : OpenSolidTorus → OpenSolidTorus := Prod.map halveRadius id

lemma radialContraction_solid (x) : radialContraction x ∈ solid :=
    (mem_solid _).mpr (halveRadius_solid _).le

variable (p : TorusReplacement ι)
def restrictedChart (i : ι) : TorusChart where
  e := p.e i ∘ radialContraction
  embeds := by
    have c : Continuous (p.e i ∘ radialContraction) := (p.cont _).comp_continuous
        (by unfold radialContraction; fun_prop) radialContraction_solid
    have j : Injective (p.e i ∘ radialContraction) := fun _ _ h =>
        (halveRadius_inj.prodMap injective_id) (p.inj i (radialContraction_solid _) (radialContraction_solid _) h)
    exact .of_continuous_injective_isOpenMap c j
       (fun A => isOpen_image_of_injOn euclideanAt_openSolidTorus euclideanAt_openSolidTorus c.continuousOn j.injOn (subset_univ A))

def restrictedTori : DisjointTori ι where
  charts := p.restrictedChart
  inside _ := by rintro _ ⟨x, b, rfl⟩; exact p.mapsTo_interior _ (radialContraction_solid x)
  disjoint i j k := by
    intro p' a b
    exact p.disjoint_images k
       (a.trans (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, radialContraction_solid x, rfl⟩))
       (b.trans (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, radialContraction_solid x, rfl⟩))

omit [Finite ι] in
lemma restrictedChart_apply (i : ι) (x : OpenSolidTorus) (h : x ∈ solid) :
   (p.restrictedTori.charts i).e x = p.e i ((1/2 : ℝ) • x.1, x.2) :=
  congrArg (p.e i) (Prod.ext (halveRadius_apply ((mem_solid x).mp h)) rfl)

/-- inner parameter ball for narrowed cage -/
def inner : Set OpenSolidTorus := closedBall 0 (1/2) ×ˢ univ
def annularCollar : Set OpenSolidTorus := {x|‖x.1‖ ∈ Icc (1/2) 1}

@[simp] lemma mem_inner (x) : x ∈ inner ↔ ‖x.1‖ ≤ 1/2 := by simp [inner]
@[simp] lemma mem_annularCollar (x) : x ∈ annularCollar ↔ 1/2 ≤‖x.1‖ ∧ ‖x.1‖ ≤ 1 := by simp [annularCollar]
lemma interior_inner : interior inner = ball 0 (1/2) ×ˢ univ := by
 rw[inner, interior_prod_eq, interior_closedBall _ (by norm_num), interior_univ]
@[simp] lemma mem_interior_inner (x) : x ∈ interior inner ↔ ‖x.1‖ < 1/2 := by simp[interior_inner]

lemma inner_sub : inner ⊆ solid := fun _ i => (mem_solid _).mpr (le_trans ((mem_inner _).mp i) (by norm_num))
lemma collar_sub : annularCollar ⊆ solid := fun _ i => (mem_solid _).mpr ((mem_annularCollar _).mp i).2
lemma inner_compact : IsCompact inner := (isCompact_closedBall ..).prod isCompact_univ
lemma collar_compact : IsCompact annularCollar := solid_compact.of_isClosed_subset
   (isClosed_Icc.preimage continuous_fst.norm) collar_sub

omit [Finite ι] in
lemma solidImage_restricted (i : ι) : (p.restrictedTori.charts i).solidImage = p.e i '' inner := by
 apply Subset.antisymm
 · rintro _ ⟨x, h, rfl⟩
   rw[p.restrictedChart_apply _ _ h]
   exact ⟨_, (mem_inner _).mpr (by dsimp; rw[norm_smul_of_nonneg (by norm_num)]; linarith [(mem_solid _).mp h]), rfl⟩
 rintro _ ⟨x, h, rfl⟩
 let y : OpenSolidTorus := ((2 : ℝ) • x.1, x.2)
 have u : y ∈ solid := (mem_solid y).mpr (by dsimp only[y]; rw[norm_smul_of_nonneg (by norm_num)]; linarith [(mem_inner x).mp h])
 exact ⟨y, u, (p.restrictedChart_apply _ _ u).trans (congrArg (p.e i) (Prod.ext (by dsimp only [y]; match_scalars; norm_num) rfl))⟩

omit [Finite ι] in
lemma interior_restricted (i : ι) : interior
    (p.restrictedTori.charts i).solidImage = p.e i '' interior inner := by
 rw[p.solidImage_restricted]; exact interior_image_of_injOn euclideanAt_openSolidTorus euclideanAt_openSolidTorus inner_compact
   ((p.cont i).mono inner_sub) ((p.inj i).mono inner_sub)

omit [Finite ι] in
lemma drilledTorus_keeps : p.drilledTorus ⊆ p.restrictedTori.drilledTorus :=
 sdiff_subset_sdiff_right (iUnion_mono fun i => by rw[p.interior_restricted]; exact image_mono (interior_mono inner_sub))

omit [Finite ι] in
lemma mem_restricted_complement_iff {x : OpenSolidTorus} (i : ι) (h : x ∈ solid) :
  p.e i x ∈ p.restrictedTori.drilledTorus ↔ x ∈ annularCollar := by
  rw [mem_annularCollar, and_iff_left ((mem_solid x).mp h)]

  unfold DisjointTori.drilledTorus
  simp_rw [interior_restricted]
  constructor
  · intro u; exact le_of_not_gt fun g => u.2 (mem_iUnion.mpr ⟨i, x, (mem_interior_inner x).mpr g, rfl⟩)
  intro u; refine ⟨interior_subset (p.mapsTo_interior _ h), fun k =>?_⟩
  obtain ⟨_, y, v, r⟩ := mem_iUnion.mp k
  obtain ⟨-, rfl⟩ := p.jointly_injective i h (inner_sub (interior_subset v)) r.symm
  exact not_lt_of_ge u ((mem_interior_inner _).mp v)

omit [Finite ι] in
theorem narrow_drilledTorus :
    p.restrictedTori.drilledTorus = p.drilledTorus ∪ ⋃i, p.e i '' annularCollar := by
 apply Subset.antisymm
 · intro x h
   by_cases k : x ∈ ⋃i, interiorImage (p.e i)
   · obtain ⟨i, y, u, rfl⟩ := mem_iUnion.mp k
     exact Or.inr (mem_iUnion.mpr ⟨i, y, (p.mem_restricted_complement_iff _ (interior_subset u)).mp h, rfl⟩)
   exact Or.inl ⟨h.1, k⟩
 exact union_subset p.drilledTorus_keeps
    (iUnion_subset fun i => by rintro _ ⟨x, d, rfl⟩; exact (p.mem_restricted_complement_iff _ (collar_sub d)).mpr d)

end TorusReplacement

end GeometricTopology

end

end

end OAI
