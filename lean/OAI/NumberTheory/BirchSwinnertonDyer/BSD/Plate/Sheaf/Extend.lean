module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Extending from a subset to a neighborhood

For a closed subset of a paracompact Hausdorff space, or an arbitrary
subset of a metrizable space, sections of any sheaf over the subset
correspond exactly to sections over a neighborhood, up to shrinking.
(Injectivity needs no hypotheses.) Thus a filtered colimit; for example
cohomology also commutes.

For surjectivity, choose local extensions (by definition of section
over a subset). Using a locally finite refinement and shrinkings,
form a piecewise combination; it is good at every point of the subset
since the germs of all pieces accumulating there agree. This gives
a section on a neighborhood. Cut to finitely many degrees as needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf

open Topology Filter Function Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] {A : Sheaf X} {U V W : Set X}

/-- If one can extend by arbitrary good family then one can extend as section
(finite degree support). -/
lemma Sections.exists_of_good (s : A.ΓOn U) (h : U ⊆ V)
    {f : ∀ x, A.stalk x} (hf : ∀ x ∈ V, A.Good x f) (e : ∀ x : U, f x = s x) :
    ∃ t, A.resOn h t = s := by
  obtain ⟨d,hd⟩ := (A.ΓOn U).sum_part s
  let t (i) := A.ofGoodOn V (fun x => (A.stalk x).part i (f x))
    (fun x hx => (hf x hx).part i) (DG.joint_part ..)
  have m i : A.resOn h (t i) = (A.ΓOn U).part i s :=
    Γ.ext fun x => congrArg ((A.stalk x).part i) (e x)
  exact ⟨∑ i ∈ d, t i, by simp only [map_sum,m,hd]⟩

lemma metrizable_para (X : Type) [TopologicalSpace X] [MetrizableSpace X] :
    ParacompactSpace X :=
  letI := metrizableSpaceMetric X
  inferInstance

private def Refines (U : Set X) : Prop :=
  ∀ w : U → Set X, (∀ i, IsOpen (w i)) → U ⊆ ⋃ i, w i →
    ∃ v : U → Set X, (∀ i, IsOpen (v i)) ∧ U ⊆ ⋃ i, v i ∧
      (∀ x ∈ U, ∃ t ∈ 𝓝 x, {i | (v i ∩ t).Nonempty}.Finite) ∧ (∀ i, v i ⊆ w i)

private lemma refines_closed [ParacompactSpace X] (h : IsClosed U) : Refines U := by
  intro w o c
  obtain ⟨v,i,j,k,l⟩ := precise_refinement_set h w o c
  exact ⟨v,i,j,fun x _ => k x,l⟩

private lemma refines_metrizable [MetrizableSpace X] : Refines U := by
  intro w o c
  let Y := ⋃ i, w i
  have op : IsOpenMap (Subtype.val : Y → X) :=
    (isOpen_iUnion o).isOpenMap_subtype_val
  have := metrizable_para Y
  obtain ⟨v,i,j,k,l⟩ := precise_refinement (fun i => (Subtype.val : Y → X) ⁻¹' w i)
    (fun i => (o i).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => by obtain ⟨a,h⟩ := mem_iUnion.mp x.2; exact mem_iUnion.mpr ⟨a,h⟩)
  refine ⟨fun i => Subtype.val '' v i, fun a => op _ (i a), ?_, ?_,
    fun a => image_subset_iff.mpr (l a)⟩
  · intro x hx
    obtain ⟨a,h⟩ := mem_iUnion.mp (j.symm ▸ mem_univ (⟨x,c hx⟩ : Y))
    exact mem_iUnion.mpr ⟨a,_,h,rfl⟩
  · intro x hx
    obtain ⟨t,ht,k⟩ := k ⟨x,c hx⟩
    refine ⟨_, op.image_mem_nhds ht, k.subset ?_⟩
    rintro i ⟨_,⟨a,h,rfl⟩,b,k,e⟩
    exact ⟨a,h,Subtype.val_injective e ▸ k⟩

private lemma extend_aux [RegularSpace X] (s : A.ΓOn U) (r : Refines U) :
    ∃ V, IsOpen V ∧ ∃ h : U ⊆ V, ∃ t, A.resOn h t = s := by
  have start (i : U) :
      ∃ (p : ∀ x, A.stalk x) (c : Set X),
        (i : X) ∈ interior c ∧ IsClosed c ∧
        ∀ x ∈ c, A.Good x p ∧ ∀ h, p x = s ⟨x,h⟩ := by
    obtain ⟨p,h,e⟩ := restrict_good.mp (s.good i)
    obtain ⟨c,hc,cl,sub⟩ := exists_mem_nhds_isClosed_subset (h.eventually.and e)
    exact ⟨p,c,mem_interior_iff_mem_nhds.mpr hc,cl,fun x hx => sub hx⟩
  choose p c hit cl localEq using start
  obtain ⟨v,op,cover,lf,sub⟩ := r (fun i => interior (c i))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨_,hit ⟨x,hx⟩⟩)
  have glue (x : X) :
      ∃ a : A.stalk x, x ∈ ⋃ i, v i → ∃ i, x ∈ v i ∧ a = p i x := by
    by_cases h : x ∈ ⋃ i, v i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨p i x, fun _ => ⟨i,hi,rfl⟩⟩
    · exact ⟨0,fun k => (h k).elim⟩
  choose f hf using glue
  have e (x : U) : f x = s x := by
    obtain ⟨i,h,k⟩ := hf x (cover x.2)
    exact k.trans ((localEq i x (interior_subset (sub i h))).2 x.2)
  have good (x) (hx : x ∈ U) : A.Good x f := by
    let a : U := ⟨x,hx⟩
    obtain ⟨ha,ea⟩ := localEq a x (interior_subset (hit a))
    apply ha.congr
    have k (i) : ∀ᶠ y in 𝓝 x, y ∈ v i → p a y = p i y := by
      by_cases m : x ∈ c i
      · obtain ⟨hi,ei⟩ := localEq i x m
        exact (ha.eq hi ((ea hx).trans (ei hx).symm)).mono fun _ q _ => q
      · filter_upwards [(cl i).isOpen_compl.mem_nhds m] with y hy h
        exact (hy (interior_subset (sub i h))).elim
    obtain ⟨t,ht,fin⟩ := lf x hx
    filter_upwards [ht,(isOpen_iUnion op).mem_nhds (cover hx),
      (eventually_all_finite fin).mpr (fun i _ => k i)] with y ht h m
    obtain ⟨i,hi,e⟩ := hf y h
    exact (m i ⟨y,hi,ht⟩ hi).trans e.symm
  exact ⟨{x | A.Good x f},
    isOpen_iff_mem_nhds.mpr fun _ h => Good.eventually h, fun x => good x,
    s.exists_of_good _ (fun _ h => h) e⟩

/-- Sections over U extend to a neighborhood. -/
def Extends (A : Sheaf X) (U : Set X) : Prop :=
  ∀ s : A.ΓOn U, ∃ V, IsOpen V ∧ ∃ h : U ⊆ V, ∃ t, A.resOn h t = s

lemma extends_closed [T2Space X] [ParacompactSpace X] (A : Sheaf X) (h : IsClosed U) :
    A.Extends U :=
  fun s => extend_aux s (refines_closed h)

lemma extends_metrizable [MetrizableSpace X] (A : Sheaf X) (U : Set X) : A.Extends U := by
  have := metrizable_para X
  exact fun s => extend_aux s refines_metrizable

lemma Sections.extend_closed [T2Space X] [ParacompactSpace X] (s : A.ΓOn U) (h : IsClosed U) :
    ∃ V, IsOpen V ∧ ∃ i : U ⊆ V, ∃ t, A.resOn i t = s :=
  A.extends_closed h s

lemma Sections.extend_open [MetrizableSpace X] (s : A.ΓOn U) :
    ∃ V, IsOpen V ∧ ∃ i : U ⊆ V, ∃ t, A.resOn i t = s :=
  A.extends_metrizable U s

lemma Sections.eq_nhds (s : A.ΓOn V) (t : A.ΓOn W) (hv : IsOpen V) (hw : IsOpen W)
    (i : U ⊆ V) (j : U ⊆ W) (e : A.resOn i s = A.resOn j t) :
    ∃ D, IsOpen D ∧ U ⊆ D ∧ ∃ (p : D ⊆ V) (q : D ⊆ W), A.resOn p s = A.resOn q t := by
  let D := {x | ∃ (h : x ∈ V) (k : x ∈ W), s ⟨x,h⟩ = t ⟨x,k⟩}
  refine ⟨D, isOpen_iff_mem_nhds.mpr ?_, ?_, fun _ h => h.choose, fun _ h => h.choose_spec.choose,
    Γ.ext fun x => x.property.choose_spec.choose_spec⟩
  · rintro x ⟨h,k,e⟩
    filter_upwards [hv.mem_nhds h,hw.mem_nhds k,eq_local e] with _ h k l
    exact ⟨h,k,l h k⟩
  · intro x h
    exact ⟨i h,j h,congrArg (· ⟨x,h⟩) e⟩

lemma Sections.zero_nhds (s : A.ΓOn V) (hv : IsOpen V) (i : U ⊆ V) (e : A.resOn i s = 0) :
    ∃ D, IsOpen D ∧ U ⊆ D ∧ ∃ p : D ⊆ V, A.resOn p s = 0 := by
  obtain ⟨D,o,h,p,_,k⟩ := s.eq_nhds 0 hv hv i i (by simp [e])
  exact ⟨D,o,h,p,by simpa using k⟩

lemma Extends.cycle (h : A.Extends U) {s} (c : (A.ΓOn U).Cycle s) :
    ∃ V, IsOpen V ∧ ∃ i : U ⊆ V, ∃ t, A.resOn i t = s ∧ (A.ΓOn V).Cycle t := by
  obtain ⟨V,o,i,t,rfl⟩ := h s
  obtain ⟨D,od,j,k,e⟩ := ((A.ΓOn V).d t).zero_nhds o i
    (by rw [← DG.Hom.d_apply₀]; exact c)
  exact ⟨D,od,j,A.resOn k t,resOn_resOn ..,(DG.Hom.d_apply₀ ..).trans e⟩

lemma Extends.boundary (h : A.Extends U) (o : IsOpen V) (i : U ⊆ V) {s}
    (b : (A.ΓOn U).Boundary (A.resOn i s)) :
    ∃ D, IsOpen D ∧ U ⊆ D ∧ ∃ p : D ⊆ V, (A.ΓOn D).Boundary (A.resOn p s) := by
  obtain ⟨u,b⟩ := b
  obtain ⟨W,w,j,t,rfl⟩ := h u
  obtain ⟨D,d,k,p,q,e⟩ := s.eq_nhds ((A.ΓOn W).d t) o w i j
    (by rw [← DG.Hom.d_apply₀,b])
  exact ⟨D,d,k,p,A.resOn q t,(DG.Hom.d_apply₀ ..).trans e.symm⟩

lemma Extends.H (h : A.Extends U) (a : (A.ΓOn U).H) :
    ∃ V, IsOpen V ∧ ∃ i : U ⊆ V, ∃ b, (A.resOn i).H b = a := by
  obtain ⟨s,c,rfl⟩ := DG.exists_cl _ a
  obtain ⟨V,o,i,t,rfl,d⟩ := h.cycle c
  exact ⟨_,o,i,_,DG.Hom.H_cl _ _ d⟩

lemma Extends.H_zero (h : A.Extends U) (o : IsOpen V) (i : U ⊆ V) {a}
    (e : (A.resOn i).H a = 0) :
    ∃ D, IsOpen D ∧ U ⊆ D ∧ ∃ p : D ⊆ V, (A.resOn p).H a = 0 := by
  obtain ⟨s,c,rfl⟩ := DG.exists_cl _ a
  rw [DG.Hom.H_cl, DG.cl_eq_zero] at e
  obtain ⟨D,o,j,p,k⟩ := h.boundary o i e
  exact ⟨_,o,j,p,by rw [DG.Hom.H_cl,DG.cl_eq_zero]; exact k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf
