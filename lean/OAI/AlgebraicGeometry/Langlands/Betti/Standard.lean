module

public import OAI.AlgebraicGeometry.Langlands.Betti.Local
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
Standard complex vector spaces as plot spaces. Products.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
variable {m n : ℕ}

/-- Compatibility of plot structure and vector space structure.
`PlotSpace.standard` equips a space with this structure if needed.
We anchor coordinate spaces specifically on `Fin n`. -/
class Standard (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [PlotSpace E] : Prop where
  plots : ∀ ⦃n : ℕ⦄ ⦃p : V n → E⦄ ⦃z⦄, Plot p z ↔ AnalyticAt ℂ p z

instance : Standard ℂ := ⟨fun _ _ _ => Iff.rfl⟩
instance : Standard (Fin n → ℂ) := ⟨fun _ _ _ => Iff.rfl⟩

section Standard

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [PlotSpace E] [Standard E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [PlotSpace F] [Standard F]

instance : Standard (E × F) where
  plots := by
    intro n p z
    change (Plot (Prod.fst ∘ p) z ∧ Plot (Prod.snd ∘ p) z) ↔ _
    rw [Standard.plots, Standard.plots]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨((ContinuousLinearMap.fst ℂ E F).analyticAt _).comp h,
       ((ContinuousLinearMap.snd ℂ E F).analyticAt _).comp h⟩⟩

lemma holo_of_analytic {f : E → F} (h : ∀ x, AnalyticAt ℂ f x) : Holo f :=
  ⟨continuous_iff_continuousAt.mpr (fun _ => (h _).continuousAt),
    fun _ _ _ hp => Standard.plots.mpr ((h _).comp (Standard.plots.mp hp))⟩

lemma holo_clm (L : E →L[ℂ] F) : Holo L :=
  holo_of_analytic L.analyticAt

def Window.linear (L : E ≃L[ℂ] F) : Window E F :=
  Window.global L.toHomeomorph (holo_of_analytic L.analyticAt)
    (holo_of_analytic L.symm.analyticAt)

lemma Window.linear_coe (L : E ≃L[ℂ] F) :
    (Window.linear L : E → F) = L := rfl

lemma Window.linear_source (L : E ≃L[ℂ] F) :
    (Window.linear L).source = Set.univ := rfl

lemma Window.linear_target (L : E ≃L[ℂ] F) :
    (Window.linear L).target = Set.univ := rfl

lemma HoloAt.analytic [FiniteDimensional ℂ E]
    {f : E → F} {x} (hf : HoloAt f x) :
    AnalyticAt ℂ f x := by
  let L : E ≃L[ℂ] V _ := (Module.finBasis ℂ E).equivFunL
  have hp : Plot L.symm (L x) := Standard.plots.mpr (L.symm.analyticAt _)
  rw [← L.symm_apply_apply x] at hf
  have h := (Standard.plots.mp (hf.plot hp)).comp (L.analyticAt x)
  simpa [Function.comp_def] using h

lemma holoAt_of_analytic [CompleteSpace F]
    {f : E → F} {x} (h : AnalyticAt ℂ f x) : HoloAt f x := by
  filter_upwards [h.eventually_analyticAt] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro _ _ _ rfl hp
  exact Standard.plots.mpr (hy.comp (Standard.plots.mp hp))

lemma Standard.pureDim [FiniteDimensional ℂ E] : PureDim E (Module.finrank ℂ E) where
  patch _ :=
    ⟨Window.linear (Module.finBasis ℂ E).equivFunL.symm, trivial⟩

instance : PureDim ℂ 1 := by
  simpa using (Standard.pureDim (E := ℂ))

instance : Nice ℂ := PureDim.nice 1

end Standard

/-! ### Products -/

variable {X Y X' Y' : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace X'] [PlotSpace X']
  [TopologicalSpace Y'] [PlotSpace Y']

def Window.prod (e : Window X X') (g : Window Y Y') : Window (X × Y) (X' × Y') where
  toOpenPartialHomeomorph :=
    e.toOpenPartialHomeomorph.prod g.toOpenPartialHomeomorph
  holoAt _ hx := ((e.holoAt hx.1).comp holo_fst.holoAt).prodMk
    ((g.holoAt hx.2).comp holo_snd.holoAt)
  holoAt_symm _ hx := ((e.holoAt_symm hx.1).comp holo_fst.holoAt).prodMk
    ((g.holoAt_symm hx.2).comp holo_snd.holoAt)

lemma Window.prod_val (e : Window X X') (g : Window Y Y') :
    (e.prod g).toOpenPartialHomeomorph =
      e.toOpenPartialHomeomorph.prod g.toOpenPartialHomeomorph := rfl

private lemma prod_patch {x : X × Y} (e : Patch X m) (g : Patch Y n)
    (hx : x.1 ∈ e.target) (hy : x.2 ∈ g.target) :
    ∃ p : Patch (X × Y) (m+n), x ∈ p.target := by
  let L : V (m+n) ≃L[ℂ] V m × V n :=
    .ofFinrankEq (by simp [Module.finrank_prod, V])
  refine ⟨(Window.linear L).trans (e.prod g), ?_⟩
  rw [Window.trans_target, Window.linear_target]
  exact ⟨⟨hx,hy⟩,trivial⟩

instance [Nice X] [Nice Y] : Nice (X × Y) where
  patch x := by
    obtain ⟨_, e, he⟩ := Nice.patch x.1
    obtain ⟨_, g, hg⟩ := Nice.patch x.2
    exact ⟨_, prod_patch e g he hg⟩

lemma PureDim.prod (m n) [PureDim X m] [PureDim Y n] :
    PureDim (X × Y) (m+n) where
  patch x := by
    obtain ⟨e, he⟩ := PureDim.patch (n := m) x.1
    obtain ⟨g, hg⟩ := PureDim.patch (n := n) x.2
    exact prod_patch e g he hg

/-! ### Elementary operations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [PlotSpace E] [Standard E] {f g : X → E} {x : X}

lemma HoloAt.add (hf : HoloAt f x) (hg : HoloAt g x) :
    HoloAt (fun y => f y + g y) x := by
  have h : Holo (fun p : E × E => p.1 + p.2) :=
    holo_of_analytic fun _ => analyticAt_fst.add analyticAt_snd
  exact h.holoAt.comp (hf.prodMk hg)

lemma HoloAt.neg (hf : HoloAt f x) :
    HoloAt (fun y => -f y) x := by
  have h : Holo (fun v : E => -v) :=
    holo_of_analytic fun _ => analyticAt_id.neg
  exact h.holoAt.comp hf

lemma HoloAt.sub (hf : HoloAt f x) (hg : HoloAt g x) :
    HoloAt (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma HoloAt.smul {f : X → ℂ} (hf : HoloAt f x) (hg : HoloAt g x) :
    HoloAt (fun y => f y • g y) x := by
  have h : Holo (fun p : ℂ × E => p.1 • p.2) :=
    holo_of_analytic fun _ => analyticAt_fst.smul analyticAt_snd
  exact h.holoAt.comp (hf.prodMk hg)

lemma HoloAt.mul {f g : X → ℂ} (hf : HoloAt f x) (hg : HoloAt g x) :
    HoloAt (fun y => f y * g y) x :=
  hf.smul hg

lemma HoloAt.inv {f : X → ℂ} (hf : HoloAt f x) (h : f x ≠ 0) :
    HoloAt (fun y => (f y)⁻¹) x := by
  have h' : HoloAt (fun z => z⁻¹) (f x) := holoAt_of_analytic (analyticAt_id.inv h)
  exact h'.comp hf

lemma HoloAt.sum {ι : Type*} {s : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ s, HoloAt (f i) x) :
    HoloAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (holo_const _).holoAt
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma holoAt_pi {ι : Type} [Fintype ι] [PlotSpace (ι → E)]
    [Standard (ι → E)] {f : X → ι → E} :
    HoloAt f x ↔ ∀ i, HoloAt (fun y => f y i) x := by
  classical
  refine ⟨fun hf i => ?_, fun h => ?_⟩
  · exact (holo_clm (ContinuousLinearMap.proj i : (ι → E) →L[ℂ] E)).holoAt.comp hf
  have e : f = fun y => ∑ i, Pi.single i (f y i) :=
    funext fun y => (Finset.univ_sum_single (f y)).symm
  rw [e]
  exact HoloAt.sum fun i _ =>
    (holo_clm (ContinuousLinearMap.single ℂ (fun _ => E) i)).holoAt.comp (h i)

lemma Holo.add (hf : Holo f) (hg : Holo g) :
    Holo (fun y => f y + g y) :=
  holo_iff.mpr fun _ => hf.holoAt.add hg.holoAt

lemma Holo.neg (hf : Holo f) :
    Holo (fun y => -f y) :=
  holo_iff.mpr fun _ => hf.holoAt.neg

lemma Holo.sub (hf : Holo f) (hg : Holo g) :
    Holo (fun y => f y - g y) :=
  holo_iff.mpr fun _ => hf.holoAt.sub hg.holoAt

lemma Holo.smul {f : X → ℂ} (hf : Holo f) (hg : Holo g) :
    Holo (fun y => f y • g y) :=
  holo_iff.mpr fun _ => hf.holoAt.smul hg.holoAt

lemma Holo.mul {f g : X → ℂ} (hf : Holo f) (hg : Holo g) :
    Holo (fun y => f y * g y) :=
  holo_iff.mpr fun _ => hf.holoAt.mul hg.holoAt

lemma Holo.sum {ι : Type*} {s : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ s, Holo (f i)) :
    Holo (fun y => ∑ i ∈ s, f i y) :=
  holo_iff.mpr fun _ => HoloAt.sum fun i hi => (hf i hi).holoAt

lemma holo_pi {ι : Type} [Fintype ι] [PlotSpace (ι → E)]
    [Standard (ι → E)] {f : X → ι → E} :
    Holo f ↔ ∀ i, Holo (fun y => f y i) := by
  simp only [holo_iff, holoAt_pi]
  exact forall_comm

end OAI.AlgebraicGeometry.Langlands.Betti
