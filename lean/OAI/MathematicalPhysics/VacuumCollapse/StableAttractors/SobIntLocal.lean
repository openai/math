module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2

-- internal

/-!
# Basic API for Sobolev fields, including germs

`HOn`, `HAt`, `HNear` all ask for continuous representatives.
Here: restriction, locality and linear algebra in parallel, e.g.
componentwise characterizations. Cⁿ implies Sobolev at order n
on compact sets or locally.

For patching to get `HOn` from `HAt` or `HNear`, see `Patch`.
For Sobolev → classical regularity, see `Embedding`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set (X d)} {f g : X d → E}
  {n m : ℕ} {x : X d}

lemma HOn.of_le (hf : HOn n f s) (hm : m ≤ n) : HOn m f s :=
  ⟨hf.mem.of_le hm, hf.continuousOn⟩

lemma HAt.of_le (hf : HAt n f x) (hm : m ≤ n) : HAt m f x :=
  let ⟨_, ht, h⟩ := hf
  ⟨_, ht, h.of_le hm⟩

lemma HNear.of_le (hf : HNear n f s) (hm : m ≤ n) : HNear m f s := fun _ hx =>
  let ⟨_, ht, _, h, e⟩ := hf _ hx
  ⟨_, ht, _, h.of_le hm, e⟩

lemma HOn.hAt (hf : HOn n f s) (hs : s ∈ 𝓝 x) : HAt n f x := ⟨_, hs, hf⟩

lemma HAt.continuousAt (hf : HAt n f x) : ContinuousAt f x :=
  let ⟨_, ht, h⟩ := hf
  h.continuousOn.continuousAt ht

lemma HAt.eventually (hf : HAt n f x) : ∀ᶠ y in 𝓝 x, HAt n f y :=
  let ⟨_, ht, h⟩ := hf
  (eventually_eventually_nhds.mpr ht).mono fun _ => h.hAt

lemma hNear_of_forall (hf : ∀ x ∈ s, HAt n f x) : HNear n f s := fun _ hx =>
  let ⟨_, ht, h⟩ := hf _ hx
  ⟨_, ht, _, h, fun _ _ => rfl⟩

lemma HNear.mono (hf : HNear n f s) (ht : t ⊆ s) : HNear n f t := fun _ hx =>
  let ⟨_, hu, _, h, e⟩ := hf _ (ht hx)
  ⟨_, hu, _, h, fun _ hx => e ⟨ht hx.1, hx.2⟩⟩

lemma HNear.congr (hf : HNear n f s) (he : EqOn f g s) : HNear n g s := fun _ hx =>
  let ⟨_, hu, _, h, e⟩ := hf _ hx
  ⟨_, hu, _, h, fun _ hx => (he hx.1).symm.trans (e hx)⟩

variable [CompleteSpace E] [CompleteSpace F]

lemma HOn.mono (hf : HOn n f s) (ht : t ⊆ s) : HOn n f t :=
  ⟨hf.mem.mono ht, hf.continuousOn.mono ht⟩

lemma HOn.congr (hf : HOn n f s) (he : EqOn f g s) : HOn n g s :=
  ⟨hf.mem.congr (ae_volIn_of_eqOn he), hf.continuousOn.congr he.symm⟩

lemma HAt.congr (hf : HAt n f x) (he : f =ᶠ[𝓝 x] g) : HAt n g x :=
  let ⟨_, ht, h⟩ := hf
  ⟨_, inter_mem ht he, (h.mono inter_subset_left).congr fun _ hy => hy.2⟩

lemma hAt_iff (he : f =ᶠ[𝓝 x] g) : HAt n f x ↔ HAt n g x :=
  ⟨fun h => h.congr he, fun h => h.congr he.symm⟩

lemma hNear_iff :
    HNear n f s ↔ ∀ x ∈ s, ∃ g, HAt n g x ∧ f =ᶠ[𝓝[s] x] g := by
  constructor
  · intro h x hx
    obtain ⟨_, ht, _, h', e⟩ := h x hx
    exact ⟨_, h'.hAt ht,
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, ht, fun _ hy => e ⟨hy.2, hy.1⟩⟩⟩
  · intro h x hx
    obtain ⟨_, ⟨_, ht, h'⟩, he⟩ := h x hx
    obtain ⟨_, hu, e⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
    exact ⟨_, inter_mem ht hu, _, h'.mono inter_subset_left, fun _ hy => e ⟨hy.2.2, hy.1⟩⟩

lemma HNear.hAt (hf : HNear n f s) (hs : s ∈ 𝓝 x) : HAt n f x := by
  obtain ⟨g, h, e⟩ := hNear_iff.mp hf x (mem_of_mem_nhds hs)
  rw [nhdsWithin_eq_nhds.mpr hs] at e
  exact h.congr e.symm

lemma HNear.continuousOn (hf : HNear n f s) : ContinuousOn f s := by
  intro x hx
  obtain ⟨g, h, e⟩ := hNear_iff.mp hf x hx
  exact h.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem e hx

/-! ## Linear algebra -/

lemma hOn_zero : HOn n (0 : X d → E) s := ⟨memH_zero, continuousOn_const⟩

lemma hAt_zero : HAt n (0 : X d → E) x := ⟨_, univ_mem, hOn_zero⟩

lemma hNear_zero : HNear n (0 : X d → E) s := hNear_of_forall fun _ _ => hAt_zero

lemma HOn.add (hf : HOn n f s) (hg : HOn n g s) : HOn n (f + g) s :=
  ⟨hf.mem.add hg.mem, hf.continuousOn.add hg.continuousOn⟩

lemma HAt.add (hf : HAt n f x) (hg : HAt n g x) : HAt n (f + g) x :=
  let ⟨_, ht, h⟩ := hf
  let ⟨_, hu, h'⟩ := hg
  ⟨_, inter_mem ht hu, (h.mono inter_subset_left).add (h'.mono inter_subset_right)⟩

lemma HNear.add (hf : HNear n f s) (hg : HNear n g s) : HNear n (f + g) s :=
  hNear_iff.mpr fun x hx =>
    let ⟨_, h, e⟩ := hNear_iff.mp hf x hx
    let ⟨_, k, d⟩ := hNear_iff.mp hg x hx
    ⟨_, h.add k, e.add d⟩

lemma HOn.clm (hf : HOn n f s) (L : E →L[ℝ] F) : HOn n (L ∘ f) s :=
  ⟨hf.mem.clm L, L.continuous.comp_continuousOn hf.continuousOn⟩

lemma HAt.clm (hf : HAt n f x) (L : E →L[ℝ] F) : HAt n (L ∘ f) x :=
  let ⟨_, ht, h⟩ := hf
  ⟨_, ht, h.clm L⟩

lemma HNear.clm (hf : HNear n f s) (L : E →L[ℝ] F) : HNear n (L ∘ f) s :=
  hNear_iff.mpr fun x hx =>
    let ⟨_, h, e⟩ := hNear_iff.mp hf x hx
    ⟨_, h.clm L, e.fun_comp L⟩

lemma HOn.neg (hf : HOn n f s) : HOn n (-f) s :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

lemma HAt.neg (hf : HAt n f x) : HAt n (-f) x :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

lemma HNear.neg (hf : HNear n f s) : HNear n (-f) s :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

lemma HOn.sub (hf : HOn n f s) (hg : HOn n g s) : HOn n (f - g) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma HAt.sub (hf : HAt n f x) (hg : HAt n g x) : HAt n (f - g) x := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma HNear.sub (hf : HNear n f s) (hg : HNear n g s) : HNear n (f - g) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma HOn.smul (hf : HOn n f s) (c : ℝ) : HOn n (c • f) s :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

lemma HAt.smul (hf : HAt n f x) (c : ℝ) : HAt n (c • f) x :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

lemma HNear.smul (hf : HNear n f s) (c : ℝ) : HNear n (c • f) s :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

variable {ι : Type} {G : ι → Type} {g₂ : X d → F}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

lemma hOn_sum {a : Finset ι} {u : ι → X d → E} (h : ∀ i ∈ a, HOn n (u i) s) :
    HOn n (∑ i ∈ a, u i) s :=
  Finset.sum_induction u (HOn n · s) (fun _ _ => HOn.add) hOn_zero h

lemma hAt_sum {a : Finset ι} {u : ι → X d → E} (h : ∀ i ∈ a, HAt n (u i) x) :
    HAt n (∑ i ∈ a, u i) x :=
  Finset.sum_induction u (HAt n · x) (fun _ _ => HAt.add) hAt_zero h

lemma hNear_sum {a : Finset ι} {u : ι → X d → E} (h : ∀ i ∈ a, HNear n (u i) s) :
    HNear n (∑ i ∈ a, u i) s :=
  Finset.sum_induction u (HNear n · s) (fun _ _ => HNear.add) hNear_zero h

omit [∀ i, CompleteSpace (G i)] in
private lemma expand_pi [Fintype ι] [DecidableEq ι] (u : X d → (i : ι) → G i) :
    u = ∑ i, ContinuousLinearMap.single ℝ G i ∘ (fun y => u y i) := by
  funext x
  rw [Finset.sum_apply]
  exact (Finset.univ_sum_single (u x)).symm

lemma hOn_pi [Fintype ι] {u : X d → (i : ι) → G i} :
    HOn n u s ↔ ∀ i, HOn n (fun y => u y i) s := by
  classical
  refine ⟨fun h i => h.clm (ContinuousLinearMap.proj i), fun h => ?_⟩
  rw [expand_pi u]
  exact hOn_sum fun i _ => (h i).clm _

lemma hAt_pi [Fintype ι] {u : X d → (i : ι) → G i} :
    HAt n u x ↔ ∀ i, HAt n (fun y => u y i) x := by
  classical
  refine ⟨fun h i => h.clm (ContinuousLinearMap.proj i), fun h => ?_⟩
  rw [expand_pi u]
  exact hAt_sum fun i _ => (h i).clm _

lemma hNear_pi [Fintype ι] {u : X d → (i : ι) → G i} :
    HNear n u s ↔ ∀ i, HNear n (fun y => u y i) s := by
  classical
  refine ⟨fun h i => h.clm (ContinuousLinearMap.proj i), fun h => ?_⟩
  rw [expand_pi u]
  exact hNear_sum fun i _ => (h i).clm _

omit [CompleteSpace E] [CompleteSpace F] in
private lemma expand_prod :
    (fun y => (f y, g₂ y)) =
      ContinuousLinearMap.inl ℝ E F ∘ f + ContinuousLinearMap.inr ℝ E F ∘ g₂ := by
  ext <;> simp

lemma HOn.prod (hf : HOn n f s) (hg : HOn n g₂ s) :
    HOn n (fun y => (f y, g₂ y)) s := by
  rw [expand_prod]
  exact (hf.clm _).add (hg.clm _)

lemma HAt.prod (hf : HAt n f x) (hg : HAt n g₂ x) :
    HAt n (fun y => (f y, g₂ y)) x := by
  rw [expand_prod]
  exact (hf.clm _).add (hg.clm _)

lemma HNear.prod (hf : HNear n f s) (hg : HNear n g₂ s) :
    HNear n (fun y => (f y, g₂ y)) s := by
  rw [expand_prod]
  exact (hf.clm _).add (hg.clm _)

lemma MemH.prod (hf : MemH n f s) (hg : MemH n g₂ s) :
    MemH n (fun y => (f y, g₂ y)) s := by
  rw [expand_prod]
  exact (hf.clm _).add (hg.clm _)

/-! ## The seminormed space -/

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma eqOn_of_volIn (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hs : s ⊆ closure (interior s)) (he : f =ᵐ[volIn s] g) : EqOn f g s :=
  (Measure.eqOn_open_of_ae_eq he isOpen_interior (hf.mono interior_subset)
    (hg.mono interior_subset)).of_subset_closure hf hg interior_subset hs

lemma HOn.norm_eq_zero (hf : HOn n f s) (hs : s ⊆ closure (interior s)) :
    hNorm n f s = 0 ↔ EqOn f 0 s :=
  hf.mem.norm_eq_zero.trans
    ⟨eqOn_of_volIn hf.continuousOn continuousOn_const hs, ae_volIn_of_eqOn⟩

/-- The seminormed space of continuous Sobolev fields (still raw data,
so differences outside `s` don't count towards the norm). -/
@[expose]
def hOnSpace (n : ℕ) (s : Set (X d)) (G : Type)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] :
    RawSpace (X d → G) where
  Has f := HOn n f s
  size f := hNorm n f s
  zero := hOn_zero
  add := HOn.add
  smul c _ hf := hf.smul c
  nonneg _ := hNorm_nonneg ..
  add_le hf hg := hf.mem.norm_add_le hg.mem
  size_smul c _ hf := hf.mem.norm_smul c

/-! ## Relation to classical derivatives -/

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma lp_two_of_continuousOn (hc : ContinuousOn f s) (hs : IsCompact s) :
    MemLp f 2 (volIn s) := /-impl-/
  (memLp_compact hs hc).mono_measure (Measure.restrict_mono interior_subset le_rfl)

lemma COn.hOn (hc : COn n f s) (hs : IsCompact s) : HOn n f s := /-impl-/ by
  refine ⟨(memH_iff_lp_pds (fun x hx => hc x (interior_subset hx))).mpr ?_,
    hc.continuousOn⟩
  intro w hw
  exact lp_two_of_continuousOn (hc.partials_on (m := 0) (by simpa using hw)).continuousOn hs

lemma CAt.hAt (hc : CAt n f x) : HAt n f x := /-impl-/ by
  obtain ⟨K, hx, h, hK⟩ := local_compact_nhds hc.ev_nat
  exact ⟨K, hx, COn.hOn (fun _ hy => h hy) hK⟩

lemma COn.hNear (hc : COn n f s) : HNear n f s :=
  hNear_of_forall fun x hx => (hc x hx).hAt

lemma HOn.pder (hf : HOn (n+1) f s) (hc : COn 1 f s) (i : Fin d) :
    HOn n (pd i f) s := /-impl-/
  ⟨hf.mem.pder (fun x hx => hc x (interior_subset hx)) i,
    (hc.pd (l := 0) i (by simp)).continuousOn⟩

lemma HAt.pder (hf : HAt (n+1) f x) (hc : CAt 1 f x) (i : Fin d) :
    HAt n (pd i f) x :=
  let ⟨_, ht, h⟩ := hf
  ⟨_, inter_mem ht (ContDiffAt.eventually hc (by simp)),
    (h.mono inter_subset_left).pder (fun _ hx => hx.2) i⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
