module
public import OAI.NumberTheory.BirchSwinnertonDyer.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod

/-! # Fixed-point projection under changing spectators.

Used for Reynolds and replica projections in Ad.
`Flocks f`: a family of isometries with nonempty joint fixed set.
`perch f x`: project to the joint fixed set.

`Nearest.fixed_map` shows that an isometry intertwining two families
preserves nearest-point projections onto their joint fixed sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Filter Filter Topology Set WithLp

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [CAT0 X] [CAT0 Y]

def fixedSet {X : Type*} {ι : Sort*} (f : ι → X → X) : Set X := {x | ∀ i, f i x = x}

variable {ι : Sort*} {f : ι → X → X}

lemma fixedSet_region (hf : ∀ i, Isometry (f i)) (he : (fixedSet f).Nonempty) :
    Region (fixedSet f) := by
  have e : fixedSet f = ⋂ i, {x | f i x = x} := Set.ext fun _ => by simp [fixedSet]
  refine ⟨?_,?_,he⟩ <;> rw [e]
  · exact isClosed_iInter fun i => isClosed_eq (hf i).continuous continuous_id
  · exact MixClosed.iInter fun i => MixClosed.fixed fun x y => (hf i).dist_eq x y |>.le

variable [CompleteSpace X] [CompleteSpace Y]

/-- The fixed-point projection remains in invariant closed convex sets. -/
lemma Nearest.fixed_mem (hf : ∀ i, Isometry (f i))
    {x p} (hp : Nearest (fixedSet f) x p) {s} (hs : Region s)
    (hi : ∀ i, MapsTo (f i) s s) (hx : x ∈ s) : p ∈ s := by
  have hm : project s p ∈ fixedSet f := fun i =>
    hs.map_project_of_short (fun a b => (hf i).dist_eq a b |>.le) (hi i) (hp.mem i)
  have he : p = project s p :=
    hp.eq_of_le hm ((Nearest.self hx).short (hs.nearest_project p))
  rw [he]
  exact hs.project_mem _

lemma Nearest.fixed_mem_hull (hf : ∀ i, Isometry (f i))
    {x p} (hp : Nearest (fixedSet f) x p)
    {s} (hi : ∀ i, MapsTo (f i) s s) (hx : x ∈ s) : p ∈ mixHull s := by
  have hx' := subset_mixHull _ hx
  apply hp.fixed_mem hf ⟨closed_mixHull _,mixClosed_mixHull _,⟨x,hx'⟩⟩ (fun i => ?_) hx'
  exact mapsTo_mixHull (hi i) (hf i).continuous (hf i).catMix

/-- Projection formula under equivariant isometric embeddings. -/
lemma Nearest.fixed_map {x p} (hp : Nearest (fixedSet f) x p)
    {g : ι → Y → Y} (hg : ∀ i, Isometry (g i))
    {k : X → Y} (hk : Isometry k) (h : ∀ i a, g i (k a) = k (f i a)) :
    Nearest (fixedSet g) (k x) (k p) := by
  have hr : Region (range k) :=
    ⟨hk.isClosedEmbedding.isClosed_range,hk.catRange,⟨_,mem_range_self x⟩⟩
  have hfix : k p ∈ fixedSet g := fun i => by rw [h,hp.mem i]
  apply (fixedSet_region hg ⟨_,hfix⟩).nearest_of_le hfix
  intro y hy
  obtain ⟨b,hb⟩ := hr.project_mem y
  have hf : b ∈ fixedSet f := by
    intro i
    apply hk.injective
    rw [← h,hb]
    refine hr.map_project_of_short (fun a b => (hg i).dist_eq a b |>.le) ?_ (hy i)
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(h i a).symm⟩

  rw [hk.dist_eq]
  apply (hp.dist_le hf).trans
  rw [← hk.dist_eq,hb]
  exact (Nearest.self (mem_range_self x)).short (hr.nearest_project y)

structure Flocks (f : ι → X → X) : Prop where
  iso (i : ι) : Isometry (f i)
  ne : (fixedSet f).Nonempty

def perch (f : ι → X → X) (x : X) : X :=
  project (fixedSet f) x

namespace Flocks

variable (hf : Flocks f)
include hf

omit [CompleteSpace X] in
lemma region : Region (fixedSet f) := fixedSet_region hf.iso hf.ne

lemma nearest (x : X) : Nearest (fixedSet f) x (perch f x) := hf.region.nearest_project x

lemma fixes (x : X) (i : ι) : f i (perch f x) = perch f x := (hf.nearest x).mem i

lemma short (x y : X) : dist (perch f x) (perch f y) ≤ dist x y :=
  (hf.nearest x).short (hf.nearest y)

lemma perch_mem {x} {s : Set X} (hc : IsClosed s) (hm : MixClosed s)
    (hi : ∀ i, MapsTo (f i) s s) (hx : x ∈ s) : perch f x ∈ s :=
  (hf.nearest x).fixed_mem hf.iso ⟨hc,hm,⟨x,hx⟩⟩ hi hx

lemma perch_map {g : ι → Y → Y} (hg : Flocks g)
    {k : X → Y} (hk : Isometry k) (h : ∀ i a, g i (k a) = k (f i a)) (x : X) :
    perch g (k x) = k (perch f x) :=
  ((hf.nearest x).fixed_map hg.iso hk h).project_eq

end Flocks

variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z]

lemma IsTensor.map_perch {T : X → Y → Z} (hT : IsTensor T)
    {g : ι → Y → Y} {k : ι → Z → Z}
    (hf : Flocks f) (hg : Flocks g) (hk : Flocks k)
    (h : ∀ i a b, k i (T a b) = T (f i a) (g i b)) (x : X) (y : Y) :
    perch k (T x y) = T (perch f x) (perch g y) := by
  let d (i : ι) (p : WithLp 2 (X × Y)) := toLp 2 (f i p.fst, g i p.snd)
  have n : Nearest (fixedSet d) (toLp 2 (x,y)) (toLp 2 (perch f x, perch g y)) := by
    refine ⟨fun i => by simp [d, hf.fixes, hg.fixes], ?_⟩
    intro p hp
    have a := (hf.nearest x).pyth (y := p.fst) (fun i => congrArg WithLp.fst (hp i))
    have b := (hg.nearest y).pyth (y := p.snd) (fun i => congrArg WithLp.snd (hp i))
    simp only [prod_dist_sq, toLp_fst, toLp_snd]
    linarith
  exact (n.fixed_map hk.iso hT.isometry (fun i _ => h i ..)).project_eq

/-- Joint preservation, expressed on tuples indexed by finite J. -/
lemma Flocks.perch_pi_mem (hf : Flocks f)
    {J : Type*} [Finite J] {x : J → X} {s : Set (J → X)}
    (hc : IsClosed s) (hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ s, ∀ z ∈ s,
      (fun j => mix t (y j) (z j)) ∈ s)
    (hi : ∀ i, MapsTo (fun y j => f i (y j)) s s)
    (hx : x ∈ s) : (fun j => perch f (x j)) ∈ s := by
  let := Fintype.ofFinite J
  let d (i : ι) (p : PiLp 2 (fun _ : J => X)) := toLp 2 (fun j => f i (p j))
  have hd (i : ι) : Isometry (d i) :=
    isometry_of_dist_sq fun p q => by simp [pi_dist_sq, d, (hf.iso i).dist_eq]
  have n : Nearest (fixedSet d) (toLp 2 x) (toLp 2 fun j => perch f (x j)) := by
    refine ⟨fun i => PiLp.ext fun _ => hf.fixes _ i, ?_⟩
    intro p hp
    simp only [pi_dist_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (hf.nearest (x j)).pyth fun i =>
      congrArg (fun w : PiLp 2 (fun _ : J => X) => w j) (hp i)
  refine n.fixed_mem hd (s := ofLp ⁻¹' s)
    ⟨hc.preimage (PiLp.continuous_ofLp ..), ⟨?_⟩, ⟨toLp 2 x,hx⟩⟩
    (fun i _ hp => hi i hp) hx
  intro t ht p q hp hq
  rw [pi_mix]
  exact hm t ht _ hp _ hq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
