import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability
import OAI.Geometry.Skein.FramedFamily.NormalDisplacement
import OAI.Topology.PlotCovers

/-!
Local pairs of frames yield isotopies by cutting off a deformation outside a chosen neighborhood.
-/

/-! Local extension of a frame motion by ambient diffeomorphisms. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Filter Set _root_.Topology Function _root_.Manifold
open Skein TangleCategory
open scoped Classical

variable {k l : ℕ}
variable {P : OpenManifold k} {A : OpenManifold l}

namespace NormalDisplacement

variable {s D : Set P.X} {K L U : Set A.X} {a b : P.X → Frame A}

structure FramePairAt (P : OpenManifold k) (A : OpenManifold l) (K U : Set A.X)
    (a b : P.X → Frame A) (s : Set P.X) (p : P.X) : Prop where
  mem : p ∈ s
  equal : a p = b p
  regularFrameAtL : ∀ x ∈ U, RegularFamilyAt P A s a (p, x)
  regularFrameAtR : ∀ x ∈ U, RegularFamilyAt P A s b (p, x)
  fixed : ∀ᶠ q in 𝓝[s] p, EqOn (a q) (b q) Kᶜ

local notation "N" => TangleCategory.Euclidean 2
local notation "W" => Skein.Euclidean 2

def admissible (P : OpenManifold k) (A : OpenManifold l)
    (S : (P.X × A.X) × W → A.X) (L : Set A.X)
    (a b : P.X → Frame A) (s : Set P.X) (z : P.X × A.X) : Prop :=
  z.2 ∈ interior L ∧
    (z.1 ∈ s → SmoothGermWithin (P.prod A) N (delta S a b) (Prod.fst ⁻¹' s) z)

variable {S : (P.X × A.X) × W → A.X} {z : P.X × A.X}

lemma admissible_near (hs : IsClosed s) (g : admissible P A S L a b s z) :
    ∀ᶠ y in 𝓝 z, admissible P A S L a b s y := by
  have n := continuousAt_snd (isOpen_interior.mem_nhds g.1)
  by_cases m : z.1 ∈ s
  · filter_upwards [n, (g.2 m).near] with y ny sy
    exact ⟨ny, fun _ => sy⟩
  · filter_upwards [n, continuousAt_fst (hs.isOpen_compl.mem_nhds m)] with y ny my
    exact ⟨ny, fun e => (my e).elim⟩

def displaceMap {X : Type} (S : (X × A.X) × W → A.X) (L : Set A.X)
    (a b : X → Frame A) (α : X → ℝ) (β : X × A.X → ℝ)
    (z : X × A.X) : A.X :=
  if z.2 ∈ interior L then
    S (z, (α z.1 * β z) • delta S a b z)
  else z.2

variable {p : P.X} {α : P.X → ℝ} {β : P.X × A.X → ℝ}

structure DiskFamily (P : OpenManifold k) (A : OpenManifold l)
    (S : (P.X × A.X) × W → A.X) (K L : Set A.X)
    (a b : P.X → Frame A) (s : Set P.X) (p : P.X) : Prop
    extends FramePairAt P A K L a b s p where
  isClosed_K : IsClosed K
  isClosed_L : IsClosed L
  subset_interior : K ⊆ interior L
  centeredDisk : ∀ z, z.2 ∈ L → CenteredDisk P A S z
  bij : ∀ x ∈ L, x ∈ TangleCategory.support (a p) →
    Bijective (pullFrame N (fun v => S ((p, x), v)) (a p) 0)

lemma DiskFamily.anchors (r : DiskFamily P A S K L a b s p) {x}
    (mx : x ∈ L) (hit : x ∈ TangleCategory.support (a p)) :
    TransverseDisk P A S s a (p, x) ∧ TransverseDisk P A S s b (p, x) := by
  have t := r.centeredDisk (p, x) mx
  have g := r.bij x mx hit
  refine ⟨⟨r.mem, r.regularFrameAtL x mx, hit, t.smoothAt, t.center, g⟩,
    ⟨r.mem, r.regularFrameAtR x mx, ?_, t.smoothAt, t.center, ?_⟩⟩
  · simpa [← r.equal] using hit
  · simpa [← r.equal] using g

lemma DiskFamily.admissible (r : DiskFamily P A S K L a b s p) {x}
    (mx : x ∈ K) (hit : x ∈ TangleCategory.support (a p)) : admissible P A S L a b s (p, x) :=
  let ⟨l, r'⟩ := r.anchors (interior_subset (r.subset_interior mx)) hit
  ⟨r.subset_interior mx, fun _ => (l.adjust r').1⟩

structure CutoffFamily (P : OpenManifold k) (A : OpenManifold l)
    (S : (P.X × A.X) × W → A.X) (K L : Set A.X)
    (a b : P.X → Frame A) (α : P.X → ℝ) (β : P.X × A.X → ℝ)
    (s : Set P.X) (p : P.X) : Prop
    extends DiskFamily P A S K L a b s p where
  smoothAtA : SmoothGermWithin P R α s p
  smoothAtB : ∀ z, SmoothAt (P.prod A) R β z
  cutoffZero : ∀ z, ¬ admissible P A S L a b s z → β =ᶠ[𝓝 z] 0
  cutoffOne : ∀ x ∈ K, x ∈ TangleCategory.support (a p) → β =ᶠ[𝓝 (p, x)] 1

local notation "F" => displaceMap S L a b α β

lemma fixed_displace (pad : ∀ z, z.2 ∈ L → CenteredDisk P A S z)
    (e : z.2 ∉ L ∨ a z.1 = b z.1 ∨ α z.1 = 0 ∨ β z = 0 ∨ delta S a b z = 0) :
    F z = z.2 := by
  rw [displaceMap]
  split_ifs with m
  · have eq := (pad z (interior_subset m)).center.self_of_nhds
    rcases e with n|e|e|e|e
    · exact (n (interior_subset m)).elim
    · rw [delta_zero e, smul_zero, eq]
    · rw [e, zero_mul, zero_smul, eq]
    · rw [e, mul_zero, zero_smul, eq]
    · rw [e, smul_zero, eq]
  · rfl

namespace CutoffFamily
variable (h : CutoffFamily P A S K L a b α β s p)
include h

lemma base (x) : F (p, x) = x :=
  fixed_displace h.centeredDisk (.inr (.inl h.equal))

lemma at_cutoffZero (m : ¬ admissible P A S L a b s z) : F =ᶠ[𝓝 z] Prod.snd :=
  (h.cutoffZero z m).mono fun _ e => fixed_displace h.centeredDisk (.inr (.inr (.inr (.inl e))))

lemma smoothAt (x) : SmoothGermWithin (P.prod A) A F (Prod.fst ⁻¹' s) (p, x) := by
  by_cases m : admissible P A S L a b s (p, x)
  · let v (y : P.X × A.X) := (α y.1 * β y) • delta S a b y
    have sa : SmoothGermWithin (P.prod A) R (fun z => α z.1) (Prod.fst ⁻¹' s) (p, x) :=
      smoothAt_fst.smoothGermWithin.thenMap h.smoothAtA h.mem self_mem_nhdsWithin
    have sv : SmoothGermWithin (P.prod A) N v (Prod.fst ⁻¹' s) (p, x) :=
      (sa.mul (h.smoothAtB _).smoothGermWithin).smul (m.2 h.mem)
    have v0 : v (p, x) = 0 := by
      unfold v
      rw [delta_zero (z := (p, x)) h.equal, smul_zero]
    have sf : SmoothGermWithin (P.prod A) A (fun y => S (y, v y)) (Prod.fst ⁻¹' s) (p, x) :=
      SmoothAt.compOn (B := (P.prod A).prod N) (f := fun y => (y, v y))
        (by rw [v0]; exact (h.centeredDisk _ (interior_subset m.1)).smoothAt)
        (smoothAt_id.smoothGermWithin.pair sv) h.mem
    refine sf.congr ?_
    filter_upwards [continuousWithinAt_snd (isOpen_interior.mem_nhds m.1)] with y my
    exact (ite_eq_left my).symm
  · exact (smoothAt_snd.congr (h.at_cutoffZero m).symm).smoothGermWithin

lemma frame (x) (mx : x ∈ L) :
    ∀ᶠ y in fiberNhds s (p, x),
      α y.1 = 1 → pullFamily A A F b y.1 y.2 = a y.1 y.2 := by
  by_cases sheet : x ∈ TangleCategory.support (a p)
  · obtain ⟨ha, hb⟩ := h.toDiskFamily.anchors mx sheet
    have agree : ∀ᶠ y in fiberNhds s (p, x),
        α y.1 = 1 → F y = S (y, delta S a b y) := by
      by_cases k : x ∈ K
      · filter_upwards [(h.cutoffOne x k sheet).filter_mono nhdsWithin_le_nhds,
          continuousWithinAt_snd (isOpen_interior.mem_nhds (h.subset_interior k))]
          with y e m l
        change y.2 ∈ interior L at m
        change β y = 1 at e
        rw [displaceMap, ite_eq_left m, e, l, mul_one, one_smul]
      · have d := ha.equal hb (by
          filter_upwards [tends_fiberNhds_fst.eventually h.fixed,
            continuousWithinAt_snd (h.isClosed_K.isOpen_compl.mem_nhds k)] with y e m using e m)
        filter_upwards [d, ha.center.filter_mono nhdsWithin_le_nhds] with y d e _
        rw [fixed_displace h.centeredDisk (.inr (.inr (.inr (.inr d)))), d, e]
    filter_upwards [ha.displacement_pullsFrame hb, fiberNhds_vert agree] with y shot e l
    exact (pullFrame_germ _ (e.mono fun _ i => i l)).trans shot
  · have off : x ∉ TangleCategory.support (b p) := by rwa [← h.equal]
    have tt := (h.smoothAt x).over_tends h.mem
    rw [show «over» F (p, x) = (p, x) from Prod.ext rfl (h.base x)] at tt
    filter_upwards [(h.regularFrameAtL x mx).off h.mem sheet,
      tt.eventually ((h.regularFrameAtR x mx).off h.mem off)] with y e e' _
    exact (pullFrame_mono (A := A) (f := fun x => F (y.1, x)) (b' := 0) (not_not.mp e')).trans
      (not_not.mp e).symm

lemma pullFrame_event (c : IsCompact L) :
    ∀ᶠ q in 𝓝[s] p, α q = 1 → pullFamily A A F b q = a q := by
  have ev : ∀ᶠ q in 𝓝[s] p, ∀ x ∈ L, α q = 1 → pullFamily A A F b q x = a q x :=
    uniform_fiberNhds c h.frame
  filter_upwards [ev, h.fixed] with q e m l
  funext x
  by_cases k : x ∈ L
  · exact e x k l
  have i : (fun y => F (q, y)) =ᶠ[𝓝 x] id := by
    filter_upwards [h.isClosed_L.isOpen_compl.mem_nhds k] with y m
    exact fixed_displace h.centeredDisk (.inl m)
  exact (pullFrame_germ _ i).trans (by
    rw [pullFrame_id]; exact (m (fun hx => k (interior_subset (h.subset_interior hx)))).symm)

end CutoffFamily
end NormalDisplacement

/-- If possible make a diffeomorphism with prescribed values. -/
def diffeoOrId (A : OpenManifold l) (f : A.X → A.X) : Diffeo A A :=
  if h : ∃ g : Diffeo A A, ∀ x, g x = f x then h.choose else .refl _ _ _

lemma diffeoOrId_eq {f : A.X → A.X} (h : ∃ g : Diffeo A A, ∀ x, g x = f x) :
    ∀ x, diffeoOrId A f x = f x := by
  rw [diffeoOrId, dite_eq_left h]; exact h.choose_spec

lemma diffeoOrId_fixed {f : A.X → A.X} {x} (e : f x = x) : diffeoOrId A f x = x := by
  by_cases h : ∃ g : Diffeo A A, ∀ x, g x = f x
  · exact (diffeoOrId_eq h x).trans e
  · rw [diffeoOrId, dite_eq_right h]; rfl

section Flex
variable {m n : ℕ} {B : OpenManifold m} {C : OpenManifold n} {s : Set P.X} {p : P.X}

/-- Smooth family of ambient diffeomorphisms. Pointwise in parameter. -/
def SmoothDiffeoFamily (P : OpenManifold k) (A : OpenManifold l) (B : OpenManifold m)
    (s : Set P.X) (g : P.X → Diffeo A B) (p : P.X) : Prop :=
  ∀ x, SmoothGermWithin (P.prod A) B (fun y => g y.1 y.2) (Prod.fst ⁻¹' s) (p, x)

namespace SmoothDiffeoFamily
variable {g : P.X → Diffeo A B}

lemma const (d : Diffeo A B) : SmoothDiffeoFamily P A B s (fun _ => d) p :=
  fun x => ((localDiffeoAt_diffeo d x).smoothAt.comp smoothAt_snd).smoothGermWithin

lemma fiber (h : SmoothDiffeoFamily P A B s g p) (m : p ∈ s) (x) :
    FiberwiseDiffeoAt P A B (fun y => g y.1 y.2) s (p, x) :=
  ⟨m, h x, localDiffeoAt_diffeo (g p) x⟩

lemma symm (h : SmoothDiffeoFamily P A B s g p) (m : p ∈ s) :
    SmoothDiffeoFamily P B A s (fun q => (g q).symm) p := by
  intro y
  obtain ⟨x, rfl⟩ := (g p).surjective y
  exact ((h.fiber m x).of_left (g := fun z => (g z.1).symm z.2)
    (Eventually.of_forall fun _ => Prod.ext rfl ((g _).symm_apply_apply _))).smoothGermWithin

lemma trans (h : SmoothDiffeoFamily P A B s g p) {f : P.X → Diffeo B C}
    (hf : SmoothDiffeoFamily P B C s f p) (m : p ∈ s) :
    SmoothDiffeoFamily P A C s (fun q => (g q).trans (f q)) p :=
  fun x => ((h.fiber m x).comp (hf.fiber m _)).smoothGermWithin

lemma act {t : Set C.X} {x : C.X} {f : C.X → P.X} {v : C.X → A.X}
    (h : SmoothDiffeoFamily P A B s g (f x))
    (hf : SmoothGermWithin C P f t x) (hv : SmoothGermWithin C A v t x)
    (mx : x ∈ t) (mem : ∀ᶠ y in 𝓝[t] x, f y ∈ s) :
    SmoothGermWithin C B (fun y => g (f y) (v y)) t x :=
  (hf.pair hv).thenMap (h _) mx mem

lemma reparam {t : Set C.X} {x : C.X} {f : C.X → P.X}
    (h : SmoothDiffeoFamily P A B s g (f x)) (hf : SmoothGermWithin C P f t x)
    (mx : x ∈ t) (mem : ∀ᶠ y in 𝓝[t] x, f y ∈ s) :
    SmoothDiffeoFamily C A B t (g ∘ f) x := by
  intro y
  have sf : SmoothGermWithin (C.prod A) P (fun z => f z.1) (Prod.fst ⁻¹' t) (x, y) :=
    smoothAt_fst.smoothGermWithin.thenMap hf mx self_mem_nhdsWithin
  exact (sf.pair smoothAt_snd.smoothGermWithin).thenMap (h y) mx
    ((tends_fiberNhds_fst (z := (x, y))).eventually mem)

end SmoothDiffeoFamily

lemma SmoothDiffeoFamily.near [T2Space A.X] {g : P.X → Diffeo A A}
    (h : SmoothDiffeoFamily P A A s g p)
    {K : Set A.X} (c : IsCompact K)
    (e : ∀ᶠ q in 𝓝[s] p, ∀ x ∉ K, g q x = x) :
    ∀ᶠ q in 𝓝[s] p, SmoothDiffeoFamily P A A s g q := by
  have inside : ∀ᶠ q in 𝓝[s] p, ∀ x ∈ K,
      SmoothGermWithin (P.prod A) A (fun y => g y.1 y.2) (Prod.fst ⁻¹' s) (q, x) :=
    uniform_fiberNhds c fun x _ => (h x).near.filter_mono nhdsWithin_le_nhds
  filter_upwards [inside, eventually_eventually_nhdsWithin.mpr e] with q h e x
  by_cases m : x ∈ K
  · exact h x m
  · refine smoothAt_snd.smoothGermWithin.congr ?_
    filter_upwards [tends_fiberNhds_fst.eventually e,
      continuousWithinAt_snd (c.isClosed.isOpen_compl.mem_nhds m)] with y e m
    exact (e _ m).symm

end Flex

section
variable {ι : Type*} [Finite ι] {s : ι → Set P.X} {D : Set P.X}
  {K U : Set A.X} {a b : P.X → Frame A} {α : P.X → ℝ}
variable [T2Space P.X] [SecondCountableTopology P.X]
  [T2Space A.X] [SecondCountableTopology A.X]

open NormalDisplacement

/-- Extension of frame motion by ambient diffeomorphisms. -/
theorem ambient_motion (hd : IsClosed D) (hs : ∀ i, IsClosed (s i))
    (c : IsCompact K) (o : IsOpen U) (sub : K ⊆ U)
    (pair : ∀ i, ∀ p ∈ D ∩ s i, FramePairAt P A K U a b (s i) p)
    (hsmooth : ∀ i, ∀ p ∈ D ∩ s i, SmoothGermWithin P R α (s i) p) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧
      ∃ g : P.X → Diffeo A A,
        (∀ p, ∀ x ∉ L, g p x = x) ∧
        (∀ p, a p = b p ∨ α p = 0 → ∀ x, g p x = x) ∧
        ∀ i, ∀ p ∈ D ∩ s i, ∀ᶠ q in 𝓝[s i] p,
          SmoothDiffeoFamily P A A (s i) g q ∧ (α q = 1 → pullFrame A (g q) (b q) = a q) := by
  let := locallyCompact A
  obtain ⟨L, cl, kl, lu⟩ := exists_compact_between c o sub
  obtain ⟨S, pad, bij⟩ := build_disk hd cl hs
    (a := a) (fun i z m => (pair i _ m.1).regularFrameAtL _ (lu m.2))
  have rig i p (m : p ∈ D ∩ s i) : DiskFamily P A S K L a b (s i) p :=
    let t := pair i p m
    { mem := t.mem
      equal := t.equal
      fixed := t.fixed
      regularFrameAtL := fun _ x => t.regularFrameAtL _ (lu x)
      regularFrameAtR := fun _ x => t.regularFrameAtR _ (lu x)
      isClosed_K := c.isClosed
      isClosed_L := cl.isClosed
      subset_interior := kl
      centeredDisk := pad
      bij := fun x mx hit => bij i (p, x) ⟨⟨m, mx⟩, hit⟩ }
  let H := ⋃ i, supportLocus a D K (s i)
  have hc : IsClosed H :=
    isClosed_iUnion_of_finite fun i =>
      supportLocus_closed hd c.isClosed (hs i) fun z m => (pair i _ m.1).regularFrameAtL _ (sub m.2)
  let G := {z | ∀ i, admissible P A S L a b (s i) z}
  have og : IsOpen G :=
    isOpen_iff_mem_nhds.mpr fun _ m =>
      eventually_all.mpr fun i => admissible_near (hs i) (m i)
  have hg : H ⊆ G := by
    intro z hz i
    obtain ⟨_, ⟨⟨m, _⟩, k⟩, e⟩ := mem_iUnion.mp hz
    exact ⟨kl k, fun s => ((rig i z.1 ⟨m, s⟩).admissible k e).2 s⟩
  let : T2Space (P.prod A).X := inferInstanceAs (T2Space (P.X × A.X))
  let : SecondCountableTopology (P.prod A).X :=
    inferInstanceAs (SecondCountableTopology (P.X × A.X))
  obtain ⟨β, sb, _, dark, bright⟩ := bump (P.prod A) og.isClosed_compl hc
    (disjoint_left.mpr fun _ n m => n (hg m))
  have load i p (m : p ∈ D ∩ s i) : CutoffFamily P A S K L a b α β (s i) p :=
    { rig i p m with
      smoothAtA := hsmooth i p m
      smoothAtB := sb
      cutoffZero := fun z n => dark.filter_mono (nhds_le_nhdsSet (show z ∈ Gᶜ from fun g => n (g i)))
      cutoffOne := fun x k e => bright.filter_mono (nhds_le_nhdsSet
        (show (p, x) ∈ H from mem_iUnion.mpr ⟨i, ⟨m, k⟩, e⟩)) }
  let f := displaceMap S L a b α β
  let g p := diffeoOrId A (fun x => f (p, x))
  have ff p x (m : x ∉ L) : f (p, x) = x := fixed_displace pad (.inl m)
  have gf p x (m : x ∉ L) : g p x = x := diffeoOrId_fixed (ff p x m)
  refine ⟨L, cl, lu, g, gf, fun p e x => diffeoOrId_fixed (fixed_displace pad
    (.inr (e.imp_right Or.inl))), fun i p m => ?_⟩
  have h := load i p m
  have en : ∀ᶠ q in 𝓝[s i] p, (g q : A.X → A.X) = fun x => f (q, x) :=
    (diffeoNearId_open h.mem h.smoothAt h.base cl (Eventually.of_forall ff)).mono fun _ e =>
      funext (diffeoOrId_eq e)
  have fp : SmoothDiffeoFamily P A A (s i) g p :=
    fun x => (h.smoothAt x).congr ((tends_fiberNhds_fst.eventually en).mono
      fun _ e => congrFun e.symm _)
  filter_upwards [en, h.pullFrame_event cl, fp.near cl (Eventually.of_forall gf)] with q e b s
  exact ⟨s, fun l => by rw [e]; exact b l⟩

end

open OAI.Topology.AffinePlot NormalDisplacement
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E}

local notation "J" => Icc (0 : ℝ) 1

/-- Motion of compact frames on a cell, by an ambient family isotopic to id. -/
structure FamilyIsotopy (A : OpenManifold l) (s : Set E) (center : E)
    (a b : E → Frame A) (L : Set A.X) (g : E × ℝ → Diffeo A A) : Prop where
  smoothDiffeoFamily : ∀ᶠ p in cover s, ∀ z ∈ p.v ×ˢ J, SmoothDiffeoFamily ((vec E).prod R) A A (p.v ×ˢ J) g z
  fixed : ∀ z, ∀ x ∉ L, g z x = x
  base : ∀ t x, g (center, t) x = x
  start : ∀ p x, g (p, 0) x = x
  stop : ∀ p ∈ s, pullFrame A (g (p, 1)) (b p) = a p

variable {center : E} {a b w : E → Frame A} {L : Set A.X}
variable {g f : E × ℝ → Diffeo A A}

lemma FamilyIsotopy.trans (h : FamilyIsotopy A s center a b L g)
    (k : FamilyIsotopy A s center b w L f) :
    FamilyIsotopy A s center a w L (fun z => (g z).trans (f z)) where
  smoothDiffeoFamily := (h.smoothDiffeoFamily.and k.smoothDiffeoFamily).mono fun _ ⟨i, j⟩ z m => (i z m).trans (j z m) m
  fixed z x m := show f z (g z x) = x by rw [h.fixed z x m,k.fixed z x m]
  base t x := show f _ (g _ x) = x by rw [h.base t x,k.base t x]
  start p x := show f _ (g _ x) = x by rw [h.start p x,k.start p x]
  stop p m := by
    rw [← h.stop p m, ← k.stop p m]
    exact (funext fun x => (localDiffeoAt_diffeo _ x).smoothAt.pullFrame_comp
        (localDiffeoAt_diffeo _ _).smoothAt _).symm

lemma fixed_inv (e : Diffeo A A) {x} (hx : e x = x) : e.symm x = x :=
  (congrArg e.symm hx.symm).trans (e.symm_apply_apply x)

lemma pullFrame_inv {e : Diffeo A A} {u v : Frame A} (h : pullFrame A e v = u) :
    pullFrame A e.symm u = v := by
  subst u
  exact funext fun x => (localDiffeoAt_diffeo e.symm x).pullFrame_inverse
    (Eventually.of_forall e.apply_symm_apply) |>.mpr rfl

lemma FamilyIsotopy.symm (h : FamilyIsotopy A s center a b L g) :
    FamilyIsotopy A s center b a L (fun z => (g z).symm) where
  smoothDiffeoFamily := h.smoothDiffeoFamily.mono fun _ i z m => (i z m).symm m
  fixed z x m := fixed_inv _ (h.fixed z x m)
  base t x := fixed_inv _ (h.base t x)
  start p x := fixed_inv _ (h.start p x)
  stop p m := pullFrame_inv (h.stop p m)

omit [FiniteDimensional ℝ E] in
lemma covered_iUnion {ι : Type*} [Finite ι] {good : Piece s → Prop} {v : ι → Set E}
    (h : ∀ i, Covered good (v i)) : Covered good (⋃ i, v i) := by
  suffices ∀ t : Set ι, t.Finite → Covered good (⋃ i ∈ t, v i) by
    simpa using this _ finite_univ
  intro t ht
  induction t, ht using Set.Finite.induction_on with
  | empty => rw [biUnion_empty]; exact .empty
  | insert _ _ ih => rw [biUnion_insert]; exact .union (h _) ih

lemma hits_cover {ι : Type*} [Finite ι] {p : ι → Piece s}
    (hp : (⋃ i, (p i).v) = s) (c : E →ᵃ[ℝ] E) (m : MapsTo c s s) :
    ∀ᶠ r in cover s, ∃ i, MapsTo c r.v (p i).v := by
  have cv : Covered (fun r : Piece s => ∃ i, r.v ⊆ (p i).v) (⋃ i, (p i).v) :=
    covered_iUnion (fun i => .one (p i) fun _ h => ⟨i, h⟩)
  rw [hp] at cv
  refine cover_iff.mpr fun r => ?_
  rw [← inter_eq_self_of_subset_left (show r.v ⊆ c ⁻¹' s from r.sub.trans m)]
  exact Covered.base_change r c cv fun _ ⟨i, h⟩ _ _ k => ⟨i, k.mono_right h⟩

variable {ι : Type*} [Finite ι]

local notation "Q" => (OpenManifold.prod (OpenManifold.prod (vec E) (vec E)) R)

structure PairIsotopy (A : OpenManifold l) (w : E → Frame A) (p : ι → Piece s)
    (L : Set A.X) (g : (E × E) × ℝ → Diffeo A A) : Prop where
  fixed : ∀ z, ∀ x ∉ L, g z x = x
  base : ∀ z, z.1.1 = z.1.2 ∨ z.2 = 0 → ∀ x, g z x = x
  near : ∀ z : (E × E) × ℝ, z.1.1 = z.1.2 → ∀ᶠ y in 𝓝 z, ∀ i j,
    y.1 ∈ (p i).v ×ˢ (p j).v →
      SmoothDiffeoFamily Q A A (Prod.fst ⁻¹' ((p i).v ×ˢ (p j).v)) g y ∧
      (y.2 = (1 : ℝ) → pullFrame A (g y) (w y.1.2) = w y.1.1)

lemma pairIsotopy [T2Space A.X] [SecondCountableTopology A.X] {p : ι → Piece s}
    (h : ∀ i, CompactFamily (vec E) A (p i).v w) :
    ∃ L, IsCompact L ∧ ∃ g, PairIsotopy A w p L g := by
  choose k hk he using fun i => (h i).2
  let K := ⋃ i, k i
  let D := {z : (E × E) × ℝ | z.1.1 = z.1.2}
  have hd : IsClosed D := isClosed_eq continuous_fst.fst continuous_fst.snd
  let t (i : ι × ι) : Set ((E × E) × ℝ) :=
    Prod.fst ⁻¹' ((p i.1).v ×ˢ (p i.2).v)
  have ht i : IsClosed (t i) :=
    ((p i.1).cell.compact.isClosed.prod (p i.2).cell.compact.isClosed).preimage continuous_fst
  have zero i q (m : q ∈ (p i).v) x (n : x ∉ K) : w q x = 0 :=
    not_not.mp fun s => n (mem_iUnion.mpr ⟨i, he i q m s⟩)
  have pair : ∀ i, ∀ z ∈ D ∩ t i, FramePairAt Q A K univ
      (fun y => w y.1.1) (fun y => w y.1.2) (t i) z := by
    rintro ⟨i, j⟩ z ⟨e, m⟩
    have n : ∀ᶠ y in 𝓝[t (i, j)] z, y.1.1 ∈ (p i).v ∧ y.1.2 ∈ (p j).v :=
      self_mem_nhdsWithin
    refine ⟨m, congrArg w e, fun x _ => ?_, fun x _ => ?_, ?_⟩
    · exact RegularFamilyAt.reparam («Q» := Q) (i := fun y => y.1.1) ((h i).1 _ m.1)
        m smoothAt_fst.fst.smoothGermWithin (n.mono fun _ => And.left)
    · exact RegularFamilyAt.reparam («Q» := Q) (i := fun y => y.1.2) ((h j).1 _ m.2)
        m smoothAt_fst.snd.smoothGermWithin (n.mono fun _ => And.right)
    · exact n.mono fun _ m _ x => (zero _ _ m.1 _ x).trans (zero _ _ m.2 _ x).symm
  let : T2Space (Q).X := inferInstanceAs (T2Space ((E × E) × ℝ))
  let : SecondCountableTopology (Q).X :=
    inferInstanceAs (SecondCountableTopology ((E × E) × ℝ))
  obtain ⟨L, c, _, g, gf, gb, k⟩ := ambient_motion (P := Q) hd ht
    (isCompact_iUnion hk) isOpen_univ (subset_univ K) pair
    (α := Prod.snd) (fun _ _ _ => smoothAt_snd.smoothGermWithin)
  refine ⟨L, c, g, gf, fun z e => gb z (e.imp_left (congrArg w)), fun z hz =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  by_cases m : z ∈ t (i, j)
  · exact eventually_nhdsWithin_iff.mp (k (i, j) z ⟨hz, m⟩)
  · filter_upwards [(ht (i, j)).isOpen_compl.mem_nhds m]
    exact fun _ n m => (n m).elim

lemma PairIsotopy.familyIsotopy {p : ι → Piece s} {g : (E × E) × ℝ → Diffeo A A}
    (h : PairIsotopy A w p L g) (hp : (⋃ i, (p i).v) = s)
    (hs : Cell s) (m : center ∈ s) :
    ∃ f, FamilyIsotopy A s center (fun _ => w center) w L f := by
  let c (u : ℝ) := AffineMap.homothety center u
  let can u v := ∃ f, FamilyIsotopy A s center (w ∘ c u) (w ∘ c v) L f
  suffices can 0 1 from by
    have c0 : w ∘ c 0 = fun _ => w center := by funext; simp [c]
    have c1 : w ∘ c 1 = w := by funext; simp [c]
    simpa only [can, c0, c1] using this
  refine (show IsPreconnected J from intervalCell.convex.isPreconnected).induction₂ can ?_
    (fun _ _ _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.trans b⟩)
    (fun _ _ _ _ ⟨_, a⟩ => ⟨_, a.symm⟩) (by simp) (by simp)
  have mc u (hu : u ∈ J) : MapsTo (c u) s s := by
    intro x mx
    change u • (x - center) + center ∈ s
    rw [add_comm]
    exact hs.convex.add_smul_sub_mem m mx hu
  intro u hu
  let r (v : ℝ) (z : E × ℝ) := ((c u z.1, c v z.1), z.2)
  have cr : Continuous (uncurry r) :=
    (((c u).continuous_of_finiteDimensional.comp continuous_snd.fst).prodMk
      ((continuous_fst.smul (continuous_snd.fst.sub continuous_const)).add continuous_const)).prodMk
        continuous_snd.snd
  have ev : ∀ᶠ v in 𝓝 u, ∀ z ∈ s ×ˢ J, ∀ i j,
      (r v z).1 ∈ (p i).v ×ˢ (p j).v →
        SmoothDiffeoFamily Q A A (Prod.fst ⁻¹' ((p i).v ×ˢ (p j).v)) g (r v z) ∧
        (z.2 = (1 : ℝ) → pullFrame A (g (r v z)) (w (c v z.1)) = w (c u z.1)) :=
    (hs.compact.prod intervalCell.compact).eventually_forall_of_forall_eventually fun z _ =>
      (cr.continuousAt (x := (u, z))).eventually (h.near (r u z) rfl)
  have choose_c u (hu : u ∈ J) {x} (mx : x ∈ s) :
      ∃ i, c u x ∈ (p i).v :=
    mem_iUnion.mp (hp.symm.subset (mc u hu mx))
  refine eventually_nhdsWithin_iff.mpr (ev.mono fun v e hv => ?_)
  refine ⟨g ∘ r v, ?_, fun _ => h.fixed _, fun _ => h.base _ (.inl (by simp [r, c])),
    fun _ => h.base _ (.inr rfl), ?_⟩
  · filter_upwards [hits_cover hp (c u) (mc u hu), hits_cover hp (c v) (mc v hv)]
    rintro t ⟨i, hi⟩ ⟨j, hj⟩ z mz
    have sr : SmoothAt ((vec E).prod R) Q (r v) z :=
      (((smoothAt_affine _ _).comp smoothAt_fst).pair
        ((smoothAt_affine _ _).comp smoothAt_fst)).pair smoothAt_snd
    exact (e z ⟨t.sub mz.1, mz.2⟩ i j ⟨hi mz.1, hj mz.1⟩).1.reparam
      (P := Q) (C := (vec E).prod R) (t := t.v ×ˢ J) (x := z) (f := r v) sr.smoothGermWithin mz (eventually_of_mem self_mem_nhdsWithin
        fun _ m => And.intro (hi m.1) (hj m.1))
  · intro x mx
    obtain ⟨i, hi⟩ := choose_c u hu mx
    obtain ⟨j, hj⟩ := choose_c v hv mx
    exact (e (x, 1) ⟨mx, by simp⟩ i j ⟨hi, hj⟩).2 rfl

/-- Global ambient transport for piecewise compact frame families. -/
theorem familyIsotopy [T2Space A.X] [SecondCountableTopology A.X] (hs : Cell s)
    (h : ∀ᶠ p in cover s, CompactFamily (vec E) A p.v w)
    (m : center ∈ s) :
    ∃ L, IsCompact L ∧ ∃ g, FamilyIsotopy A s center (fun _ => w center) w L g := by
  obtain ⟨v, hv, hv', e⟩ := cover_finite hs h
  have := hv.fintype
  obtain ⟨L, c, g, hg⟩ := pairIsotopy (p := fun i : v => i.val) (fun i => hv' i.val i.prop)
  exact ⟨L, c, hg.familyIsotopy (by simpa [iUnion_subtype] using e) hs m⟩

end

end OAI.Geometry.Skein.FramedFamily
