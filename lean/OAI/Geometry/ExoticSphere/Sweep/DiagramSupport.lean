import OAI.Geometry.Skein.WeightedSamples

/-!
Describe the support of a framed diagram and the images of its insertion slots.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology Skein.PhasedTangle Skein.FramedFamily
  Skein.WeightedTangle
open Skein.TangleCategory (Frame support pullFrame)
open Skein.Cylinder (PlacementPiecewiseSmooth)

abbrev SupportPair (X : Type) := Set X × Set X

variable {X Y : Type}

def diagonalSupport (a : Set X) : SupportPair X := (a, a)

def supportBack (f : Y → X) (k : SupportPair X) : SupportPair Y := (f ⁻¹' k.1, f ⁻¹' k.2)

def supportPush (f : Y → X) (k : SupportPair Y) : SupportPair X := (f '' k.1, f '' k.2)

lemma diagonalSupport_mono : Monotone (diagonalSupport (X := X)) :=
  fun _ _ h => ⟨h, h⟩

lemma back_push {f : Y → X} {k l} :
    k ≤ supportBack f l ↔ supportPush f k ≤ l :=
  and_congr image_subset_iff.symm image_subset_iff.symm

lemma supportBack_mono {f : Y → X} : Monotone (supportBack f) :=
  fun _ _ h => ⟨preimage_mono h.1, preimage_mono h.2⟩

lemma supportPush_mono {f : Y → X} : Monotone (supportPush f) :=
  fun _ _ h => ⟨image_mono h.1, image_mono h.2⟩

section
variable [TopologicalSpace X] [TopologicalSpace Y]

structure Separated (k l : SupportPair X) : Prop where
  left : Disjoint k.1 (closure l.1)
  right : Disjoint l.1 (closure k.1)
  low : Disjoint k.2 l.2

namespace Separated
variable {k l k' l' : SupportPair X}

lemma symm (h : Separated k l) : Separated l k := ⟨h.right, h.left, h.low.symm⟩

lemma high (h : Separated k l) : Disjoint k.1 l.1 := h.left.mono_right subset_closure

lemma mono (h : Separated k l) (a : k' ≤ k) (b : l' ≤ l) : Separated k' l' :=
  ⟨h.left.mono a.1 (closure_mono b.1),
    h.right.mono b.1 (closure_mono a.1), h.low.mono a.2 b.2⟩

lemma sup (a : Separated k l) (b : Separated k l') : Separated k (l ⊔ l') where
  left := by
    change Disjoint k.1 (closure (l.1 ∪ l'.1))
    rw [closure_union]; exact a.left.union_right b.left
  right := a.right.union_left b.right
  low := a.low.union_right b.low

lemma sup_left (a : Separated k l) (b : Separated k' l) : Separated (k ⊔ k') l :=
  (a.symm.sup b.symm).symm

lemma bot : Separated k ⊥ :=
  ⟨by simp, by simp, by simp⟩

lemma high_open (ho : IsOpen k.1) (right : Disjoint l.1 (closure k.1))
    (low : Disjoint k.2 l.2) : Separated k l where
  left := (right.mono_right subset_closure).symm.closure_right ho
  right := right
  low := low

lemma boxes {a b : Set X} (ha : IsOpen a) (hb : IsOpen b)
    (d : Disjoint a b) : Separated (diagonalSupport a) (diagonalSupport b) :=
  high_open ha (d.symm.closure_right hb) d

lemma pull (h : Separated k l) {f : Y → X} (hf : Continuous f) :
    Separated (supportBack f k) (supportBack f l) :=
  ⟨(h.left.preimage _).mono_right (hf.closure_preimage_subset _),
   (h.right.preimage _).mono_right (hf.closure_preimage_subset _),
   h.low.preimage _⟩

lemma push (h : Separated k l) {f : X → Y} (o : IsOpenMap f) (inj : Injective f) :
    Separated (supportPush f k) (supportPush f l) := by
  have cl (a : Set X) : f ⁻¹' closure (f '' a) ⊆ closure a := by
    simpa only [preimage_image_eq _ inj] using o.preimage_closure_subset_closure_preimage
      (s := f '' a)
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · rintro _ ⟨_, hx, rfl⟩ hy
    exact disjoint_left.mp h.left hx (cl _ hy)
  · rintro _ ⟨_, hx, rfl⟩ hy
    exact disjoint_left.mp h.right hx (cl _ hy)
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩; cases inj e; exact disjoint_left.mp h.low hx hy

end Separated
end

structure RawSupport (X V : Type) where
  hole : Set X
  w : ℝ → X → V

namespace RawSupport

variable {Z V : Type} {a b : RawSupport X V}

lemma ext (h : a.hole = b.hole) (g : a.w = b.w) : a = b := by
  cases a; cases b; cases h; cases g; rfl

def pre (a : RawSupport X V) (f : Y → X) : RawSupport Y V :=
  ⟨f ⁻¹' a.hole, fun c y => a.w c (f y)⟩

def totalSupport (a : Y → RawSupport X V) : RawSupport (Y × X) V :=
  ⟨{z | z.2 ∈ (a z.1).hole}, fun c z => (a z.1).w c z.2⟩

variable [AddCommMonoid V]

instance : Zero (RawSupport X V) := ⟨⟨∅, 0⟩⟩

instance : Add (RawSupport X V) := ⟨fun a b => ⟨a.hole ∪ b.hole, a.w + b.w⟩⟩

instance : AddCommMonoid (RawSupport X V) where
  add_assoc _ _ _ := ext (union_assoc ..) (add_assoc ..)
  zero_add _ := ext (empty_union _) (zero_add _)
  add_zero _ := ext (union_empty _) (add_zero _)
  add_comm _ _ := ext (union_comm ..) (add_comm ..)
  nsmul := nsmulRec

lemma add_hole : (a+b).hole = a.hole ∪ b.hole := rfl

def nonblackSupport (a : RawSupport X V) : Set X :=
  a.hole ∪ {x | ∃ c : ℝ, c ≠ 0 ∧ a.w c x ≠ 0}

def active (a : RawSupport X V) : Set X := a.nonblackSupport ∪ _root_.Function.support (a.w 0)

def fullSupport (a : RawSupport X V) : SupportPair X := (a.nonblackSupport, a.active)

lemma hole_nonblackSupport : a.hole ⊆ a.nonblackSupport := subset_union_left

lemma nonblackSupport_active : a.nonblackSupport ⊆ a.active := subset_union_left

lemma hole_active : a.hole ⊆ a.active := hole_nonblackSupport.trans nonblackSupport_active

lemma hit {c x} (h : a.w c x ≠ 0) : x ∈ a.active := by
  rcases eq_or_ne c 0 with rfl|k
  · exact .inr h
  exact .inl (.inr ⟨_, k, h⟩)

lemma miss {x} (h : x ∉ a.active) (c) : a.w c x = 0 :=
  by_contradiction fun k => h (hit k)

lemma fullSupport_zero : fullSupport (0 : RawSupport X V) = ⊥ := by
  have h : nonblackSupport (0 : RawSupport X V) = ∅ := by
    change ∅ ∪ {x : X | ∃ c : ℝ, c ≠ 0 ∧ (0:V) ≠ 0} = ∅
    simp
  apply Prod.ext h
  change nonblackSupport (0 : RawSupport X V) ∪ _root_.Function.support (0 : X → V) = ∅; rw [h, support_zero, empty_union]

lemma sum_hit {c x} (h : (a+b).w c x ≠ 0) :
    a.w c x ≠ 0 ∨ b.w c x ≠ 0 :=
  (em _).imp_right fun e y => h (by change a.w c x + b.w c x = 0; rw [not_not.mp e, y, add_zero])

lemma nonblackSupport_add : (a+b).nonblackSupport ⊆ a.nonblackSupport ∪ b.nonblackSupport := by
  rintro x (h|⟨c,k,h⟩)
  · exact Or.imp Or.inl Or.inl h
  exact Or.imp (fun t => .inr ⟨c, k, t⟩) (fun t => .inr ⟨c, k, t⟩) (sum_hit h)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def reducedSupport (a : RawSupport X V) : SupportPair X :=
  (a.nonblackSupport, _root_.Function.support (a.w 0) ∪ (a.nonblackSupport ∩ closure a.hole))

lemma reducedSupport_le : a.reducedSupport ≤ a.fullSupport :=
  ⟨le_rfl, union_subset subset_union_right (inter_subset_left.trans subset_union_left)⟩

lemma hole_reducedSupport : a.hole ⊆ a.reducedSupport.2 :=
  fun _ h => .inr ⟨hole_nonblackSupport h, subset_closure h⟩

lemma pre_reducedSupport {f : Y → X} (hf : Continuous f) :
    (a.pre f).reducedSupport ≤ supportBack f a.reducedSupport :=
  ⟨le_rfl, fun _ => Or.imp_right (And.imp_right (fun e => hf.closure_preimage_subset _ e))⟩

lemma totalSupport_const (a : RawSupport X V) :
    (totalSupport (fun _ : Y => a)).reducedSupport ≤ supportBack Prod.snd a.reducedSupport :=
  a.pre_reducedSupport continuous_snd

lemma totalSupport_slice (a : Y → RawSupport X V) (p : Y) :
    (a p).reducedSupport ≤ supportBack (Prod.mk p) (totalSupport a).reducedSupport :=
  (totalSupport a).pre_reducedSupport (continuous_const.prodMk continuous_id)

end RawSupport

namespace Separated
variable [TopologicalSpace X] {V : Type} [AddCommMonoid V] {a b : RawSupport X V}

lemma thinner (h : Separated a.fullSupport b.fullSupport) :
    Separated a.reducedSupport b.reducedSupport :=
  h.mono RawSupport.reducedSupport_le RawSupport.reducedSupport_le

section
variable (h : Separated a.reducedSupport b.reducedSupport)
include h

lemma rest {x} (r : x ∈ a.nonblackSupport) (r' : x ∈ a.reducedSupport.2) :
    x ∉ b.active := by
  rintro (e|e)
  · exact disjoint_left.mp h.high r e
  exact disjoint_left.mp h.low r' (.inl e)

lemma hole {x} (r : x ∈ a.hole) : x ∉ b.active :=
  h.rest (RawSupport.hole_nonblackSupport r) (RawSupport.hole_reducedSupport r)

lemma avoid_high {x} (r : x ∈ a.nonblackSupport) :
    ∀ᶠ y in 𝓝 x, y ∉ b.nonblackSupport :=
  (isClosed_closure.isOpen_compl.eventually_mem (disjoint_left.mp h.left r : x ∉
        closure b.nonblackSupport)).mono
    fun _ n k => n (subset_closure k)

lemma hit {c x} (r : a.w c x ≠ 0) : b.w c x = 0 := by
  by_contra e
  rcases eq_or_ne c 0 with rfl|k
  · exact disjoint_left.mp h.low (.inl r) (.inl e)
  exact disjoint_left.mp h.high (.inr ⟨_, k, r⟩) (.inr ⟨_, k, e⟩)

lemma support (c) : Function.support ((a+b).w c) =
    Function.support (a.w c) ∪ Function.support (b.w c) := by
  refine Subset.antisymm (fun _ r => RawSupport.sum_hit r) ?_
  rintro x (r|r)
  · change a.w c x + b.w c x ≠ 0
    rwa [h.hit r, add_zero]
  · change a.w c x + b.w c x ≠ 0
    rwa [h.symm.hit r, zero_add]

lemma high_eq : (a+b).nonblackSupport = a.nonblackSupport ∪ b.nonblackSupport := by
  refine Subset.antisymm RawSupport.nonblackSupport_add ?_
  rintro x ((r|⟨c,k,r⟩)|(r|⟨c,k,r⟩))
  · exact .inl (.inl r)
  · exact .inr ⟨_, k, (Set.ext_iff.mp (h.support c) x).mpr (.inl r)⟩
  · exact .inl (.inr r)
  · exact .inr ⟨_, k, (Set.ext_iff.mp (h.support c) x).mpr (.inr r)⟩

lemma active_eq : (a+b).active = a.active ∪ b.active := by
  unfold RawSupport.active
  rw [h.high_eq, h.support]
  exact union_union_union_comm ..

lemma fullSupport_sum : (a+b).fullSupport = a.fullSupport ⊔ b.fullSupport :=
  Prod.ext h.high_eq h.active_eq

lemma reducedSupport_sum : (a+b).reducedSupport = a.reducedSupport ⊔ b.reducedSupport := by
  apply Prod.ext h.high_eq
  change Function.support ((a+b).w 0) ∪ _ = _
  rw [h.support, h.high_eq, RawSupport.add_hole, closure_union, union_inter_distrib_right,
    inter_union_distrib_left, inter_union_distrib_left]
  have hl : a.nonblackSupport ∩ closure b.hole = ∅ :=
    disjoint_iff_inter_eq_empty.mp (h.left.mono_right (closure_mono RawSupport.hole_nonblackSupport))
  have hr : b.nonblackSupport ∩ closure a.hole = ∅ :=
    disjoint_iff_inter_eq_empty.mp (h.right.mono_right (closure_mono RawSupport.hole_nonblackSupport))
  rw [hl, hr, empty_union, union_empty]
  exact union_union_union_comm ..

end

lemma disjointColors (h : Separated a.fullSupport b.fullSupport) (u : DisjointWeights a.w)
    (v : DisjointWeights b.w) :
    DisjointWeights (a+b).w := by
  intro c d x r s
  rcases RawSupport.sum_hit r with r|r <;> rcases RawSupport.sum_hit s with s|s
  · exact u _ _ _ r s
  · exact (disjoint_left.mp h.low (RawSupport.hit r) (RawSupport.hit s)).elim
  · exact (disjoint_left.mp h.low (RawSupport.hit s) (RawSupport.hit r)).elim
  · exact v _ _ _ r s

lemma sub_disjointColors (h : Separated a.reducedSupport b.reducedSupport)
    (u : DisjointWeights (a+b).w) :
    DisjointWeights a.w := by
  have k {c x} (r : a.w c x ≠ 0) : (a+b).w c x ≠ 0 :=
    (Set.ext_iff.mp (h.support c) x).mpr (.inl r)
  exact fun _ _ _ r s => u _ _ _ (k r) (k s)

end Separated

namespace RawSupport

variable {V : Type} [AddCommMonoid V] {a b A B : RawSupport X V}

def cut (a : RawSupport X V) (s : Set X) : RawSupport X V :=
  ⟨a.hole ∩ s, fun c => s.indicator (a.w c)⟩

lemma cut_add (s : Set X) : (a+b).cut s = a.cut s + b.cut s :=
  ext (union_inter_distrib_right ..) (funext fun _ => indicator_add ..)

lemma cut_twice {s t : Set X} : (a.cut s).cut t = a.cut (t ∩ s) :=
  ext (by change (_ ∩ s) ∩ t = _ ∩ (t ∩ s); rw [inter_assoc, inter_comm t])
    (funext fun c => by
      funext x
      change t.indicator (s.indicator (a.w c)) x = (t ∩ s).indicator (a.w c) x
      by_cases u : x ∈ s <;> by_cases v : x ∈ t <;> simp [indicator, u, v])

lemma cut_zero {s : Set X} (d : Disjoint a.active s) : a.cut s = 0 :=
  ext (disjoint_iff_inter_eq_empty.mp (d.mono_left hole_active))
    (funext fun c => by
      funext x
      by_cases h : x ∈ s
      · exact (indicator_of_mem h _).trans (miss (disjoint_left.mp d.symm h) c)
      · exact indicator_of_notMem h _)

lemma cut_all {s : Set X} (d : a.active ⊆ s) : a.cut s = a :=
  ext (inter_eq_left.mpr (hole_active.trans d)) (funext fun _ =>
    indicator_eq_self.mpr fun _ h => d (hit h))

lemma cut_fullSupport (s : Set X) : (a.cut s).fullSupport ≤ a.fullSupport := by
  have w (c x) : (a.cut s).w c x ≠ 0 → a.w c x ≠ 0 := fun h e =>
    h (indicator_apply_eq_zero.mpr fun _ => e)

  have r : (a.cut s).nonblackSupport ⊆ a.nonblackSupport := by
    rintro x (k|⟨c,k,t⟩)
    · exact .inl k.1
    exact .inr ⟨_, k, w _ _ t⟩
  exact ⟨r, union_subset_union r (fun _ => w 0 _)⟩

lemma cut_out {s : Set X} (d : Disjoint a.active s) : a.cut sᶜ = a :=
  cut_all (disjoint_left.mp d)

lemma cut_active (d : Disjoint a.active b.active) : (a+b).cut b.activeᶜ = a := by
  rw [cut_add, cut_zero (disjoint_compl_right (α := Set X) (a := b.active)),
    cut_out d, add_zero]

lemma residue [TopologicalSpace X] (eq : a+b = A+B) (h : Separated a.fullSupport b.fullSupport)
    (k : Separated A.fullSupport B.fullSupport) (g : Separated b.fullSupport B.fullSupport) :
    ∃ z : RawSupport X V, z + B = a ∧ z + b = A ∧ Separated z.fullSupport b.fullSupport ∧
      Separated z.fullSupport B.fullSupport := by
  have r : a.cut B.activeᶜ = A.cut b.activeᶜ := by
    rw [← cut_active h.low, ← cut_active k.low, cut_twice, cut_twice, inter_comm, eq]
  refine ⟨a.cut B.activeᶜ, ?_, ?_, h.mono (cut_fullSupport _) le_rfl,
      r.symm ▸ k.mono (cut_fullSupport _) le_rfl⟩
  · rw [r]
    exact (by
      simpa only [cut_active h.low, cut_add (a := A),
        cut_out (s := b.active) g.symm.low]
        using congrArg (cut · b.activeᶜ) eq.symm)

  · simpa only [cut_active k.low, cut_add (a := a),
      cut_out (s := B.active) g.low]
      using congrArg (cut · B.activeᶜ) eq

end RawSupport

abbrev Fiber (M : Manifold.Collars.CollaredPiece 2) := (Inner M).atlas.E →L[ℝ] Plane

abbrev FramedSupport (M : Manifold.Collars.CollaredPiece 2) := RawSupport M.inside.X (Sweep.Fiber M)

variable {K : Type} {L : K → Manifold.Collars.CollaredPiece 2}
  {M : Manifold.Collars.CollaredPiece 2}
  {t : ∀ k, Skein.WeightedTangle.Site (L k)} {s : Skein.WeightedTangle.Site M}

def slotImages (e : Slots L M) := ⋃ k, range (e k).f

def diagramSupport (a : ColoredOp t s) : FramedSupport M := ⟨slotImages a.placements, a.profile⟩

lemma diagramSupport_slot (a : ColoredOp t s) (k : K) (x) :
    (a.placements k).f x ∈ (diagramSupport a).hole :=
  mem_iUnion.mpr ⟨_, _, rfl⟩

variable {P : Topology.Prism} {t : P → ∀ k, Skein.WeightedTangle.Site (L k)}
  {s : P → Skein.WeightedTangle.Site M}

def familySupport (a : ∀ p, ColoredOp (t p) (s p)) :=
  RawSupport.totalSupport fun p => diagramSupport (a p)

end Sweep

end

end OAI.Geometry.ExoticSphere
