import OAI.Geometry.Skein.BallConfiguration
import OAI.Geometry.Skein.Lee.MovieStateSum
import OAI.Geometry.Skein.SignedMovie.StandardLabels

/-!
A continuous two-coloring of a finite disjoint union of compact connected components is determined
by one color per component. For the closed surfaces of degree zero considered here, each component
of Euler characteristic zero contributes a factor of two to the evaluation.
-/

namespace OAI.Geometry.ExoticSphere

open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open scoped Matrix Classical ContDiff _root_.Topology _root_.Manifold
open Skein Skein.DiskReading
open Skein.BallOperations
open Skein.Lee Skein.Lee.Khovanov Skein.Lee.Khovanov.ClosedTangles Skein.Projection
  Skein.Projection.BallEvaluation
open Skein.Lee.Complexes Skein.Lee.Complexes.ChainComplex Skein.Lee.Contraction Skein.Lee.BasedTangle Skein.Lee.Diagram Matrix
open Skein.EulerShift OAI.Topology.AlexanderSpanier
noncomputable section
namespace BallEvaluation.Components.Colorings

set_option maxHeartbeats 400000
open Skein.SignedMovie Skein.SignedMovie.EmptyBoundary
open Skein.Lee.ColoredMovie
open Skein.Lee.Complexes.Matching Skein.Lee.Complexes.GradedSum Skein.Lee.Tangle Skein.Lee.Tangle.Boundary
  Skein.Lee.ColoringSystem
open Skein.Projection.RectangleMap Skein.Projection.RectangleMap.Colorings
open Skein.Lee.ModFour

variable {X Y ι : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
local notation "¢" => HasEuler

structure Decomposition (V : Set X) (ι : Type) where
 part : ι → Set X
 cover : V=⋃j, part j
 disjoint {i j : ι} (h : i ≠ j) : Disjoint (part i) (part j)
 compact_part (i : ι) : IsCompact (part i)
 connected_part (i : ι) : IsConnected (part i)
 eulerChar_part_zero (i : ι) : ¢ (part i) 0

variable {V S : Set X} [Fintype ι]
namespace Decomposition
variable (a : Colorings.Decomposition V ι)
include a
omit [T2Space X] [Fintype ι] in
lemma part_subset (i : ι) : a.part i ⊆ V := by
  conv_rhs => rw[a.cover]
  exact subset_iUnion _ i

omit [T2Space X] [Fintype ι] in
lemma part_nonempty (i : ι) : (a.part i).Nonempty := (a.connected_part i).1

omit [T2Space X] in
lemma isCompact : IsCompact V := by rw [a.cover]; exact isCompact_iUnion a.compact_part

omit [T2Space X] [Fintype ι] in
lemma eulerChar_finite_union_zero [TopologicalSpace.MetrizableSpace X] (v : Finset ι) :
    ¢ ((⋃ i ∈ v, a.part i) : Set X) 0 := by
 classical
 induction v using Finset.induction_on with
 | empty => rw [show (⋃ i∈(∅ : Finset ι), a.part i)=∅ from by simp]; exact hasEuler_empty
 | @insert i s n h =>
    rw [show (⋃ x ∈ insert i s, a.part x) = a.part i∪ ⋃ x ∈ s, a.part x from by aesop]
    have k : IsCompact (⋃ x ∈ s, a.part x) :=
      s.finite_toSet.isCompact_biUnion (fun i _ => a.compact_part i)
    have d : Disjoint (a.part i) (⋃ x ∈ s, a.part x) := by
      rw [Set.disjoint_left]; intro z p u; obtain ⟨j, m⟩ := mem_iUnion.mp u; obtain ⟨t, w⟩ := mem_iUnion.mp m
      exact Set.disjoint_left.mp (a.disjoint (fun (e : i = j) => n (e.symm ▸ t))) p w
    exact Eq.mp (show ¢ (a.part i∪ ⋃ x ∈ s, a.part x : Set X) ((0 : ℤ)+0) = _ by simp)
      (hasEuler_disjoint_union (a.compact_part i) k (a.eulerChar_part_zero i) h d)

omit [T2Space X] in
lemma eulerChar_zero [TopologicalSpace.MetrizableSpace X] : ¢ V 0 := by
  rw [a.cover, ← show (⋃ x ∈ (Finset.univ : Finset ι), a.part x)=⋃ x, a.part x from by aesop]; exact a.eulerChar_finite_union_zero Finset.univ

end Decomposition

structure SplitComponents (V Q : Set X) (ι : Type) where
 remainder : Set X
 components : Colorings.Decomposition remainder ι
 eq_union : V = Q∪remainder
 disjoint : Disjoint Q remainder
 compact : IsCompact Q
 eulerChar_zero : ¢ Q 0

omit [T2Space X] in
private lemma constant_on_connected {V U : Set X} (d : BoolMap V) (h : U ⊆ V) (u : IsConnected U)
    {x y : X} (i : x ∈ U) (j : y ∈ U) :
    d.extend x = d.extend y :=
 u.isPreconnected.constant (d.continuousOn_extend.mono h) i j

namespace Decomposition
variable (a : Colorings.Decomposition V ι)
include a
omit [Fintype ι] in
lemma extend_finite_coloring (v : Finset ι) (w : ι→Bool) :
    ∃ f : X→Bool, ContinuousOn f (⋃ x ∈ v, a.part x) ∧ ∀i ∈ v, EqOn f (fun _ => w i)
      (a.part i) := by
 classical
 induction v using Finset.induction_on with
 | empty => exact ⟨fun _=>false,continuousOn_const,by simp⟩
 | @insert i s n h =>
   obtain ⟨u, o, e⟩ := h
   let U:=⋃ x ∈ s, a.part x
   have k : IsCompact U := s.finite_toSet.isCompact_biUnion fun j _ => a.compact_part j
   have m (j : ι)(L : j ∈ s) : a.part j ⊆ U :=
     (subset_iUnion_of_subset j (subset_iUnion_of_subset L subset_rfl))
   obtain ⟨f, c, d, z⟩ :=
     glue_colorings (f := fun _ => w i) (a.compact_part i).isClosed k.isClosed continuousOn_const o
       (by
     intro x h
     obtain ⟨j, t⟩ := mem_iUnion.mp h.2; obtain ⟨L, l⟩ := mem_iUnion.mp t
     exact (Set.disjoint_left.mp (a.disjoint (fun (e : i = j) => n (e.symm ▸ L))) h.1 l).elim)
   have l : (⋃ x∈insert i s,a.part x)=a.part i ∪ U:=by unfold U; aesop
   refine ⟨f, l.symm ▸ c, ?_⟩
   intro j h x J; rcases Finset.mem_insert.mp h with rfl|L
   · exact d J
   exact (z (m j L J)).trans (e j L J)

abbrev basepoint (i : ι) : X := (a.part_nonempty i).choose

omit [T2Space X] [Fintype ι] in
lemma basepoint_mem (i : ι) : a.basepoint i ∈ a.part i := (a.part_nonempty i).choose_spec

def sample (d : BoolMap V) (i : ι) : Bool := d.extend (a.basepoint i)

omit [T2Space X] [Fintype ι] in
lemma eqOn_sample (d : BoolMap V) (i : ι) : EqOn d.extend (fun _ => a.sample d i) (a.part i) :=
  fun _ w => constant_on_connected d (a.part_subset i) (a.connected_part i) w (a.basepoint_mem i)

omit [T2Space X] [Fintype ι] in
lemma sample_injective : Injective (a.sample) := by
 intro r s e; refine ContinuousMap.ext fun x => ?_ ; rcases x with ⟨x, x0⟩
 obtain ⟨i, u⟩ := Set.mem_iUnion.mp (show x∈⋃i, a.part i from a.cover ▸ x0)
 exact (BoolMap.extend_apply _ x0).symm.trans ((a.eqOn_sample r i u).trans
     ((congrFun e i).trans ((a.eqOn_sample s i u).symm.trans (BoolMap.extend_apply _ x0))))

lemma sample_surjective (w : ι→Bool) : ∃d : BoolMap V, a.sample d = w := by
 obtain ⟨f, h, k⟩ := a.extend_finite_coloring Finset.univ w
 have g : V=⋃ x ∈ Finset.univ, a.part x := a.cover.trans (by aesop)
 refine ⟨BoolMap.ofContinuousOn f (show ContinuousOn f V from g ▸ h), funext fun i => ?_⟩
 rw [sample, BoolMap.extend_apply _ (a.part_subset i (a.basepoint_mem i))]
 exact k _ (Finset.mem_univ _) (a.basepoint_mem i)

def coloringEquiv : BoolMap V ≃ (ι→Bool) :=
  Equiv.ofBijective _ ⟨a.sample_injective, a.sample_surjective⟩

end Decomposition

variable [TopologicalSpace.MetrizableSpace X]

omit [T2Space X] [TopologicalSpace.MetrizableSpace X] in
private lemma isCompact_colorFiber (U : Set X) (d : BoolMap U) (h : IsCompact U) (b : Bool) :
    IsCompact (U∩d.extend⁻¹'{b}) := by
 obtain ⟨w, i, z⟩ := continuousOn_iff_isClosed.mp d.continuousOn_extend {b} isClosed_singleton; rw [Set.inter_comm U, z]; exact h.inter_left i

omit [TopologicalSpace.MetrizableSpace X] in
private lemma finite_cohomology_colorFiber (U : Set X) (d : BoolMap U) (h : IsCompact U)
    (i : FiniteCohomology U) :
    FiniteCohomology (coloredPart d.extend U) := by
 classical
 let T := coloredPart d.extend U; let F := U∩d.extend⁻¹'{false}; have m : IsCompact T := Colorings.isCompact_colorFiber U d h true; let a := Colorings.isCompact_colorFiber U d h false
 have o:T∪F=U:= by ext x; change (x∈U∧d.extend x=true)∨(x∈U∧d.extend x=false) ↔ _; cases d.extend x<;> simp
 have s : T ⊆ U := inter_subset_left
 rcases T.eq_empty_or_nonempty with p|⟨x,g⟩
 · change FiniteCohomology T; rw [p]; exact hasEuler_empty.1
 let r : U→T := fun y => if v : y.val ∈ T then ⟨y.val, v⟩ else ⟨x, g⟩
 have c : Continuous r := by
    let p : U→X := fun y => (r y).val
    refine Continuous.subtype_mk (f := p) ?_ _
    rw [←continuousOn_univ, show (univ : Set U) = Subtype.val ⁻¹' T∪Subtype.val ⁻¹' F from by rw [←Set.preimage_union, o]; ext; simp]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (m.isClosed.preimage continuous_subtype_val)
      (a.isClosed.preimage continuous_subtype_val)
    · refine continuous_subtype_val.continuousOn.congr ?_; intro y v
      simp only [p, r, dite_eq_left (show y.val ∈ T from v)]
    refine (continuousOn_const (c := x)).congr ?_; intro y v
    have k:y.val∉T:=by intro w; exact Bool.noConfusion ((show d.extend y.val=true from w.2).symm.trans v.2)
    simp [p, r, k]
 exact finiteCohomology_retract (inclusion s) r (continuous_inclusion s) c (fun u => by simp [r]) i

private def restrict {U T : Set X} (d : BoolMap U) (h : T ⊆ U) : BoolMap T :=
  d.comp (ContinuousMap.inclusion h)

omit [T2Space X] [TopologicalSpace.MetrizableSpace X] in
private lemma restrict_eqOn {U T : Set X} (d : BoolMap U) (h : T ⊆ U) :
    EqOn (Colorings.restrict d h).extend d.extend T :=
  fun _ p => (BoolMap.extend_apply _ p).trans (BoolMap.extend_apply _ (h p)).symm

namespace SplitComponents
variable (a : SplitComponents V S ι)
include a
omit [T2Space X] [Fintype ι] [TopologicalSpace.MetrizableSpace X] in
lemma remainder_subset : a.remainder ⊆ V := subset_union_right.trans_eq a.eq_union.symm

omit [T2Space X] [Fintype ι] [TopologicalSpace.MetrizableSpace X] in
lemma subset : S ⊆ V := subset_union_left.trans_eq a.eq_union.symm

private def restrictColoring (r : BoolMap V) :=
  (a.components.sample (Colorings.restrict r a.remainder_subset), Colorings.restrict r a.subset)

omit [TopologicalSpace.MetrizableSpace X] in
omit [T2Space X] [Fintype ι] in
private lemma restrictColoring_eqOn (r : BoolMap V) (i : ι) :
    EqOn r.extend (fun _ => (a.restrictColoring r).1 i) (a.components.part i) :=
  fun _ p => ((Colorings.restrict_eqOn r a.remainder_subset
        (a.components.part_subset i p)).symm.trans (a.components.eqOn_sample _ _ p))

def coloringEquiv : BoolMap V ≃ (ι→Bool) × (BoolMap S) := by
 refine Equiv.ofBijective (a.restrictColoring) ⟨?_, ?_⟩
 · intro x y e; refine ContinuousMap.ext fun z => ((BoolMap.extend_apply _ z.prop).symm.trans ((?_ : x.extend z.val = y.extend z.val).trans (BoolMap.extend_apply _ z.prop)))
   rcases ((a.eq_union ▸ z.prop):z.val∈S ∪ a.remainder) with j|j
   · exact (Colorings.restrict_eqOn _ a.subset j).symm.trans
       ((congrArg BoolMap.extend (congrArg Prod.snd e) |> fun v => congrFun v z.val).trans
         (Colorings.restrict_eqOn _ a.subset j))
   obtain ⟨i, j⟩ :=
     Set.mem_iUnion.mp (show z.val∈⋃i, a.components.part i from a.components.cover ▸ j)
   exact (a.restrictColoring_eqOn x i j).trans ((congrFun (congrArg Prod.fst e) i).trans
       (a.restrictColoring_eqOn y i j).symm)
 rintro ⟨w, d⟩
 obtain ⟨u, t⟩ := a.components.sample_surjective w
 obtain ⟨f, g, p, v⟩ :=
   glue_colorings a.compact.isClosed a.components.isCompact.isClosed d.continuousOn_extend
     u.continuousOn_extend (a.disjoint.inter_eq ▸ eqOn_empty _ _)
 let r := BoolMap.ofContinuousOn f (show ContinuousOn f V from a.eq_union ▸ g)
 have s : EqOn r.extend f V := fun _ k => BoolMap.extend_apply _ k
 refine ⟨r, Prod.ext (funext fun i => ?_) (ContinuousMap.ext fun z => ?_)⟩
 · have n := a.components.part_subset i (a.components.basepoint_mem i)
   exact (Colorings.restrict_eqOn _ a.remainder_subset n).trans ((s (a.remainder_subset n)).trans
       ((v n).trans (congrFun t i)))
 exact ( (BoolMap.extend_apply r (a.subset z.prop)).symm.trans ((s (a.subset z.prop)).trans
       ((p z.prop).trans (BoolMap.extend_apply _ z.prop))))

lemma eulerChar_colorFiber (d : BoolMap V) :
    χ ↑(coloredPart d.extend V) = χ ↑(coloredPart (a.coloringEquiv d).2.extend S) := by
 classical
 let r := a.restrictColoring d
 let O := coloredPart r.2.extend S
 let z := Finset.univ.filter (fun i => r.1 i)
 let Z:=⋃ i ∈ z, a.components.part i
 have fi (i:ι) : i∈z↔r.1 i=true:=by simp [z]
 have h : coloredPart d.extend V = O∪Z := by
    ext x; constructor
    · rintro ⟨i,(w:d.extend x=true)⟩; rcases a.eq_union ▸ i with p|p
      · left; exact ⟨p, (show r.2.extend x = true from (Colorings.restrict_eqOn d a.subset p).trans w)⟩
      obtain ⟨y, e⟩ := mem_iUnion.mp (a.components.cover ▸ p)
      exact Or.inr (mem_iUnion₂.mpr ⟨y, (fi y).mpr ((a.restrictColoring_eqOn d y e).symm.trans w),
            e⟩)
    rintro (⟨p,(w:r.2.extend x=true)⟩|t)
    · exact ⟨a.subset p, (show d.extend x = true from (Colorings.restrict_eqOn d a.subset
              p).symm.trans w)⟩
    obtain ⟨i, e, f⟩ := mem_iUnion₂.mp t
    exact ⟨a.remainder_subset (a.components.part_subset i f),
        (show d.extend x = true from (a.restrictColoring_eqOn d i f).trans ((fi i).mp e))⟩
 have k : IsCompact O := Colorings.isCompact_colorFiber S r.2 a.compact true
 have i : IsCompact Z := z.finite_toSet.isCompact_biUnion fun j _ => a.components.compact_part j
 have p := finite_cohomology_colorFiber S r.2 a.compact a.eulerChar_zero.1
 have t : Z ⊆ a.remainder := iUnion₂_subset fun i _ => a.components.part_subset i
 have s :=
   hasEuler_disjoint_union k i (show ¢ O (χ ↑O) from ⟨p, rfl⟩)
     (a.components.eulerChar_finite_union_zero z) (a.disjoint.mono inter_subset_left t)
 rw [h, s.2, add_zero]; rfl

end SplitComponents

private lemma exists_odd_eq_re_add_im (t : ℤ) :
    ∃a : ℤ, Odd a ∧ ((phase t).re + (phase t).im : ℝ) = a := by
  rw [phase_mod]; generalize h : t % 4 = x
  have g := h ▸ (Int.emod_nonneg t (show (4 : ℤ) ≠ 0 from by decide))
  have w := h ▸ (Int.emod_lt_of_pos t (show (0 : ℤ) < 4 from by decide))
  interval_cases x
  · exact ⟨1, by decide, by simp [phase]⟩
  · exact ⟨1, by decide, by simp [phase]⟩
  · exact ⟨-1,by decide,by
     unfold phase; simp_rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
     rw [show (2 : ℕ) = 1+1 from rfl, pow_succ]; norm_num [pow_two, Complex.mul_re, Complex.mul_im]⟩
  · exact ⟨-1,by decide,by
     unfold phase; simp_rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
     rw [show (3 : ℕ) = 2+1 from rfl, pow_succ]; norm_num [pow_two, Complex.mul_re, Complex.mul_im]⟩

private lemma sum_ne_one_of_even {ι : Type} (s : Finset ι) (f : ι→ℤ) (k : Even s.card) :
    (∑ x ∈ s, phase (f x)) ≠ (1 : ℂ) := by
 choose g a b using exists_odd_eq_re_add_im
 intro e
 have m := congrArg (fun z : ℂ => z.re+z.im) e
 simp_rw [Complex.re_sum, Complex.im_sum, ← Finset.sum_add_distrib, b] at m
 have q : (∑ x∈s,g (f x):ℤ)=1:= by exact_mod_cast (by simpa using m : (∑ i∈s, (g (f i):ℝ))=1)
 choose n j using a
 obtain ⟨u, k⟩ := k
 simp_rw [j, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum] at q
 simp [k] at q; omega

private lemma even_card_colorings {U : Type}[TopologicalSpace U] (y : U)[Fintype C(U, Bool)] :
    Even (Fintype.card C(U, Bool)) := by
 classical
 let E := {f : C(U, Bool)// f y = false}
 have m (f : C(U, Bool))(s : Bool) : Continuous (fun x => Bool.xor s (f x)) :=
   (continuous_of_discreteTopology (f := Bool.xor s)).comp f.continuous
 let e : C(U, Bool) ≃ Bool × E := {
    toFun f := ⟨f y, ⟨⟨fun z => Bool.xor (f y) (f z), m ..⟩, by simp⟩⟩
    invFun g := ⟨fun x => Bool.xor g.1 (g.2.val x), m ..⟩
    left_inv f:=by ext x; simp
    right_inv := by
      rintro ⟨b, ⟨t, i⟩⟩; cases b <;> apply Prod.ext
      · simp [i]
      · apply Subtype.ext; ext x; simp [i]
      · simp [i]
      apply Subtype.ext; ext x; simp [i] }
 rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
 exact ⟨_, two_mul _⟩

variable (H : X≃ₜ Y)

variable (a : Colorings.Decomposition V ι)

def Decomposition.map : Colorings.Decomposition (H '' V) ι where
 part i := H '' a.part i
 cover := (congrArg (Set.image H) a.cover).trans (image_iUnion ..)
 disjoint h := by
   rw [Set.disjoint_left]; rintro _ ⟨i, v, rfl⟩ ⟨j, w, e⟩; exact Set.disjoint_left.mp (a.disjoint h) v (H.injective e ▸ w)
 compact_part i := (a.compact_part i).image H.continuous
 eulerChar_part_zero i := hasEuler_homeomorph (H.image _) (a.eulerChar_part_zero i)
 connected_part i := (a.connected_part i).image H H.continuous.continuousOn

variable (a' : SplitComponents V S ι)

def SplitComponents.map : SplitComponents (H '' V) (H '' S) ι where
 remainder := _
 components := a'.components.map H
 eq_union := (congrArg (Set.image H) a'.eq_union).trans (image_union ..)
 disjoint:= by rw [Set.disjoint_left]; rintro _ ⟨i,v,rfl⟩ ⟨j,w,e⟩; exact Set.disjoint_left.mp a'.disjoint v (H.injective e ▸ w)
 compact := a'.compact.image H.continuous
 eulerChar_zero := hasEuler_homeomorph (H.image _) a'.eulerChar_zero

variable {l r : ℝ}

private lemma exists_cobordism_coefficient {W : FramedSurface}
    {F : Khovanov.ClosedTangles.emptyWord.basedComplex.complex.Matrices
        Khovanov.ClosedTangles.emptyWord.basedComplex.complex}
    {q}(k : F ∈ Hom Khovanov.ClosedTangles.emptyWord.basedComplex.complex
        Khovanov.ClosedTangles.emptyWord.basedComplex.complex 0 q)(s : ClosedMovieMap W l r
        ⟨Khovanov.ClosedTangles.emptyWord, Khovanov.ClosedTangles.emptyWord, q, F, k⟩)
      {M : Set SpaceTime}
    (z : SplitComponents (W.slab l r) M ι)(x : M.Nonempty) :
    ∃ c : ℂ, c ≠ 1 ∧ F Khovanov.ClosedTangles.emptyWord.basedComplex.baseState.val
      Khovanov.ClosedTangles.emptyWord.basedComplex.baseState.val = (2 : ℂ)^Fintype.card ι*c ∧
      (IsConnected M → c = 2) := by
 classical
 obtain ⟨f, g, a, b, K, v⟩ := exists_localizedPerturbation s
 let p := g.change s.admissible subset_rfl 1 one_mem_unitSegment
 let R := W.pullback (f 1); have t : R.rectangle l r a b = R.slab l r := K.rectangle_eq_slab
 let t0 := g.invertible 1 one_mem_unitSegment
 let C := t0.homeomorph.symm
 let J := C '' M
 have e : R.rectangle l r a b = C '' W.slab l r :=
   t.trans ((RectangleMap.slab_pullback t0 (fun x i => g.fixedOutside _ _ i
           one_mem_unitSegment)).trans (congrFun t0.homeomorph.image_symm.symm _))
 let Z : SplitComponents (R.rectangle l r a b) J ι := e.symm ▸ z.map C
 let := finite_colorings v.realizesMap
 let := Fintype.ofFinite (BoolMap (R.rectangle l r a b))
 let D (U : Set SpaceTime) (d : BoolMap U) := phase (-χ ↑(coloredPart d.extend U))
 let : Finite (BoolMap J) :=
   Finite.of_injective (fun x => Z.coloringEquiv.symm (fun _ => false, x))
     (fun x y t => congrArg Prod.snd (Z.coloringEquiv.symm.injective t))
 let := Fintype.ofFinite (BoolMap J)
 have L : J.Nonempty := x.image _
 obtain ⟨t₄, t₅⟩ := L
 let cost:=∑u : BoolMap J, D J u
 refine ⟨cost, ?_, ?_, ?_⟩
 · exact sum_ne_one_of_even (ι := BoolMap J) Finset.univ (fun u => -χ ↑(coloredPart u.extend J)) (by rw [Finset.card_univ]; exact even_card_colorings (U:=↥J) ⟨t₄, t₅⟩)
 · erw [closedMovie_entry k (σ := fun q => W.pullback (f q)) v p.regularSlab]
   change ∑d : BoolMap _, D _ d = (2 : ℂ)^_*_
   rw [← Z.coloringEquiv.symm.sum_comp]
   rw [Fintype.sum_prod_type]
   have j (i : ι→Bool)(d : BoolMap J) : D _ (Z.coloringEquiv.symm (i, d)) = D _ d := by
     unfold D; rw [Z.eulerChar_colorFiber, Z.coloringEquiv.apply_symm_apply]
   simp_rw [j]; rw [Finset.sum_const]; change _ = (2 : ℂ)^Fintype.card ι * cost
   simp [cost, nsmul_eq_mul]
 · intro i
   have H := i.image C C.continuous.continuousOn
   let A : Colorings.Decomposition J Unit := { part := fun _ => J, cover := by ext x; aesop, disjoint := fun i => False.elim (i (Subsingleton.elim ..)), compact_part := fun _ => Z.compact, eulerChar_part_zero := fun _ => Z.eulerChar_zero, connected_part := fun _ => H }
   have h (d : BoolMap J) : ¢ (coloredPart d.extend J : Set SpaceTime) 0 := by
     have h := A.eqOn_sample d ()
     generalize e : A.sample d () = q at h
     cases q
     · rw [show coloredPart d.extend J=∅ from eq_empty_iff_forall_notMem.mpr fun x
           ⟨w, v⟩ => (Bool.false_ne_true ( (h w).symm.trans v))]
       exact hasEuler_empty
     rw [show coloredPart d.extend J = J from le_antisymm inter_subset_left
         (fun x w => ⟨w, (show d.extend x = true from h w)⟩)]
     exact Z.eulerChar_zero
   unfold cost D; simp_rw [ (h _).2]; simp [phase_zero, Fintype.card_congr A.coloringEquiv]

variable {L : FramedLink} (u : IsEmptyLink L) {p : ClosedMap} {d : NullaryDrawing L}
include u

lemma exists_movie_evaluation {m : PresentsLink L} {S : Set AmbientSpace} (x : S.Nonempty)
    (i : SplitComponents (ballSurface d) S ι) (t : ballShift d = 0)
    (w : BallEvaluation.RepresentsMap m.conePresentation [] d.surface p) :
    ∃ a : ℂ, a ≠ 1 ∧ HasScalar p ((2 : ℂ)^Fintype.card ι*a) ∧ (IsConnected S→a = 2) := by
 have a : p.source = ClosedTangles.emptyWord := w.ends.1; have k : p.target = ClosedTangles.emptyWord := w.ends.2.trans (closedWord_eq_empty (curve_eq_empty m u))
 have c : p.q = 0 := by
    have q := (w.eulerCount ((LinkPresentation.ofCone m).valid_nullary d)).euler_eq; rw [LinkPresentation.support_nullary] at q; unfold ballShift at t; rw [q, neg_neg] at t; exact t
 cases p; cases a; cases k; cases c;rename_i F g
 obtain ⟨_, _, r, Z, f, v, z, y⟩ := w
 have J : Z.support=f.symm '' (euclideanEquiv.symm '' ballSurface d) := by rw [support_eq_interior u,f.image_symm,euclideanEquiv.image_symm_eq_preimage]; exact Set.ext fun x=> (z.pull x).mem.symm
 let I := euclideanEquiv.symm.toHomeomorph.trans f.symm
 let Y := I '' S
 let B : SplitComponents Z.support Y ι := by
    have h := i.map I; change SplitComponents (f.symm ∘ euclideanEquiv.symm '' ballSurface d) Y ι at h
    simpa only [Set.image_comp, J] using h
 have k : Y.Nonempty := x.image _
 have H : Z.support.Nonempty := k.mono B.subset
 have cx : IsCompact Z.support :=
   J.symm ▸ (d.compact_exterior.image euclideanEquiv.symm.continuous).image f.symm.continuous
 obtain ⟨w, m, o⟩ := cx.exists_isMinOn (f := dt) H dt.continuous.continuousOn
 obtain ⟨t, n, i'⟩ := cx.exists_isMaxOn (f := dt) H dt.continuous.continuousOn
 have wa : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < dt w :=
   (gt_mem_nhds (show 0 < dt w from v.positive w m)).filter_mono nhdsWithin_le_nhds
 obtain ⟨a, y, j⟩ := (y.and wa).exists; obtain ⟨b, y, l'⟩ := (y.and (eventually_gt_atTop (dt t))).exists
 have R : Z.slab a b = Z.support :=
   Set.Subset.antisymm inter_subset_right (fun _ w => ⟨⟨(j.trans_le (o w)).le,
           (lt_of_le_of_lt (i' w) l').le⟩, w⟩)
 obtain ⟨α, h, j, l⟩ :=
   exists_cobordism_coefficient g y (R.symm ▸ B : SplitComponents (Z.slab a b) Y ι) k
 exact ⟨α, h, ⟨rfl, rfl, rfl, j⟩, fun c => l (c.image I I.continuous.continuousOn)⟩

lemma exists_ball_evaluation (F : Khovanov.DiagramChoice) {S : Set AmbientSpace} (x : S.Nonempty)
    (i : SplitComponents (ballSurface d) S ι) (t : ballShift d = 0) :
   ∃ a : ℂ, a ≠ 1 ∧ (labelSystem (complexPresentations F)).nullaryValue d =
     ((2 : ℂ)^Fintype.card ι*a) • EmptyBoundary.unitLabel u F ∧ (IsConnected S→a = 2) := by
 let s := LinkPresentation.standard L; obtain ⟨p, w⟩ := (s.valid_nullary d).exists_map
 obtain ⟨a, h, g, k⟩ := exists_movie_evaluation u x i t w
 exact ⟨a, h, label_eq_smul u F (d := d) (c := _) ⟨s.linkCone, p, w, g⟩, k⟩

end BallEvaluation.Components.Colorings

end

end OAI.Geometry.ExoticSphere
