import OAI.Geometry.Skein.Lee.GluingSigns
import OAI.Geometry.Skein.Projection.CurveDiagram

/-!
Continuous Boolean colorings of the strands determine the endpoint colors of an elementary tangle.
Gluing strips gives a reading of an entire tangle word.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

section Bool
variable {X : Type*} [TopologicalSpace X]
variable {ι : Type*} [Finite ι]

lemma glue_continuousOn_bool {U : ι→Set X} {f : ι→X→Bool}
   (cl : ∀i, IsClosed (U i)) (cont : ∀i, ContinuousOn (f i) (U i))
   (same : ∀i j, EqOn (f i) (f j) (U i∩U j)) :
   ∃g, ContinuousOn g (⋃i, U i) ∧ ∀i, EqOn g (f i) (U i) := by
 let g (x : X) := if h : ∃i, x ∈ U i then f h.choose x else false
 have t : ∀i, EqOn g (f i) (U i) := by
   intro i x u; have h : ∃i, x ∈ U i := ⟨_, u⟩
   simp only [g, dite_eq_left h]; exact same _ i ⟨h.choose_spec, u⟩
 refine ⟨g, continuousOn_iff_isClosed.mpr ?_, t⟩
 intro s p
 refine ⟨_, ?_, eq_comm.mp (inter_eq_self_of_subset_left inter_subset_right)⟩
 rw [inter_iUnion]
 apply isClosed_iUnion_of_finite
 intro i
 have n : ContinuousOn g (U i) := (cont _).congr (t i)
 obtain ⟨v, h, w⟩ := continuousOn_iff_isClosed.mp n s p; rw [w]; exact h.inter (cl i)

lemma glue_colorings {U W : Set X} {f g : X→Bool}
   (u : IsClosed U) (w : IsClosed W) (s : ContinuousOn f U) (r : ContinuousOn g W)
     (i : EqOn f g (U∩W)) :
   ∃h, ContinuousOn h (U∪W) ∧ EqOn h f U ∧ EqOn h g W := by
 obtain ⟨h, c, t⟩ :=
   glue_continuousOn_bool (U := fun b : Bool => if b then W else U)
     (f := fun b => if b then g else f)
   (by intro b; split <;>first | exact u|exact w)
   (by intro b; split <;>first | exact s|exact r)
   (by intros b b'; split_ifs <;> first|exact fun _ _=>rfl|exact i|exact inter_comm _ _ ▸ i.symm)
 exact ⟨_, c.mono fun x j => j.elim
   (fun e => mem_iUnion.mpr ⟨false, e⟩) (fun e => mem_iUnion.mpr ⟨true, e⟩),
   t false, t true⟩

end Bool

variable {A B : OrientedBoundary} {a b l r c : ℝ} {S : OrientedCurve}

def fiberColors (S : OrientedCurve) (a : ℝ) (A : OrientedBoundary) (f : Space→Bool) :
    Orientations A.n :=
  fun i => f (a, orderedPoint S a A i)

namespace StrandGraphs
variable (k : StrandGraphs S a c A)

def param (i) (t : ℝ) := (t, k.graph t i)

def strand (i : Fin A.n) := k.param i '' uIcc a c

def support := ⋃i, k.strand i

lemma compact (i) : IsCompact (k.strand i) :=
  isCompact_uIcc.image_of_continuousOn (continuousOn_id.prodMk (k.continuousOn i))

lemma compact_all : IsCompact k.support := isCompact_iUnion (fun _ => k.compact _)

lemma connected (i) : IsPreconnected (k.strand i) :=
  isPreconnected_Icc.image _ (continuousOn_id.prodMk (k.continuousOn i))

lemma support_eq_band (h : S.fiber c = range (k.graph c)) : S.band a c = k.support := by
 have e : ∀x ∈ uIcc a c, S.fiber x = range (k.graph x) :=
   fun x i => if m : x = c then m ▸ h else (k.sorted _ i m).range_eq_fiber
 ext ⟨x, y⟩; constructor
 · rintro ⟨i, j⟩
   obtain ⟨z, rfl⟩ : y ∈ range (k.graph x) := (e x j) ▸ (show y ∈ S.fiber x from i)
   exact mem_iUnion.mpr ⟨_, mem_image_of_mem _ j⟩
 intro v; obtain ⟨t, s, d, p⟩ := mem_iUnion.mp v; cases p
 exact ⟨show k.graph _ t ∈ S.fiber x from (e _ d) ▸ mem_range_self _, d⟩

lemma constantOn_strand {f : Space→Bool} (s : ContinuousOn f k.support) (i) :
   EqOn f (fun _ => fiberColors S a A f i) (k.strand i) := by
 have h := ((k.connected i).image _ (s.mono (subset_iUnion _ i))).subsingleton
 intro x y
 unfold fiberColors; rw [(k.sorted _ left_mem_uIcc k.ne).orderedPoint_eq]
 exact h (mem_image_of_mem _ y) (mem_image_of_mem _ (mem_image_of_mem (k.param i) left_mem_uIcc))

lemma end_value {f : Space→Bool} (s : ContinuousOn f k.support) (i) :
    f (c, k.graph c i) = fiberColors S a A f i := k.constantOn_strand s i
      (mem_image_of_mem _ right_mem_uIcc)

lemma eqOn_of_colors_eq {f g : Space→Bool} (s : ContinuousOn f k.support)
    (v : ContinuousOn g k.support)
    (d : fiberColors S a A f = fiberColors S a A g) : EqOn f g k.support := by
 intro x p; obtain ⟨i, n⟩ := mem_iUnion.mp p
 exact (k.constantOn_strand s i n).trans ((congrFun d i).trans (k.constantOn_strand v i n).symm)

lemma from_singularFiber {b : TransversePlane→Bool} (t : Orientations A.n)
    (d : ∀i, b (k.graph c i) = t i) :
    ∃ f : Space→Bool, ContinuousOn f k.support ∧ fiberColors S a A f = t ∧
        ∀x, (c, x) ∈ k.support → f (c, x) = b x := by
 obtain ⟨f, v, e⟩ :=
   glue_continuousOn_bool (f := fun i (_ : Space) => t i) (fun i => (k.compact i).isClosed)
     (fun _ => continuousOn_const)
   (by
     intro i j x
     rintro ⟨⟨u, p, rfl⟩, w, y, z⟩
     cases congrArg Prod.fst z
     have g := congrArg Prod.snd z; simp only [param] at g
     by_cases l : u = c
     · subst u; rw [←d, ←d, g]
     have n := k.sorted _ p l
     rw [n.strictMono_y.injective (congrArg Prod.fst g)])
 refine ⟨_, v, ?_ , ?_⟩
 · unfold fiberColors;rw [(k.sorted _ left_mem_uIcc k.ne).orderedPoint_eq]
   exact funext fun i => e i (mem_image_of_mem _ left_mem_uIcc)
 intro x y
 obtain ⟨i, w, u, m⟩ := mem_iUnion.mp y; cases m
 exact (e i (mem_image_of_mem _ u)).trans (d i).symm

end StrandGraphs

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

variable {A B : OrientedBoundary} {l c r : ℝ} {S : OrientedCurve}

lemma realizesStep_surface {f : SingularFiber S l c r A B} {s : Step A B} (o : RealizesStep s f) :
    S.band l r = f.left.support∪f.right.support := by
   have w : S.fiber c = range (f.left.graph c) ∨ S.fiber c = range (f.right.graph c) := by
     cases s
     exacts [Or.inr (FoldLimits.fiber_eq_range o), Or.inl (FoldLimits.fiber_eq_range o), Or.inl (CrossingLimits.fiber_eq_range o)]
   have d := f.lower;have h := f.upper
   ext ⟨x, y⟩; constructor
   · rintro ⟨b, j⟩
     change x ∈ uIcc _ _ at j;rw [uIcc_of_lt (d.trans h)] at j
     have a : y ∈ S.fiber x := b
     rcases lt_trichotomy x c with v|v|v
     · have k := mem_uIcc.mpr (.inl (⟨j.1, v.le⟩ : l ≤ x ∧ x ≤ c))
       obtain ⟨i, rfl⟩ : y ∈ range (f.left.graph x) := (f.left.sorted _ k v.ne).range_eq_fiber ▸ a
       exact .inl (mem_iUnion.mpr ⟨_, mem_image_of_mem _ k⟩)
     · subst x
       obtain e|e:=w
       all_goals rw [e] at a; obtain ⟨i, rfl⟩ := a
       exacts [Or.inl (mem_iUnion.mpr ⟨_, mem_image_of_mem _ right_mem_uIcc⟩),
         Or.inr (mem_iUnion.mpr ⟨_, mem_image_of_mem _ right_mem_uIcc⟩)]
     have k := mem_uIcc.mpr (.inr (⟨v.le, j.2⟩ : c ≤ x ∧ x ≤ r))
     obtain ⟨i, rfl⟩ : y ∈ range (f.right.graph x) := (f.right.sorted _ k v.ne').range_eq_fiber ▸ a
     exact .inr (mem_iUnion.mpr ⟨_, mem_image_of_mem _ k⟩)
   have inn {a} {A : OrientedBoundary} (g : StrandGraphs S a c A) (v : a = l ∨ a = r) :
       g.support ⊆ S.band l r := by
     intro y b; obtain ⟨i, x, p, rfl⟩ := mem_iUnion.mp b
     refine ⟨if k : x = c then k.symm ▸ (g.limit_mem i) else (g.sorted _ p k).mem _,
         mem_uIcc.mpr (.inl ?_)⟩
     unfold StrandGraphs.param; rcases mem_uIcc.mp p with e|e <;>dsimp only <;> rcases v with rfl|rfl <;> constructor <;> linarith [e.1,e.2]
   exact union_subset (inn _ (.inl rfl)) (inn _ (.inr rfl)) (a := (x, y))

/-- Characterization of loop flips. -/
structure ColorCorrespondence (S : OrientedCurve) (l r : ℝ) (A B : OrientedBoundary)
    (p : Orientations A.n→Orientations B.n→Prop) :
    Prop where
  compact : IsCompact (S.band l r)
  color_relation {f : Space→Bool} : ContinuousOn f (S.band l r) → p (fiberColors S l A f) (fiberColors S r B f)
  exists_coloring {a b} : p a b → ∃ f, ContinuousOn f (S.band l r) ∧ fiberColors S l A f = a ∧ fiberColors S r B f = b
  unique_coloring {f g} : ContinuousOn f (S.band l r) → ContinuousOn g (S.band l r) →
    fiberColors S l A f = fiberColors S l A g→fiberColors S r B f = fiberColors S r B g→EqOn f g (S.band l r)

lemma extend_finite_colors {n} (x : Fin n→TransversePlane) (a : Orientations n)
    (d : ∀i j, x i = x j→ a i = a j) :
     ∃ f : TransversePlane→Bool, ∀i, f (x i) = a i := by
 refine ⟨fun q => if h : q ∈ range x then a h.choose else false, fun i => ?_⟩
 simp only [dite_eq_left (mem_range_self i)];exact d _ _ (mem_range_self i).choose_spec

lemma RegularStrip.colorCorrespondence (g : RegularStrip S l r A) :
    ColorCorrespondence S l r A A Eq := by
 have z := StrandGraphs.support_eq_band g.toStrandGraphs g.sorted_right.range_eq_fiber
 have e : ∀{f}, ContinuousOn f (S.band l r)→fiberColors S l A f = fiberColors S r A f := fun o => by
    conv => rhs;unfold fiberColors;rw [g.sorted_right.orderedPoint_eq]
    exact funext fun i => (g.toStrandGraphs.end_value (z ▸ o) i).symm
 refine ⟨z ▸ g.toStrandGraphs.compact_all, e, fun {a b} i => ?_, ?_⟩
 · obtain ⟨s, v⟩ := extend_finite_colors (g.graph r) a
      (fun _ _ h => congrArg _ (g.sorted_right.strictMono_y.injective (congrArg Prod.fst h)))
   obtain ⟨f, x, d, _⟩ := StrandGraphs.from_singularFiber g.toStrandGraphs a v
   exact ⟨_, z ▸ x, d, (e (z ▸ x)).symm.trans (d.trans i)⟩
 rw [z]; exact fun {_ _} h j i _ => g.toStrandGraphs.eqOn_of_colors_eq h j i

def CompatibleColors (f : SingularFiber S l c r A B) (a : Orientations A.n)
    (b : Orientations B.n) :=
    ∃ x : TransversePlane→Bool, (∀i, x (f.left.graph c i) = a i) ∧ (∀j, x (f.right.graph c j) = b j)

lemma SingularFiber.colorCorrespondence {f : SingularFiber S l c r A B} {s : Step A B}
    (o : RealizesStep s f) :
    ColorCorrespondence S l r A B (CompatibleColors f) := by
  refine ⟨realizesStep_surface o ▸ f.left.compact_all.union f.right.compact_all, ?_, ?_, ?_⟩
  · rw [realizesStep_surface o]
    exact fun {g} h => ⟨fun q => g (c, q), f.left.end_value (h.mono subset_union_left),
      f.right.end_value (h.mono subset_union_right)⟩
  · rintro a b ⟨x, p, q⟩
    obtain ⟨g, u, y, d⟩ := f.left.from_singularFiber a p
    obtain ⟨k, v, z, j⟩ := f.right.from_singularFiber b q
    have i : EqOn g k (f.left.support ∩ f.right.support) := by
      rintro ⟨h, e⟩ ⟨m, n⟩
      have w {A : OrientedBoundary} {a} {g : StrandGraphs S a c A} (n : (h, e) ∈ g.support) :
          h ∈ uIcc a c := by
        obtain ⟨t, r, u, v⟩ := mem_iUnion.mp n; cases v;exact u
      have y : h = c := le_antisymm ((uIcc_of_lt f.lower ▸ w m : h ∈ Icc l c).2)
         (show h ∈ Icc c r by rw [←uIcc_of_lt f.upper, uIcc_comm];exact w n).1
      subst h; rw [d _ m, j _ n]
    obtain ⟨e, h, hg, hk⟩ :=
      glue_colorings f.left.compact_all.isClosed f.right.compact_all.isClosed u v i
    have m {l} {A : OrientedBoundary} {f : StrandGraphs S l c A} {g k} (hg : EqOn g k f.support) :
        fiberColors S l A g = fiberColors S l A k := by
       unfold fiberColors; rw [(f.sorted _ left_mem_uIcc f.ne).orderedPoint_eq]
       exact funext fun _ => hg (mem_iUnion.mpr ⟨_, mem_image_of_mem _ left_mem_uIcc⟩)
    exact ⟨_, realizesStep_surface o ▸ h, (m hg).trans y, (m hk).trans z⟩
  rw [realizesStep_surface o]; rintro a b h k i j x (p|p)
  exacts [f.left.eqOn_of_colors_eq (h.mono subset_union_left) (k.mono subset_union_left) i p,
    f.right.eqOn_of_colors_eq (h.mono subset_union_right) (k.mono subset_union_right) j p]

open Lee.Diagram.Position
variable {n : ℕ} {i : Position n}

def FoldColors (i : Position n) (a : Orientations n) (b : Orientations (n+2)) :=
  b∘skipPair i = a ∧ b (top i) = b (bot i)

def stepColors : Step A B → Orientations A.n→Orientations B.n→Prop
 | .cross i ..=> fun a b=> b=a∘Permutation.swap i
 | .cup i ..=> FoldColors i
 | .cap i ..=> Function.swap (FoldColors i)

lemma FoldLimits.colors_iff {x y} {f : StrandGraphs S l c ⟨n, x⟩} {g : StrandGraphs S r c ⟨n+2, y⟩}
  (o : FoldLimits i f g) {a b} :
    FoldColors i a b ↔ ∃x : TransversePlane→Bool, (∀j, x (f.graph c j) = a j) ∧ ∀j,
      x (g.graph c j) = b j := by
 constructor
 · intro h
   have w : {j k : Fin (n+2)} → j < k → g.graph c j = g.graph c k → b j = b k := by
     intro _ _ h' k'
     rw [(o.unique_pair h' k').1, (o.unique_pair h' k').2];exact h.2
   obtain ⟨x, u⟩ := extend_finite_colors (g.graph c) b (fun j k q => by
     rcases lt_trichotomy j k with r|rfl|r;exact w r q;rfl;exact (w r q.symm).symm)
   exact ⟨_, fun j => (congrArg _ (o.eq_off_fold j)).trans ((u _).trans (congrFun h.1 j)), u⟩
 rintro ⟨_, u, v⟩
 exact ⟨funext fun i => by rw [Function.comp_apply, ←v, ←u, o.eq_off_fold], by rw [←v, ←v, o.fold]⟩

lemma RealizesStep.colorCorrespondence {f : SingularFiber S l c r A B} {s : Step A B}
    (o : RealizesStep s f) :
 ColorCorrespondence S l r A B (stepColors s) := by
 suffices stepColors s=CompatibleColors f by rw [this]; exact SingularFiber.colorCorrespondence o
 funext x y; apply propext
 cases s
 · exact FoldLimits.colors_iff o
 · exact (FoldLimits.colors_iff o).trans (exists_congr fun _ => and_comm)
 change CrossingLimits _ _ _ _ at o
 constructor
 · intro h
   obtain ⟨g, p⟩ := extend_finite_colors (f.left.graph _) x fun _ _ q => congrArg _ (o.inj q)
   exact ⟨_, p, fun j => by rw [o.eq_swap, p, h];rfl⟩
 rintro ⟨_, p, q⟩
 exact funext fun i=>by rw [Function.comp_apply,←p,←q,o.eq_swap]

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

variable {A B : OrientedBoundary} {n : ℕ}

def twistByDirection (A : OrientedBoundary) : Orientations A.n ≃ Orientations A.n where
  toFun v i := !checkerboardColor (A.directions i) (v i)
  invFun v i := !checkerboardColor (A.directions i) (v i)
  left_inv v := funext fun i=>by simp [checkerboardColor]; cases A.directions i <;> simp
  right_inv v := funext fun i=>by simp [checkerboardColor]; cases A.directions i <;> simp

lemma foldLimits_flip {i : Position n} {a b} (h : CupDirections i a b) (v w) :
    CupDirections i v w ↔ FoldColors i (twistByDirection ⟨n, a⟩ v)
      (twistByDirection ⟨n+2, b⟩ w) := by
  have t : ∀k, b (i.skipPair k) = a k := congrFun h.2
  have u : (twistByDirection ⟨n+2, b⟩ w) ∘ i.skipPair = twistByDirection ⟨n, a⟩ (w∘i.skipPair) :=
    funext fun x => congrArg Bool.not (congrArg (fun z => z (w (i.skipPair x)))
        (congrArg checkerboardColor (t x)))
  unfold FoldColors CupDirections
  rw [u, (twistByDirection _).injective.eq_iff]
  dsimp only [twistByDirection, Equiv.coe_fn_mk]
  rw [Function.Injective.eq_iff (@Bool.not_inj), h.1, checkerboardColor_eq_iff, and_comm]

lemma colors_iff_stepColors (s : Step A B) (v w) :
    s.color v w ↔ stepColors s (twistByDirection A v) (twistByDirection B w) := by
 cases s
 · exact foldLimits_flip ‹_› ..
 · exact foldLimits_flip ‹_› ..
 rename_i i e x y h
 subst y; simp only [Step.color, stepColors]
 exact (twistByDirection _).injective.eq_iff.symm

open Lee.BasedTangle

def toBoundaryColors (A : OrientedBoundary) := (colour A.n).trans (twistByDirection A)

variable {x : Word A B}

abbrev LeftColors (x : Word A B) (k : x.basedComplex.IsolatedState) :=
  toBoundaryColors A (leftColors k.val)

abbrev RightColors (x : Word A B) (k : x.basedComplex.IsolatedState) :=
  toBoundaryColors B (rightColors k.val)

def UniqueColorExtension (x : Word A B) (p : Orientations A.n→Orientations B.n→Prop) :=
  BasedEquiv.Thin x.basedComplex ∧
    ∀ v w, p v w ↔ ∃ k : x.basedComplex.IsolatedState, LeftColors x k = v ∧ RightColors x k = w

lemma uniqueColorExtension_nil (A : OrientedBoundary) : UniqueColorExtension (.nil A) Eq := by
 have k := bijectiveEnds_unit A.basedBoundary
 let E := LeftColors (Word.nil A)
 have e : E = RightColors (.nil _) :=
   funext fun i => congrArg (toBoundaryColors A) (Lee.Tangle.identity_state_colors i.val)
 refine ⟨fun _ _ p => k.left.1 p.1, ?_⟩
 change ∀v w, v = w ↔ ∃i, E i = v ∧ _ = _; rw [←e]
 have t : Function.Surjective E := (toBoundaryColors _).surjective.comp k.left.2
 exact fun _ _ => ⟨fun i => let ⟨j, u⟩ := t _; ⟨_, u, u.trans i⟩, fun ⟨_, u, v⟩ => u.symm.trans v⟩

lemma uniqueColorExtension_singleton (s : Step A B) :
    UniqueColorExtension (singletonWord s) (stepColors s) := by
 let r : BasedEquiv (singletonWord s).basedComplex s.basedComplex := rightUnitor s.basedComplex
 have i := s.orientationData.thin
 refine ⟨fun x y h => r.equiv.injective (i _ _ ?_), ?_⟩
 · exact ⟨(r.compatible_image _).1.symm.trans (h.1.trans (r.compatible_image _).1),
      (r.compatible_image _).2.symm.trans (h.2.trans (r.compatible_image _).2)⟩
 refine fun v w => ⟨fun h => ?_, ?_⟩
 · have d := (colors_iff_stepColors s _ _).mpr
       (((twistByDirection A).apply_symm_apply v).symm ▸ ((twistByDirection B).apply_symm_apply w|>.symm ▸ h) :
          stepColors s (twistByDirection A ((twistByDirection A).symm v)) (twistByDirection B ((twistByDirection B).symm w)))
   obtain ⟨t, a, b⟩ := s.orientationData.exists_isolated d
   obtain ⟨j, rfl⟩ := r.equiv.surjective t
   exact ⟨j, (congrArg (toBoundaryColors A) (r.compatible_image _).1).trans
       ((twistByDirection A).eq_symm_apply.mp a),
     (congrArg (toBoundaryColors B) (r.compatible_image _).2).trans ((twistByDirection B).eq_symm_apply.mp b)⟩
 rintro ⟨j, rfl, rfl⟩
 change stepColors s (toBoundaryColors A ((singletonWord s).basedComplex.leftColors j))
   (toBoundaryColors B ((singletonWord s).basedComplex.rightColors j))
 rw [(r.compatible_image j).1, (r.compatible_image j).2]
 exact (colors_iff_stepColors s _ _).mp (s.orientationData.directions_mem _)

lemma ElementaryStrip.unique_color_extension (a b) {S} (h : ElementaryStrip S a b x) :
    ∃p, UniqueColorExtension x p ∧ ColorCorrespondence S a b A B p := by
 cases h
 exacts [⟨_, uniqueColorExtension_nil _, RegularStrip.colorCorrespondence ‹_›⟩, ⟨_, uniqueColorExtension_singleton _, RealizesStep.colorCorrespondence ‹_›⟩]

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

open Lee.BasedTangle
variable {A B D : OrientedBoundary} {l r a : ℝ} {S : OrientedCurve}

inductive ReadsStates (S : OrientedCurve) (f : Space→Bool) :
     ℝ→ℝ→ {A B : OrientedBoundary}→Word A B→List LocalState→Prop where
  | box {A B:OrientedBoundary} {l r:ℝ} {x:Word A B} (p:ElementaryStrip S l r x)
     (i : x.basedComplex.IsolatedState) (v : LeftColors x i = fiberColors S l A f) (w : RightColors x i = fiberColors S r B f) :
     ReadsStates S f l r x (x.localStates i.val)
  | chain {A B D:OrientedBoundary} {l a r:ℝ} {x:Word A B} {y:Word B D} {s t}
     (left : ReadsStates S f l a x s) (right : ReadsStates S f a r y t) :
     ReadsStates S f l r (x.cat y) (s++t)

abbrev zeroColor : Space→Bool := fun _ => false

abbrev ReadsMovie (S : OrientedCurve) (l r : ℝ) (x : Word A B) :=
   ReadsStates S zeroColor l r x (x.localStates x.basedComplex.baseState.val)

abbrev ColoredReading (S : OrientedCurve) (f : Space→Bool) (l r : ℝ) (x : Word A B)
    (i : x.basedComplex.IsolatedState) :=
   ReadsStates S f l r x (x.localStates i.val) ∧ LeftColors x i = fiberColors S l A f

variable {x : Word A B} {y : Word B D} {f : Space→Bool}

lemma ElementaryStrip.ends (p : ElementaryStrip S l r x) :
    l < r ∧ (∃b, OrderedFiber S l A b) ∧ ∃c, OrderedFiber S r B c := by
 cases p with
 | regularStrip f=> exact ⟨f.lt,⟨_,f.sorted _ left_mem_uIcc f.lt.ne⟩,_,f.sorted_right⟩
 | box f _=>exact ⟨f.lower.trans f.upper,⟨_,f.left.sorted _ left_mem_uIcc f.lower.ne⟩,_,f.right.sorted _ left_mem_uIcc f.upper.ne'⟩

lemma ReadsStates.ends {s} (m : ReadsStates S f l r x s) :
    l < r ∧ (∃b, OrderedFiber S l A b) ∧ ∃c, OrderedFiber S r B c := by
 induction m with
 | box p=>exact p.ends
 | chain _ _ h g=>exact ⟨h.1.trans g.1, h.2.1,g.2.2⟩

def concatState (x : Word A B) (y : Word B D) := (x.concatEquiv y).basedEquiv.equiv

lemma colors_append (x : Word A B) (y : Word B D)
    (k : (x.basedComplex⋆y.basedComplex).IsolatedState) :
    (x.cat y).localStates (concatState x y k).val = x.localStates
      (x.basedComplex.fst y.basedComplex k).val++y.localStates
      (x.basedComplex.snd y.basedComplex k).val := by
  have e : (concatState x y k).val = (x.concatEquiv y).equiv k.val := by
    unfold concatState; by_contra u
    exact (x.concatEquiv y).basedEquiv.nonzero k
      (by rw [(x.concatEquiv y).forward_permutation.entry_eq, ite_eq_right (Ne.symm u)])
  rw [e, x.localStates_concat]

lemma concatState_left (k : (x.basedComplex⋆y.basedComplex).IsolatedState) :
    LeftColors (x.cat y) (concatState x y k) = LeftColors x (x.basedComplex.fst y.basedComplex k) :=
  congrArg (toBoundaryColors _) (((x.concatEquiv y).basedEquiv.compatible_image _).1.symm.trans
      (colors_comp _).1)

lemma concatState_right (k : (x.basedComplex⋆y.basedComplex).IsolatedState) :
    RightColors (x.cat y) (concatState x y k) = RightColors y
      (x.basedComplex.snd y.basedComplex k) :=
  congrArg (toBoundaryColors _) (((x.concatEquiv y).basedEquiv.compatible_image _).2.symm.trans
      (colors_comp _).2)

lemma ReadsStates.exists_state {s} (m : ReadsStates S f l r x s) :
   ∃i, LeftColors x i = fiberColors S l A f ∧ RightColors x i = fiberColors S r B f ∧
     x.localStates i.val = s := by
 induction m with
 | box p i v w=> exact ⟨_,v,w,rfl⟩
 | @chain A B C l m n x y _ _ _ _ ih ig =>
   obtain ⟨i, a, b, rfl⟩ := ih
   obtain ⟨j, c, d, rfl⟩ := ig
   let e := (toBoundaryColors B).injective (b.trans c.symm)
   exact ⟨concatState x y (x.basedComplex.glueState _ i j e), by erw [concatState_left,BasedComplex.fst_glue,a],
     by erw [concatState_right,BasedComplex.snd_glue,d], by erw [colors_append, BasedComplex.fst_glue,BasedComplex.snd_glue]⟩

variable {i : x.basedComplex.IsolatedState}
namespace ColoredReading

lemma right (h : ColoredReading S f l r x i) : RightColors x i = fiberColors S r B f := by
 obtain ⟨j, v, w, u⟩ := h.1.exists_state
 cases (show i = j from Subtype.ext (x.state_ext ((toBoundaryColors _).injective (h.2.trans v.symm)) u.symm)); exact w

lemma append (k : (x.basedComplex⋆y.basedComplex).IsolatedState)
    (p : ColoredReading S f l a x (x.basedComplex.fst _ k)) (q : ColoredReading S f a r y
        (x.basedComplex.snd _ k)) :
    ColoredReading S f l r (x.cat y) (concatState x y k) :=
 ⟨colors_append .. ▸ p.1.chain q.1, (concatState_left _).trans p.2⟩

end ColoredReading

lemma fiberColors_off :
 LeftColors x x.basedComplex.baseState = fiberColors S l A zeroColor ∧
   RightColors x x.basedComplex.baseState = fiberColors S r B zeroColor := by
 have e (T : OrientedBoundary) : toBoundaryColors T T.basedBoundary.base = fun _ => false := by
    change twistByDirection _ (colour _ (((colour _).symm _) : _)) = _
    rw [Equiv.apply_symm_apply]
    funext i;simp [twistByDirection, checkerboardColor]
 constructor
 · unfold LeftColors; rw [x.basedComplex.left, e];rfl
 unfold RightColors; rw [x.basedComplex.right, e];rfl

lemma ElementaryStrip.reads (p : ElementaryStrip S l r x) : ReadsMovie S l r x :=
    .box p _ (fiberColors_off (r := r)).1 (fiberColors_off (l := l)).2

lemma ReadsMovie.append (p : ReadsMovie S l a x) (q : ReadsMovie S a r y) :
    ReadsMovie S l r (x.cat y) :=
  show ReadsStates .. by
   rw [←(x.concatEquiv y).basedEquiv.map_baseState, show (x.concatEquiv y).basedEquiv.equiv =
       concatState .. from rfl, colors_append]
   have e :
       x.basedComplex.fst y.basedComplex (x.basedComplex⋆y.basedComplex).baseState =
         x.basedComplex.baseState :=
     BasedComplex.fst_glue ..
   have d :
       x.basedComplex.snd y.basedComplex (x.basedComplex⋆y.basedComplex).baseState =
         y.basedComplex.baseState :=
     BasedComplex.snd_glue ..
   rw [e, d]
   exact ReadsStates.chain p q

lemma ReadsStates.read {s} (m : ReadsStates S f l r x s) : ReadsMovie S l r x := by
 induction m
 · exact ElementaryStrip.reads ‹_›
 exact ReadsMovie.append ‹_› ‹_›

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection.StrandGluing

open Function Set Metric _root_.Topology
open scoped _root_.Topology Classical
noncomputable section

open Lee Lee.BasedTangle Lee.Diagram
variable {A B C : OrientedBoundary} {S : OrientedCurve} {a b c l r o : ℝ}
section

private lemma continuousOn_piecewise {a b c : ℝ} (_u : a ≤ b) (_v : b ≤ c)
    {X : Type}[TopologicalSpace X] (f g : ℝ→X)
 (e : f b = g b) (i : ContinuousOn f (Icc a b))(j : ContinuousOn g (Icc b c)) :
   ContinuousOn (fun x => if x < b then f x else g x) (Icc a c) := by
 apply ContinuousOn.mono (s := Icc a b ∪Icc b c)
 refine ContinuousOn.union_of_isClosed (i.congr ?_) (j.congr ?_) isClosed_Icc isClosed_Icc
 · rintro x h; rcases lt_or_eq_of_le h.2 with h|h; · exact ite_eq_left h
   rw [h]; simp[e]
 · intro x h; exact ite_eq_right h.1.not_gt
 intro x t; rcases le_total x b with h|h; exact Or.inl ⟨t.1,h⟩; exact Or.inr ⟨h,t.2⟩

private abbrev extendLeftGraph (v : RegularStrip S l b A) (f : StrandGraphs S b c A) (_e : b < c) :
    ℝ→ Fin A.n→TransversePlane :=
  fun x => if x < b then v.graph x else f.graph x
include S
lemma stitch_right {x} (v : RegularStrip S l b A) (f : StrandGraphs S b c A) (e : b < c)
    (d : b ≤ x) :
    extendLeftGraph v f e x = f.graph x :=
  ite_eq_right d.not_gt

lemma stitch_left {x} (v : RegularStrip S l b A) (f : StrandGraphs S b c A) (e : b < c)
    (d : x ≤ b) :
    extendLeftGraph v f e x = v.graph x := by
 rcases lt_or_eq_of_le d with h|h; exact ite_eq_left h
 subst x; rw[stitch_right v f e le_rfl]
 exact (f.sorted _ left_mem_uIcc e.ne).eq v.sorted_right

private def extendLeft (v : RegularStrip S l b A) (f : StrandGraphs S b c A) (e : b < c) :
    StrandGraphs S l c A where
 graph := extendLeftGraph v f e
 ne := (v.lt.trans e).ne
 continuousOn j := by
   rw [uIcc_of_lt (v.lt.trans e)]
   rw [show (fun x => extendLeftGraph v f e x j) = (fun x => if x < b then v.graph x j else f.graph x j) from (by funext x; unfold extendLeftGraph; split<;>rfl)]
   apply continuousOn_piecewise v.lt.le e.le (fun x => v.graph x j) (fun x => f.graph x j) ?_
     (uIcc_of_lt v.lt ▸ v.continuousOn _) (uIcc_of_lt e ▸ f.continuousOn _)
   exact congrFun (v.sorted_right.eq (f.sorted _ left_mem_uIcc e.ne)) j
 limit_mem i := (stitch_right v f e e.le) ▸ f.limit_mem _
 sorted x p h := by
   rw [uIcc_of_lt (v.lt.trans e)] at p
   rcases le_total x b with m|m
   · rw [stitch_left v f e m]; exact v.sorted_on_Icc ⟨p.1, m⟩
   rw [stitch_right v f e m]; exact f.sorted _ (uIcc_of_lt e ▸ ⟨m, p.2⟩) h

private abbrev extendRightGraph (v : RegularStrip S c r A) (f : StrandGraphs S c b A) (_e : b < c) :
    ℝ→ Fin A.n→TransversePlane :=
  fun x => if c < x then v.graph x else f.graph x

lemma tack_left {x} (v : RegularStrip S c r A) (f : StrandGraphs S c b A) (e : b < c) (d : x ≤ c) :
    extendRightGraph v f e x = f.graph x :=
  ite_eq_right d.not_gt

lemma tack_right {x} (v : RegularStrip S c r A) (f : StrandGraphs S c b A) (e : b < c) (d : c ≤ x) :
    extendRightGraph v f e x = v.graph x := by
 rcases lt_or_eq_of_le d with h|h; exact ite_eq_left h
 subst x; rw[tack_left v f e le_rfl]
 exact (f.sorted _ left_mem_uIcc e.ne').eq (v.sorted_on_Icc (left_mem_Icc.mpr v.lt.le))

private def extendRight (v : RegularStrip S c r A) (f : StrandGraphs S c b A) (e : b < c) :
    StrandGraphs S r b A where
 graph := extendRightGraph v f e
 ne := (e.trans v.lt).ne'
 continuousOn j := by
    rw [uIcc_comm, uIcc_of_lt (e.trans v.lt)]
    let m : extendRightGraph v f e = fun x => if x < c then f.graph x else v.graph x := by
       funext x; by_cases h : x < c
       · rw [tack_left v f e h.le]; exact (ite_eq_left h).symm
       rw [tack_right v f e (le_of_not_gt h)]; exact (ite_eq_right h).symm
    rw [show (fun x=> extendRightGraph v f e x j)=fun x=> if x<c then f.graph x j else v.graph x j from funext fun x=> (congrFun (congrFun m x) j).trans (by split <;> rename_i h <;> simp
      )]
    apply continuousOn_piecewise e.le v.lt.le (fun x => f.graph x j) (fun x => v.graph x j) ?_ (by
       have i := f.continuousOn j; rwa [uIcc_comm c b, uIcc_of_lt e] at i) (uIcc_of_lt v.lt ▸ v.continuousOn _)
    exact congrFun (((v.sorted_on_Icc (left_mem_Icc.mpr v.lt.le)).eq
          (f.sorted _ left_mem_uIcc e.ne')).symm) j
 limit_mem i := (tack_left v f e e.le) ▸ f.limit_mem _
 sorted x p h := by
   rw [uIcc_comm, uIcc_of_lt (e.trans v.lt)] at p
   rcases le_total x c with m|m
   · rw [tack_left v f e m]; exact f.sorted _ (uIcc_comm c b ▸ uIcc_of_lt e ▸ ⟨p.1, m⟩) h
   rw [tack_right v f e m]; exact v.sorted_on_Icc ⟨m, p.2⟩

private def glueRegularStrips (g : RegularStrip S l b A) (v : RegularStrip S b c A) :
    RegularStrip S l c A where
 toStrandGraphs := extendLeft g v.toStrandGraphs v.lt
 lt := g.lt.trans v.lt
 sorted_right := by
   change OrderedFiber S c A (extendLeftGraph g v.toStrandGraphs v.lt c)
   rw [stitch_right _ _ _ v.lt.le]; exact v.sorted_right

private lemma realizesStep {o₁ o₂ p₁ p₂ : ℝ} (s : Step A B) (f : SingularFiber S o₁ c p₁ A B)
    (g : SingularFiber S o₂ c p₂ A B) (h : f.left.graph c = g.left.graph c)
    (k : f.right.graph c = g.right.graph c) (u : RealizesStep s f) :
    RealizesStep s g := by
 cases s with
 | cup => exact ⟨k ▸ u.1,fun j=> by rw [←h, ←k]; exact u.2 j, by rw [←k]; exact u.3, fun x t=> u.4 x (k.symm ▸ t)⟩
 | cap => exact ⟨h ▸ u.1,fun j=> by rw [←h, ←k]; exact u.2 j, by rw [←h]; exact u.3, fun x t=> u.4 x (h.symm ▸ t)⟩
 | cross => exact ⟨h ▸ u.1,h ▸ u.2,fun j=> by rw [←h, ←k]; exact u.3 j, by rw [←h]; exact u.4, by rw [←h]; exact u.5⟩

lemma prepend_regular (v : RegularStrip S l b A) {x : Word A B} (p : ElementaryStrip S b r x) :
    ElementaryStrip S l r x := by
 cases p with
 | regularStrip f=> exact .regularStrip (glueRegularStrips v f)
 | box f u=>
    rename_i c s
    let g :=
      SingularFiber.mk (v.lt.trans f.lower) f.upper (extendLeft v f.left f.lower) f.right f.singular
    refine .box g ?_
    -- Same of h(centre c).
    exact realizesStep _ f g (stitch_right v f.left f.lower f.lower.le).symm rfl u
lemma append_regular (v : RegularStrip S b r B) {x : Word A B} (p : ElementaryStrip S l b x) :
    ElementaryStrip S l r x := by
 cases p with
 | regularStrip f=> exact .regularStrip (glueRegularStrips f v)
 | box f u=>
    let g :=
      SingularFiber.mk f.lower (f.upper.trans v.lt) f.left (extendRight v f.right f.upper)
        f.singular
    exact .box g (realizesStep _ f g rfl (tack_left v f.right f.upper f.upper.le).symm u)

def wordLength : {A B : OrientedBoundary}→Word A B → ℕ
 | _, _, .nil _=>0
 | _,_,.cons _ l=>1+wordLength l

omit S in
lemma wordLength_append {A B C:OrientedBoundary} (f:Word A B)(g:Word B C):wordLength (f.cat g)=wordLength f+wordLength g := by induction f with
 | nil=> simp [wordLength,Word.cat]
 | cons s f ih=> simpa only [wordLength,Word.cat,add_assoc] using congrArg (1+·) (ih g)

lemma elementary_of_short {f : Space→Bool} {L : ℝ} {s} (w : Word A B) (p : ReadsStates S f L r w s)
    (q : wordLength w ≤ 1) :
    ElementaryStrip S L r w := by
 induction p with
 | box p=>exact p
 | @chain A B D l m r x y s t e k ih ig=>
   rw [wordLength_append] at q
   have f := ih (by omega); have v := ig (by omega)
   cases x
   case nil=> cases f with
     | regularStrip z=> exact prepend_regular z v
   case cons s x=>
     cases y
     case nil=>
       rw [Word.cat_nil]; cases v with | regularStrip z=> exact append_regular z f
     case cons s y=> change 1+_+(1+_)≤1 at q; omega

end

lemma elementary_singleton {p : Space→Bool} {s : Step A B} {L : ℝ} {q}
    (h : ReadsStates S p L r (singletonWord s) q) :
    ElementaryStrip S L r (singletonWord s) :=
  elementary_of_short _ h (by simp [singletonWord, wordLength])

end

end OAI.Geometry.Skein.Projection.StrandGluing
