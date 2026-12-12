import OAI.Geometry.Skein.Lee.OrientedDiagrams
import OAI.Geometry.Skein.Projection.Codimension

/-!
Read an oriented curve in order of the first coordinate. At a fold two branches have the same limit,
and at a crossing the two transverse coordinates determine the swap and its sign.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

abbrev TransversePlane := ℝ × ℝ

abbrev Space := ℝ × TransversePlane

structure OrientedCurve where
 support : Set Space
 direction : Space → Option Bool -- None if x tangent.
namespace OrientedCurve

def restrict (S : OrientedCurve) (u : Set ℝ) : Set Space := S.support ∩ Prod.fst ⁻¹' u

def band (S : OrientedCurve) (a b : ℝ) : Set Space := S.restrict (uIcc a b)

def fiber (S:OrientedCurve) (a:ℝ) : Set TransversePlane := {z | (a,z) ∈ S.support}

end OrientedCurve

variable {A B : OrientedBoundary} {a b c : ℝ} {S : OrientedCurve}

structure OrderedFiber (S : OrientedCurve) (a : ℝ) (A : OrientedBoundary)
    (p : Fin A.n→TransversePlane) :
    Prop where
  range_eq_fiber : S.fiber a = range p
  strictMono_y : StrictMono (fun i => (p i).1)
  directions (i : Fin A.n) : S.direction (a, p i) = some (A.directions i)

lemma eq_of_ordered_range {n : ℕ} {p q : Fin n→TransversePlane}
    (f : StrictMono (fun i => (p i).1)) (g : StrictMono (fun i => (q i).1))
    (v : range p = range q) : p = q := by
 have bound {p q : Fin n→TransversePlane} (f : StrictMono (fun i => (p i).1))
     (g : StrictMono (fun i => (q i).1))
    (v : range p = range q) (i) : ∃j, i ≤ j ∧ p i = q j := by
   have b : ∀k, ∃t, q t = p k := fun k => (v ▸ mem_range_self _ : _ ∈ range q)
   choose d h using b
   have y : StrictMono d := fun k l e => g.lt_iff_lt.mp
    (show (q _).1 < _ by rw [h, h]; exact f e)
   exact ⟨_, y.id_le i, (h _).symm⟩
 funext i
 obtain ⟨j, h, e⟩ := bound f g v i
 obtain ⟨l, k, w⟩ := bound g f v.symm j
 have s := f.injective (congrArg Prod.fst (e.trans w))
 rwa [←le_antisymm h (k.trans s.ge)] at e

namespace OrderedFiber
variable {p : Fin A.n→TransversePlane}

lemma eq {q : Fin A.n→TransversePlane} (h : OrderedFiber S a A p) (g : OrderedFiber S a A q) :
    p = q :=
 eq_of_ordered_range h.strictMono_y g.strictMono_y (h.range_eq_fiber.symm.trans g.range_eq_fiber)

lemma boundary_eq {q : Fin B.n→TransversePlane} (h : OrderedFiber S a A p)
    (g : OrderedFiber S a B q) :
    A = B := by
 have inj {q : Fin A.n→TransversePlane} (f : OrderedFiber S a A q) : Function.Injective q :=
   fun _ _ i => f.strictMono_y.injective (congrArg Prod.fst i)
 have n : A.n = B.n := by
   have sub {A B : OrientedBoundary} {p : Fin A.n→TransversePlane} {q : Fin B.n→TransversePlane}
       (h : OrderedFiber S a A p) (g : OrderedFiber S a B q) :
       A.n ≤ B.n := by
     have r : ∀i, ∃j, q j = p i :=
       fun _ => (g.range_eq_fiber ▸ (h.range_eq_fiber ▸ mem_range_self _ : _ ∈ S.fiber a) : _ ∈
           range q)
     choose d u using r
     simpa using Fintype.card_le_of_injective d
       (fun i j e => h.strictMono_y.injective (congrArg Prod.fst ((u i).symm.trans ((congrArg q e).trans (u j)))))
   exact le_antisymm (sub h g) (sub g h)
 clear inj
 obtain ⟨m, x⟩ := A
 obtain ⟨_, y⟩ := B
 cases n
 have k :=
   eq_of_ordered_range h.strictMono_y g.strictMono_y (h.range_eq_fiber.symm.trans g.range_eq_fiber)
 cases k
 exact congrArg _ (show x = y from funext fun _ => Option.some.inj ((h.directions _).symm.trans
       (g.directions _)))

lemma mem (h : OrderedFiber S a A p) (i) : (a, p i) ∈ S.support :=
  show p i ∈ S.fiber a from h.range_eq_fiber ▸ mem_range_self _

end OrderedFiber

def RegularFiber (S : OrientedCurve) (a : ℝ) : Prop := ∃ A p, OrderedFiber S a A p

def orderedPoint (S : OrientedCurve) (a : ℝ) (A : OrientedBoundary) : Fin A.n→TransversePlane :=
  if h : ∃ p, OrderedFiber S a A p then h.choose else 0

lemma OrderedFiber.orderedPoint_eq {p : Fin A.n→TransversePlane} (h : OrderedFiber S a A p) :
    orderedPoint S a A = p := by
  simp only [orderedPoint, dite_eq_left (show ∃p, OrderedFiber S a A p from ⟨_, h⟩)]
  exact OrderedFiber.eq ((show ∃p, OrderedFiber S a A p from ⟨_, h⟩).choose_spec) h

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

variable {A B : OrientedBoundary} {a b c l r : ℝ} {n : ℕ} {S : OrientedCurve}

/-- Regular paths from the outer level to a central level. -/
structure StrandGraphs (S : OrientedCurve) (a c : ℝ) (A : OrientedBoundary) where
 graph : ℝ → Fin A.n→TransversePlane
 ne : a ≠ c
 continuousOn (i) : ContinuousOn (fun x => graph x i) (uIcc a c)
 limit_mem (i) : graph c i ∈ S.fiber c
 sorted (x : ℝ) (h : x ∈ uIcc a c) (e : x ≠ c) : OrderedFiber S x A (graph x)

/-- All regular, including ends. -/
structure RegularStrip (S : OrientedCurve) (l r : ℝ)
    (A : OrientedBoundary) extends StrandGraphs S l r A where
  lt : l < r
  sorted_right : OrderedFiber S r A (graph r)

namespace RegularStrip

lemma sorted_on_Icc (w : RegularStrip S l r A) {x} (h : x ∈ Icc l r) : OrderedFiber S x A (w.graph x) := by
  by_cases e : x = r
  · subst x; exact w.sorted_right
  exact w.sorted _ (uIcc_of_lt w.lt ▸ h) e

end RegularStrip

namespace StrandGraphs

lemma regularStrip (f : StrandGraphs S a c A) (h : l < r)
   (k : Icc l r ⊆ uIcc a c) (p : c ∉ Icc l r) : Nonempty (RegularStrip S l r A) := by
 have g : ∀x ∈ uIcc l r, OrderedFiber S x A (f.graph x) :=
   fun x i => f.sorted _ (k (uIcc_of_lt h ▸ i))
    (fun j => p (by rwa [←j, ←uIcc_of_lt h]))
 exact ⟨⟨⟨f.graph, h.ne, fun i => (f.continuousOn _).mono (by rwa [uIcc_of_lt h]),
   fun i => (g _ right_mem_uIcc).mem i, fun _ q _ => g _ q⟩, h, g _ right_mem_uIcc⟩⟩

def restrict (f : StrandGraphs S a c A) {l} (r : uIcc l c ⊆ uIcc a c) (e : l ≠ c) :
    StrandGraphs S l c A :=
  ⟨f.graph, e, fun i => (f.continuousOn i).mono r, f.limit_mem, fun _ q => f.sorted _ (r q)⟩

lemma exists_approach_filter (e : a ≠ c) :
    ∃ f : Filter ℝ, f.NeBot ∧ f ≤ 𝓝[uIcc a c] c ∧ ∀ᶠ r in f, r ∈ uIcc a c ∧ r ≠ c := by
 have huh : ∀{f : Filter ℝ}, f.NeBot → f ≤ 𝓝 c→ (∀ᶠ r in f, r ∈ uIcc a c ∧ r ≠ c)→ _ :=
   fun {f} h u k => (⟨f, h, le_inf u (le_principal_iff.mpr (k.mono (fun _ x => x.1))), k⟩ :
    ∃ f : Filter ℝ, f.NeBot ∧ f ≤ 𝓝[uIcc a c] c ∧ ∀ᶠ r in f, r ∈ uIcc a c ∧ r ≠ c)
 rcases lt_or_gt_of_ne e with h | h
 · refine huh (nhdsLT_neBot c) nhdsWithin_le_nhds ?_
   filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
   exact fun _ p q => ⟨mem_uIcc.mpr (.inl ⟨q.le, p.le⟩), p.ne⟩
 refine huh (nhdsGT_neBot c) nhdsWithin_le_nhds ?_
 filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
 exact fun _ p q => ⟨mem_uIcc.mpr (.inr ⟨p.le, q.le⟩), p.ne'⟩

lemma limit_eq (f g : StrandGraphs S a c A) : f.graph c = g.graph c := by
 funext i
 obtain ⟨F, n, j, k⟩ := exists_approach_filter f.ne
 exact tendsto_nhds_unique_of_eventuallyEq
   (((f.continuousOn i) _ right_mem_uIcc).mono_left j)
   (((g.continuousOn i) _ right_mem_uIcc).mono_left j) (k.mono fun _ p =>
     congrFun ((f.sorted _ p.1 p.2).eq (g.sorted _ p.1 p.2)) i)

end StrandGraphs

open Lee.Diagram.Position

structure FoldLimits{n : ℕ} (i : Position n) {x y} (f : StrandGraphs S a c ⟨n, x⟩)
    (g : StrandGraphs S b c ⟨n+2, y⟩) :
    Prop where
  fiber_eq_range : S.fiber c = range (g.graph c)
  eq_off_fold (j) : f.graph c j = g.graph c (skipPair i j)
  fold : g.graph c (top i) = g.graph c (bot i)
  unique_pair {j k : Fin (n+2)} (lt : j < k) (h : g.graph c j = g.graph c k) : j = top i ∧ k = bot i

structure CrossingLimits{n : ℕ} (i : Position n) (e : Bool) {x y} (f : StrandGraphs S a c ⟨n+2, x⟩)
    (g : StrandGraphs S b c ⟨n+2, y⟩) :
    Prop where
  fiber_eq_range : S.fiber c = range (f.graph c)
  inj : Function.Injective (f.graph c)
  eq_swap (j) : g.graph c j = f.graph c (Permutation.swap i j)
  eq_y : (f.graph c i.top).1 = (f.graph c i.bot).1
  depth_order : decide ((f.graph c (top i)).2 < (f.graph c (bot i)).2) = e

structure SingularFiber (S : OrientedCurve) (l c r : ℝ) (A B : OrientedBoundary) where
  lower : l < c
  upper : c < r
  left : StrandGraphs S l c A
  right : StrandGraphs S r c B
  singular : ¬ RegularFiber S c

def RealizesStep : Step A B → SingularFiber S l c r A B → Prop
  | .cup i .., k=> FoldLimits i k.left k.right
  | .cap i .., k=> FoldLimits i k.right k.left
  | .cross i e .., k=> CrossingLimits i e k.left k.right

def singletonWord (s : Step A B) : Word A B := .cons s (.nil _)

inductive ElementaryStrip (S : OrientedCurve) (l r : ℝ) : {A B : OrientedBoundary}→Word A B→Prop
 | regularStrip {A:OrientedBoundary} (f:RegularStrip S l r A) : ElementaryStrip S l r (.nil A)
 | box {A B:OrientedBoundary} {c:ℝ} (f:SingularFiber S l c r A B) {s:Step A B} (o:RealizesStep s f) : ElementaryStrip S l r (singletonWord s)

namespace SingularFiber

lemma unique_singular (f : SingularFiber S l c r A B) {v} (h : v ∈ Icc l r) (d:¬RegularFiber S v) :
    v = c := by
 rcases lt_trichotomy v c with k|k|k
 exacts [(d ⟨_, _, f.left.sorted _ (mem_uIcc.mpr (.inl ⟨h.1, k.le⟩)) k.ne⟩).elim, k,
   (d ⟨_, _, f.right.sorted _ (mem_uIcc.mpr (.inr ⟨k.le, h.2⟩)) k.ne'⟩).elim]

end SingularFiber

lemma FoldLimits.eq {i j : Position n} {x y} {f f' : StrandGraphs S a c ⟨n, x⟩}
    {g g' : StrandGraphs S b c ⟨n+2, y⟩}
     (h : FoldLimits i f g) (q : FoldLimits j f' g') : i = j := by
 have e: g.graph c (top j) = g.graph c (bot j) := by rw [g.limit_eq g'];exact q.fold
 have d := h.unique_pair (Fin.lt_def.mpr (Nat.lt_succ_self j.val)) e
 exact Fin.ext (congrArg (Fin.val (n := n+2)) d.1.symm)

lemma CrossingLimits.eq {i j : Position n} {e z : Bool} {x y}
  {f f' : StrandGraphs S a c ⟨n+2, x⟩} {g g' : StrandGraphs S b c ⟨n+2, y⟩}
  (h : CrossingLimits i e f g) (v : CrossingLimits j z f' g') : i = j ∧ e = z := by
 have w: Permutation.swap j i.top=i.bot:= h.inj (by rw [f.limit_eq f',←v.eq_swap,g.limit_eq g' |>.symm,
     h.eq_swap, Permutation.swap_top, f.limit_eq f'])
 have a : i = j := by
    rcases cover j i.top with t|t|⟨d,t⟩
    · exact Fin.ext (congrArg (Fin.val (n := n+2)) t)
    · rw [t, Permutation.swap_bot] at w
      unfold top bot at w t; simp at t w; omega
    rw [t, Permutation.swap_skipPair] at w; exact (top_ne_bot i (t.trans w)).elim
 subst j
 exact ⟨rfl, by rw [←h.depth_order, ←v.depth_order, f.limit_eq f']⟩

lemma RealizesStep.same {s t : Step A B} {f g : SingularFiber S l c r A B} (p : RealizesStep s f)
    (q : RealizesStep t g) :
    s = t := by
 cases s <;> cases t
 · cases FoldLimits.eq p q; rfl
 · cases FoldLimits.eq p q; rfl
 rcases CrossingLimits.eq p q with ⟨rfl, rfl⟩; rfl

namespace ElementaryStrip
variable {x y : Word A B}

lemma eq (p : ElementaryStrip S l r x) (q : ElementaryStrip S l r y) : x = y := by
  cases p with
  | regularStrip f =>
    cases q with
    | regularStrip=> rfl
    | box g _ => exact (g.singular ⟨_,_,f.sorted_on_Icc ⟨g.lower.le,g.upper.le⟩⟩).elim
  | box f u =>
    cases q with
    | regularStrip g=> exact (f.singular ⟨_,_,g.sorted_on_Icc ⟨f.lower.le,f.upper.le⟩⟩).elim
    | box g v =>
      cases f.unique_singular ⟨g.lower.le, g.upper.le⟩ g.singular
      rw [RealizesStep.same u v]

end ElementaryStrip

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

abbrev RanksBy {n} (v : Fin n→ℝ) (r : Permutation n) : Prop := ∀ i j, v i < v j ↔ r i < r j

variable {m n : ℕ}

lemma exists_rank {v : Fin n→ℝ} (h : Function.Injective v) : ∃r, RanksBy v r := by
 let e := (Finset.univ.image v).orderIsoOfFin
    (k := n) (by rw [Finset.card_image_of_injOn h.injOn];simp)
 let p i :=
   (⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : (Finset.univ.image v : Finset _))
 exact ⟨Equiv.ofBijective (e.symm ∘ p) ((Finite.injective_iff_bijective).mp
   (fun _ _ g => h (congrArg Subtype.val (e.symm.injective g)))), fun i j => (show p i < p j ↔ _ from e.symm.lt_iff_lt.symm)⟩

private lemma eq_of_range_order {v q : Fin m→Fin n} {p : Permutation m}
   (r : range v = range q)
   (h : ∀i j, p i < p j ↔ v i < v j)
   (g : ∀i j, p i < p j ↔ q i < q j) : v = q := by
 have b : {v q : Fin m→Fin n}→ range v = range q → (∀ i j, p i < p j ↔ v i < v j) →
     (∀ i j, p i < p j ↔ q i < q j) → ∀ i, v i ≥ q i := by
   intro v q r u t
   have j : ∀i, ∃k, q k = v i := fun _ => (r ▸ mem_range_self _ : _ ∈ range q)
   choose d y using j
   have l : StrictMono (p∘d∘p.symm) := by
     intro i j e
     dsimp only [Function.comp_apply]
     rw [t, y, y, ←u]
     simpa using e
   intro i
   by_contra! e
   have w := l.id_le (p i)
   simp only [id_eq, Function.comp_apply, p.symm_apply_apply] at w
   exact w.not_gt ((t _ _).mpr ((y _).symm ▸ e))
 exact funext fun i => le_antisymm (b r.symm g h i) (b r h g i)

lemma ranksBy_eq {p q : Permutation n} (h : ∀i j, p i < p j ↔ q i < q j) : p = q := by
 ext1
 have g := eq_of_range_order (p.surjective.range_eq.trans q.surjective.range_eq.symm)
   (p := p) (fun _ _ => Iff.rfl) h
 apply congrFun g

open Lee.Diagram.Position

lemma concatState_insert (p : Permutation n) (q : Permutation (n+2)) (i : Position n)
    (h : ∀a b, p a < p b ↔ q (skipPair i a) < q (skipPair i b))
    (g : ∀a, q (top i) < q (skipPair i a) ↔ q (bot i) < q (skipPair i a)) :
    ∃k, Permutation.ExtendsAcrossPair i k p q := by
 have d : ∀x ≠ q (top i), x ≠ q (bot i)→ (q (top i) < x ↔ q (bot i) < x) := by
    intro x r t; obtain ⟨a, rfl⟩ := q.surjective x
    obtain rfl|rfl|⟨b,rfl⟩:=cover i a
    exacts [(r rfl).elim, (t rfl).elim, g b]
 let a := (q (top i)).val
 let b := (q (bot i)).val
 have l : a ≠ b := fun h => top_ne_bot i (q.injective (Fin.ext h))
 let k : Position n := ⟨min a b, by dsimp only [a, b] at *;omega⟩
 have e : max a b = min a b+1 := by
   have w := d (bot k)
   have w' :=
      (fun (v : min a b+1 ≠ a) (u : min a b+1 ≠ b) =>
         (w (fun e => v (congrArg Fin.val e)) (fun e => u (congrArg Fin.val e)) : a < min a b+1 ↔ b < min a b+1))
   suffices ∀ (a b : ℕ), a ≠ b →
     (min a b+1 ≠ a→min a b+1 ≠ b→ (a < min a b+1 ↔ b < min a b+1)) →
     max a b = min a b+1 from this a b l w'
   clear * -
   intro a b l w
   by_contra z
   have t := w (by omega) (by omega)
   omega
 have u : (q (top i) = top k ∧ q (bot i) = bot k) ∨
   (q (top i) = bot k ∧ q (bot i) = top k) := by
     simp only [a, b, top, bot, k, Fin.ext_iff] at *;omega
 refine ⟨k, ?_⟩
 suffices q∘skipPair i = skipPair k∘p from fun z => congrFun this z
 apply eq_of_range_order _ h
 · intro a b; simp only [skipPair, Fin.lt_def, Function.comp_apply, k]; split_ifs<;>omega
 rw [Function.Surjective.range_comp p.surjective]
 ext y; constructor
 · rintro ⟨x, rfl⟩
   have a := q.injective.ne (not_top i x); have b := q.injective.ne (not_bot i x)
   obtain r|r|⟨z,r⟩:=cover k (q (skipPair i x))
   · grind
   · grind
   exact ⟨_, r.symm⟩
 rintro ⟨z, rfl⟩
 have a := not_top k z; have b := not_bot k z
 obtain ⟨x, h⟩ := q.surjective (skipPair k z)
 obtain rfl|rfl|⟨z,rfl⟩:=cover i x
 · grind
 · grind
 exact ⟨_, h⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

def shearedDepth (h : ℝ) (p : TransversePlane) : ℝ := p.1*h+p.2

lemma continuous_shearedDepth (h : ℝ) : Continuous (shearedDepth h) :=
  (continuous_fst.mul continuous_const).add continuous_snd

variable {A B : OrientedBoundary} {a b c l r h : ℝ} {S : OrientedCurve} {n : ℕ}

def DistinctDepth (S : OrientedCurve) (h : ℝ) (x : ℝ) := InjOn (shearedDepth h) (S.fiber x)

def DepthOrder (S : OrientedCurve) (h a : ℝ) {A : OrientedBoundary} (p : Permutation A.n) :=
    RanksBy (fun i => shearedDepth h (orderedPoint S a A i)) p

lemma exists_depth_order {g} (s : OrderedFiber S a A g) (m : DistinctDepth S h a) :
    ∃ p : Permutation A.n, DepthOrder S h a (A := A) p := by
  unfold DepthOrder; rw [s.orderedPoint_eq]; exact exists_rank fun i j e =>
    s.strictMono_y.injective (congrArg Prod.fst (m (s.mem _) (s.mem _) e))

lemma StrandGraphs.at_c (f : StrandGraphs S a c A) (d : Permutation A.n)
   (m : ∀x ∈ uIcc a c, DistinctDepth S h x) (n : DepthOrder S h a (A := A) d)
   (i j) (o : f.graph c i ≠ f.graph c j) :
   shearedDepth h (f.graph c i) < shearedDepth h (f.graph c j) ↔ d i < d j := by
 unfold DepthOrder at n; rw [(f.sorted _ left_mem_uIcc f.ne).orderedPoint_eq] at n
 rw [←n i j]
 by_contra k
 apply o
 obtain ⟨w, u, t⟩ := intermediate_value_uIcc
    (((continuous_shearedDepth h).comp_continuousOn (f.continuousOn i)).sub
      ((continuous_shearedDepth h).comp_continuousOn (f.continuousOn j)))

      (mem_uIcc (a := (0 : ℝ))|>.mpr (by simp only [Pi.sub_apply, Function.comp_apply, sub_nonpos, sub_nonneg]; push Not at k; grind))
 have b := sub_eq_zero.mp t
 by_cases e : w = c
 · subst w; exact m _ u (f.limit_mem _) (f.limit_mem _) b
 have s := f.sorted _ u e
 rw [s.strictMono_y.injective (congrArg Prod.fst (m _ u (s.mem _) (s.mem _) b))]

open Lee.Diagram.Position

lemma FoldLimits.distinctDepth {i : Position n} {x y} {f : StrandGraphs S a c ⟨n, x⟩}
    {g : StrandGraphs S b c ⟨n+2, y⟩}
  (u : FoldLimits i f g) (v : ∀x ∈ uIcc a c, DistinctDepth S h x) (w : ∀x ∈ uIcc b c,
      DistinctDepth S h x)
  {p d} (l : DepthOrder S h a (A := ⟨n, x⟩) p) (r : DepthOrder S h b (A := ⟨n+2, y⟩) d) : ∃j,
    Permutation.ExtendsAcrossPair i j p d := by
 have jk :
     {j k : Fin (n+2)}→j ≠ k→(j = i.top→k ≠ i.bot) →(j = i.bot→k ≠ i.top)→ g.graph c j ≠
       g.graph c k := by
   intro j k e y z h
   rcases lt_or_gt_of_ne e with m|m
   exacts [y (u.unique_pair m h).1 (u.unique_pair m h).2, z (u.unique_pair m h.symm).2 (u.unique_pair m h.symm).1]
 apply concatState_insert
 · intro a b
   by_cases e : a = b
   · simp [e]
   have t := jk (fun j => e (Position.injective i j)) (fun r => (not_top _ _ r).elim)
      (fun r => (not_bot _ _ r).elim)
   have s:f.graph c a≠f.graph c b:= by rw [u.eq_off_fold,u.eq_off_fold]; exact t
   rw [←f.at_c p v l a b s, u.eq_off_fold, u.eq_off_fold, g.at_c d w r _ _ t]
 intro a
 rw [←g.at_c d w r _ _ (jk (not_top i a).symm (fun _ => not_bot i a) (fun _ => not_top i a)),
      u.fold, g.at_c d w r _ _ (jk (not_bot i a).symm (fun _ => not_bot i a) (fun _ => not_top i a))]

lemma CrossingLimits.distinctDepth {i : Position n} {x y} {f : StrandGraphs S a c ⟨n+2, x⟩}
    {g : StrandGraphs S b c ⟨n+2, y⟩} {e}
  (u : CrossingLimits i e f g) (v : ∀x ∈ uIcc a c, DistinctDepth S h x) (w : ∀x ∈ uIcc b c,
      DistinctDepth S h x)
  {p d} (l : DepthOrder S h a (A := ⟨_, x⟩) p) (r : DepthOrder S h b (A := ⟨_, y⟩) d) :
  d = p.swapAt i ∧ p.increasing i = e := by
 constructor
 · refine ranksBy_eq fun j k => ?_
   by_cases e : j = k
   · simp [e]
   have m := u.inj.ne ((Permutation.swap i).injective.ne e)
   have d:g.graph c j≠g.graph c k:= by rw [u.eq_swap,u.eq_swap]; exact m
   rw [←g.at_c _ w r _ _ d, u.eq_swap, u.eq_swap, f.at_c p v l _ _ m]
   rfl
 rw [←u.depth_order]
 have m := f.at_c _ v l _ _ (u.inj.ne (top_ne_bot i))
 simp [shearedDepth, u.eq_y] at m
 unfold Permutation.increasing; simp [m]

variable {x : Word A B}

lemma ElementaryStrip.depth_order (m : ElementaryStrip S l r x) (b : ∀j ∈ Icc l r,
      DistinctDepth S h j) {p d}
  (u : DepthOrder S h l (A := A) p) (v : DepthOrder S h r (A := B) d) :
    x.CompatiblePermutations p d := by
  cases m with
  | regularStrip f =>
    refine ranksBy_eq fun i j => ?_
    by_cases e : i = j
    · simp [e]
    have y : Function.Injective (f.graph r) :=
      fun _ _ t => f.sorted_right.strictMono_y.injective (congrArg Prod.fst t)
    rw [←f.at_c _ (uIcc_of_lt f.lt ▸ b) u i j (y.ne e)]
    unfold DepthOrder at v; rw [f.sorted_right.orderedPoint_eq] at v
    exact v _ _
  | @box _ c f s o =>
    refine ⟨_, ?_, rfl⟩
    have i:∀j∈uIcc l c,DistinctDepth S h j:=by rw [uIcc_of_lt f.lower]; exact fun j y=> b _ ⟨y.1,le_trans y.2 f.upper.le⟩
    have k:∀j∈uIcc r c,DistinctDepth S h j:=by rw [uIcc_comm,uIcc_of_lt f.upper]; exact fun _ y=> b _ ⟨le_trans f.lower.le y.1,y.2⟩
    cases s
    exacts [FoldLimits.distinctDepth o i k u v, FoldLimits.distinctDepth o k i v u, CrossingLimits.distinctDepth o i k u v]

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

/-- Wedge determinant of two conormal columns. -/
def det (u v : TransversePlane) := u.1 * v.2 - u.2 * v.1

abbrev Frame := Space→L[ℝ] TransversePlane

def e₁ : Space := (1, 0)

def e₂ : Space := (0, 1, 0)

def e₃ : Space := (0, 0, 1)

def vx (f : Frame) : ℝ := det (f e₂) (f e₃)

def vy (f : Frame) : ℝ := det (f e₃) (f e₁)

def vz (f : Frame) : ℝ := det (f e₁) (f e₂)
/-- A spanning vector of the oriented tangent when the conormal has full rank. -/
def tangent (f : Frame) : Space := (vx f, vy f, vz f)

lemma expand_frame (M : Frame) (p : Space) :
  M p = p.1 • M e₁ + p.2.1 • M e₂ + p.2.2 • M e₃ := by
 have : p.1 • e₁ + p.2.1 • e₂ + p.2.2 • e₃=p:=by simp [e₁,e₂,e₃,Prod.smul_mk, show (0:TransversePlane)=(0,0) from rfl]
 rw [←map_smul, ←map_smul, ←map_smul, ←map_add, ←map_add, this]

lemma tangent_mem_ker (f : Frame) : f (tangent f) = 0 := by
 rw [expand_frame]
 ext <;> simp [tangent, vx, vy, vz, det] <;> ring

lemma ker_vector_parallel {f : Frame} {w : Space} (z : f w = 0) (m : Space→L[ℝ] ℝ) :
    m (tangent f) • w = m w • tangent f := by
 have t (p : Space) : m p = p.1*m e₁+p.2.1*m e₂+p.2.2*m e₃ := by
    conv => lhs; arg 2; rw [←show p.1 • e₁ + p.2.1 • e₂ + p.2.2 • e₃ = p from by ext <;> simp [e₁, e₂, e₃]]
    simp
 have a (u) : det (f w) u=0:=by simp [z,det]

 have b := a (f e₁)
 have c := a (f e₂)
 have d := a (f e₃)
 rw [expand_frame f w] at b c d
 simp [det] at b c d
 rw [t, t w]
 ext <;> simp [tangent, vx, vy, vz, det]

 linear_combination m e₃*c-m e₂*d
 linear_combination m e₁*d-m e₃*b
 linear_combination m e₂*b-m e₁*c

def signOption (c : ℝ) : Option Bool := if c = 0 then none else some (decide (0 < c))

/-- Raw geometric link. -/
structure FramedCurve where
  support : Set Space
  conormal : Space → Frame

namespace FramedCurve
variable (L : FramedCurve)

def curve (L : FramedCurve) : OrientedCurve where
 support := L.support
 direction w := signOption (vx (L.conormal w))

abbrev fiber (a : ℝ) : Set TransversePlane := L.curve.fiber a

def transverse (L : FramedCurve) (a : ℝ) := ∀v ∈ L.fiber a, vx (L.conormal (a, v)) ≠ 0

def separated (L : FramedCurve) (a : ℝ) := InjOn Prod.fst (L.fiber a)

/-- Vertical tangency is isolated of first order. -/
def simpleFold (L : FramedCurve) (p : Space) := ∃ m : Space→ℝ, DifferentiableAt ℝ m p ∧
  (∀ᶠ w in 𝓝 p, w ∈ L.support → m w = vx (L.conormal w)) ∧ fderiv ℝ m p (tangent (L.conormal p)) ≠ 0

def slope (L : FramedCurve) (p : Space) : ℝ := vy (L.conormal p) / vx (L.conormal p)

/-- At a line of constant x, Morse turns with nonvertical tangents, transverse crossings, no two
events simultaneous. -/
structure GenericAt (L : FramedCurve) (a : ℝ) : Prop where
  fold (v : TransversePlane) (h : v ∈ L.fiber a) (t : vx (L.conormal (a, v)) = 0) :
    vy (L.conormal (a, v)) ≠ 0 ∧ L.simpleFold (a, v) ∧
     (∀w ∈ L.fiber a, w ≠ v→ vx (L.conormal (a, w)) ≠ 0) ∧ L.separated a

  crossing (v w : TransversePlane) (h : v ∈ L.fiber a) (s : w ∈ L.fiber a) (n : v ≠ w)
      (g : v.1 = w.1) :
    L.slope (a, v) ≠ L.slope (a, w) ∧
      ∀u ∈ L.fiber a, u ≠ v→u ≠ w→ ∀t ∈ L.fiber a, t ≠ u→t.1 ≠ u.1

lemma generic_of_regular (a) (C : L.transverse a) (D : L.separated a) : GenericAt L a where
  fold v m s := ((C v m) s).elim
  crossing _ _ g k d w := (d (D g k w)).elim

end FramedCurve

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] (σ : J→FramedCurve)

/-- Smooth conormal data near a point, not requiring geometric regularity. -/
def exists_localParametrization (j : J) (w : Space) :=
  ∃ f : J×Space → TransversePlane, SmoothNear f (j, w) ∧
   (∀ᶠ z in 𝓝 (j, w), z.2 ∈ (σ z.1).support ↔ f z = 0) ∧
   ∀ᶠ z in 𝓝 (j, w), z.2 ∈ (σ z.1).support → fiberDeriv f z = (σ z.1).conormal z.2

lemma vx_contDiff {f : J → Frame} {n : ℕ∞ω} {j : J} (h : ContDiffAt ℝ n f j) :
    ContDiffAt ℝ n (fun t => vx (f t)) j := by
 unfold vx det; fun_prop

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection.VerticalJuxtaposition

open scoped Classical ContDiff _root_.Topology
noncomputable section

open Set Filter Lee.BasedTangle Lee.Diagram FramedCurve

variable {W Z Y : FramedCurve} {t l r x q : ℝ}

structure SeparatedUnion (Y W Z : FramedCurve) : Prop where
 support_eq : Y.support = W.support ∪ Z.support
 left_conormal : EqOn Y.conormal W.conormal W.support
 right_conormal : EqOn Y.conormal Z.conormal Z.support
 locally_disjoint_left : ∀ (v : Space), v ∈ W.support→ ∀ᶠ w in 𝓝 v, w ∉ Z.support
 locally_disjoint_right : ∀ (v : Space), v ∈ Z.support→ ∀ᶠ w in 𝓝 v, w ∉ W.support
 distinct_y (x : ℝ) (v w : TransversePlane) : v ∈ W.fiber x→ w ∈ Z.fiber x→v.1 ≠ w.1

namespace SeparatedUnion
variable (u : SeparatedUnion Y W Z)
include u
theorem symm : SeparatedUnion Y Z W where
 support_eq := u.support_eq.trans (union_comm ..)
 left_conormal := u.right_conormal
 right_conormal := u.left_conormal
 locally_disjoint_left := u.locally_disjoint_right
 locally_disjoint_right := u.locally_disjoint_left
 distinct_y _ _ _ h k := (u.distinct_y _ _ _ k h).symm

lemma fiber_union (x : ℝ) : Y.fiber x = W.fiber x ∪ Z.fiber x := by
 ext v; change _ ∈ Y.support ↔ _ ∈ W.support ∨ _ ∈ Z.support; rw [u.support_eq]; rfl

private lemma mem_left {v p : TransversePlane} (_h : v ∈ Y.fiber x) (e : v ∈ W.fiber x)
    (i : p ∈ Y.fiber x) (k : v.1 = p.1) :
    p ∈ W.fiber x := by
 rcases (u.fiber_union x ▸ i : p ∈ W.fiber x ∪ Z.fiber x) with t|t
 exact t
 exact ((u.distinct_y x v p e t) k).elim

lemma same_side {U V : TransversePlane} (i : U ∈ Y.fiber x) (j : V ∈ Y.fiber x) (k : U.1 = V.1) :
    U ∈ W.fiber x ∧ V ∈ W.fiber x ∨ U ∈ Z.fiber x ∧ V ∈ Z.fiber x := by
 rcases (u.fiber_union x ▸ i : U ∈ W.fiber x ∪ Z.fiber x) with v|v
 exact Or.inl ⟨v, u.mem_left i v j k⟩
 exact Or.inr ⟨v, u.symm.mem_left i v j k⟩

lemma separated (d : W.separated x) (e : Z.separated x) : Y.separated x := by
 intro p hp q hq k
 rcases u.same_side hp hq k with ⟨a,b⟩|⟨a,b⟩
 exact d a b k
 exact e a b k

lemma simpleFold {p : Space} (d : W.simpleFold p) (e : p ∈ W.support) : Y.simpleFold p := by
 rcases d with ⟨v, l, s, h⟩
 refine ⟨v, l, ?_, ?_⟩
 · filter_upwards [s, u.locally_disjoint_left _ e] with q a b t
   have p : q ∈ W.support := (u.support_eq ▸ t : q ∈ W.support∪Z.support).resolve_right b
   rw [u.left_conormal p]; exact a p
 rw [u.left_conormal e]; exact h

lemma generic_of_left (i : W.GenericAt x) (j : Z.transverse x ∧ Z.separated x) : Y.GenericAt x := by
 obtain ⟨hr, hl⟩ := j
 refine ⟨?_, ?_⟩
 · intro v h k
   have p : v ∈ W.fiber x := by
     refine (u.fiber_union x ▸ h : v ∈ _∪Z.fiber x).resolve_right ?_
     exact fun d => hr v d ((u.right_conormal (show _ from d)) ▸ k)
   obtain ⟨l, d, f, g⟩ := i.fold v p ((u.left_conormal (show _ from p)) ▸ k)
   refine ⟨?_ , u.simpleFold d p, ?_, u.separated g hl⟩
   · rw [u.left_conormal (show _ from p)]; exact l
   intro w a b
   rcases (u.fiber_union x ▸ a : w ∈ W.fiber x ∪ Z.fiber x) with a|a
   · rw [u.left_conormal (show _ from a)]; exact f w a b
   rw [u.right_conormal (show _ from a)]; exact hr w a
 intro v w a b c k
 obtain ⟨d, e⟩ := (u.same_side a b k).resolve_right (fun h => c (hl h.1 h.2 k))
 obtain ⟨H, U⟩ := i.crossing v w d e c k
 unfold FramedCurve.slope
 rw [u.left_conormal (show (x, v) ∈ W.support from d), u.left_conormal (show (x, w) ∈
       W.support from e)]
 refine ⟨H, fun x' P v w t I W => ?_⟩
 by_contra eq
 rcases u.same_side P I eq.symm with ⟨P,I⟩|⟨P,I⟩
 exact (U _ P v w t I W) eq
 exact W (hl I P eq)

end SeparatedUnion

end

end OAI.Geometry.Skein.Projection.VerticalJuxtaposition
