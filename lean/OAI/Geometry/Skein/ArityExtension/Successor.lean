import OAI.Geometry.Skein.ArityExtension.SeparatingCuts

/-!
Cutting around the first two slots extends an evaluation by one arity. Independence of the cut and a
signed interchange law give the extension from two slots to three.
-/

/-! ## Two first slots suffice, no arc choices in the expansion -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {f a b : AmbientBall S} {L A B : FramedLink} {F : BallFilling f L}
  {r k l : List (SeparatingCut.Slot S)}

variable {N : ℕ} (P : TruncatedEvaluation S N)

lemma cutMap_eq_comp (ba : a.body ⊆ b.inside)
    (v : SubballCut F (r++k) l b B) (u : SubballCut F r (k++l) a A)
    (i : k.length+1+l.length ≤ N) :
    P.cutMap u = (P.cutMap v).comp (P.cutMap (restrictCut ba v u)) := by
  refine fiber_linearMap_ext fun j x => ?_
  rw [LinearMap.comp_apply, LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
  let z := cutAfterCollapse ba v u x
  have y : P.cutMap z = P.cutMap v := fiber_linearMap_ext fun _ _ => by
    unfold z; rw [LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion, collapse_cutAfterCollapse ba v u]
  rw [P.eval_cut z (List.length_cons .. ▸ i) (by omega), y, inner_cutAfterCollapse ba v u]

lemma evalCut_nested (ba : a.body ⊆ b.inside)
    (v : SubballCut F (r++k) l b B) (u : SubballCut F r (k++l) a A)
    (i : r.length+k.length ≤ N)
    (j : k.length+1+l.length ≤ N) :
    evalCut P.toLinearEvaluation u = evalCut P.toLinearEvaluation v := by
  rw [evalCut, evalCut, cutMap_eq_comp P ba v u j, LinearMap.comp_apply, P.eval_cut (restrictCut ba v u) i (by omega)]; rfl

variable {s t : SeparatingCut.Slot S}

lemma evalCut_nested_pair (ba : a.body ⊆ b.inside)
    (v : SubballCut F [s, t] l b B) (u : SubballCut F [s, t] l a A)
    (i : 2 ≤ N) (j : 1+l.length ≤ N) :
    evalCut P.toLinearEvaluation u = evalCut P.toLinearEvaluation v :=
  evalCut_nested (r := [s, t]) (k := []) P ba v u i j

theorem evalCut_independent (v : SubballCut F [s, t] l b B) (u : SubballCut F [s, t] l a A)
    (i : 2 ≤ N) (j : 1+l.length ≤ N) :
    evalCut P.toLinearEvaluation u = evalCut P.toLinearEvaluation v := by
  obtain ⟨_, _, _, _, _, _, p, q, r, w, z, h, d⟩ := exists_common_cut_refinement u v
  rw [←evalCut_nested_pair P w u p i j, ←evalCut_nested_pair P z v q i j,
      evalCut_nested_pair P h r p i j, evalCut_nested_pair P d r q i j]

namespace Successor

def IsPairCutValue (F : BallFilling f L) (x : Fiber S.ballData L) :=
  ∃ (a : AmbientBall S) (A : FramedLink) (s t : SeparatingCut.Slot S)
    (l : List (SeparatingCut.Slot S)) (v : SubballCut F [s, t] l a A), x =
    evalCut P.toLinearEvaluation v

open Classical in
noncomputable def eval : Evaluation S :=
  fun {_ _} F =>
    if _i : F.slots.length = N+1 then
      if p : ∃ x, IsPairCutValue P F x then p.choose else 0
    else P.eval F

variable (n : 2 ≤ N)

include n in
lemma eval_eq_pairCut (v : SubballCut F [s, t] l b B) (j : 1+l.length ≤ N) :
    eval P F = evalCut P.toLinearEvaluation v := by
  unfold eval; split
  · let p : ∃ x, IsPairCutValue P F x := ⟨_, _, _, _, _, _, v, rfl⟩
    rw [dite_eq_left p]
    obtain ⟨a, A, x, y, k, u, h⟩ := p.choose_spec
    obtain ⟨rfl, rfl, rfl⟩ :=
      (show s = x ∧ t = y ∧ l = k by simpa using v.slots_eq.symm.trans u.slots_eq)
    exact h.trans (evalCut_independent P v u n j)
  rename_i h
  rw [v.slots_eq] at h
  exact P.eval_cut v (by simp at *;omega) ((Nat.add_comm ..) ▸ j)

lemma eval_of_ne_succ (i : F.slots.length ≠ N+1) : eval P F = P.eval F := by
  unfold eval; rw [dite_eq_right i]

lemma eval_of_le (i : F.slots.length ≤ N) : eval P F = P.eval F := eval_of_ne_succ P (by omega)

end Successor

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

private lemma forall₂_split_pair {α β} {R : α→β→Prop} {l : List α} {s t : α} {q : List β}
    (p : List.Forall₂ R ([s, t]++l) q) : ∃ x y r, q=[x, y]++r ∧
        List.Forall₂ R [s, t] [x, y] ∧ List.Forall₂ R l r := by
  obtain _|⟨w,u⟩:=p
  obtain _|⟨z,v⟩:=u
  exact ⟨_, _, _, rfl, .cons w (.cons z .nil), v⟩

variable {f dest : AmbientBall S} {L : FramedLink} {F : BallFilling f L}
    {N : ℕ} (P : TruncatedEvaluation S N) (n : 2 ≤ N)

include n in
lemma exists_first_pair (i : F.slots.length = N+1) :
    ∃ s t l, F.slots=[s, t]++l ∧ 1+l.length = N := by
  rcases e:F.slots with _|⟨s,_|⟨t,l⟩⟩ <;> rw [e] at i <;> simp at i <;> try omega
  exact ⟨_, _, _, rfl, by omega⟩

open Successor

include n in
lemma nextEval_transport {G : BallFilling dest L} (c : FillingTransport F G) :
    eval P F = eval P G := by
  by_cases j : F.slots.length = N+1; swap
  · rw [eval_of_ne_succ P j, eval_of_ne_succ P
        (mt (Eq.trans (List.Forall₂.length_eq c.transports_slots)) j)]
    exact P.eval_transport c

  obtain ⟨s, t, l, e, h⟩ := exists_first_pair n j
  obtain ⟨a, A, v⟩ := exists_cut_prefix e
  obtain ⟨x, y, r, o, k, m⟩ := forall₂_split_pair (e ▸ c.transports_slots)
  let w := c.pushCut v o k m
  have y : P.cutMap v = P.cutMap w :=
    fiber_linearMap_ext fun _ _ => by
      rw [LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
      exact P.eval_transport (c.collapse v m w ..)
  rw [eval_eq_pairCut P n v h.le, eval_eq_pairCut P n w (by rw [←m.length_eq]; exact h.le),
    evalCut, evalCut, y, P.eval_transport (c.inner v k w)]

variable {r r' l l' : List (SeparatingCut.Slot S)} {G : BallFilling f L} {a : AmbientBall S}
  {A : FramedLink}
    (v : SubballCut F r l a A) (p : F.Reparametrization G)
    (u : G.slots = r'++l')
    (g : List.Forall₂ SeparatingCut.Slot.Reparam r r')
    (q : List.Forall₂ SeparatingCut.Slot.Reparam l l')

private lemma bodies_reparam (s : List.Forall₂ SeparatingCut.Slot.Reparam l l') :
    bodies l = bodies l' := by
  induction s with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_, i, -⟩ := h
    rw [bodies_cons, bodies_cons, i.body, ih]

include v p u g q in
lemma reparamCut : SubballCut G r' l' a A where
  ball_subset := v.ball_subset
  slots_eq := u
  inside_subset := bodies_reparam g ▸ v.inside_subset
  outside_disjoint := bodies_reparam q ▸ v.outside_disjoint
  matches_link x i := by
    refine EventuallyEq.trans ?_ (v.matches_link x i)
    have b : x ∉ bodies F.slots := by
      rw [v.slots_eq, bodies_append];exact fun y => y.elim
        (fun r => Set.disjoint_left.mp a.inside_disj_boundary (v.inside_subset r) i)
        (Set.disjoint_left.mp v.outside_disjoint (a.boundary_sub i))
    filter_upwards [f.inside_open.mem_nhds (v.ball_subset (a.boundary_sub i)),
      (bodies_closed _).isOpen_compl.mem_nhds b] with y m t
    exact (p.frame ⟨f.inside_sub m, mt (fun i => holes_subset _ i) t⟩).symm

include p g q in
private lemma evalCut_reparam (w : SubballCut G r' l' a A) :
    evalCut P.toLinearEvaluation v = evalCut P.toLinearEvaluation w := by
  have b : v.inner.Reparametrization w.inner := by
    refine ⟨g, fun x t => p.frame ⟨f.inside_sub (v.ball_subset t.1), ?_⟩⟩
    rw [v.slots_eq, holes_append]
    exact fun i => i.elim t.2 (mt (fun h => holes_subset l h)
      (disjoint_left.mp v.outside_disjoint t.1))
  have t : P.cutMap v = P.cutMap w := by
    refine fiber_linearMap_ext fun j z => ?_

    rw [LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
    apply P.eval_reparam; refine ⟨.cons (_root_.refl _) q, fun x h => ?_⟩
    have m : x ∉ a.inside∪holes l :=
      (holes_cons l (Slot.mk a A j z)) ▸ h.2
    have i := mt Or.inl m
    rw [(v.frame_collapse_outside j z i).self_of_nhds,
        (w.frame_collapse_outside j z i).self_of_nhds]
    apply p.frame; refine ⟨h.1, ?_⟩
    rw [v.slots_eq, holes_append]
    exact mt (fun t => union_subset_union_left _ ((holes_subset r).trans v.inside_subset) t) m
  rw [evalCut, evalCut, t, P.eval_reparam b]

include p n in
lemma nextEval_reparam : eval P F = eval P G := by
  by_cases j : F.slots.length = N+1;swap
  · rw [eval_of_ne_succ P j, eval_of_ne_succ P (mt (Eq.trans p.slots.length_eq) j)]; exact P.eval_reparam p
  obtain ⟨s, t, d, e, h⟩ := exists_first_pair n j
  obtain ⟨_, _, v⟩ := exists_cut_prefix e
  obtain ⟨x, y, l, o, b, k⟩ := forall₂_split_pair (e ▸ p.slots)
  let w := reparamCut v p o b k
  rw [eval_eq_pairCut P n v h.le, eval_eq_pairCut P n w (by rw [←k.length_eq]; exact h.le)]
  exact evalCut_reparam P v p b k w

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {f a b : AmbientBall S} {L A B : FramedLink} {F G J : BallFilling f L}
    {r r' k l l' : List (SeparatingCut.Slot S)}
variable {N : ℕ} (P : TruncatedEvaluation S N) (n : 2 ≤ N)
namespace Successor

include n in
lemma eval_eq_cut_of_ge_two (v : SubballCut F r l b B) (h : 2 ≤ r.length) (i : r.length ≤ N)
    (j : r.length+l.length ≤ N+1) :
    eval P F = evalCut P.toLinearEvaluation v := by
  rcases r with _|⟨s,_|⟨t,k⟩⟩ <;> simp only [List.length_cons,List.length_nil] at h i j
  any_goals omega
  obtain ⟨_, _, e⟩ := exists_cut_prefix (r := [s, t]) (F := v.inner) (l := k) rfl
  let u := extendCut (r := [s, t]) (k := k) v e
  rw [eval_eq_pairCut P n u (by simp;omega)]
  exact evalCut_nested (r := [s, t]) (k := k) P e.ball_subset v u (by simp;omega) (by omega)

variable (v : SubballCut F r l a A) (s : F.sheet = G.sheet)

include v s in
lemma replaceSlots (x : G.slots = r'++l') (y : bodies r = bodies r') (z : bodies l = bodies l') :
    SubballCut G r' l' a A where
  ball_subset := v.ball_subset
  slots_eq := x
  inside_subset := y ▸ v.inside_subset
  outside_disjoint := z ▸ v.outside_disjoint
  matches_link := by unfold Filling.frame;rw [←s];exact v.matches_link

include s in
lemma cutMap_congr (w : SubballCut G r' l a A) : P.cutMap v = P.cutMap w := by
  refine fiber_linearMap_ext fun j x => ?_
  have y : v.collapse j x = w.collapse j x :=
    Filling.ext rfl (v.sheet_collapse_congr j x s)
  rw [LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion, y]

variable {u m : List (SeparatingCut.Slot S)}

include n in
lemma linear_first (a : AmbientBall S) (A : FramedLink) (j : Bidegree)
    (x y : S.ballData.Label A j) (c d : ℂ)
    (i : F.slots = ⟨a, A, j, c • x + d • y⟩ :: m)
    (t : G.slots = ⟨a, A, j, x⟩ :: m)
    (u' : J.slots = ⟨a, A, j, y⟩ :: m)
    (e : F.sheet = G.sheet) (h : F.sheet = J.sheet) :
    eval P F = c • eval P G+d • eval P J := by
  by_cases q : m.length = N; swap
  · rw [eval_of_ne_succ P (by simp [i, q]), eval_of_ne_succ P (by simp [t, q]),
        eval_of_ne_succ P (by simp [u', q])]
    exact P.linear_first a A j x y c d i t u' e h
  rcases m with _|⟨z,l⟩
  · simp at q; omega
  have k:1+l.length≤N := by simp at q; omega
  obtain ⟨_, _, p⟩ := exists_cut_prefix (r := [⟨a, A, j, c • x + d • y⟩, z]) (l := l) i

  let p' := replaceSlots (r' := [⟨a, A, j, x⟩, z]) (l' := l) p e t (by simp) rfl
  let p'' := replaceSlots (r' := [⟨a, A, j, y⟩, z]) (l' := l) p h u' (by simp) rfl
  rw [eval_eq_pairCut P n p k, eval_eq_pairCut P n p' k, eval_eq_pairCut P n p'' k]
  rw [evalCut, evalCut, evalCut, ←cutMap_congr P p e p', ←cutMap_congr P p h p'']
  rw [P.linear_first (G := p'.inner) (J := p''.inner) a A j x y c d (m := [z]) rfl rfl rfl e h,
      map_add, map_smul, map_smul]

include n in
def linearEvaluation : LinearEvaluation S where
  eval := eval P
  linear_first a b j := linear_first P n a b j

end Successor

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace Successor
variable {f a b : AmbientBall S} {L A B : FramedLink} {F : BallFilling f L}
    {r k l : List (SeparatingCut.Slot S)}
variable {N : ℕ} (P : TruncatedEvaluation S N) (n : 2 ≤ N)

lemma cutMap_eq_of_le (v : SubballCut F r l b B) (i : l.length+1 ≤ N) :
    (linearEvaluation P n).cutMap v = P.cutMap v :=
  fiber_linearMap_ext fun _ _ => by
    rw [LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
    exact eval_of_le P (by rw [v.slots_collapse];exact i)

lemma eval_cut_append (v : SubballCut F (r++k) l b B) (h : 2 ≤ r.length)
    (j : r.length+k.length+l.length ≤ N+1) (w : r.length ≤ N) :
    eval P F = (linearEvaluation P n).cutMap v (eval P v.inner) := by
  obtain ⟨_, _, c⟩ := exists_cut_prefix (F := v.inner) (r := r) (l := k) rfl
  let u := extendCut v c
  rw [eval_eq_cut_of_ge_two P n u h w (by simp;omega),
      eval_eq_cut_of_ge_two P n c h w (by omega), evalCut, cutMap_eq_comp P c.ball_subset v u (by omega),
      LinearMap.comp_apply,cutMap_eq_of_le P n v (by omega)]
  rfl

lemma eval_cut_of_le_one (u : SubballCut F r l a A) (h : r.length ≤ 1)
    (j : l.length+1 ≤ N+1) :
    eval P F = (linearEvaluation P n).cutMap u (eval P u.inner) := by
  rw [eval_of_le P (show u.inner.slots.length ≤ N by change r.length ≤ N;omega)]
  rcases l with _|⟨z,l⟩
  · rw [cutMap_eq_of_le P n u (by simp;omega),
        eval_of_le P (show F.slots.length≤N by simp [u.slots_eq];omega)]
    exact P.eval_cut u (by simp;omega) (by simp;omega)
  simp only [List.length_cons] at j
  obtain ⟨_, _, w⟩ := exists_cut_prefix (r := [_, z]) (l := l) (u.slots_collapse 0 0)
  let t := body_subset_of_collapse (k := [z]) u 0 w
  let v := cutBeforeCollapse (k := [z]) u 0 w
  have e : (linearEvaluation P n).cutMap u = (P.cutMap v).comp (P.cutMap (restrictCut t v u)) := by
    refine fiber_linearMap_ext fun i x => ?_
    rw [LinearEvaluation.cutMap_inclusion, LinearMap.comp_apply, LinearEvaluation.cutMap_inclusion]
    change eval P _ = _
    let d := cutAfterCollapse t v u x
    have y : P.cutMap d = P.cutMap v :=
      fiber_linearMap_ext fun _ _=> by unfold d;rw [LinearEvaluation.cutMap_inclusion,LinearEvaluation.cutMap_inclusion,
        collapse_cutAfterCollapse t v u]
    erw [eval_eq_pairCut P n d (by omega), evalCut, y, inner_cutAfterCollapse t v u]

  erw [e, LinearMap.comp_apply,
      ←P.eval_cut (restrictCut t v u) (by simp;omega) (by simp;omega)]
  by_cases g : F.slots.length ≤ N
  · rw [eval_of_le P g]; rw [v.slots_eq, List.length_append] at g
    exact P.eval_cut v g (by simp;omega)
  rw [v.slots_eq] at g
  exact eval_eq_cut_of_ge_two P n v (by simp at *;omega) (by simp;omega) (by simp;omega)

lemma eval_cut (v : SubballCut F r l a A)
    (i : r.length+l.length ≤ N+1) (j : l.length+1 ≤ N+1) :
    eval P F = (linearEvaluation P n).cutMap v (eval P v.inner) := by
  rcases r with _|⟨_,_|⟨x,r⟩⟩
  · exact eval_cut_of_le_one P n v (by simp) j
  · exact eval_cut_of_le_one P n v (le_refl 1) j
  rename_i y
  exact eval_cut_append (r := [y, x]) (k := r) P n v le_rfl (by simp only [List.length_cons, List.length_nil] at *; omega) n

end Successor

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable (P : TruncatedEvaluation S 2)

def TernaryCompatibility : Prop :=
  ∀ {f L} {F G : BallFilling f L} {s t r : SeparatingCut.Slot S},
    F.slots=[s, t, r] → G.slots=[s, r, t] → F.sheet = G.sheet →
    ∃ (a : AmbientBall S) (A : FramedLink)
        (v : SubballCut F [s, t, r] [] a A)
        (w : SubballCut G [s, r, t] [] a A),
      ∃ (p : AmbientBall S) (B : FramedLink) (c : SubballCut v.inner [s, t] [r] p B)
        (q : AmbientBall S) (H : FramedLink) (d : SubballCut w.inner [s, r] [t] q H),
        P.cutMap v (evalCut P.toLinearEvaluation c) = koszulSign t.deg.1 r.deg.1 •
          P.cutMap w (evalCut P.toLinearEvaluation d)

variable {f : AmbientBall S} {L : FramedLink} {F G : BallFilling f L} {s t r : SeparatingCut.Slot S}
    {a b : AmbientBall S} {A B : FramedLink}

open Successor

private lemma nextEval_nested (v : SubballCut F [s, t, r] [] a A)
    (c : SubballCut v.inner [s, t] [r] b B) :
    eval P F = P.cutMap v (evalCut P.toLinearEvaluation c) := by
  rw [eval_cut P le_rfl v le_rfl (by simp),
    cutMap_eq_of_le P le_rfl v (by simp)]
  rw [←eval_eq_pairCut P le_rfl c le_rfl]

lemma nextEval_swap_last (h : TernaryCompatibility P)
    (e : F.slots=[s, t, r]) (j : G.slots=[s, r, t]) (d : F.sheet = G.sheet) :
    eval P F = koszulSign t.deg.1 r.deg.1 • eval P G := by
  obtain ⟨_, _, v, w, _, _, c, _, _, u, p⟩ := h e j d
  rw [nextEval_nested P v c, nextEval_nested P w u, p]

private lemma nextEval_swap_first (e : F.slots=[s, t, r]) (j : G.slots=[t, s, r])
    (d : F.sheet = G.sheet) :
    eval P F = koszulSign s.deg.1 t.deg.1 • eval P G := by
  obtain ⟨_, _, v⟩ := exists_cut_prefix (r := [s, t]) (l := [r]) e
  let w := replaceSlots (r' := [t, s]) (l' := [r]) v d j (by simp [union_comm]) rfl
  rw [eval_eq_pairCut P le_rfl v le_rfl, eval_eq_pairCut P le_rfl w le_rfl, evalCut, evalCut,
      cutMap_congr P v d w]
  rw [P.eval_swap (F := v.inner) (G := w.inner) [] [] s t rfl rfl d, map_smul]

def ternaryExtension (h : TernaryCompatibility P) : TruncatedEvaluation S 3 where
  toLinearEvaluation := linearEvaluation P le_rfl
  zero_of_gt {f L F} v := (eval_of_ne_succ P v.ne').trans (P.zero_of_gt (by omega))
  eval_transport {f g L F G} c := nextEval_transport P le_rfl c
  eval_reparam {f L F G} r := nextEval_reparam P le_rfl r
  eval_swap {f L F G} l r s t i j d := by
    change eval P F = koszulSign _ _ • eval P G
    by_cases a : l.length+r.length = 1;swap
    · rw [eval_of_ne_succ P (by rw [i];simp;omega),
        eval_of_ne_succ P (by rw [j];simp;omega)]
      exact P.eval_swap l r s t i j d
    rcases l with _|⟨x,l⟩
    · rcases r with _|⟨x,r⟩
      · simp at a
      simp at a; subst r; exact nextEval_swap_first P i j d
    have t:l=[] ∧ r=[] := by simp only [List.length_cons] at a; constructor <;>
      apply List.eq_nil_of_length_eq_zero <;>omega
    cases t.1; cases t.2
    exact nextEval_swap_last P h i j d
  eval_cut v := eval_cut P le_rfl v

end

end OAI.Geometry.Skein.ArityExtension
