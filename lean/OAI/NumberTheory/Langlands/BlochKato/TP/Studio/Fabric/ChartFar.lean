module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stamps
public import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite

/-!
# Simultaneous anchor chart detection

On a slot cut by a finite legal forest of pure edges, strict equalities
can be tested after marking any finite set of vertices (including
spectators). The marks used for this test may be required to fulfill
pairwise constraints ("can chart this operator"), provided each
constraint is eventually satisfied as either end is taken far out
while the other remains fixed.

We assume a marker scheme with a nontrivial filter: widths become
arbitrarily large, and a mark at a parent relays to every sufficiently
far mark at the child. Thus after marking roots by detection one may
keep marking children formally without changing the test slot.

Kinematics will use this for the single-edge, two-edge propagation
(triangle), and two independent-edge tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

variable {R : Type} [Ring R]
variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
variable {B : Type} [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {a : Roads S} {t : Bed P S B} {C : Type} {p : C → P}
local notation "D" => Twist P S

open Filter

/-- Ungarnished route. -/
def Plain (l : Route P S) : Prop :=
  ∀ i x, Job.tag i x ∉ l.jobs

/-- A forest slot presented by a pure-edge route. -/
def Bare (a : Roads S) (K : Set D) : Prop :=
  ∃ l, Plain l ∧ l.Legal a ∧ l.cuts = K

/-- A way of reading far anchors. -/
structure Atlas (F : Fabric R D) (t : Bed P S B) (a : Roads S)
    (p : C → P) (far : Filter C) : Prop where
  neBot : far.NeBot
  nonneg (c) : 0 ≤ p c
  wide (b : B) : ∀ᶠ c in far, b ≤ t.pole (p c)
  edge {i j : ℕ} {x : S} : i ≠ j → 0 ≤ x → a i j x →
    ∀ r, ∀ᶠ c in far, F.Guard {seam i j x, mark j (p r)} (mark i (p c))

/-- All marker cuts available. -/
def pool (p : C → P) : Set D :=
  {d | ∃ i c, mark i (p c) = d}

/-- A restriction test with a finite set of guarded markers. -/
structure Chart (F : Fabric R D) (p : C → P) (K : Set D) where
  T : Finset ℕ
  s : ℕ → C
  L : Set D
  inc : K ⊆ L
  pool : L ⊆ K ∪ pool p
  sees {i} : i ∈ T → F.Guard L (mark i (p (s i)))

variable {K : Set (Twist P S)} {far : Filter C}

/-- Condition eventually satisfied along either axis. -/
def Legible (far : Filter C) (q : C → C → Prop) : Prop :=
  ∀ r, ∀ᶠ c in far, q r c ∧ q c r

/-- Pairwise requests en bloc. -/
def ReadsOn (q : C → C → Prop) (T : Finset ℕ) (s : ℕ → C) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → q (s i) (s j)

/-- Chart filter. Eventually tests any axis; any legible request on any
pair of axes is eventually fulfilled. -/
def charts (F : Fabric R D) (p : C → P) (far : Filter C) (K : Set D) :
    Filter (F.Chart p K) where
  sets := {S | ∃ (T : Finset ℕ) (q : C → C → Prop), Legible far q ∧
    ∀ u : F.Chart p K, T ⊆ u.T → ReadsOn q u.T u.s → u ∈ S}
  univ_sets := ⟨∅,fun _ _ => True,fun _ => by simp,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨T,q,h,w⟩ inc
    exact ⟨T,q,h,fun u tu qu => inc (w u tu qu)⟩
  inter_sets := by
    rintro _ _ ⟨T,q,h,w⟩ ⟨T',q',h',w'⟩
    refine ⟨T ∪ T',fun a b => q a b ∧ q' a b, ?_, ?_⟩
    · intro r
      filter_upwards [h r,h' r] with _ h h'
      exact ⟨⟨h.1,h'.1⟩,⟨h.2,h'.2⟩⟩
    · intro u tu qu
      exact ⟨w u (Finset.subset_union_left.trans tu) (fun _ i _ j e => (qu _ i _ j e).1),
        w' u (Finset.subset_union_right.trans tu) (fun _ i _ j e => (qu _ i _ j e).2)⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Turn S] in
theorem chart_axis (i) : ∀ᶠ u in F.charts p far K, i ∈ u.T :=
  ⟨{i},fun _ _ => True,fun _ => by simp,fun _ t _ => t (Finset.mem_singleton_self _)⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Turn S] in
theorem chart_pair {q : C → C → Prop} (h : Legible far q) {i j} (ne : i ≠ j) :
    ∀ᶠ u in F.charts p far K, q (u.s i) (u.s j) :=
  ⟨{i,j},q,h,fun _ t w => w _ (t (by simp)) _ (t (by simp)) ne⟩

/-! ## Building charts root first -/

namespace ChartBuild

open Function (update)

variable {q : C → C → Prop}

private lemma extend (hq : Legible far q) {T : Finset ℕ} {s : ℕ → C}
    (read : ReadsOn q T s) (i : ℕ) :
    ∀ᶠ c in far, ReadsOn q (insert i T) (update s i c) := by
  have ok : ∀ᶠ c in far, ∀ j ∈ T, q (s j) c ∧ q c (s j) :=
    (eventually_all_finset _).mpr fun _ _ => hq _
  filter_upwards [ok] with c hc x hx y hy ne
  by_cases h : x = i
  · subst x
    simpa [Ne.symm ne] using (hc _ ((Finset.mem_insert.mp hy).resolve_left (Ne.symm ne))).2
  by_cases k : y = i
  · subst y
    simpa [h] using (hc _ ((Finset.mem_insert.mp hx).resolve_left h)).1
  simpa [h,k] using read x ((Finset.mem_insert.mp hx).resolve_left h)
    y ((Finset.mem_insert.mp hy).resolve_left k) ne

variable {l : Route P S} {T : Finset ℕ} {x : F.A} {d : Twist P S}
  (h : F.Loom t a) (b : F.Bounds t a) (loupe : F.Loupe)
  (atlas : F.Atlas t a p far)
  (hx : x ∈ (F.w d).space)
  (legal : l.Legal a) (plain : Plain l)
  (legible : Legible far q)

/-- We can mark these indices, reading across them, while retaining the
counterexample. Our slot remains a forest, paying only original payers
and marked indices. -/
private def Can (l : Route P S) (a : Roads S) (p : C → P)
    (q : C → C → Prop) (x : F.A) (d : D) (T : Finset ℕ) : Prop :=
  ∃ (s : ℕ → C) (m : Route P S) (L : Set D),
    ReadsOn q T s ∧ l.cuts ⊆ L ∧ L ⊆ l.cuts ∪ pool p ∧
    (∀ j ∈ T, F.Guard L (mark j (p (s j)))) ∧
    m.Legal a ∧ m.pay ⊆ l.pay ∪ T ∧ m.cuts = L ∧ x ∉ (F.den L d).space

include atlas legible

include h b loupe hx in
private lemma root {i} (hi : i ∉ T) (root : i ∉ l.pay)
    (w : Can l a p q x d T) : Can l a p q x d (insert i T) := by
  have := atlas.neBot
  obtain ⟨s,m,_,read,inc,incl,guard,g,pay,rfl,counter⟩ := w
  have im : i ∉ m.pay := fun e => (Finset.mem_union.mp (pay e)).elim root hi
  by_contra bad
  apply counter
  rw [← F.rf_zero _ _ ⟨x,hx⟩]
  refine h.strict_far b loupe g im _ (fun k => ?_)
  obtain ⟨c,rc,wc⟩ := ((extend legible read i).and (atlas.wide k)).exists
  refine ⟨_,atlas.nonneg c,wc,?_⟩
  rw [F.cut_rf,F.rf_zero]
  by_contra counter'
  let n : Route P S := .cons (.tag i (p c)) .nil
  apply bad
  refine ⟨_,m.append n,_,rc,inc.trans (Set.subset_insert ..),?_,?_,
    g.append (by simp [n,atlas.nonneg c]) (by simp [n,im]),?_,?_,counter'⟩
  · exact Set.insert_subset_iff.mpr ⟨Or.inr ⟨i,c,rfl⟩,incl⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]
      exact F.guard_mem (Set.mem_insert ..) (mark_nonneg.mpr (atlas.nonneg c))
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact (F.covers_subset (Set.subset_insert ..)).guard (guard _ hj)
  · rw [Route.pay_append]
    exact Finset.union_subset
      (pay.trans (Finset.union_subset_union_right (Finset.subset_insert ..))) (by simp [n])
  · simp [n]

include legal in
omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
private lemma child {i j : ℕ} {u : S} (hi : i ∉ T) (hj : j ∈ T)
    (e : Job.edge i j u ∈ l.jobs)
    (w : Can l a p q x d T) : Can l a p q x d (insert i T) := by
  have := atlas.neBot
  obtain ⟨s,m,L,read,inc,incl,guard,g,pay,cuts,counter⟩ := w
  obtain ⟨ne,nn,ok⟩ := legal.job e
  obtain ⟨c,rc,wc⟩ := ((extend legible read i).and (atlas.edge ne nn ok (s j))).exists
  refine ⟨_,m,L,rc,inc,incl,?_,g,
    pay.trans (Finset.union_subset_union_right (Finset.subset_insert ..)),cuts,counter⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · rw [Function.update_self]
    refine Covers.guard (Covers.ofGuards ?_) wc
    rintro _ (rfl|rfl) h
    · exact F.guard_mem (inc (Route.mem_cuts.mpr ⟨_,e,rfl⟩)) h
    · exact guard _ hj
  · rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
    exact guard _ hk

include legal

include h b loupe hx in
private lemma roots (no : x ∉ (F.den l.cuts d).space)
    (skip : ∀ i ∈ T, i ∉ l.pay) : Can l a p q x d T := by
  induction T using Finset.induction_on with
  | empty =>
    have := atlas.neBot
    obtain ⟨c⟩ := nonempty_of_neBot far
    exact ⟨fun _ => c,l,_,fun _ e => (Finset.notMem_empty _ e).elim,
      Set.Subset.rfl, Set.subset_union_left, by simp, legal, by simp,rfl,no⟩
  | @insert i T hi ih =>
    exact root h b loupe atlas hx legible hi (skip i (by simp)) <|
      ih (fun _ e => skip _ (Finset.mem_insert_of_mem e))

include plain

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
private lemma children (start : Can l a p q x d T)
    {g : Route P S} (ok : g.Legal a) (sub : g.jobs ⊆ l.jobs)
    (seed : g.used ⊆ g.pay ∪ T) : Can l a p q x d (g.pay ∪ T) := by
  induction g with
  | nil => simpa
  | cons tag g ih =>
    have head : tag ∈ l.jobs := sub (by simp)
    have next : Can l a p q x d (g.pay ∪ T) := by
      refine ih ok.2.2 (fun _ e => sub (List.mem_cons_of_mem _ e)) ?_
      intro k hk
      have ky := seed (Finset.mem_union_right _ hk)
      rw [Route.pay,Finset.insert_union] at ky
      exact (Finset.mem_insert.mp ky).resolve_left (ne_of_mem_of_not_mem hk ok.2.1)
    cases tag with
    | tag => exact (plain _ _ head).elim
    | edge i j _ =>
      rw [Route.pay,Job.payer_edge,Finset.insert_union]
      by_cases hi : i ∈ g.pay ∪ T
      · rwa [Finset.insert_eq_of_mem hi]
      refine child atlas legal legible hi ?_ head next
      have hj := seed (x := j) (by simp)
      rw [Route.pay,Finset.insert_union] at hj
      exact (Finset.mem_insert.mp hj).resolve_left (Ne.symm ok.1.1)

include h b loupe hx in
private lemma counter (no : x ∉ (F.den l.cuts d).space) (T : Finset ℕ) :
    ∃ u : F.Chart p l.cuts, T ⊆ u.T ∧ ReadsOn q u.T u.s ∧ x ∉ (F.den u.L d).space := by
  let start := (T ∪ l.used) \ l.pay
  have r : Can l a p q x d start :=
    roots h b loupe atlas hx legal legible no (fun _ e => (Finset.mem_sdiff.mp e).2)
  have inc : T ∪ l.used ⊆ l.pay ∪ start := by
    intro i e
    by_cases hi : i ∈ l.pay
    · exact Finset.mem_union_left _ hi
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨e,hi⟩)
  obtain ⟨s,_,L,read,sub,ss,guard,-,-,-,no⟩ :=
    children atlas legal plain legible r legal (fun _ => id) (Finset.subset_union_right.trans inc)
  exact ⟨⟨_,s,L,sub,ss,guard _⟩,Finset.subset_union_left.trans inc,read,no⟩

end ChartBuild

/-- Tests detect strict equalities after cutting by more marks. -/
def ChartFaithful (F : Fabric R D) (a : Roads S) (p : C → P) (far : Filter C) : Prop :=
  ∀ {K}, Bare a K → ∀ {d} (x y : F.slot K d),
    (∀ᶠ u in F.charts p far K,
      (F.res u.inc d).f x = (F.res u.inc d).f y) → x = y

lemma Atlas.faithful (h : F.Loom t a) (b : F.Bounds t a) (loupe : F.Loupe)
    (atlas : F.Atlas t a p far) : F.ChartFaithful a p far := by
  rintro _ ⟨l,plain,legal,rfl⟩ d x y ⟨T,q,legible,test⟩
  rw [← sub_eq_zero]
  obtain ⟨z,hz⟩ := F.rf_surj _ _ (x-y)
  rw [←hz,F.rf_zero]
  by_contra no
  obtain ⟨u,sub,read,contra⟩ :=
    ChartBuild.counter h b loupe atlas z.2 legal plain legible no T
  have eq : (F.res u.inc d).f (x-y) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact test u sub read
  rw [←hz,F.res_rf,F.rf_zero] at eq
  exact contra eq

omit [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem Chart.down (u : F.Chart p K) : F.Covers K u.L := F.covers_subset u.inc

lemma ChartFaithful.compare (h : F.ChartFaithful a p far) (k : Bare a K)
    {r} {f g : F.Op F K r}
    (test : ∀ᶠ u in F.charts p far K, f.restrict u.down = g.restrict u.down) : f = g := by
  apply Op.ext
  intro d e w
  ext x
  apply h k
  filter_upwards [test] with u eq
  change (u.down.map _).f _ = (u.down.map _).f _
  rw [← f.restrict_map_apply _ u.down, ← g.restrict_map_apply _ u.down, eq]

namespace Bare

variable {x y z w : ℕ} {e g : S}
omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

lemma one (xy : x ≠ y) (nn : 0 ≤ e) (ok : a x y e) :
    Bare (P := P) a {seam x y e} :=
  ⟨.cons (.edge x y e) .nil, by simp [Plain, xy, nn, ok]⟩

lemma fork (xy : x ≠ y) (nn : 0 ≤ e) (ok : a x y e)
    (zw : z ≠ w) (ng : 0 ≤ g) (og : a z w g) (xz : x ≠ z) (xw : x ≠ w) :
    Bare (P := P) a {seam x y e, seam z w g} :=
  ⟨.cons (.edge x y e) (.cons (.edge z w g) .nil),
    by simp [Plain, xy, nn, ok, zw, ng, og, xz, xw]⟩

lemma two (xy : x ≠ y) (nn : 0 ≤ e) (ok : a x y e) (ot : a y x (turn e))
    (zw : z ≠ w) (ng : 0 ≤ g) (og : a z w g)
    (apart : ({x,y} : Set ℕ) ≠ {z,w}) :
    Bare (P := P) a {seam x y e, seam z w g} := by
  by_cases h : x ≠ z ∧ x ≠ w
  · exact fork xy nn ok zw ng og h.left h.right
  rw [← seam_turn y x e]
  apply fork xy.symm (turn_nonneg.mpr nn) ot zw ng og
  all_goals intro bad; apply apart
  all_goals grind [Set.pair_comm]

end Bare

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
