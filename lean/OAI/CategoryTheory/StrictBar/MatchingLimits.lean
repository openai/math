import OAI.CategoryTheory.StrictBar.DecoratedExpansions

/-!
We use induction on an inverse order to prove a lifting criterion for limits over finite independent
fans.
-/

/-! An inverse induction for fan-shaped transition systems. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open Limits

variable {J : Type} [Preorder J]

structure InverseOrder (J : Type) [Preorder J] where
  height : J → ℕ
  anti : Antitone height
  bound : ∃ n, ∀ j, height j ≤ n
  base : J
  zero : height base = 0
  least (j) : height j = 0 → base ≤ j
  root : J → J
  rt (j) : root j ≤ j
  ht (j) : height (root j) = height j
  same {i j} : i ≤ j → height i = height j → root i = root j

namespace InverseOrder

variable (T : InverseOrder J) (F : J ⥤ Cochain)

abbrev shift {i j : J} (e : i ≤ j) := F.map (homOfLE e)

@[reassoc]
lemma shift_comp {i j k : J} (e : i ≤ j) (d : j ≤ k) :
    shift F e ≫ shift F d = shift F (e.trans d) := by
  rw [shift, shift, ← F.map_comp]
  rfl

structure Fan (j : J) where
  I : Type
  finite : Finite I
  inhabited : Nonempty I
  leaf : I → J
  le (i) : j ≤ leaf i
  lower (i) : T.height (leaf i) < T.height j
  cover {k} : j ≤ k → T.height k < T.height j → ∃ i, leaf i ≤ k
  trivialFib_map (i) : trivialFib Cochain (shift F (le i))

  independent (i) :
    ∃ s, s ≫ shift F (le i) = 𝟙 _ ∧
      ∀ t, ∃ (u : I) (a : leaf i ≤ leaf u),
        leaf t ≤ leaf u ∧ StrictBar.FactorsThrough (shift F a) (s ≫ shift F (le t))

variable {T F}

structure PartialLift (T : InverseOrder J) (c : Cone F) {A B : Cochain}
    (x : A ⟶ c.pt) (f : A ⟶ B) (n : ℕ) where
  leg (j : J) (h : T.height j ≤ n) : B ⟶ F.obj j
  comm (j : J) (h : T.height j ≤ n) : f ≫ leg j h = x ≫ c.π.app j
  compat {i j} (e : i ≤ j) (h : T.height i ≤ n) :
    leg i h ≫ shift F e = leg j ((T.anti e).trans h)

variable {c : Cone F} {A B : Cochain} {x : A ⟶ c.pt} {f : A ⟶ B}
  {n : ℕ}

lemma open_one (hf : cof Cochain f) (w : PartialLift T c x f n)
    (j : J) (h : T.height j = n+1) (L : Fan T F j) :
    ∃ p, f ≫ p = x ≫ c.π.app j ∧
      ∀ (k : J) (e : j ≤ k) (b : T.height k ≤ n), p ≫ shift F e = w.leg k b := by
  have b (i) : T.height (L.leaf i) ≤ n :=
    Nat.lt_succ_iff.mp (lt_of_lt_of_eq (L.lower i) h)
  have t (i) : (x ≫ c.π.app j) ≫ shift F (L.le i) =
      f ≫ w.leg (L.leaf i) (b i) := by
    rw [assoc, shift, c.w, w.comm]

  have := L.finite
  have := L.inhabited
  obtain ⟨p, m, r⟩ := lift_fan (fun i => shift F (L.le i))
    L.trivialFib_map hf _ (fun i => w.leg _ (b i)) t (by
      intro i
      obtain ⟨s, l, u⟩ := L.independent i
      refine ⟨s, l, fun i' => ?_⟩
      obtain ⟨k, a, d, g⟩ := u i'
      exact ⟨_,shift F a,shift F d, by rw [shift_comp,shift_comp],
        by rw [w.compat,w.compat],g⟩)
  refine ⟨p, m, fun k e v => ?_⟩
  obtain ⟨i, d⟩ := L.cover e (by omega)
  rw [← shift_comp F (L.le i) d, ← assoc, r, w.compat]

lemma open_more (hf : cof Cochain f) (w : PartialLift T c x f n)
    (fan : ∀ j, T.height j ≠ 0 → Nonempty (Fan T F j)) :
    ∃ v : PartialLift T c x f (n+1),
      ∀ j (b : T.height j ≤ n), v.leg j (Nat.le_succ_of_le b) = w.leg j b := by
  have allp (j) (h : T.height j ≤ n+1) :
      ∃ p, f ≫ p = x ≫ c.π.app j ∧
        ∀ (k : J) (e : j ≤ k) (b : T.height k ≤ n), p ≫ shift F e = w.leg k b := by
    by_cases b : T.height j ≤ n
    · exact ⟨_, w.comm j b, fun _ e _ => w.compat e b⟩
    · exact open_one hf w j (by omega) (fan j (by omega)).some
  choose p left right using allp

  let leg (j) (b : T.height j ≤ n+1) : B ⟶ F.obj j :=
    p (T.root j) (by rwa [T.ht]) ≫ shift F (T.rt j)

  refine ⟨⟨leg, ?_, ?_⟩, fun j b => right _ _ _ (T.rt j) b⟩
  · intro j h
    unfold leg
    rw [← assoc, left, assoc, shift, c.w]
  · intro i j e h
    unfold leg
    rw [assoc, shift_comp]
    by_cases b : T.height j ≤ n
    · exact (right _ _ _ _ b).trans (right _ _ _ _ b).symm
    have eq := T.same e (by have := T.anti e; omega)
    have aux {a b : J} (u : a = b) (h k) (d : a ≤ j) (r : b ≤ j) :
        p a h ≫ shift F d = p b k ≫ shift F r := by subst b; rfl
    exact aux eq _ _ _ _

lemma fan_trivialFib (hc : IsLimit c)
    (fan : ∀ j, T.height j ≠ 0 → Nonempty (Fan T F j)) :
    trivialFib Cochain (c.π.app T.base) := by
  rw [← (cof Cochain).rlp_eq_of_wfs (trivialFib Cochain)]
  intro A B f hf
  refine ⟨fun {x y} sq => ?_⟩
  have h (n : ℕ) : ∃ w : PartialLift T c x f n,
      w.leg T.base (by rw [T.zero]; exact Nat.zero_le _) = y := by
    induction n with
    | zero =>
      refine ⟨⟨fun j b => y ≫ shift F (T.least j (Nat.eq_zero_of_le_zero b)),
        ?_, ?_⟩, ?_⟩
      · intro j b
        rw [← assoc, ← sq.w, assoc, shift, c.w]
      · intro i j e b
        rw [assoc, shift_comp]
      · change y ≫ F.map (𝟙 T.base) = y
        rw [F.map_id, comp_id]

    | succ n ih =>
      obtain ⟨w, t⟩ := ih
      obtain ⟨v, r⟩ := open_more hf w fan
      exact ⟨v, (r T.base _).trans t⟩
  obtain ⟨n, b⟩ := T.bound
  obtain ⟨w, t⟩ := h n
  let d : Cone F :=
    ⟨B, ⟨fun j => w.leg j (b j),
      fun i j e => (id_comp _).trans (w.compat (leOfHom e) (b i)).symm⟩⟩
  refine ⟨⟨⟨hc.lift d, ?_, (hc.fac d T.base).trans t⟩⟩⟩
  exact hc.hom_ext fun j => by rw [assoc,hc.fac]; exact w.comm j (b j)

end InverseOrder

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace State

variable {x : WeightedSites C true} {M N : State x}

abbrev height (M : State x) := M.dark.ncard

lemma loose_le_of_zero (h : M.height = 0) : loose x ≤ M :=
  Adds.mk (fun _ e => (e rfl).elim)
    (by rw [(Set.ncard_eq_zero M.dark.toFinite).mp h]; exact Set.empty_subset _)

open Classical in

def root (M : State x) : State x where
  peer p := if p ∈ M.dark then M.peer p else p
  involutive p := by
    by_cases h : p ∈ M.dark
    · rw [ite_eq_left h, ite_eq_left (M.close h), M.involutive]
    · rw [ite_eq_right h, ite_eq_right h]
  signs p := by
    split
    · exact M.signs p
    · exact fun e => (e rfl).elim
  weight_peer p := by
    split
    · exact M.weight_peer p
    · rfl
  dark := M.dark
  edge h := by rw [ite_eq_left h]; exact M.edge h
  close h := by rw [ite_eq_left h]; exact M.close h

open Classical in
lemma root_peer (M : State x) (p) :
    M.root.peer p = if p ∈ M.dark then M.peer p else p := rfl

lemma root_le (M : State x) : M.root ≤ M := by
  refine Adds.mk ?_ Set.Subset.rfl
  intro p
  rw [root_peer]
  split
  · exact fun _ => rfl
  · exact fun e => (e rfl).elim

def inverseOrder (x : WeightedSites C true) : InverseOrder (State x) where
  height := height
  anti _ _ h := Set.ncard_le_ncard (adds h).reflectsDark
  bound := ⟨(Set.univ : Set (StrictBar.Pin x)).ncard, fun _ => Set.ncard_le_ncard (Set.subset_univ _)⟩
  base := loose x
  zero := Set.ncard_empty _
  least _ := loose_le_of_zero
  root := root
  rt := root_le
  ht _ := rfl
  same {M N} h e := by
    have t : N.dark = M.dark :=
      Set.eq_of_subset_of_ncard_le (adds h).reflectsDark e.le
    refine ext (fun p => ?_) t.symm
    rw [root_peer, root_peer, t]
    split
    · next a => exact (adds h).stays _ (M.edge a)
    · rfl

abbrev Leaf (M : State x) :=
  {s : Set (StrictBar.Pin x) //
    s ⊆ M.dark ∧ s.ncard < M.height ∧ ∀ p ∈ s, M.peer p ∈ s}

namespace Leaf

variable (u v : Leaf M)

lemma inhabited (h : M.height ≠ 0) : Nonempty (Leaf M) :=
  ⟨∅,Set.empty_subset _,by rw [Set.ncard_empty]; exact Nat.pos_of_ne_zero h,
    fun _ t => t.elim⟩

abbrev toState (u : Leaf M) : State x where
  toMatching := M.toMatching
  dark := u.val
  edge t := M.edge (u.2.1 t)
  close := u.2.2.2 _

lemma le : M ≤ u.toState := pairs rfl u.2.1

lemma cover (e : M ≤ N) (l : N.height < M.height) :
    ∃ u : Leaf M, u.toState ≤ N :=
  ⟨⟨N.dark, (adds e).reflectsDark, l, fun p t => by
      rw [(adds e).stays p (M.edge ((adds e).reflectsDark t))]
      exact N.close t⟩,
    Adds.mk (adds e).stays Set.Subset.rfl⟩

abbrev pair (u v : Leaf M) : Leaf M :=
  ⟨u.val ∩ v.val,
    Set.Subset.trans Set.inter_subset_left u.2.1,
    lt_of_le_of_lt (Set.ncard_le_ncard Set.inter_subset_left) u.2.2.1,
    fun _ h => ⟨u.2.2.2 _ h.1, v.2.2.2 _ h.2⟩⟩

end Leaf
end State

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat
open DG.SimplicialTotal (SimplexOp)

namespace State

open DecoratedExpansion

variable {x : WeightedSites C true} {H : Matching x} {M : State x}
  (P : SplitDiagram (MarkedContext C) DG.DGCat)
  (n : SimplexOp)

structure EdgeColor (H : Matching x) where
  dark : Set (StrictBar.Pin x)
  edge {p} : p ∈ dark → H.peer p ≠ p
  close {p} : p ∈ dark → H.peer p ∈ dark

abbrev edgeColor (M : State x) : EdgeColor M.toMatching := ⟨M.dark, M.edge, M.close⟩

abbrev Leaf.edgeColor (u : Leaf M) : EdgeColor M.toMatching := u.toState.edgeColor

namespace EdgeColor

variable (a b : EdgeColor H)

abbrev obj : State x := ⟨H, a.dark, a.edge, a.close⟩

abbrev strandMarks : StrandMarks (MatchedExpansion.std H (dimension n)).context :=
  (model n a.obj).strandMarks

lemma le (h : a.obj ≤ b.obj) : a.strandMarks n ≤ b.strandMarks n := by
  rintro _ ⟨p, k, e⟩
  exact ⟨p, fun t => k ((adds h).reflectsDark t), e⟩

lemma union (c : EdgeColor H) (h : a.dark ∩ b.dark ⊆ c.dark) :
    (c.strandMarks n).val ⊆ (a.strandMarks n).val ∪ (b.strandMarks n).val := by
  rintro _ ⟨p, k, e⟩
  by_cases t : p ∈ a.dark
  · exact Or.inr ⟨p, fun u => k (h ⟨t, u⟩), e⟩
  · exact Or.inl ⟨p, t, e⟩

lemma step (h : a.obj ≤ b.obj) :
    (stateDiagram P n x).map (homOfLE h) = StrandMarks.markMap P (a.le n b h) := by
  have e : StrandMarks.step (a.le n b h) =
      (model n a.obj).extensionMap (model n b.obj) (𝟙 n) (compatibleStates_id.mpr h) :=
    eq_extensionMap _ _ _ _ (.id _)
  change P.map _ = _
  simp only [StrandMarks.markMap, e]

variable (s t : Section (stateDiagram P n x))

lemma follows (h : a.obj ≤ b.obj) :
    (StrandMarks.markMap P (a.le n b h)).obj (s.obj a.obj) = s.obj b.obj := by
  rw [← a.step P n b h]
  exact s.map _

lemma shift (h : a.obj ≤ b.obj) :
    InverseOrder.shift (fiber s t) h =
      on (StrandMarks.markMap P (a.le n b h))
        (a.follows P n b s h) (a.follows P n b t h) :=
  on_congr (a.step P n b h) (s.map _) (t.map _) _ _

lemma trivialFib_shift (d : AdmissibleReduction P) (h : a.obj ≤ b.obj) :
    trivialFib Cochain (InverseOrder.shift (fiber s t) h) := by
  rw [a.shift P n b s t h]
  exact (StrandMarks.trivialCover P d _).fiberTrivialFib _ _

lemma independent (d : AdmissibleReduction P) (h : a.obj ≤ b.obj) :
    ∃ r, r ≫ InverseOrder.shift (fiber s t) h = 𝟙 _ ∧
      ∀ (c v : EdgeColor H) (f : a.obj ≤ c.obj) (g : b.obj ≤ v.obj),
        b.dark ∩ c.dark ⊆ v.dark →
        StrictBar.FactorsThrough (InverseOrder.shift (fiber s t) g)
          (r ≫ InverseOrder.shift (fiber s t) f) := by
  obtain ⟨r, e, j⟩ := StrandMarks.independent P d _
    (a.follows P n b s h) (a.follows P n b t h)
  refine ⟨r, ?_, ?_⟩
  · rw [a.shift P n b s t h]
    exact e
  · intro c v f g k
    rw [b.shift P n v s t g, a.shift P n c s t f]
    exact j _ _ (b.union n c v k) _ _ _ _

end EdgeColor

lemma fan (d : AdmissibleReduction P) (s t : Section (stateDiagram P n x))
    (M : State x) (h : M.height ≠ 0) :
    Nonempty (InverseOrder.Fan (inverseOrder x) (fiber s t) M) := by
  refine ⟨{
    I := Leaf M
    finite := inferInstance
    inhabited := Leaf.inhabited h
    leaf := Leaf.toState
    le := Leaf.le
    lower := fun u => u.2.2.1
    cover := fun e k => Leaf.cover e k
    trivialFib_map := fun u => M.edgeColor.trivialFib_shift P n u.edgeColor s t d u.le
    independent := ?_ }⟩
  intro u
  obtain ⟨r, e, j⟩ := M.edgeColor.independent P n u.edgeColor s t d u.le
  refine ⟨r, e, fun v => ?_⟩
  let a : u.toState ≤ (u.pair v).toState := State.pairs rfl Set.inter_subset_left
  exact ⟨u.pair v, a, State.pairs rfl Set.inter_subset_right,
    j v.edgeColor (u.pair v).edgeColor v.le a Set.Subset.rfl⟩

end State

namespace DecoratedExpansion

open Limits

lemma loose_componentProj (P : SplitDiagram (MarkedContext C) DG.DGCat) (d : AdmissibleReduction P)
    (n : SimplexOp) (x : WeightedSites C true) :
    TrivialCover ((model n (loose x)).componentProj P) := by
  refine ⟨componentProj_bij _ _ d, ?_⟩
  rw [model_componentProj]
  rintro a b _ _ rfl rfl
  let c := limit.cone (stateDiagram P n x)
  let h : IsLimit (diagonalCone c a b) := fiberLimit (limit.isLimit _) ..
  exact (State.inverseOrder x).fan_trivialFib h
    (State.fan P n d (coneSection c a) (coneSection c b))

end DecoratedExpansion

end

end OAI.CategoryTheory.StrictBar
