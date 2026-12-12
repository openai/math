import OAI.Geometry.Skein.WeightedTangle.OppositeTransport

/-!
The actions at individual inputs commute and combine into a simultaneous action that preserves
pairings and isomorphisms.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Function
open FramedFamily PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
  {X Y Z : Labels} {d e : Prop} {s : Site M}
  {t : ∀ i, Site (L i)} {a : Site N} {C : Interpretation X} {E : Interpretation Y}
  {F : TermMap X Y True}

/-- Drawn equality can be tested on graded inputs via linearity. -/
lemma Arrow.InducedByHomMap.eq_of_grade {x y : ClosedTerm X True s} {b c : ClosedTerm Y True a}
    {f g : Arrow C s → Arrow E a}
    (hf : InducedByHomMap x y b c (fun u v => v = f u))
    (hg : InducedByHomMap x y b c (fun u v => v = g u))
    (h : ∀ i (u : Arrow C s), u.grade i → u.Route x y → f u = g u)
    {u : Arrow C s} (r : u.Route x y) : f u = g u := by
  obtain ⟨w, rfl⟩ := r.write
  obtain ⟨f', ef⟩ := hf
  obtain ⟨g', eg⟩ := hg
  rw [← ef, ← eg]
  apply congrArg (E.arrow b c)
  clear r
  induction w using (C.complex x y).coh.cx.toGrading.induction with
  | H i x hx =>
    apply E.arrow_injective b c
    rw [ef, eg]
    exact h i _ hx (route _)
  | A => simp [*]

lemma Arrow.InducedByHomMap.ends {x x' y y' : ClosedTerm X True s}
    {b b' c c' : ClosedTerm Y True a} {r : Arrow C s → Arrow E a → Prop}
    (h : InducedByHomMap x y b c r)
    (ex : x = x') (ey : y = y') (eb : b = b') (ec : c = c') :
    InducedByHomMap x' y' b' c' r := by
  subst x' y' b' c'; exact h

namespace RestrictedTransport
variable (D : RestrictedTransport C d)

private lemma commute_partial_right (A : Term X True t s)
    (x y : ∀ i, ClosedTerm X True (t i)) {i j : I} (ne : i ≠ j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (u : Arrow C (t i)) (v : Arrow C (t j))
    (ru : u.Route (x i) (y i)) (rv : v.Route (x j) (y j))
    (gv : v.grade 0)
    (hA : A.HasFiniteFibers d) (hx : ∀ i, (x i).HasFiniteFibers d) (hy : ∀ i,
        (y i).HasFiniteFibers d) :
    D.applyContext (A.partialSubstitution y i) u * D.applyContext (A.partialSubstitution x j) v =
    D.applyContext (A.partialSubstitution y j) v * D.applyContext (A.partialSubstitution x i)
      u := by
  refine Arrow.InducedByHomMap.eq_of_grade
    (b := A.plug x) (c := A.plug y)
    (f := fun u => D.applyContext (A.partialSubstitution y i) u * D.applyContext (A.partialSubstitution x j) v)
    (g := fun u => D.applyContext (A.partialSubstitution y j) v * D.applyContext (A.partialSubstitution x i) u)
    ?_ ?_ ?_ ru

  · have r := rv.applyContext D.toContextAction (A.partialSubstitution x j)
    rw [A.fill_partialSubstitution, ← A.fill_diagonal x y ne rest] at r
    apply ((Arrow.InducedByHomMap.applyContext D.toContextAction (A.partialSubstitution y i) (x i)
          (y i)).compose
      ((Arrow.InducedByHomMap.before (D.applyContext (A.partialSubstitution x j) v) _ (D.grade_applyContext _ gv)).ends
        r.2 rfl r.1 (A.fill_partialSubstitution ..))).imply
    rintro _ _ _ _ ⟨_, rfl, rfl⟩; rfl
  · have r := rv.applyContext D.toContextAction (A.partialSubstitution y j)
    rw [A.fill_partialSubstitution, A.fill_diagonal x y ne.symm (fun k a b => rest k b a)] at r
    apply ((Arrow.InducedByHomMap.applyContext D.toContextAction (A.partialSubstitution x i) (x i)
          (y i)).compose
      ((Arrow.InducedByHomMap.after _ (D.applyContext (A.partialSubstitution y j) v) (D.grade_applyContext _ gv)).ends
        rfl r.1 (A.fill_partialSubstitution ..) r.2)).imply
    rintro _ _ _ _ ⟨_, rfl, rfl⟩; rfl
  · intro g w gw rw'
    rw [D.swap A x y ne rest w v rw'.1 rw'.2 rv.1 rv.2 gw gv hA hx hy,
      koszulSign_zero, Arrow.one_action]

lemma swap_zero (A : Term X True t s)
    (x y : ∀ i, ClosedTerm X True (t i)) {i j : I} (ne : i ≠ j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (u : Arrow C (t i)) (v : Arrow C (t j))
    (ru : u.Route (x i) (y i)) (rv : v.Route (x j) (y j))
    (g : u.grade 0 ∨ v.grade 0)
    (hA : A.HasFiniteFibers d) (hx : ∀ i, (x i).HasFiniteFibers d) (hy : ∀ i,
        (y i).HasFiniteFibers d) :
    D.applyContext (A.partialSubstitution y i) u * D.applyContext (A.partialSubstitution x j) v =
    D.applyContext (A.partialSubstitution y j) v * D.applyContext (A.partialSubstitution x i)
      u := by
  rcases g with gu | gv
  · exact (D.commute_partial_right A x y ne.symm (fun k a b => rest k b a)
      v u rv ru gu hA hx hy).symm
  exact D.commute_partial_right A x y ne rest u v ru rv gv hA hx hy

open scoped Classical in
/-- Intermediate target after changing the coordinates in l. -/
def intermediate (u : ∀ i, Arrow C (t i)) (l : List I) (i : I) : ClosedTerm X True (t i) :=
  if i ∈ l then (u i).tgt else (u i).src

def partialAction (A : Term X True t s) (u : ∀ i, Arrow C (t i)) : List I → Arrow C s
  | [] => C.idArrow (A.plug fun i => (u i).src)
  | i :: l => D.applyContext (A.partialSubstitution (intermediate u l) i) (u i) * partialAction A u l

def indices (I : Type) (h : Finite I) : List I :=
  letI := Fintype.ofFinite I
  (Finset.univ : Finset I).toList

def multiAction (A : Term X True t s) (u : ∀ i, Arrow C (t i)) : Arrow C s :=
  D.partialAction A u (indices I A.finite)

lemma indices_nodup (h : Finite I) : (indices I h).Nodup := Finset.nodup_toList _

lemma indices_mem (h : Finite I) (i : I) : i ∈ indices I h := by
  let := Fintype.ofFinite I
  exact Finset.mem_toList.mpr (Finset.mem_univ i)

variable (A : Term X True t s)
variable (u : ∀ i, Arrow C (t i))

lemma intermediate_out {l : List I} {i} (h : i ∉ l) : intermediate u l i = (u i).src :=
  ite_eq_right h

lemma intermediate_in {l : List I} {i} (h : i ∈ l) : intermediate u l i = (u i).tgt := ite_eq_left h

lemma intermediate_cons_of_ne (l : List I) {i j} (h : i ≠ j) :
    intermediate u (j :: l) i = intermediate u l i := by
  by_cases e : i ∈ l
  · rw [intermediate_in u (show i ∈ j :: l from List.mem_cons.mpr (.inr e)), intermediate_in u e]
  rw [intermediate_out u (show i ∉ j :: l from fun m =>
       (List.mem_cons.mp m).elim h e), intermediate_out u e]

lemma intermediate_nil : intermediate u [] = fun i => (u i).src := by
  funext; simp [intermediate]

lemma intermediate_indices (h : Finite I) : intermediate u (indices I h) = fun i => (u i).tgt :=
  funext fun i => intermediate_in u (indices_mem h i)

lemma intermediate_hasFiniteFibers (hu : ∀ i, (u i).HasFiniteFibers d) (l : List I) (i) :
    (intermediate u l i).HasFiniteFibers d := by
  by_cases h : i ∈ l
  · rw [intermediate_in u h]; exact (hu i).2
  rw [intermediate_out u h]; exact (hu i).1

lemma intermediate_route {l : List I} {i} (h : i ∉ l) :
    (D.applyContext (A.partialSubstitution (intermediate u l) i) (u i)).Route
      (A.plug (intermediate u l)) (A.plug (intermediate u (i :: l))) := by
  constructor
  · rw [D.src_applyContext, ← intermediate_out u h, A.fill_partialSubstitution]
  · rw [D.tgt_applyContext, ← intermediate_in u (List.mem_cons_self (a := i) (l := l))]
    exact A.fill_partialSubstitution_at _ _ _ fun _ n => intermediate_cons_of_ne u l n

lemma partialAction_route {l : List I} (h : l.Nodup) :
    (D.partialAction A u l).Route (A.plug fun i => (u i).src) (A.plug (intermediate u l)) := by
  induction l with
  | nil => rw [partialAction,intermediate_nil]; exact C.route_idArrow _
  | cons i l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp h
    rw [partialAction]
    exact (D.intermediate_route A u a).mul (ih b)

lemma partialAction_hasFiniteFibers (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d)
    {l : List I} (n : l.Nodup) :
    (D.partialAction A u l).HasFiniteFibers d :=
  (D.partialAction_route A u n).hasFiniteFibers (h.plug fun i => (hu i).1)
    (h.plug (intermediate_hasFiniteFibers u hu l))

lemma multiAction_path :
    (D.multiAction A u).Route (A.plug fun i => (u i).src) (A.plug fun i => (u i).tgt) := by
  have := D.partialAction_route A u (indices_nodup A.finite)
  rw [intermediate_indices] at this
  exact this

lemma src_multiAction :
    (D.multiAction A u).src = A.plug fun i => (u i).src := (D.multiAction_path ..).1

lemma tgt_multiAction :
    (D.multiAction A u).tgt = A.plug fun i => (u i).tgt := (D.multiAction_path ..).2

lemma multiAction_route {x y : ∀ i, ClosedTerm X True (t i)}
    (r : ∀ i, (u i).Route (x i) (y i)) :
    (D.multiAction A u).Route (A.plug x) (A.plug y) := by
  rw [← funext fun i => (r i).1, ← funext fun i => (r i).2]
  exact D.multiAction_path ..

lemma multiAction_hasFiniteFibers (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) :
    (D.multiAction A u).HasFiniteFibers d := D.partialAction_hasFiniteFibers A u h hu
      (indices_nodup _)

lemma multiAction_grade (g : ∀ i, (u i).grade 0) : (D.multiAction A u).grade 0 := by
  unfold multiAction
  generalize indices I A.finite = l
  induction l with
  | nil => rw [partialAction]; exact C.grade_idArrow _
  | cons i l ih =>
    rw [partialAction]; exact Arrow.grade_zero_mul (D.grade_applyContext _ (g i)) ih

lemma multiAction_idArrow (x : ∀ i, ClosedTerm X True (t i)) (h : A.HasFiniteFibers d)
    (hx : ∀ i, (x i).HasFiniteFibers d) :
    D.multiAction A (fun i => C.idArrow (x i)) = C.idArrow (A.plug x) := by
  unfold multiAction
  generalize indices I A.finite = l
  induction l with
  | nil => rw [partialAction]
  | cons i l ih =>
    have e : intermediate (fun i => C.idArrow (x i)) l = x := by
      funext j
      by_cases k : j ∈ l
      · exact intermediate_in (fun i => C.idArrow (x i)) k
      exact intermediate_out (fun i => C.idArrow (x i)) k
    rw [partialAction, ih, e, D.applyContext_idArrow _ _ (h.partialSubstitution hx i) (hx i),
        A.fill_partialSubstitution]
    exact Interpretation.idArrow_mul (C.idArrow _)

lemma multiAction_empty [IsEmpty I] :
    D.multiAction A u = C.idArrow (A.plug fun i => (u i).src) := by
  unfold multiAction
  generalize indices I A.finite = l
  cases l with
  | nil => rw [partialAction]
  | cons i => exact isEmptyElim i

private lemma intermediate_same (v : ∀ i, Arrow C (t i))
    (src : ∀ i, (v i).src = (u i).src)
    (l : List I) (present : ∀ i ∈ l, v i = u i) :
    intermediate v l = intermediate u l := by
  funext i
  by_cases h : i ∈ l
  · rw [intermediate_in v h, intermediate_in u h, present i h]
  rw [intermediate_out v h, intermediate_out u h, src]

private lemma partialAction_same (v : ∀ i, Arrow C (t i))
    (src : ∀ i, (v i).src = (u i).src)
    (l : List I) (present : ∀ i ∈ l, v i = u i) :
    D.partialAction A v l = D.partialAction A u l := by
  induction l with
  | nil => rw [partialAction,partialAction,funext src]
  | cons i l ih =>
    have o : ∀ j ∈ l, v j = u j := fun j h => present j (List.mem_cons.mpr (.inr h))
    rw [partialAction, partialAction, ih o, intermediate_same u v src l o,
        present i List.mem_cons_self]

private lemma partialAction_post (v : ∀ i, Arrow C (t i))
    (i : I) (w : Arrow C (t i)) (join : w.src = (u i).tgt)
    (here : v i = w * u i) (rest : ∀ j, j ≠ i → v j = u j)
    (cross : ∀ j, j ≠ i → w.grade 0 ∨ (u j).grade 0)
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) (hw : w.HasFiniteFibers d)
    (l : List I) (n : l.Nodup) (m : i ∈ l) :
    D.partialAction A v l =
      D.applyContext (A.partialSubstitution (intermediate u l) i) w * D.partialAction A u l := by

  have hv : ∀ i, (v i).HasFiniteFibers d := by
    intro j
    by_cases e : j = i
    · subst j; rw [here]; exact hw.mul (hu i)
    rw [rest j e]; exact hu j
  have src : ∀ j, (v j).src = (u j).src := by
    intro j
    by_cases e : j = i
    · subst j; rw [here]; rfl
    rw [rest j e]
  have unchanged (l : List I) (j) (e : j ≠ i) : intermediate v l j = intermediate u l j := by
    by_cases jm : j ∈ l
    · rw [intermediate_in v jm, intermediate_in u jm, rest j e]
    rw [intermediate_out v jm, intermediate_out u jm, src]
  induction l with
  | nil => cases m
  | cons j l ih =>
    obtain ⟨out, no⟩ := List.nodup_cons.mp n
    rw [partialAction, partialAction]
    rcases List.mem_cons.mp m with rfl | m'
    · have o : ∀ j ∈ l, v j = u j := fun j jm =>
        rest j (fun e => out (e ▸ jm))
      rw [D.partialAction_same A u v src l o, intermediate_same u v src l o, here,
        D.applyContext_mul _ _ _ join (h.partialSubstitution (intermediate_hasFiniteFibers u hu l) _) hw (hu _), mul_assoc]
      rw [A.partialSubstitution_eq (intermediate u l) _ _
          (fun _ e => intermediate_cons_of_ne u l e)]

    · have ne : j ≠ i := fun e => out (e.symm ▸ m')
      have rw' : w.Route (intermediate u l i) (intermediate v (j :: l) i) := by
        rw [intermediate_cons_of_ne v l ne.symm, intermediate_in u m', intermediate_in v m', here]
        exact ⟨join, rfl⟩
      have ru : (u j).Route (intermediate u l j) (intermediate v (j :: l) j) := by
        rw [intermediate_out u out, intermediate_in v List.mem_cons_self, rest j ne]
        exact (u j).route
      have swap := D.swap_zero A (intermediate u l) (intermediate v (j :: l)) ne
        (fun k a b => ((intermediate_cons_of_ne v l a).trans (unchanged l k b)).symm)
        (u j) w ru rw' (cross j ne).symm h (intermediate_hasFiniteFibers u hu l) (intermediate_hasFiniteFibers v hv _)
      rw [ih no m', rest j ne, ← mul_assoc,
        A.partialSubstitution_eq (intermediate v l) j (intermediate v (j :: l)) (fun _ e => intermediate_cons_of_ne v l e),
        swap, mul_assoc,
        ← A.partialSubstitution_eq (intermediate u (j :: l)) i _ (unchanged _)]

lemma multiAction_post (v : ∀ i, Arrow C (t i))
    (i : I) (w : Arrow C (t i)) (join : w.src = (u i).tgt)
    (here : v i = w * u i) (rest : ∀ j, j ≠ i → v j = u j)
    (cross : ∀ j, j ≠ i → w.grade 0 ∨ (u j).grade 0)

    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) (hw : w.HasFiniteFibers d) :
    D.multiAction A v =
      D.applyContext (A.partialSubstitution (fun j => (u j).tgt) i) w * D.multiAction A u := by
  have := D.partialAction_post A u v i w join here rest cross h hu hw _
    (indices_nodup A.finite) (indices_mem _ _)
  rw [intermediate_indices] at this
  exact this

lemma multiAction_one (x : ∀ i, ClosedTerm X True (t i)) (i : I)
    (hx : ∀ i, (u i).src = x i)
    (rest : ∀ j, j ≠ i → u j = C.idArrow (x j))
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) :
    D.multiAction A u = D.applyContext (A.partialSubstitution x i) (u i) := by
  have fx : ∀ i, (x i).HasFiniteFibers d := fun i => hx i ▸ (hu i).1
  rw [D.multiAction_post A (fun j => C.idArrow (x j)) u i (u i) (hx i)
    (Arrow.mul_pt (hx i)).symm rest
    (fun _ _ => .inr (C.grade_idArrow _)) h (fun i => .point (fx i)) (hu i),
    D.multiAction_idArrow A x h fx]
  change D.applyContext (A.partialSubstitution x i) (u i) * _ = _
  apply Arrow.mul_pt
  rw [D.src_applyContext, hx, A.fill_partialSubstitution]

lemma multiAction_context (B : Context X True a s)
    (v : Unit → Arrow C a) (h : B.HasFiniteFibers d) (hv : ∀ i, (v i).HasFiniteFibers d) :
    D.multiAction B v = D.applyContext B (v ()) := by
  rw [D.multiAction_one B v (fun i => (v i).src) () (fun _ => rfl)
    (fun _ n => (n rfl).elim) h hv,
    ← B.test_partialSubstitution (fun i => (v i).src) () B rfl rfl]

def Sparse : Prop := ∀ i j, j ≠ i → (u i).grade 0 ∨ (u j).grade 0

lemma Sparse.zero {u : ∀ i, Arrow C (t i)}
    (g : ∀ i, (u i).grade 0) : Sparse u :=
  fun i _ _ => .inl (g i)

lemma Sparse.except {u : ∀ i, Arrow C (t i)}
    (i : I) (g : ∀ j, j ≠ i → (u j).grade 0) : Sparse u := by
  intro j k ne
  by_cases h : j = i
  · subst j; exact .inr (g k ne)
  exact .inl (g j h)

def PartialInputs (p : ∀ i, Arrow C (t i)) :=
  ∀ i, p i = u i ∨ p i = C.idArrow (u i).src

namespace PartialInputs
variable {u} {p : ∀ i, Arrow C (t i)}

lemma hasFiniteFibers (hp : PartialInputs u p) (hu : ∀ i, (u i).HasFiniteFibers d) (i) :
    (p i).HasFiniteFibers d := by
  rcases hp i with h | h
  · rw [h]; exact hu i
  · rw [h]; exact .point (hu i).1

lemma grade (hp : PartialInputs u p) (i) (g : (u i).grade 0) : (p i).grade 0 := by
  rcases hp i with h | h
  · rw [h]; exact g
  · rw [h]; exact C.grade_idArrow _

lemma steps [Finite I] (P : (∀ i, Arrow C (t i)) → Prop)
    (base : P (fun i => C.idArrow (u i).src))
    (step : ∀ (i : I) p q, PartialInputs u p → PartialInputs u q →
      (u i).src = (p i).tgt → q i = u i * p i → (∀ j, j ≠ i → q j = p j) →
      P p → P q) :
    P u := by
  classical
  let := Fintype.ofFinite I
  let play (s : Finset I) (i) := if i ∈ s then u i else C.idArrow (u i).src
  have part s : PartialInputs u (play s) := by
    intro i
    by_cases h : i ∈ s
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  suffices h : ∀ s, P (play s) by
    have : play Finset.univ = u := funext fun i => ite_eq_left (Finset.mem_univ i)
    exact this ▸ h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : play ∅ = fun i => C.idArrow (u i).src := funext fun i =>
      ite_eq_right (Finset.notMem_empty i)
    rw [this]; exact base
  | @insert i s hi ih =>
    refine step i _ _ (part s) (part _) ?_ ?_ ?_ ih
    · simp [play, hi, Interpretation.tgt_idArrow]
    · simp [play, hi, Interpretation.mul_idArrow]
    · intro j n
      simp [play, n]

end PartialInputs

lemma multiAction_induction (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d)
    (sp : Sparse u)
    (P : (∀ i, Arrow C (t i)) → Prop)
    (base : P (fun i => C.idArrow (u i).src))
    (step : ∀ (i : I) p q, PartialInputs u p → PartialInputs u q →
      (u i).src = (p i).tgt → q i = u i * p i → (∀ j, j ≠ i → q j = p j) →
      P p →
      D.multiAction A q =
        D.applyContext (A.partialSubstitution (fun j => (p j).tgt) i) (u i) * D.multiAction A p →
      P q) :
    P u := by
  have := A.finite
  apply PartialInputs.steps P base
  intro i p q hp hq join here rest ih
  apply step i p q hp hq join here rest ih
  exact D.multiAction_post A p q i (u i) join here rest
    (fun j n => (sp i j n).imp_right (hp.grade j)) h (hp.hasFiniteFibers hu) (hu i)

lemma multiAction_mul (v : ∀ i, Arrow C (t i))
    (join : ∀ i, (u i).src = (v i).tgt) (sp : Sparse u)
    (cross : ∀ i j, j ≠ i → (u i).grade 0 ∨ (v j).grade 0)
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) (hv : ∀ i,
        (v i).HasFiniteFibers d) :
    D.multiAction A (fun i => u i * v i) =
      D.multiAction A u * D.multiAction A v := by
  apply D.multiAction_induction A u h hu sp
    (fun p => D.multiAction A (fun i => p i * v i) = D.multiAction A p * D.multiAction A v)
  · rw [D.multiAction_idArrow _ _ h (fun i => (hu i).1),
      funext fun i => Arrow.pt_mul (join i).symm,
      funext join]
    exact (D.multiAction_path A v).after.symm
  intro i p q hp _ k here rest ih eqn
  have grades (j) (n : j ≠ i) :
      (u i).grade 0 ∨ (p j * v j).grade 0 := by
    rcases sp i j n with a|b
    · exact .inl a
    rcases cross i j n with a|c
    · exact .inl a
    exact .inr (Arrow.grade_zero_mul (hp.grade j b) c)
  rw [eqn, mul_assoc, ← ih]
  exact D.multiAction_post A (fun j => p j * v j) _ i (u i) k
    (by simp only [here, mul_assoc]) (fun j n => by rw [rest j n]) grades h
    (fun j => (hp.hasFiniteFibers hu j).mul (hv j)) (hu i)

lemma multiAction_mul_left (v : ∀ i, Arrow C (t i))
    (join : ∀ i, (u i).src = (v i).tgt)
    (g : ∀ i, (u i).grade 0)
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) (hv : ∀ i,
        (v i).HasFiniteFibers d) :
    D.multiAction A (fun i => u i * v i) =
      D.multiAction A u * D.multiAction A v :=
  D.multiAction_mul A u v join (.zero g) (fun i _ _ => .inl (g i)) h hu hv

lemma multiAction_mul_right (v : ∀ i, Arrow C (t i))
    (join : ∀ i, (u i).src = (v i).tgt) (sp : Sparse u)
    (g : ∀ i, (v i).grade 0)
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) (hv : ∀ i,
        (v i).HasFiniteFibers d) :
    D.multiAction A (fun i => u i * v i) =
      D.multiAction A u * D.multiAction A v :=
  D.multiAction_mul A u v join sp (fun _ j _ => .inr (g j)) h hu hv

lemma multiAction_square (p q : ∀ i, Arrow C (t i))
    (v : ∀ i, Arrow C (t i))
    (sq : ∀ i, Arrow.Square (p i) (q i) (u i) (v i))
    (gp : ∀ i, (p i).grade 0) (gq : ∀ i, (q i).grade 0) (sp : Sparse v)
    (h : A.HasFiniteFibers d) (fp : ∀ i, (p i).HasFiniteFibers d) (fq : ∀ i,
        (q i).HasFiniteFibers d) :
    Arrow.Square (D.multiAction A p) (D.multiAction A q) (D.multiAction A u)
      (D.multiAction A v) := by
  constructor
  · rw [src_multiAction, src_multiAction]
    exact D.multiAction_route A u (fun i => (sq i).top)
  · rw [tgt_multiAction, tgt_multiAction]
    exact D.multiAction_route A v (fun i => (sq i).bot)
  rw [← D.multiAction_mul_left A q u (fun i => (sq i).top.2.symm) gq h fq
      (fun i => (sq i).top.hasFiniteFibers (fp i).1 (fq i).1),
    funext fun i => (sq i).comm,
    D.multiAction_mul_right A v p (fun i => (sq i).bot.1) sp gp h
      (fun i => (sq i).bot.hasFiniteFibers (fp i).2 (fq i).2) fp]

lemma multiAction_pairing (v : ∀ i, Arrow C (t i))
    (p : ∀ i, (u i).InversePair (v i))
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) :
    (D.multiAction A u).InversePair (D.multiAction A v) := by
  have hv := fun i => (p i).route.hasFiniteFibers (hu i).2 (hu i).1

  refine ⟨D.multiAction_grade A u (fun i => (p i).grade),
    D.multiAction_grade A v (fun i => (p i).grade'), ?_, ?_, ?_⟩
  · rw [tgt_multiAction, src_multiAction]
    exact D.multiAction_route A v (fun i => (p i).route)
  · rw [← D.multiAction_mul_left A u v (fun i => (p i).route.2.symm)
        (fun i => (p i).grade) h hu hv, funext fun i => (p i).cancel,
      D.multiAction_idArrow _ _ h (fun i => (hu i).2), tgt_multiAction]
  · rw [← D.multiAction_mul_left A v u (fun i => (p i).route.1)
        (fun i => (p i).grade') h hv hu, funext fun i => (p i).cancel',
      D.multiAction_idArrow _ _ h (fun i => (hu i).1), src_multiAction]

lemma multiAction_iso (iso : ∀ i, (u i).IsIso)
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) :
    (D.multiAction A u).IsIso :=
  ⟨_, D.multiAction_pairing A u _ (fun i => (iso i).pair) h hu⟩

variable {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
  {r : ∀ i, J i → K}

lemma multiAction_splice (b : ∀ k, Site (R k)) (hr : InputPartition r)
    (B : ∀ i, Term X True (fun j => b (r i j)) (t i))
    (v : ∀ k, Arrow C (b k)) (sp : Sparse v)
    (h : A.HasFiniteFibers d) (hb : ∀ i, (B i).HasFiniteFibers d) (hv : ∀ k,
        (v k).HasFiniteFibers d) :
    D.multiAction (A.splice b hr B) v =
      D.multiAction A (fun i => D.multiAction (B i) (fun j => v (r i j))) := by
  let child (p : ∀ k, Arrow C (b k)) (i : I) :=
    D.multiAction (B i) (fun j => p (r i j))
  refine D.multiAction_induction (A.splice b hr B) v (h.splice hb) hv sp
    (fun p => D.multiAction (A.splice b hr B) p = D.multiAction A (child p)) ?_ ?_
  · have kids : child (fun k => C.idArrow (v k).src) =
        fun i => C.idArrow ((B i).plug fun j => (v (r i j)).src) :=
      funext fun i => D.multiAction_idArrow _ _ (hb i) (fun _ => (hv _).1)
    rw [D.multiAction_idArrow _ _ (h.splice hb) (fun _ => (hv _).1),
      kids, D.multiAction_idArrow _ _ h (fun i => (hb i).plug fun _ => (hv _).1),
      Term.plug_splice]
  intro k p q hp _ join here rest ih eqn
  obtain ⟨⟨i, j⟩, rfl⟩ := hr.2 k

  let Y i := (child p i).tgt
  have Yeq i : Y i = (B i).plug fun j => (p (r i j)).tgt :=
    D.tgt_multiAction ..
  let m := (B i).partialSubstitution (fun j => (p (r i j)).tgt) j
  have mf := (hb i).partialSubstitution (fun j => (hp.hasFiniteFibers hv (r i j)).2) j
  have cf i : (child p i).HasFiniteFibers d :=
    D.multiAction_hasFiniteFibers _ _ (hb i) (fun _ => hp.hasFiniteFibers hv _)
  have yf i : (Y i).HasFiniteFibers d := (cf i).2
  have drill : (A.partialSubstitution Y i).pre m =
      (A.splice b hr B).partialSubstitution (fun k => (p k).tgt) (r i j) := by
    refine Term.test_partialSubstitution _ _ _ _ ?_ ?_
    · rw [Context.pre_e, A.partialSubstitution_placements, (B i).partialSubstitution_placements,
          Term.splice_placements]
    · rw [Context.fill_pre, (B i).fill_partialSubstitution, ← Yeq, A.fill_partialSubstitution,
          Term.plug_splice,
        ← funext Yeq]

  have far {l} (n : l ≠ i) (s : J l) : r l s ≠ r i j :=
    fun e => n (congrArg Sigma.fst (show (⟨l, s⟩ : Sigma J) = ⟨i, j⟩ from hr.1 e))
  have near {s} (n : s ≠ j) : r i s ≠ r i j := by
    intro e
    have eq : (⟨i, s⟩ : Sigma J) = ⟨i, j⟩ := hr.1 e
    exact n (eq_of_heq (Sigma.mk.inj eq).2)

  have flat (ng : ¬(v (r i j)).grade 0) k (n : k ≠ r i j) :
      (p k).grade 0 := hp.grade k ((sp _ _ n).resolve_left ng)

  have moved : child q i = D.applyContext m (v (r i j)) * child p i := by
    refine D.multiAction_post (B i) (fun s => p (r i s)) (fun s => q (r i s))
      j (v (r i j)) join here (fun s n => rest _ (near n))
      ?_ (hb i) (fun _ => hp.hasFiniteFibers hv _) (hv _)
    intro s n
    exact (sp _ _ (near n)).imp_right (hp.grade _)

  rw [eqn, ih, ← drill, D.applyContext_pre _ _ _ (h.partialSubstitution yf i) mf (hv _)]
  refine (D.multiAction_post A (child p) (child q) i (D.applyContext m (v (r i j))) ?_
    moved ?_ ?_ h cf ((hv _).applyContext mf D.toContextAction)).symm

  · change _ = Y i
    rw [D.src_applyContext, join, Yeq]
    exact (B i).fill_partialSubstitution ..
  · intro l n
    exact congrArg (D.multiAction (B l)) (funext fun s => rest _ (far n s))
  · intro l n
    by_cases g : (v (r i j)).grade 0
    · exact .inl (D.grade_applyContext _ g)
    exact .inr (D.multiAction_grade _ _ (fun s => flat g _ (far n s)))

end RestrictedTransport

end

end OAI.Geometry.Skein.WeightedTangle
