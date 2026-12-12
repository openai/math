import OAI.CategoryTheory.BigradedDG.Morita.AdditiveActions
import OAI.CategoryTheory.BigradedDG.Morita.DotProjectors

/-!
Delooping decompositions yield retracts of sums of shifts on the diagonal and comparison maps
between the reduced objects.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Bimodule.comp
open Multimap Dotted

variable {J : Type} {I K : J → Type}

lemma Dotted.dotShift_sigma [Fintype J] (I : J → Type) [∀ j, Finite (I j)] :
    dotShift (Sigma I) = ∑ j, dotShift (I j) := by
  let : ∀ j, Fintype (I j) := fun _ => Fintype.ofFinite _
  unfold dotShift
  simp_rw [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

namespace GradedMultimap

variable {S : J → BundledCategory} {T : BundledCategory} {f : (∀ j, S j) → T}
  (s : GradedMultimap S T f)
variable {x : ∀ j, (S j).Dotted (I j)} {y : ∀ j, (S j).Dotted (K j)}
variable {z : ∀ j, S j}
variable {a b : ∀ j, (S j).cohomology (x j).obj (z j)}

open Function

lemma congruentModDots_one [DecidableEq J] (j : J) (fa : ∀ k, k ≠ j → HomologicalZero (a k))
    {u v} (h : (x j).CongruentModDots u v) :
    (s.dotted x).CongruentModDots (s.map (update a j u)) (s.map (update a j v)) := by
  induction h with
  | refl _ => exact .refl _
  | step r t i =>
    rw [(s.map_update_linear _ j fa).map_add]
    have e : s.map (update a j (t ⋄ (x j).dot i)) =
        s.map (update a j t) ⋄ (s.dotted x).dot ⟨j, i⟩ := by
      have fc k (hk : k ≠ j) : HomologicalZero (update a j t k) := by
        rw [update_of_ne hk]
        exact fa k hk
      dsimp only [dotted]
      rw [s.slotEndMap_eq, ← s.map_mul _ _ (commonActive_at j fc (insertEnd_cold _ _ _))]
      apply congrArg
      funext k
      by_cases hk : k = j
      · subst k
        rw [update_self, update_self, insertEnd_here]
      rw [update_of_ne hk, update_of_ne hk, insertEnd_there _ _ hk, cohomComp_id]
    rw [e]
    exact .step ..
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma descends {c : ∀ j, (S j).cohomology (x j).obj (y j).obj}
    (fc : ∀ j, HomologicalZero (c j)) (h : ∀ j, (x j).Descends (y j) (c j)) :
    (s.dotted x).Descends (s.dotted y) (s.map c) := by
  classical
  rintro ⟨j, i⟩
  have fc' (k) (_ : k ≠ j) := fc k
  have e : (s.dotted y).dot ⟨j, i⟩ ⋄ s.map c =
      s.map (update c j ((y j).dot i ⋄ c j)) := by
    dsimp only [dotted]
    rw [s.slotEndMap_eq, ← s.map_mul _ _ (commonActive_at j (insertEnd_cold _ _ _) fc')]
    apply congrArg
    funext k
    by_cases hk : k = j
    · subst k; rw [update_self, insertEnd_here]
    rw [update_of_ne hk, insertEnd_there _ _ hk, id_cohomComp]
  rw [e, ← (s.map_update_linear _ _ fc').map_zero]
  exact s.congruentModDots_one j fc' (h j i)

private lemma congruentModDots_finset (w : Finset J)
    (fa : ∀ j, HomologicalZero (a j)) (fb : ∀ j, HomologicalZero (b j))
    (h : ∀ j, (x j).CongruentModDots (a j) (b j)) (away : ∀ j ∉ w, a j = b j) :
    (s.dotted x).CongruentModDots (s.map a) (s.map b) := by
  classical
  induction w using Finset.induction_on generalizing a with
  | empty =>
    rw [show a = b from funext (fun j => away j (Finset.notMem_empty _))]
    exact .refl _
  | @insert j w _ ih =>
    have t := s.congruentModDots_one j (a := a) (fun k _ => fa k) (h j)
    rw [update_eq_self] at t
    refine t.trans (ih ?_ ?_ ?_)
    · intro k
      by_cases e : k = j
      · subst k; rw [update_self]; exact fb _
      · rw [update_of_ne e]; exact fa _
    · intro k
      by_cases e : k = j
      · subst k; rw [update_self]; exact .refl _
      · rw [update_of_ne e]; exact h _
    · intro k hk
      by_cases e : k = j
      · subst k; rw [update_self]
      · rw [update_of_ne e]; exact away _ (by simp [e, hk])

variable [Finite J]

lemma congruentModDots (fa : ∀ j, HomologicalZero (a j)) (fb : ∀ j, HomologicalZero (b j))
    (h : ∀ j, (x j).CongruentModDots (a j) (b j)) :
    (s.dotted x).CongruentModDots (s.map a) (s.map b) :=
  letI := Fintype.ofFinite J
  s.congruentModDots_finset Finset.univ fa fb h (by simp)

lemma congruentModDots_cancel {p : ∀ j, (S j).cohomology (z j) (x j).obj}
    (fp : ∀ j, HomologicalZero (p j)) (fa : ∀ j, HomologicalZero (a j))
    (h : ∀ j, (x j).CongruentModDots (p j ⋄ a j) ((S j).one _)) :
    (s.dotted x).CongruentModDots (s.map p ⋄ s.map a) (T.one _) := by
  have fc (j) : HomologicalZero (p j ⋄ a j) := by
    obtain ⟨q, hp⟩ := fp j
    obtain ⟨r, ha⟩ := fa j
    exact ⟨q+r, (hp.mul ha).of_degree_eq (by ext <;> simp)⟩
  have := s.congruentModDots fc (fun _ => homologicalZero_id _) h
  rwa [s.map_mul _ _ (commonActive_homologicalZero fp fa), s.map_one] at this

variable [∀ j, Finite (I j)] [∀ j, Finite (K j)]

lemma reducedIsomorphic_zero (h : ∀ j, (x j).ReducedIsomorphic (y j) 0) :
    (s.dotted x).ReducedIsomorphic (s.dotted y) 0 := by
  let := Fintype.ofFinite J
  let p j := Classical.choice (h j)
  have fu j : HomologicalZero (p j).u := by
    let d := (0 : Degree) + dotShift (K j) - dotShift (I j)
    exact ⟨d.2, (p j).degree_u.of_degree_eq (Prod.ext (by simp [dotShift]) rfl)⟩
  have fv j : HomologicalZero (p j).v := by
    let d := -(0 : Degree) + dotShift (I j) - dotShift (K j)
    exact ⟨d.2, (p j).degree_v.of_degree_eq (Prod.ext (by simp [dotShift]) rfl)⟩

  refine ⟨⟨_, _,
    (s.gr_sum (singleActive_homologicalZero fu) _ (fun j => (p j).degree_u)).of_degree_eq ?_,
    (s.gr_sum (singleActive_homologicalZero fv) _ (fun j => (p j).degree_v)).of_degree_eq ?_,
    s.descends fu (fun j => (p j).descends_u), s.descends fv (fun j => (p j).descends_v),
    s.congruentModDots_cancel fv fu (fun j => (p j).vu),
    s.congruentModDots_cancel fu fv (fun j => (p j).uv)⟩⟩ <;>
    simp [dotShift_sigma, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]

lemma reduction (h : ∀ j, (x j).Reduction (z j)) :
    (s.dotted x).Reduction (f z) := by
  let : IsEmpty (Sigma (fun _ : J => Empty)) := ⟨fun j => j.2.elim⟩
  exact (ReducedIsomorphic.of_shiftedIso (x := unmarked (f z))
      (y := s.dotted (fun j => unmarked (z j)))
    (.refl ..)).diagonalRetract (s.reducedIsomorphic_zero h)

lemma reducedIsomorphic (done : ∀ j, (S j).IsComplete)
    {d : J → Degree} (h : ∀ j, (x j).ReducedIsomorphic (y j) (d j)) :
    (s.dotted x).ReducedIsomorphic (s.dotted y) (∑ᶠ j, d j) := by
  let p j := (done j).shift.some.iso (d j) (x j).obj
  have g j := (x j).shiftedIsomorphic_along (p j)
  exact (s.shiftedIsomorphic g).reducedIsomorphic.diagonalRetract (s.reducedIsomorphic_zero fun j =>
    ((g j).reducedIsomorphic.symm.trans (h j)).cast (add_neg_cancel _))

lemma reducedIsomorphic_here (done : ∀ j, (S j).IsComplete) (j : J)
    {d} (h : (x j).ReducedIsomorphic (y j) d)
    (away : ∀ k, k ≠ j → (x k).ReducedIsomorphic (y k) 0) :
    (s.dotted x).ReducedIsomorphic (s.dotted y) d := by
  classical
  refine (s.reducedIsomorphic done (d := fun k => if k = j then d else 0) ?_).cast ?_
  · intro k
    split
    · subst k; exact h
    · exact away _ ‹_›
  · rw [finsum_eq_single _ j (fun _ h => ite_eq_right h), ite_eq_left rfl]

end GradedMultimap

namespace Dotted

variable {S T : BundledCategory} {L : Type}
variable {x : S.Dotted J} {y : S.Dotted L} {a : S}
variable {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful)

include ff

lemma CongruentModDots.of_map {u v : S.cohomology x.obj a}
    (h : (F.dotted x).CongruentModDots (F.mapCohomology u) (F.mapCohomology v)) :
    x.CongruentModDots u v := by
  suffices t : ∀ {u v : T.cohomology _ (F.obj a)}, (F.dotted x).CongruentModDots u v →
      x.CongruentModDots (F.mapCohomology.inv (ff _ _) u) (F.mapCohomology.inv (ff _ _) v) from
    (by simpa only [CohomologyMap.inv_apply] using t h)
  intro u v e
  induction e with
  | refl _ => exact .refl _
  | step r s i =>
    have eq : (F.mapCohomology.inv (ff _ _)) (s ⋄ (F.dotted x).dot i) =
        (F.mapCohomology.inv (ff _ _) s) ⋄ x.dot i := by
      apply show Function.Injective F.mapCohomology from (ff _ _).injective
      rw [CohomologyMap.apply_inv, F.h_mul, CohomologyMap.apply_inv]
    rw [map_add, eq]
    exact .step ..
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma Descends.of_map {u : S.cohomology x.obj y.obj} (h : (F.dotted x).Descends (F.dotted y)
      (F.mapCohomology u)) :
    x.Descends y u := by
  intro j
  apply CongruentModDots.of_map ff
  rw [F.h_mul, map_zero]
  exact h j

lemma ReducedIsomorphic.of_map {d} (h : (F.dotted x).ReducedIsomorphic (F.dotted y) d) :
    x.ReducedIsomorphic y d := by
  obtain ⟨p⟩ := h
  refine ⟨⟨_, _, (F.mapCohomology.inv (ff _ _)).map_degree p.degree_u,
        (F.mapCohomology.inv (ff _ _)).map_degree p.degree_v,
    .of_map ff ?_, .of_map ff ?_, .of_map ff ?_, .of_map ff ?_⟩⟩
  · rw [CohomologyMap.apply_inv]; exact p.descends_u
  · rw [CohomologyMap.apply_inv]; exact p.descends_v
  · rw [F.h_mul, CohomologyMap.apply_inv, CohomologyMap.apply_inv, F.h_one]; exact p.vu
  · rw [F.h_mul, CohomologyMap.apply_inv, CohomologyMap.apply_inv, F.h_one]; exact p.uv

end Dotted

variable {S T : BundledCategory} {w x y z : S} {d : Degree}

def Deloops (S : BundledCategory) (x y : S) : Prop :=
  ∃ p : S.Dotted (Option Empty), p.obj = y ∧ (unmarked x).AdmitsDelooping p

namespace Deloops

lemma shift (h : S.Deloops x y) (s : S.ShiftedIso x w d) (t : S.ShiftedIso y z d) :
    S.Deloops w z := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p.along t, rfl, hp.shiftedIsomorphic (.of_empty s) (p.shiftedIsomorphic_along _)⟩

lemma diagonalRetract (h : S.Deloops x y) (s : S.Isomorphic x w) (t : S.Isomorphic y z) :
    S.Deloops w z := h.shift s.some.change t.some.change

lemma diagonalRetract_more (h : S.Deloops x y) (t : S.Isomorphic y z) :
    S.Deloops x z := h.diagonalRetract (.refl ..) t

lemma map (h : S.Deloops x y) (F : S ⥤ₕ T) :
    T.Deloops (F.obj x) (F.obj y) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨F.dotted p, rfl, (hp.map F).shiftedIsomorphic (.of_empty (.refl ..)) (.refl _)⟩

lemma of_map {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful)
    (h : T.Deloops (F.obj x) (F.obj y)) :
    S.Deloops x y := by
  obtain ⟨p, e, hp⟩ := h
  obtain ⟨q, eq, hq⟩ := Dotted.exists_over (d := 0) ff y p (by rw [e]; exact .refl ..)
  exact ⟨q, eq, .of_map ff (hp.shiftedIsomorphic (.of_empty (.refl ..)) (DotIsomorphic.symm hq))⟩

def weight (b : Bool) : Degree := if b then (0, 1) else (0, -1)

end Deloops

namespace Dotted.Delooping

variable {x : S.Dotted J} {y : S.Dotted (Option J)} (b : Delooping x y)

def entry (i : Bool) := if i then y.dot none ⋄ b.u else b.u

def exit (i : Bool) := if i then b.v else b.v ⋄ y.dot none

lemma gr_entry (i : Bool) : Homogeneous (Deloops.weight i) (b.entry i) := by
  cases i
  · exact b.u_gr
  · exact b.top_gr

lemma gr_exit (i : Bool) : Homogeneous (-Deloops.weight i) (b.exit i) := by
  cases i
  · exact b.bot_gr.of_degree_eq (by decide)
  · exact b.v_gr.of_degree_eq (by decide)

lemma diag (i : Bool) : b.exit i ⋄ b.entry i = S.one _ := by
  cases i
  · exact (cohomComp_assoc ..).trans b.dottedComposite
  · exact b.dottedComposite

lemma cross_term_zero {i j : Bool} (h : i ≠ j) : b.exit i ⋄ b.entry j = 0 := by
  cases i <;> cases j
  · exact (h rfl).elim
  · change (b.v ⋄ y.dot none) ⋄ y.dot none ⋄ b.u = _
    rw [cohomComp_assoc, b.top_zero, map_zero]
  · exact b.composite_zero
  · exact (h rfl).elim

lemma both : ∑ i, b.entry i ⋄ b.exit i = S.one _ := by
  rw [Fintype.sum_bool, add_comm]
  change b.u ⋄ b.v ⋄ y.dot none + (y.dot none ⋄ b.u) ⋄ b.v = _
  rw [cohomComp_assoc, b.sum_eq_id]

def biproduct {w : Bool → S} (s : ∀ i, S.ShiftedIso x.obj (w i) (Deloops.weight i)) :
    S.Biproduct w y.obj where
  pieces i := {
    inl := b.entry i ⋄ (s i).inv
    out := (s i).val ⋄ b.exit i
    deg_inl := ((b.gr_entry i).mul (s i).grInv).of_degree_eq (add_neg_cancel _)
    deg_out := ((s i).gr.mul (b.gr_exit i)).of_degree_eq (add_neg_cancel _)
    id := by rw [cohomComp_assoc, ← cohomComp_assoc (b.exit _), b.diag, id_cohomComp]; exact (s i).cancel.1
  }
  disj i j h := by
    change ((s i).val ⋄ b.exit i) ⋄ b.entry j ⋄ (s j).inv = _
    rw [cohomComp_assoc, ← cohomComp_assoc (b.exit _), b.cross_term_zero h, map_zero,
        LinearMap.zero_apply, map_zero]
  total := by
    rw [← b.both]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (b.entry i ⋄ (s i).inv) ⋄ (s i).val ⋄ b.exit i = _
    rw [cohomComp_assoc, ← cohomComp_assoc (s i).inv, (s i).cancel.2, id_cohomComp]

end Dotted.Delooping

namespace Deloops

lemma biproduct (h : S.Deloops x y) {w : Bool → S} (s : ∀ i, S.ShiftedIso x (w i) (weight i)) :
    Nonempty (S.Biproduct w y) :=
  let ⟨_, e, ⟨b⟩⟩ := h
  e ▸ ⟨b.biproduct s⟩

abbrev Pair (S : BundledCategory) (x y : S) :=
  ∃ w : Bool → S, (∀ i, Nonempty (S.ShiftedIso x (w i) (weight i))) ∧ Nonempty (S.Biproduct w y)

lemma pair (h : S.Deloops x y) (t : S.Shift) : Pair S x y :=
  ⟨_, fun _ => ⟨t.iso _ _⟩, h.biproduct fun _ => t.iso _ _⟩

lemma compare (h : S.Deloops x y) (k : Pair S x z) : S.Isomorphic y z := by
  obtain ⟨w, s, ⟨q⟩⟩ := k
  obtain ⟨p⟩ := h.biproduct fun i => (s i).some
  exact p.isomorphic q

end Deloops

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
