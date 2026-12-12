import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.CategoryTheory.BigradedDG.Morita.Delooping

/-!
Graded actions in several variables transport biproducts, retracts and delooping decompositions in
any slot.
-/

/-!
## `GradedMultimap` and direct sums

Linearity in each slot. Transport of product retracts and direct sums.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG
open Multimap Function

namespace GradedMultimap

variable {I : Type} {S : I → BundledCategory} {U : BundledCategory} {f : (∀ i, S i) → U}
variable (s : GradedMultimap S U f)
variable {x y : ∀ i, S i}

def ret (p : ∀ i, (S i).Retract (x i) (y i)) :
    U.Retract (f x) (f y) where
  inl := s.map (fun i => (p i).inl)
  out := s.map (fun i => (p i).out)
  deg_inl := s.gr (fun i => (p i).deg_inl)
  deg_out := s.gr (fun i => (p i).deg_out)
  id := by
    rw [← s.map_mul _ _ (commonActive_zero (fun i => (p i).deg_out) (fun i => (p i).deg_inl))]
    simp only [fun i => (p i).id]
    exact s.map_one _

private lemma center_slot {V : BundledCategory} {x y z w : V}
    (a : V.cohomology x y → V.cohomology z w)
    (h : ∀ u, BundledHom.ofHom (a u) = BundledHom.ofHom u) :
    ∃ (d : V.cohomology x z) (c : V.cohomology w y), HomologicalZero d ∧ HomologicalZero c ∧ ∀ u,
      c ⋄ (a u ⋄ d) = u := by
  cases show z = x from congrArg BundledHom.src (h 0)
  cases show w = y from congrArg BundledHom.tgt (h 0)
  exact ⟨V.one _, V.one _, ⟨0, V.underlying.one_degree _⟩, ⟨0, V.underlying.one_degree _⟩,
    fun u => by rw [cohomComp_id,id_cohomComp]; exact BundledHom.ofHom_inj (h u)⟩

private lemma other_slot {T : Type} [Nonempty T]
    {V : BundledCategory} {x y z w : V} {u : V.cohomology x y}
    (a : T → V.cohomology z w)
    (e : ∃ v, ∀ t, BundledHom.ofHom (a t) = BundledHom.id v)
    (ex : z = x)
    (h : HomologicalZero u) :
    ∃ (d : V.cohomology x z) (c : V.cohomology w y), HomologicalZero d ∧ HomologicalZero c ∧ ∀ t,
      HomologicalZero (a t) ∧ c ⋄ (a t ⋄ d) = u := by
  subst x
  obtain ⟨v, e⟩ := e
  let t := Classical.arbitrary T
  have e₀ : z = v := congrArg BundledHom.src (e t)
  subst v
  cases show z = w from congrArg BundledHom.tgt (e t).symm
  refine ⟨V.one _, u, ⟨0, V.underlying.one_degree _⟩, h, fun t => ?_⟩
  rw [show a t = V.one _ from BundledHom.ofHom_inj (e t)]
  exact ⟨⟨0, V.underlying.one_degree _⟩, by rw [cohomComp_id, cohomComp_id]⟩

theorem map_update_linear [DecidableEq I] (a : ∀ j, (S j).cohomology (x j) (y j))
    (i : I) (h : ∀ j, j ≠ i → HomologicalZero (a j)) :
    IsLinearMap ℂ (fun u => s.map (Function.update a i u)) := by
  let k := FixSlots.update x i
  have slot (j : I) :
      ∃ (d : (S j).cohomology (x j) (k.args (x i) j)) (c : (S j).cohomology (k.args (y i) j) (y j)),
        HomologicalZero d ∧ HomologicalZero c ∧ ∀ u : (S i).cohomology (x i) (y i),
        (j ≠ i → HomologicalZero (k.send u j)) ∧
        c ⋄ (k.send u j ⋄ d) = Function.update a i u j := by
    by_cases e : j = i
    · subst j
      obtain ⟨d, c, g, p, r⟩ :=
        center_slot (fun u : (S i).cohomology (x i) (y i) => k.send u i) k.activeSlot
      exact ⟨d, c, g, p, fun u => ⟨fun ne => (ne rfl).elim, by rw [update_self, r]⟩⟩

    · obtain ⟨z, hz⟩ := k.otherSlots j e
      obtain ⟨d, c, g, p, r⟩ := other_slot (fun u : (S i).cohomology (x i) (y i) => k.send u j)
        ⟨z, hz⟩ (update_of_ne e _ _) (h j e)
      exact ⟨d, c, g, p, fun u => ⟨fun _ => (r u).1, by rw [update_of_ne e]; exact (r u).2⟩⟩
  choose d c hd hc r using slot
  have eqn (u : (S i).cohomology (x i) (y i)) :
      s.map (update a i u) = s.map c ⋄ (s.focus k).mapCohomology u ⋄ s.map d := by
    rw [focus_h, ← s.map_mul _ _ ((k.singleActive u).commonActive_left hd),
      ← s.map_mul _ _ (SingleActive.commonActive_right _ hc)]
    · exact congrArg s.toMultimap.map (funext fun j => (r j u).2).symm
    apply singleActive_at i
    intro j e
    obtain ⟨p, g⟩ := (r j u).1 e
    obtain ⟨q, k⟩ := hd j
    have m := g.mul k
    exact ⟨p+q, m⟩
  constructor
  · intro u v
    simp only [eqn, map_add, LinearMap.add_apply]
  · intro c u
    simp only [eqn, map_smul, LinearMap.smul_apply]

lemma map_zero_slot (a : ∀ i, (S i).cohomology (x i) (y i)) (i : I) (e : a i = 0)
    (h : ∀ j, j ≠ i → HomologicalZero (a j)) :
    s.map a = 0 := by
  classical
  have := (s.map_update_linear a i h).map_zero
  rw [← e, update_eq_self] at this
  exact this

section
variable (V : ∀ i, Submodule ℂ ((S i).cohomology (x i) (y i)))

private lemma update_val [DecidableEq I] (m : ∀ i, V i) (i : I) (a : V i) :
    (fun j => (update m i a j).val) =
      update (fun j => (m j).val) i a.val := by
  funext j
  by_cases e : j = i
  · subst j
    rw [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]

def multi (h : ∀ i, ∀ a ∈ V i, HomologicalZero a) :
    MultilinearMap ℂ (fun i => V i) (U.cohomology (f x) (f y)) where
  toFun m := s.map (fun j => (m j).val)
  map_update_add' m i a b := by
    rw [update_val, update_val, update_val]
    exact (s.map_update_linear _ i (fun j _ => h j _ (m j).property)).map_add a.val b.val
  map_update_smul' m i r a := by
    rw [update_val, update_val]
    exact (s.map_update_linear _ i (fun j _ => h j _ (m j).property)).map_smul r a.val

end

variable [DecidableEq I] [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

lemma map_sum_gr (a : ∀ i, J i → (S i).cohomology (x i) (y i)) (d : I → ℤ)
    (h : ∀ i j, Homogeneous (0, d i) (a i j)) :
    s.map (fun i => ∑ j, a i j) = ∑ j : ∀ i, J i, s.map (fun i => a i (j i)) := by
  let V (i : I) : Submodule ℂ ((S i).cohomology (x i) (y i)) :=
    ((S i).homComplex (x i) (y i)).coh.G (0, d i)
  let u (i : I) (j : J i) : V i := ⟨a i j, h i j⟩
  let m := s.multi V (fun _ _ h => ⟨_, h⟩)
  have e : (fun i => ∑ j, a i j) = (fun i => (∑ j, u i j).val) := by
    funext i
    rw [Submodule.coe_sum]
  rw [e]
  exact m.map_sum u

omit [DecidableEq I] [Fintype I] in
lemma ret_disj {z : ∀ i, S i}
    (p : ∀ i, (S i).Retract (x i) (z i))
    (q : ∀ i, (S i).Retract (y i) (z i))
    (i : I) (h : (p i).out ⋄ (q i).inl = 0) :
    (s.ret p).out ⋄ (s.ret q).inl = 0 := by
  refine (s.map_mul _ _ (commonActive_zero (fun i => (p i).deg_out)
    (fun i => (q i).deg_inl))).symm.trans ?_
  refine s.map_zero_slot _ i h (fun j _ => ?_)
  have e := (p j).deg_out.mul (q j).deg_inl
  exact ⟨0, e⟩

omit [DecidableEq I] [Fintype I] in
lemma ret_idem (p : ∀ i, (S i).Retract (x i) (y i)) :
    (s.ret p).idem = s.map (fun i => (p i).idem) :=
  (s.map_mul _ _ (commonActive_zero (fun i => (p i).deg_inl) (fun i => (p i).deg_out))).symm

def biproduct {g : ∀ i, J i → S i} (p : ∀ i, (S i).Biproduct (g i) (x i)) :
    U.Biproduct (fun j : ∀ i, J i => f (fun i => g i (j i))) (f x) where
  pieces j := s.ret (fun i => (p i).pieces (j i))
  disj j j' h := by
    have e : ∃ i, j i ≠ j' i := by
      by_contra! e
      exact h (funext e)
    obtain ⟨i, h⟩ := e
    exact s.ret_disj _ _ i ((p i).disj _ _ h)
  total := by
    calc
      _ = ∑ j : ∀ i, J i, s.map (fun i => ((p i).pieces (j i)).idem) :=
        Finset.sum_congr rfl (fun j _ => s.ret_idem (fun i => (p i).pieces (j i)))
      _ = s.map (fun i => ∑ j, ((p i).pieces j).idem) :=
        (s.map_sum_gr (fun i j => ((p i).pieces j).idem) (fun _ => 0) (fun _ _ => Retract.gr_idem _)).symm
      _ = _ := by simp_rw [Retract.idem,Biproduct.total]; exact s.map_one _

end GradedMultimap

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] QuasiFunctor.mapCohomology QuasiFunctor.compose QuasiFunctor.tensor
  Bimodule.comp

namespace BundledCategory
open Multimap

variable {J : Type} {S : J → BundledCategory} {U : BundledCategory} {f : (∀ j, S j) → U}

namespace Multimap

variable {x y z : ∀ j, S j}

/-- Identity except for one given endomorphism. -/
def insertEnd (x : ∀ j, S j) (i : J) (a : (S i).cohomology (x i) (x i)) :
    ∀ j, (S j).cohomology (x j) (x j) := by
  classical
  exact Function.update (fun j => (S j).one (x j)) i a

lemma insertEnd_here (x : ∀ j, S j) (i a) : insertEnd x i a i = a := by
  classical
  exact Function.update_self ..

lemma insertEnd_there (x : ∀ j, S j) {i j} (a) (e : j ≠ i) :
    insertEnd x i a j = (S j).one _ := by
  classical
  exact Function.update_of_ne e ..

lemma homologicalZero_id (u : U) : HomologicalZero (U.one u) :=
  ⟨0, U.underlying.one_degree _⟩

lemma insertEnd_cold (x : ∀ j, S j) (i a j) (e : j ≠ i) : HomologicalZero (insertEnd x i a j) := by
  rw [insertEnd_there _ _ e]
  exact homologicalZero_id _

lemma homologicalZero_insertEnd (x : ∀ j, S j) (i) {a} (h : HomologicalZero a) (j) :
    HomologicalZero (insertEnd x i a j) := by
  by_cases e : j = i
  · subst j; rwa [insertEnd_here]
  exact insertEnd_cold x i a j e

lemma singleActive_insertEnd (x : ∀ j, S j) (i a) : SingleActive (insertEnd x i a) :=
  singleActive_at i (insertEnd_cold x i a)

lemma commonActive_at (i : J) {a : ∀ j, (S j).cohomology (y j) (z j)}
    {b : ∀ j, (S j).cohomology (x j) (y j)}
    (h : ∀ j, j ≠ i → HomologicalZero (a j)) (k : ∀ j, j ≠ i → HomologicalZero (b j)) :
      CommonActive a b := by
  intro j hj j' hj'
  have : j = i := Classical.byContradiction fun e => hj ⟨h _ e, k _ e⟩
  subst j
  exact (Classical.byContradiction fun e => hj' ⟨h _ e, k _ e⟩).symm

end Multimap

namespace GradedMultimap

variable (s : GradedMultimap S U f)

variable {x y : ∀ j, S j}

lemma gr_one_slot {i : J} {d} {a : ∀ j, (S j).cohomology (x j) (y j)}
    (h : Homogeneous d (a i)) (k : ∀ j, j ≠ i → Homogeneous 0 (a j)) : Homogeneous d (s.map a) := by
  classical
  have hg := singleActive_at i (a := a) (fun j e => ⟨0, k j e⟩)
  refine (s.gr_sum hg (fun j => if j = i then d else 0) ?_).of_degree_eq ?_
  · intro j
    split
    · subst j; exact h
    · exact k j ‹_›
  rw [finsum_eq_single _ i (fun _ e => ite_eq_right e), ite_eq_left rfl]

/-- Action at one endomorphism. -/
def slotEndMap (x : ∀ j, S j) (i : J) :
    CohomologyMap ((S i).homComplex (x i) (x i)) (U.homComplex (f x) (f x)) where
  toLinearMap := by
    classical
    exact IsLinearMap.mk' (fun a => s.map (insertEnd x i a))
      (s.map_update_linear _ i fun _ _ => homologicalZero_id _)
  graded d a h := by
    refine s.gr_one_slot (i := i) (a := insertEnd x i a) (by rwa [insertEnd_here]) ?_
    intro j e
    rw [insertEnd_there _ _ e]
    exact (S j).underlying.one_degree _

lemma slotEndMap_eq (x : ∀ j, S j) (i a) : s.slotEndMap x i a = s.map (insertEnd x i a) := rfl

lemma slotEndMap_one (x : ∀ j, S j) (i) :
    s.slotEndMap x i ((S i).one _) = U.one _ := by
  classical
  exact (congrArg s.toMultimap.map (Function.update_eq_self ..)).trans (s.map_one x)

lemma slotEndMap_mul (x : ∀ j, S j) (i a b) :
    s.slotEndMap x i (a ⋄ b) = s.slotEndMap x i a ⋄ s.slotEndMap x i b := by
  rw [slotEndMap_eq, slotEndMap_eq, slotEndMap_eq, ← s.map_mul _ _
    (commonActive_at i (insertEnd_cold x i a) (insertEnd_cold x i b))]
  apply congrArg
  funext j
  by_cases e : j = i
  · subst j; rw [insertEnd_here, insertEnd_here, insertEnd_here]
  rw [insertEnd_there _ _ e, insertEnd_there _ _ e, insertEnd_there _ _ e, cohomComp_id]

lemma slotEndMap_naturality {a : ∀ j, (S j).cohomology (x j) (y j)} (ha : SingleActive a)
    {i : J} {b : (S i).cohomology (x i) (x i)} {c : (S i).cohomology (y i) (y i)}
    (hb : HomologicalZero b) (hc : HomologicalZero c) (h : a i ⋄ b = c ⋄ a i) :
    s.map a ⋄ s.slotEndMap x i b = s.slotEndMap y i c ⋄ s.map a := by
  rw [slotEndMap_eq, slotEndMap_eq, ← s.map_mul _ _ (ha.commonActive_left
        (homologicalZero_insertEnd x i hb)),
    ← s.map_mul _ _ (ha.commonActive_right (homologicalZero_insertEnd y i hc))]
  apply congrArg
  funext j
  by_cases e : j = i
  · subst j; rw [insertEnd_here, insertEnd_here, h]
  rw [insertEnd_there _ _ e, insertEnd_there _ _ e, cohomComp_id, id_cohomComp]

lemma slotEndMap_scaled {a : ∀ j, (S j).cohomology (x j) (y j)} (ha : SingleActive a)
    {i : J} {b : (S i).cohomology (x i) (x i)} {c : (S i).cohomology (y i) (y i)}
    (hb : HomologicalZero b) (hc : HomologicalZero c) (h : Proportional (a i ⋄ b) (c ⋄ a i)) :
    Proportional (s.map a ⋄ s.slotEndMap x i b) (s.slotEndMap y i c ⋄ s.map a) := by
  obtain ⟨u, h⟩ := h
  refine ⟨u, ?_⟩
  rw [← LinearMap.smul_apply, ← map_smul, ← map_smul]
  obtain ⟨q, hc⟩ := hc
  exact s.slotEndMap_naturality ha hb ⟨q, hc.smul _⟩ (by rw [map_smul, LinearMap.smul_apply, h])

lemma slotEndMap_comm (x : ∀ j, S j) (i a) {j} {b : (S j).cohomology (x j) (x j)}
    (hb : HomologicalZero b) (e : i ≠ j) :
    s.slotEndMap x i a ⋄ s.slotEndMap x j b = s.slotEndMap x j b ⋄ s.slotEndMap x i a :=
  s.slotEndMap_naturality (singleActive_insertEnd x i a) hb hb
    (by rw [insertEnd_there _ _ e.symm, cohomComp_id, id_cohomComp])

end GradedMultimap

lemma Dotted.homologicalZero {I : Type} (x : U.Dotted I) (i) :
    HomologicalZero (x.dot i) := ⟨2, x.gr _⟩

namespace GradedMultimap

variable {I : J → Type}
variable (s : GradedMultimap S U f)

/-- Evaluation with dots. -/
abbrev dotted (x : ∀ j, (S j).Dotted (I j)) : U.Dotted (Sigma I) where
  obj := f (fun j => (x j).obj)
  dot i := s.slotEndMap (fun j => (x j).obj) i.1 ((x i.1).dot i.2)
  gr i := (s.slotEndMap _ _).map_degree ((x i.1).gr i.2)
  dot_sq i := by rw [← s.slotEndMap_mul, (x i.1).dot_sq, map_zero]
  comm := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    by_cases e : i = j
    · subst j
      rw [← s.slotEndMap_mul, (x i).comm, s.slotEndMap_mul]
    exact s.slotEndMap_comm _ _ _ ((x j).homologicalZero l) e

variable {x y : ∀ j, (S j).Dotted (I j)}

lemma preservesDots {a : ∀ j, (S j).cohomology (x j).obj (y j).obj} (ha : SingleActive a)
    (h : ∀ j, (x j).PreservesDots (y j) (a j)) :
    (s.dotted x).PreservesDots (s.dotted y) (s.map a) :=
  fun i => s.slotEndMap_scaled ha ((x i.1).homologicalZero i.2) ((y i.1).homologicalZero i.2)
    (h _ _)

lemma dotIsomorphic (h : ∀ j, (x j).DotIsomorphic (y j)) :
    (s.dotted x).DotIsomorphic (s.dotted y) :=
  ⟨(s.iso (fun j => (h j).shiftedIso.iso)).change,
    s.preservesDots (singleActive_zero fun j => (h j).shiftedIso.gr) fun j => (h j).preservesDots⟩

lemma inverts_map {v w : ∀ j, S j}
    {a : ∀ j, (S j).cohomology (v j) (w j)} {b : ∀ j, (S j).cohomology (w j) (v j)}
    (h : ∀ j, AreInverses (a j) (b j)) (c : CommonActive a b) :
    AreInverses (s.map a) (s.map b) := by
  have c' : CommonActive b a :=
    fun _ hi _ hj => c (fun m => hi m.symm) (fun m => hj m.symm)
  constructor
  · rw [← s.map_mul _ _ c]
    simp only [fun i => (h i).1]
    exact s.map_one _
  · rw [← s.map_mul _ _ c']
    simp only [fun i => (h i).2]
    exact s.map_one _

lemma shiftedIsomorphic_one {i : J} {d}
    (h : (x i).ShiftedIsomorphic (y i) d) (k : ∀ j, j ≠ i → (x j).DotIsomorphic (y j)) :
    (s.dotted x).ShiftedIsomorphic (s.dotted y) d := by
  classical
  let δ j := if j = i then d else 0
  have hh j : (x j).ShiftedIsomorphic (y j) (δ j) := by
    unfold δ
    split
    · subst j; exact h
    · exact k j ‹_›
  let a j := (hh j).shiftedIso.val
  let b j := (hh j).shiftedIso.inv
  have ga j (e : j ≠ i) : Homogeneous 0 (a j) := (hh j).shiftedIso.gr.of_degree_eq (ite_eq_right e)
  have gb j (e : j ≠ i) : Homogeneous 0 (b j) :=
    (hh j).shiftedIso.grInv.of_degree_eq (by rw [show δ j = 0 from ite_eq_right e, neg_zero])
  have fa j (e : j ≠ i) : HomologicalZero (a j) := ⟨0, ga j e⟩
  have fb j (e : j ≠ i) : HomologicalZero (b j) := ⟨0, gb j e⟩
  have de : δ i = d := ite_eq_left rfl
  exact ⟨⟨s.map a, s.map b,
      s.gr_one_slot ((hh i).shiftedIso.gr.of_degree_eq de) ga,
      s.gr_one_slot ((hh i).shiftedIso.grInv.of_degree_eq (congrArg Neg.neg de)) gb,
      s.inverts_map (fun j => (hh j).shiftedIso.cancel) (commonActive_at i fa fb)⟩,
    s.preservesDots (singleActive_at i fa) (fun j => (hh j).preservesDots)⟩

private lemma shiftedIsomorphic_finset (t : Finset J) {d : J → Degree}
    (h : ∀ j ∈ t, (x j).ShiftedIsomorphic (y j) (d j)) (k : ∀ j ∉ t, (x j).DotIsomorphic (y j)) :
    (s.dotted x).ShiftedIsomorphic (s.dotted y) (∑ j ∈ t, d j) := by
  classical
  induction t using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.sum_empty]
    exact s.dotIsomorphic (fun j => k j (Finset.notMem_empty j))
  | @insert i t m ih =>
    rw [Finset.sum_insert m]
    let z j := if j = i then x j else y j
    have ne j (e : j ≠ i) : z j = y j := ite_eq_right e
    have r : z i = x i := ite_eq_left rfl
    refine (ih (y := z) ?_ ?_).trans (s.shiftedIsomorphic_one (i := i) ?_ ?_)
    · intro j hj
      rw [ne j (by rintro rfl; exact m hj)]
      exact h _ (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases e : j = i
      · subst j
        rw [r]; exact .refl _
      · rw [ne j e]
        exact k j (by simpa [e] using hj)
    · rw [r]
      exact h _ (Finset.mem_insert_self _ _)
    · intro j e
      rw [ne j e]
      exact .refl _

lemma shiftedIsomorphic [Finite J] {d : J → Degree} (h : ∀ j, (x j).ShiftedIsomorphic (y j) (d j)) :
    (s.dotted x).ShiftedIsomorphic (s.dotted y) (∑ᶠ j, d j) := by
  let := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype]
  exact s.shiftedIsomorphic_finset _ (fun j _ => h j) (by simp)

end GradedMultimap

namespace Multimap.PartialNatIso

variable {I : J → Type}

lemma dotIsomorphic {g} {s : GradedMultimap S U f} {t : GradedMultimap S U g}
    (m : PartialNatIso s.toMultimap t.toMultimap)
    (x : ∀ j, (S j).Dotted (I j)) :
    (s.dotted x).DotIsomorphic (t.dotted x) :=
  ⟨(m.app (fun j => (x j).obj)).change, fun i => .of_eq
    (m.square _ (singleActive_insertEnd (fun j => (x j).obj) i.1 ((x i.1).dot i.2)))⟩

lemma dotIsomorphic_proj (i : J) {g} {s : GradedMultimap S (S i) g}
    (m : PartialNatIso s.toMultimap (.proj S i)) (x : ∀ j, (S j).Dotted (I j)) :
    ((s.dotted x).reindexDots (fun k => ⟨i, k⟩)).DotIsomorphic (x i) := by
  let v := fun j => (x j).obj
  refine ⟨(m.app v).change, fun k => .of_eq ?_⟩
  change (m.app v).val ⋄ s.slotEndMap v i ((x i).dot k) = _ ⋄ (m.app v).val
  have h : (m.app v).val ⋄ s.slotEndMap v i ((x i).dot k) =
      insertEnd v i ((x i).dot k) i ⋄ (m.app v).val :=
    m.square _ (singleActive_insertEnd v i ((x i).dot k))
  rwa [insertEnd_here] at h

private lemma insertEnd_map {T : J → BundledCategory} (p : ∀ j, S j ⥤ₕ T j) (v : ∀ j, S j) (i a) :
    insertEnd (fun j => (p j).obj (v j)) i ((p i).mapCohomology a) = fun j => (p j).mapCohomology
      (insertEnd v i a j) := by
  funext j
  by_cases e : j = i
  · subst j; rw [insertEnd_here, insertEnd_here]
  rw [insertEnd_there _ _ e, insertEnd_there _ _ e, QuasiFunctor.h_one]

lemma dotIsomorphic_square {T : J → BundledCategory} {V : BundledCategory} {g}
    {s : GradedMultimap S U f} {t : GradedMultimap T V g}
    {p : ∀ j, S j ⥤ₕ T j} {q : U ⥤ₕ V}
    (m : PartialNatIso (s.toMultimap.post q) (t.toMultimap.pre p))
    (x : ∀ j, (S j).Dotted (I j)) :
    (q.dotted (s.dotted x)).DotIsomorphic (t.dotted (fun j => (p j).dotted (x j))) := by
  let v := fun j => (x j).obj
  refine ⟨(m.app v).change, fun i => .of_eq ?_⟩
  let a := (x i.1).dot i.2
  change (m.app v).val ⋄ q.mapCohomology (s.slotEndMap v i.1 a) =
    t.slotEndMap (fun j => (p j).obj (v j)) i.1 ((p i.1).mapCohomology a) ⋄ (m.app v).val
  rw [s.slotEndMap_eq, t.slotEndMap_eq, insertEnd_map]
  exact m.square _ (singleActive_insertEnd v i.1 a)

end Multimap.PartialNatIso

section nestSect

variable {K : Type} {T : K → BundledCategory} {A : J → Type} {r : ∀ j, A j → K}
variable {g : ∀ j, (∀ i, T (r j i)) → S j}

variable (s : GradedMultimap S U f) (t : ∀ j, GradedMultimap (fun i => T (r j i)) (S j) (g j))
variable (inj : Function.Injective (fun k : Sigma A => r k.1 k.2))
include inj

private lemma nest_insertEnd (x : ∀ k, T k) (j i a) :
    (fun j' => (t j').map
      (x := fun h => x (r j' h)) (y := fun h => x (r j' h))
      (fun h => insertEnd x (r j i) a (r j' h))) =
    insertEnd (fun j' => g j' (fun h => x (r j' h))) j
      ((t j).slotEndMap (fun h => x (r j h)) i a) := by
  funext j'
  by_cases e : j' = j
  · subst j'
    rw [insertEnd_here, GradedMultimap.slotEndMap_eq]
    apply congrArg
    funext i'
    by_cases e : i' = i
    · subst i'; rw [insertEnd_here, insertEnd_here]
    have ne : r j i' ≠ r j i := fun h =>
      e (Sigma.mk.inj_iff.mp (inj (a₁ := ⟨j, i'⟩) (a₂ := ⟨j, i⟩) h)).2.eq
    rw [insertEnd_there _ _ e, insertEnd_there _ _ ne]
  rw [insertEnd_there _ _ e]
  refine Eq.trans (congrArg _ ?_) ((t j').map_one _)
  funext i'
  exact insertEnd_there _ _ (fun h =>
    e (congrArg Sigma.fst (@inj ⟨j', i'⟩ ⟨j, i⟩ h)))

variable {s t}

lemma Multimap.PartialNatIso.dotIsomorphic_subst {h} {u : GradedMultimap T U h}
    (m : PartialNatIso u.toMultimap (s.toMultimap.subst (T := T) r (fun j => (t j).toMultimap)))
    {I : K → Type} (x : ∀ k, (T k).Dotted (I k)) :
    let y := s.dotted fun j => (t j).dotted fun i => x (r j i)
    Dotted.DotIsomorphic ((u.dotted x).reindexDots (fun l => ⟨r l.1 l.2.1, l.2.2⟩)) y := by
  let v := fun k => (x k).obj
  refine ⟨(m.app v).change, ?_⟩
  rintro ⟨j, i, n⟩
  let a := (x (r j i)).dot n
  refine .of_eq ?_
  change (m.app v).val ⋄ u.slotEndMap v (r j i) a =
    s.slotEndMap (fun j => g j (fun i => v (r j i))) j
      ((t j).slotEndMap (fun i => v (r j i)) i a) ⋄ (m.app v).val
  rw [s.slotEndMap_eq, ← nest_insertEnd t inj]
  exact m.square _ (singleActive_insertEnd v _ a)

end nestSect

namespace GradedMultimap

variable (s : GradedMultimap S U f)

section

variable {x y : ∀ j, S j} {i : J}
variable {b : ∀ j, (S j).cohomology (y j) (x j)} {a : ∀ j, (S j).cohomology (x j) (y j)}
variable (gb : ∀ j, j ≠ i → HomologicalZero (b j)) (ga : ∀ j, j ≠ i → HomologicalZero (a j))
variable (h : ∀ j, j ≠ i → b j ⋄ a j = (S j).one _)

include gb ga h

lemma slotEndMap_wrap (c : (S i).cohomology (y i) (y i)) :
    s.map b ⋄ s.slotEndMap y i c ⋄ s.map a = s.slotEndMap x i (b i ⋄ c ⋄ a i) := by
  have mid : ∀ j, j ≠ i → HomologicalZero (insertEnd y i c j ⋄ a j) := by
    intro j e
    rw [insertEnd_there _ _ e, id_cohomComp]
    exact ga j e
  rw [slotEndMap_eq, slotEndMap_eq,
    ← s.map_mul _ _ (commonActive_at i (insertEnd_cold y i c) ga),
    ← s.map_mul _ _ (commonActive_at i gb mid)]
  apply congrArg
  funext j
  by_cases e : j = i
  · subst j; rw [insertEnd_here, insertEnd_here]
  rw [insertEnd_there _ _ e, id_cohomComp, insertEnd_there _ _ e, h j e]

lemma slotEndMap_pair : s.map b ⋄ s.map a = s.slotEndMap x i (b i ⋄ a i) := by
  simpa only [slotEndMap_one, id_cohomComp] using s.slotEndMap_wrap gb ga h ((S i).one _)

end

lemma admitsDelooping {I K : J → Type} {x : ∀ j, (S j).Dotted (I j)} {y : ∀ j, (S j).Dotted (K j)}
    (r : ∀ j, I j → K j) (i : J) (n : K i)
    (h : (x i).AdmitsDelooping ((y i).reindexDots (fun a => Option.elim a n (r i))))
    (k : ∀ j, j ≠ i → (x j).DotIsomorphic ((y j).reindexDots (r j))) :
    (s.dotted x).AdmitsDelooping
      ((s.dotted y).reindexDots fun a => Option.elim a ⟨i, n⟩ (fun p => ⟨p.1, r p.1 p.2⟩)) := by
  classical
  obtain ⟨b⟩ := h
  let X := fun j => (x j).obj
  let Y := fun j => (y j).obj
  let u (j) : (S j).cohomology (X j) (Y j) :=
    if e : j = i then e.symm ▸ b.u else (k j e).shiftedIso.val
  let v (j) : (S j).cohomology (Y j) (X j) :=
    if e : j = i then e.symm ▸ b.v else (k j e).shiftedIso.inv
  have u0 : u i = b.u := dite_eq_left rfl
  have v0 : v i = b.v := dite_eq_left rfl
  have un j (e : j ≠ i) : u j = (k j e).shiftedIso.val := dite_eq_right e
  have vn j (e : j ≠ i) : v j = (k j e).shiftedIso.inv := dite_eq_right e
  have gu j (e : j ≠ i) : Homogeneous 0 (u j) := by rw [un j e]; exact (k j e).shiftedIso.gr
  have gv j (e : j ≠ i) : Homogeneous 0 (v j) := by
    rw [vn j e]
    exact (k j e).shiftedIso.grInv.of_degree_eq neg_zero
  have fu j (e : j ≠ i) : HomologicalZero (u j) := ⟨0, gu j e⟩
  have fv j (e : j ≠ i) : HomologicalZero (v j) := ⟨0, gv j e⟩
  have uv j (e : j ≠ i) : AreInverses (u j) (v j) := by
    rw [un j e, vn j e]
    exact (k j e).shiftedIso.cancel
  refine ⟨⟨s.map u, s.map v,
    s.gr_one_slot (by rw [u0]; exact b.u_gr) gu,
    s.gr_one_slot (by rw [v0]; exact b.v_gr) gv, ?_, ?_, ?_, ?_⟩⟩
  · rw [s.slotEndMap_pair fv fu (fun j e => (uv j e).2), u0, v0, b.composite_zero, map_zero]
  · change s.map v ⋄ s.slotEndMap Y i ((y i).dot n) ⋄ s.map u = _
    rw [s.slotEndMap_wrap fv fu (fun j e => (uv j e).2), u0, v0]
    exact (congrArg (s.slotEndMap X i) b.dottedComposite).trans (s.slotEndMap_one X i)
  · change s.map u ⋄ s.map v ⋄ s.slotEndMap Y i ((y i).dot n) +
      s.slotEndMap Y i ((y i).dot n) ⋄ s.map u ⋄ s.map v = _
    rw [← cohomComp_assoc, s.slotEndMap_pair fu fv (fun j e => (uv j e).1),
      u0, v0, ← s.slotEndMap_mul, ← s.slotEndMap_mul, ← map_add, cohomComp_assoc]
    exact (congrArg (s.slotEndMap Y i) b.sum_eq_id).trans (s.slotEndMap_one Y i)
  · refine s.preservesDots (x := x) (y := fun j => (y j).reindexDots (r j))
      (singleActive_at i fu) ?_
    intro j
    by_cases e : j = i
    · subst j
      rw [u0]
      exact b.preservesDots
    rw [un j e]
    exact (k j e).preservesDots

end GradedMultimap

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita
