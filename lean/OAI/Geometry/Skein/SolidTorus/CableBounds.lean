import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.Skein.SolidTorus.CrossingBounds

/-!
Single-crossing exchange gives grading bounds, cone decompositions and generation by cables at fixed
weight.
-/

/-!
## The tube lemma, formal part

From the single-crossing package `SlopeFunctors`, we derive all four of.
-/

namespace OAI.Geometry.Skein.SolidTorus.AnnularOperations

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function
open EnhancedSewing ExoticSphere.AnnularWords ExoticSphere.Annulus.SimpleObjects
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace SlopeFunctors
variable {S : Morita.BundledCategory} (T : SlopeFunctors S)

abbrev Range := T.GeneratedByPeaks (fun _ t => -1 ≤ t ∧ t ≤ 1)

lemma testers {x} (r : T.Range x) (j : Tag) : HomLowerBound S x (T.v.power j) := by
  induction r with
  | cell i d h x c =>
    have a : T.GeneratedByPeaks (fun _ t => t = 0) (T.v.simple i) := GeneratedBy.self i rfl
    have b : T.GeneratedByPeaks (fun _ t => t = 0) (T.v.power j) :=
      (T.wordObject j).mono fun _ _ hh => hh.2.2
    obtain ⟨p, q⟩ :=
      T.peaks.nonnegativeHoms _ _ (T.generatedByPeaks_iff.mp a) (T.generatedByPeaks_iff.mp b)
    exact HomLowerBound.split p q c.gr c.grInv c.cancel.1 h.2 (by have := h.1; omega)
  | zero _ h => exact HomLowerBound.zero h
  | retract a _ ih => exact ih.ret a
  | ext t _ _ u v => exact HomLowerBound.ext t u v

lemma detect {x} (safe : ∀ j d, T.peaks.occurs x j d →
    (-1 ≤ totalDegree d ∧ totalDegree d ≤ 1) ∨ HomLowerBound S x (T.v.simple j)) : T.Range x := by
  refine T.generatedByPeaks_iff.mpr ?_
  intro j d p
  constructor
  · by_contra! l
    obtain ⟨i, e, q, r, a, g, ne⟩ := T.peaks.below x (-1) ⟨_, _, p, l⟩
    have c := (safe _ _ q).resolve_left (by omega)
    exact ne (c.2 r g)
  · by_contra! l
    obtain ⟨i, e, q, r, a, g, ne⟩ := T.peaks.above x 1 ⟨_, _, p, l⟩
    have c := (safe _ _ q).resolve_left (by omega)
    exact ne (c.1 (by rw [totalDegree_neg]; omega) g)

lemma tag {n : ℕ} {w : ℤ} (h : (n : ℤ) % 2 = w % 2) :
    ∃ i : Tag, i.symmetricDegree = n ∧ i.charge = w :=
  ⟨_, HighestWeight.ofNC_spec h (by simp)⟩

lemma central (n : ℕ) (t : ℤ) (small : t = 0 ∨ t = 1)
    (parity : (n : ℤ) % 2 = (t-1) % 2)
    (x) (hx : x ∈ T.slopeValues t (longitudes n ++ [plus])) :
    T.Range x := by
  induction n using Nat.strong_induction_on generalizing t x with
  | h n ih =>
    obtain ⟨i, ni, wi⟩ := tag parity
    obtain ⟨k, nk, wk⟩ := tag (n := n) (w := 1-t) (by omega)
    have s := T.shiftedTriangleZ i (x := x) (by rwa [ni, wi, sub_add_cancel])
    refine T.detect ?_
    intro j d p
    rcases T.generatedByPeaks_iff.mp s.sizes _ _ p with ⟨wj,⟨_,cost⟩ | nj⟩
    · left; omega
    rw [more_charge, wi, sub_add_cancel] at wj
    rw [n_more, ni] at nj
    right
    suffices HomLowerBound S x (T.v.power j) from (this.symm.ret (T.v.retract j).some).symm
    refine T.bend k j (by omega) ?_ x (by rwa [nk, wj])
    intro y hy
    exact T.testers
      (ih j.symmetricDegree (by omega) k.charge (by omega) (by have := j.n_mod; omega) y hy) k

theorem turn (i : Tag) {x} (hx : x ∈ T.slopeValues (i.charge+1) (longitudes i.symmetricDegree ++
        [plus])) :
    T.Range x := by
  let t := (i.charge + 1) % 2
  let r := (i.charge + 1) / 2
  have p : (i.symmetricDegree : ℤ) % 2 = (t-1) % 2 := by have := i.n_mod; omega
  obtain ⟨j, nj, wj⟩ := tag p
  have h := T.adjoinDiagonal (T.mem_longitudeValues j)
  rw [nj, wj, sub_add_cancel] at h
  have k := T.changeCharge r h
  rw [List.append_nil, show t + 2*r = i.charge + 1 by omega] at k
  refine GeneratedBy.per k hx (via _ _ (T.raise r) (T.central _ t (by omega) p _ h) ?_)
  exact fun _ _ a _ _ _ => a

abbrev Lower (m : ℤ) := T.GeneratedByPeaks (fun _ t => m ≤ t)

lemma improve {x b} (h : ∀ m, m < b → T.Lower m x → T.Lower (m+1) x) :
    T.Lower b x := by
  refine T.generatedByPeaks_iff.mpr ?_
  intro i d p
  by_contra! bad
  obtain ⟨⟨j, e⟩, q, f⟩ := Set.exists_min_image _ (fun p : Tag × Degree => totalDegree p.2)
    (T.peaks.fin x) ⟨(i, d), p⟩
  have r := h (totalDegree e) (lt_of_le_of_lt (f (i, d) p) bad)
    (T.generatedByPeaks_iff.mpr fun i' d' p' => f (i', d') p')
  have := T.generatedByPeaks_iff.mp r j e q
  omega

theorem lower (i : Tag) {x} (hx : x ∈ T.slopeValues (i.charge+2) (longitudes i.symmetricDegree ++
        [double])) :
    T.Lower (-1) x := by
  refine T.improve ?_
  intro m l b
  obtain ⟨a, c, ha, hc, t⟩ := (T.skeinRelation _ _ LZ).left hx
  refine GeneratedBy.left t ?_ ?_
  · have r : T.Range a := T.turn (more i) (by
      rw [more_charge, n_more, add_assoc, longitudes_succ, List.append_assoc]
      exact ha)
    exact r.mono fun _ _ h => by omega
  · suffices merBound : T.Lower m c from merBound.mono fun _ _ h => by omega
    obtain ⟨z, y, hz, hy, u⟩ := (T.skeinRelation _ _ ZL).left hc
    refine GeneratedBy.left u ?_ ((b.per hx hy).mono fun _ _ h => by omega)
    have k := T.adjoinDiagonal (T.mem_longitudeValues i)
    have o := T.outside k
    rw [add_assoc] at o
    exact GeneratedBy.per o hz (via _ _ T.longitude (T.turn i k) fun _ _ h _ _ _ => by omega)

theorem cone (i : Tag) :
    ∃ d z, totalDegree d = -1 ∧
      S.FormsTriangle (T.shift.obj d (T.v.simple (more (more i)))) (T.addDouble.obj (T.v.power i))
        z ∧
      T.LengthBound (i.charge+2) i.symmetricDegree z := by
  have h := (T.shiftedTriangleX i (T.adjoinDouble (T.mem_longitudeValues i))).head
  rw [more_charge, more_charge, add_assoc, n_more, n_more,
    show (↑(i.symmetricDegree+1+1 : ℕ) : ℤ) - 2 = i.symmetricDegree by omega] at h
  exact h

abbrev iteratedCable (p : Tag × ℕ) := T.addDouble.obj^[p.2] (T.v.power p.1)

def Output (w : ℤ) (p : Tag × ℕ) :=
  p.1.symmetricDegree ≤ 1 ∧ p.1.charge + 2*p.2 = w

abbrev CableGeneration (w m : ℤ) :=
  T.GeneratedBy T.iteratedCable (fun p t => Output w p ∧ m ≤ t)

lemma cableGeneration_core (i : Tag) (u : i.symmetricDegree ≤ 1) :
    T.CableGeneration i.charge 0 (T.v.power i) :=
  GeneratedBy.self (i, 0) ⟨⟨u, by simp⟩, le_rfl⟩

lemma cableGeneration_next {w m x} (h : T.CableGeneration w m x) :
    T.CableGeneration (w+2) m (T.addDouble.obj x) := by
  refine (h.push T.addDouble).bind ?_
  rintro ⟨i, e⟩ t ⟨⟨n, c⟩, l⟩
  change T.GeneratedBy _ _ (T.addDouble.obj (T.addDouble.obj^[e] (T.v.power i)))
  rw [← Function.iterate_succ_apply' T.addDouble.obj]
  refine GeneratedBy.self (i, e+1) ⟨⟨n, ?_⟩, by omega⟩
  change i.charge + 2*(e : ℤ) = w at c
  change i.charge + 2*↑(e+1 : ℕ) = w+2
  omega

lemma transferGeneration {w k x m} (a : T.LengthBound w k x) (b : T.Lower m x)
    (hCable : ∀ i : Tag, (i.symmetricDegree : ℤ) ≤ k → T.CableGeneration i.charge 0 (T.v.simple i)) :
    T.CableGeneration w m x := by
  have r : T.GeneratedByPeaks (fun i t => (i.charge = w ∧ i.symmetricDegree ≤ k) ∧ m ≤ t) x :=
    T.generatedByPeaks_iff.mpr fun _ _ p => ⟨T.generatedByPeaks_iff.mp a _ _ p, T.generatedByPeaks_iff.mp b _ _ p⟩
  refine r.bind ?_
  rintro i t ⟨⟨rfl, n⟩, l⟩
  exact (hCable i n).mono fun _ _ h => ⟨h.1, by omega⟩

lemma cableGeneration_wordObject (i : Tag)
    (hCable : ∀ j : Tag, j.symmetricDegree ≤ i.symmetricDegree → T.CableGeneration j.charge 0
        (T.v.simple j)) :
    T.CableGeneration i.charge 0 (T.v.power i) := by
  refine (T.wordObject i).bind ?_
  rintro j _ ⟨n, w, rfl⟩
  rw [← w]
  exact (hCable j n).mono fun _ _ h => ⟨h.1, by omega⟩

lemma cableGeneration_step (i : Tag)
    (hCable : ∀ j : Tag, j.symmetricDegree ≤ i.symmetricDegree → T.CableGeneration j.charge 0
        (T.v.simple j)) :
    T.CableGeneration (more (more i)).charge 0 (T.v.simple (more (more i))) := by
  obtain ⟨d, z, cost, t, a⟩ := T.cone i
  -- Lower bound transfers to the remainder since it cannot cancel a through top.
  have b : T.Lower (-1) z := by
    have l := T.lower i (T.adjoinDouble (T.mem_longitudeValues i))
    refine T.generatedByPeaks_iff.mpr fun j e p => T.generatedByPeaks_iff.mp l j e
      ((T.peaks.split t ?_ j e).mpr (.inr p))
    intro u g f r s
    have only : T.GeneratedByPeaks (fun u _ => u = more (more i))
        (T.shift.obj d (T.v.simple (more (more i)))) :=
      GeneratedBy.cell _ rfl (T.shift.iso ..)
    have n := (T.generatedByPeaks_iff.mp a _ _ s).2
    rw [T.generatedByPeaks_iff.mp only _ _ r, n_more, n_more] at n
    omega
  have s := T.transferGeneration a b (fun j n => hCable j (by omega))
  have u := GeneratedBy.left t (T.cableGeneration_next (T.cableGeneration_wordObject i hCable))
    (s.mono fun _ _ h => ⟨h.1, by omega⟩)
  rw [more_charge, more_charge, add_assoc]
  refine u.change (T.shift.iso ..).symm ?_
  exact fun _ _ h => ⟨h.1, by rw [totalDegree_neg]; omega⟩

lemma cableGeneration_top (i : Tag) : T.CableGeneration i.charge 0 (T.v.simple i) := by
  induction h : i.symmetricDegree using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases small : i.symmetricDegree ≤ 1
    · exact (T.cableGeneration_core i small).ret (T.v.retract i).some
    obtain ⟨k, r⟩ := i
    change k = n at h
    change ¬ k ≤ 1 at small
    match k with
    | 0 | 1 => omega
    | k+2 =>
      refine T.cableGeneration_step (k, r) ?_
      intro j nj
      change j.symmetricDegree ≤ k at nj
      exact ih j.symmetricDegree (by omega) j rfl

theorem cableGeneration (i : Tag) : T.CableGeneration i.charge 0 (T.v.power i) :=
  T.cableGeneration_wordObject i (fun j _ => T.cableGeneration_top j)

lemma generateDiagonal (i : Tag) {x} (hx : x ∈ T.slopeValues (i.charge+1)
      (longitudes i.symmetricDegree ++ [plus])) :
    T.CableGeneration (i.charge+1) (-1) x := by
  have a := (T.shiftedTriangleZ i hx).lengthBound
  rw [more_charge] at a
  exact T.transferGeneration a ((T.turn i hx).mono fun _ _ h => h.1)
    (fun j _ => T.cableGeneration_top j)

theorem generateTriple (i : Tag) {x} (hx : x ∈ T.slopeValues (i.charge+3)
      (longitudes i.symmetricDegree ++ [triple])) :
    T.CableGeneration (i.charge+3) 0 x := by
  have LX : SkeinRelation triple AnnularOperations.longitude double plus := .inl ⟨rfl, rfl, .inr rfl⟩
  obtain ⟨b, z, hb, hz, t⟩ := (T.skeinRelation _ _ LX).left hx
  refine GeneratedBy.left t ?_ ?_
  · have r := T.adjoinDouble (T.mem_longitudeValues (more i))
    have a := T.cableGeneration_next (T.cableGeneration (more i))
    rw [more_charge, add_assoc] at r a
    rw [n_more, longitudes_succ, List.append_assoc] at r
    exact GeneratedBy.per r hb a
  · have u := T.generateDiagonal (raiseBy 1 i) (x := z)
    rw [raise_charge, mul_one, add_assoc] at u
    exact (u hz).mono fun _ _ h => ⟨h.1, by omega⟩

/-- At fixed charge, even arbitrary shifts of words can be generated (allowing arbitrary
shifts). -/
lemma transferGeneration_words {w x}
    (a : S.GeneratedInDegrees T.words (fun p _ => p.weight = w) x) :
    S.GeneratedInDegrees T.iteratedCable (fun p _ => Output w p) x := by
  refine a.of_generators T.shift ?_
  rintro p d rfl
  have b := (T.cableGeneration p.weightLabel).like (T.v.word_eq_power p)
  rw [p.weightLabel_charge] at b
  exact Morita.BundledCategory.GeneratedInDegrees.monotone b fun _ _ h => h.1

lemma iteratedCable_slopeValues {w i e} (h : Output w (i, e)) :
    T.iteratedCable (i, e) ∈ T.slopeValues w (longitudes i.symmetricDegree ++ List.replicate e
        double) := by
  have eqn : i.charge + 2*e = w := h.2
  clear h
  subst w
  induction e with
  | zero =>
    rw [List.replicate_zero, List.append_nil, Nat.cast_zero, mul_zero, add_zero]
    exact T.mem_longitudeValues i
  | succ e ih =>
    change T.addDouble.obj^[e+1] _ ∈ _
    rw [show i.charge + 2*↑(e+1 : ℕ) = i.charge + 2*e + 2 by omega,
      List.replicate_add, ← List.append_assoc, Function.iterate_succ_apply']
    exact T.adjoinDouble ih

end SlopeFunctors

end

end OAI.Geometry.Skein.SolidTorus.AnnularOperations
