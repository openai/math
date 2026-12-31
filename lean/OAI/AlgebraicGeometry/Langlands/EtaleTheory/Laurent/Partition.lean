module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Log

/-!
# Additive partition for Čech contraction

Provided the weight bound is greater than minus the number of variables,
each exponent allowed on the intersection has some nonnegative coordinate.
Grouping by a choice of such coordinates gives a decomposition of unity
on boxes, carrying each family on an intersection to the family on the
potentially larger open where one specified chart condition is dropped.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent

open Forms AddMonoidAlgebra

public structure Partition {X : Type*} [AddCommGroup X] {ι : Type*} [Fintype ι]
    (B : Set ι → AddSubgroup X) where
  cut (i : ι) : X →+ X
  sum {J : Set ι} {x} (hx : x ∈ B J) : ∑ i, cut i x = x
  lower {J : Set ι} {x} {i : ι} (hx : x ∈ B (insert i J)) : cut i x ∈ B J

variable {K ι : Type} [CommRing K] [Fintype ι]

open Classical in
lemma pouch_partition (w : ℤ) (hw : -(Fintype.card ι : ℤ) < w) :
    Nonempty (Partition fun J : Set ι => pouch K J w) := by
  choose i hi using fun (e : ι → ℤ) (he : w ≤ ∑ j, e j) => choose_pivot hw he
  let p (j : ι) (e : ι → ℤ) := ∃ h, i e h = j
  let cut (j : ι) : Laurent K ι →+ Laurent K ι :=
    AddMonoidHom.mk' (fun x => ofCoeff (Finsupp.filter (p j) x.coeff)) (by
      intro x y; ext e; by_cases h : p j e <;> simp [h])
  refine ⟨cut,?_,?_⟩
  · intro J x hx
    ext e
    by_cases h : w ≤ ∑ j, e j
    · simp [cut,p,Finsupp.filter_apply,h]
    · have z := hx e (fun g => h g.2)
      simp [cut,p,h,z]
  · intro J x j hx e he
    by_cases h : p j e
    · simp [cut,h]
      obtain ⟨hw,rfl⟩ := h
      apply hx
      intro g
      apply he
      refine ⟨fun j hj => ?_, hw⟩
      by_cases h : j = i e hw
      · exact h.symm ▸ hi e hw
      · exact g.1 j (by simp [h,hj])
    · simp [cut,h]

public lemma weight_partition [LinearOrder ι]
    (c : Coords (algebraMap K (Laurent K ι)) (x K))
    (n : ℕ) (w : ℤ) (hw : -(Fintype.card ι : ℤ) < w) :
    Nonempty (Partition fun J : Set ι => boxWeight K J n w) := by
  classical
  obtain ⟨p⟩ := pouch_partition (K := K) w hw
  let : Fintype (Rows ι n) := @Fintype.ofFinite _ rows_finite
  let f := algebraMap K (Laurent K ι)
  let cut (i : ι) : Forms f →+ Forms f := .mk'
    (fun ω => ∑ l : Rows ι n, p.cut i (c.coeff l ω) • wedge f (x K) l.val)
    (by intros; simp [add_smul, Finset.sum_add_distrib])
  refine ⟨cut,?_,?_⟩
  · intro J ω hω
    simp only [cut, AddMonoidHom.mk'_apply]
    rw [Finset.sum_comm]
    have hg := grade_of_box hω
    have e := congrArg (grade f n).subtype ((c.basis n).sum_repr ⟨ω,hg⟩)
    rw [map_sum] at e
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) e
    rw [← Finset.sum_smul, p.sum (c.coeff_mem hω l), c.coeff_apply l hg,
      map_smul, c.basis_apply]
    rfl
  · intro J ω i hω
    apply sum_mem
    intro l _
    rw [smul_wedge]
    exact mem_box (p.lower (c.coeff_mem hω l)) _ l.property.1

public lemma rel_partition [LinearOrder ι]
    (c : Coords (algebraMap K (Laurent K ι)) (x K)) (n : ℕ) :
    Nonempty (Partition fun J : Set ι => rel K J n) := by
  rcases le_or_gt n (Fintype.card ι) with h|h
  · exact weight_partition c n _ (by omega)
  · refine ⟨fun _ => 0, ?_, fun _ => zero_mem _⟩
    intro J x hx
    have := grade_of_box hx
    rw [c.vanish h, Submodule.mem_bot] at this
    simp [this]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent
