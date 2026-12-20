module

public import OAI.NumberTheory.EllipticRank.ANG.Refine
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set
variable {ι : Type} [Fintype ι] {z k l : Sector ι} {f : Face ι}

/-- Peel off shards, retaining left child. -/
inductive Peel (z : Sector ι) : Sector ι → ℕ → Prop
  | refl : Peel z z 0
  | step {k f n} (s : Split k f) (p : Peel z s.l n) : Peel z k (n+1)

lemma Peel.le {n} (p : Peel z k n) : z ≤ k := by
  induction p with
  | refl => exact le_rfl
  | step s _ ih => exact ih.trans s.l_le

private lemma peel_aux (T : Finset (Face ι)) (h : z ≤ k)
    (low : ∀ f ∈ T, z.carrier ⊆ side f)
    (finish : ∀ x ∈ k.carrier, (∀ f ∈ T, x ∈ side f) → x ∈ z.carrier) :
    ∃ n ≤ T.card, Peel z k n := by
  classical
  induction T using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl := le_antisymm h (fun x m => finish x m (by simp))
    exact ⟨0,Nat.zero_le _,.refl⟩
  | @insert f T ne ih =>
    rw [Finset.card_insert_of_notMem ne]
    simp only [Finset.mem_insert, forall_eq_or_imp] at low finish
    rcases slice k f with left|⟨nz,right⟩|s
    · obtain ⟨n,m,p⟩ := ih h low.2 (fun x a b => finish x a ⟨left a,b⟩)
      exact ⟨n,by omega,p⟩
    · obtain ⟨x,m⟩ := z.solid
      exact ((side_strict nz low.1 ((Sector.dir_mem_interior_cone _).mpr m)).not_ge
        ((mem_side_neg x).mp (right (h (interior_subset m))))).elim
    · have sub : z ≤ s.l := fun x m => s.left.symm.subset ⟨h m,low.1 m⟩
      obtain ⟨n,m,p⟩ := ih sub low.2 (fun x a b => finish x (s.l_le a) ⟨s.low a,b⟩)
      exact ⟨n+1,Nat.succ_le_succ m,.step s p⟩

private lemma rect_faces (c w : Slope ι) :
    ∃ T : Finset (Face ι), T.card ≤ 2 * Fintype.card ι ∧
      ∀ x, x ∈ rect c w ↔ ∀ f ∈ T, x ∈ side f := by
  classical
  let l : ι → Face ι := fun i => (c i - w i/2) • coord none - coord (some i)
  let r : ι → Face ι := fun i => coord (some i) - (c i + w i/2) • coord none
  refine ⟨Finset.univ.image l ∪ Finset.univ.image r, (Finset.card_union_le ..).trans ?_,?_⟩
  · simpa [two_mul] using add_le_add (Finset.card_image_le (f := l) (s := Finset.univ))
      (Finset.card_image_le (f := r) (s := Finset.univ))
  intro x
  simp [rect_Icc,Pi.le_def, or_imp,forall_and,l,r,side]

lemma peel_path [Nonempty ι] (k l : Sector ι)
    (box : ∃ c w, z.carrier = rect c w) :
    ∃ K n, k ≤ K ∧ l ≤ K ∧ Peel z K n ∧ 0 < n ∧ n ≤ 2 * Fintype.card ι := by
  obtain ⟨c,w,e⟩ := box
  obtain ⟨T,b,m⟩ := rect_faces c w
  simp only [← e] at m
  have e : z.carrier ≠ univ := z.compact.ne_univ
  obtain ⟨x,out⟩ := not_forall.mp (mt eq_univ_of_forall e)
  let X := Sector.ofRect x 1 (fun _ => zero_lt_one)
  have inX : x ∈ X.carrier := fun _ => by simp
  let K := hull (hull k l) (hull z X)
  have zk : z ≤ K := (hull_left z X).trans (hull_right ..)
  obtain ⟨n,p,j⟩ := peel_aux T zk (fun f mf x mx => (m x).mp mx f mf)
    (fun x _ => (m x).mpr)
  refine ⟨K,n,(hull_left k l).trans (hull_left ..),(hull_right k l).trans (hull_left ..),j,?_,
    p.trans b⟩
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  have eq : z = K := by
    generalize K = L at j ⊢
    cases j
    rfl
  rw [eq] at out
  exact out ((hull_right (hull k l) _) ((hull_right z X) inX))

lemma Split.out (s : Split k f) (h : z ≤ s.l) :
    ∀ p ∈ z.cone, p ∉ interior s.r.cone := by
  intro p m j
  have low := side_cone s.low (Sector.cone_mono h m)
  have high := side_strict (neg_ne_zero.mpr s.ne) s.high j
  exact (not_lt_of_ge low) (by simpa using high)

lemma Split.ortho (s : Split k f) (h : z ≤ s.l) :
    Disjoint (interior s.r.carrier) (interior z.carrier) :=
  disjoint_left.mpr fun x m j => s.out h (Wind.dir x)
    (interior_subset ((Sector.dir_mem_interior_cone _).mpr j))
    ((Sector.dir_mem_interior_cone _).mpr m)

end OAI.NumberTheory.EllipticRank.ANG
