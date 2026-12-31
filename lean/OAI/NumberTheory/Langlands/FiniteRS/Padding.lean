module

public import OAI.NumberTheory.Langlands.BZ.ClassificationMore

/-!
# Padding

For bicharacters of cuspidal supports with values in an abelian group,
to understand all pairs it suffices to understand all pairs of the
same positive weight. No condition on torsion in the target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {A B : Type*} [CommGroup A] [CommGroup B] {F G : Irr K → Irr K → A}
  {x y z : Irr K}

/-- Sum of supports. -/
def Joined (x y z : Irr K) := z.support = x.support + y.support

structure Bichar (F : Irr K → Irr K → A) : Prop where
  left ⦃x y z : Irr K⦄ : Joined x y z → ∀ t, F z t = F x t * F y t
  right ⦃x y z : Irr K⦄ : Joined x y z → ∀ t, F t z = F t x * F t y

namespace Bichar

lemma swap (f : Bichar F) : Bichar (fun x y => F y x) :=
  ⟨f.right,f.left⟩

lemma mul (f : Bichar F) (g : Bichar G) : Bichar (fun x y => F x y * G x y) where
  left _ _ _ h t := by rw [f.left h,g.left h,mul_mul_mul_comm]
  right _ _ _ h t := by rw [f.right h,g.right h,mul_mul_mul_comm]


lemma map (f : Bichar F) (k : A →* B) : Bichar (fun x y => k (F x y)) where
  left _ _ _ h t := by rw [f.left h,map_mul]
  right _ _ _ h t := by rw [f.right h,map_mul]

lemma inv (f : Bichar F) : Bichar (fun x y => (F x y)⁻¹) where
  left _ _ _ h t := by rw [f.left h,mul_inv]
  right _ _ _ h t := by rw [f.right h,mul_inv]

lemma comp_left (f : Bichar F) {u : Irr K → Irr K}
    (hu : ∀ {x y z}, Joined x y z → Joined (u x) (u y) (u z)) :
    Bichar (fun x y => F (u x) y) where
  left _ _ _ h := f.left (hu h)
  right _ _ _ h t := f.right h (u t)

lemma comp_right (f : Bichar F) {u : Irr K → Irr K}
    (hu : ∀ {x y z}, Joined x y z → Joined (u x) (u y) (u z)) :
    Bichar (fun x y => F x (u y)) :=
  (f.swap.comp_left hu).swap

end Bichar

/-- Replace by generic constituent of same support. -/
abbrev regen (x : Irr K) := Irr.ofSupport x.support

variable [GenericTheory K]

@[simp] lemma support_regen (x : Irr K) : (regen x).support = x.support := Irr.support_ofSupport _

@[simp] lemma rank_regen (x : Irr K) : (regen x).rank = x.rank := by
  rw [← Irr.sum_support_rank,support_regen,Irr.sum_support_rank]

namespace Joined

lemma exists_for (x y : Irr K) : ∃ z, Joined x y z := ⟨_,Irr.support_ofSupport _⟩

lemma rank (h : Joined x y z) : z.rank = x.rank + y.rank := by

  rw [← Irr.sum_support_rank,h,Multiset.map_add,Multiset.sum_add,Irr.sum_support_rank,
    Irr.sum_support_rank]

lemma central (h : Joined x y z) : z.central = x.central * y.central := by
  rw [Irr.central_eq_support,h,Multiset.map_add,Multiset.prod_add,← Irr.central_eq_support,
    ← Irr.central_eq_support]

lemma dual (h : Joined x y z) : Joined x.dual y.dual z.dual := by
  rw [Joined,Irr.support_dual,h,Multiset.map_add,Irr.support_dual,Irr.support_dual]

lemma conjugate (h : Joined x y z) : Joined x.conjugate y.conjugate z.conjugate := by
  rw [Joined,Irr.support_conjugate,h,Multiset.map_add,Irr.support_conjugate,Irr.support_conjugate]

lemma twist (χ : LocalChar K) (h : Joined x y z) :
    Joined (x.twist χ) (y.twist χ) (z.twist χ) := by
  rw [Joined,Irr.support_twist,h,Multiset.map_add,Irr.support_twist,Irr.support_twist]

lemma with_one (h : z.support = x.support) : Joined x 1 z := by
  rw [Joined,h,Irr.support_one,add_zero]
end Joined

namespace Bichar

lemma one (f : Bichar F) (x) : F 1 x = 1 :=
  (mul_left_cancel ((f.left (Joined.with_one (z:=1) rfl) x).symm.trans (mul_one _).symm))

lemma congr_left (f : Bichar F) (h : x.support = y.support) (t) : F x t = F y t := by
  rw [f.left (Joined.with_one h), f.one,mul_one]

lemma congr (f : Bichar F) {x y z t : Irr K} (h : x.support = z.support)
    (k : y.support = t.support) : F x y = F z t :=
  (f.congr_left h _).trans (f.swap.congr_left k _)


lemma support (f : Bichar F) (x y) : F x y = (x.support.map fun l => F l.toIrr y).prod := by
  rw [f.congr_left (show x.support = (Irr.ofSupport x.support).support from
    (Irr.support_ofSupport _).symm)]
  induction x.support using Multiset.induction with
  | empty => rw [Irr.ofSupport_zero, f.one]; simp
  | cons l m ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,← ih]
    refine f.left ?_ y
    rw [Joined,Irr.support_ofSupport,Irr.support_ofSupport,Letter.support_toIrr,
      Multiset.singleton_add]

lemma trivial (f : Bichar F)
    (H : ∀ ⦃x y : Irr K⦄, x.rank = y.rank → F x y = 1) (x y) : F x y = 1 := by
  have rel (x y z : Irr K) (h : x.rank = y.rank) : F x z * F z y = 1 := by
    obtain ⟨_,u⟩ := Joined.exists_for x z
    obtain ⟨_,v⟩ := Joined.exists_for y z
    have e := H (u.rank.trans ((congrArg (· + z.rank) h).trans v.rank.symm))
    rwa [f.left u,f.right v,f.right v,H h,H (x:=z) rfl,one_mul,mul_one] at e
  have rank (x y z : Irr K) (h : x.rank = y.rank) : F x z = F y z :=
    mul_right_cancel ((rel x y z h).trans (rel y y z rfl).symm)
  let l := Irr.triv K 1
  have left (z) (n : ℕ) : F (Irr.triv K n) z = F l z ^ n := by
    induction n with
    | zero => rw [pow_zero]; exact f.one z
    | succ n ih =>
      obtain ⟨w,h⟩ := Joined.exists_for (Irr.triv K n) l

      rw [rank _ w z h.rank.symm, f.left h,ih,pow_succ]
  have e := rel l l y rfl
  rw [rank y (.triv K y.rank) l rfl,left l,H (x:=l) rfl,one_pow,mul_one] at e
  rw [rank x (.triv K x.rank) y rfl,left,e,one_pow]

/-- Equal positive ranks and generic classes suffice. -/
lemma unique (f : Bichar F) (g : Bichar G)
    (h : ∀ x y : Irr K, x.Generic → y.Generic → 0 < x.rank → x.rank = y.rank → F x y = G x y)
    (x y) : F x y = G x y := by
  apply mul_inv_eq_one.mp
  refine (f.mul g.inv).trivial ?_ x y
  intro a b hab
  apply mul_inv_eq_one.mpr
  rcases Nat.eq_zero_or_pos a.rank with z|p
  · rw [Irr.eq_one_of_rank_zero z,f.one,g.one]
  · rw [← f.congr (support_regen a) (support_regen b),
      ← g.congr (support_regen a) (support_regen b)]
    exact h _ _ (Irr.generic_ofSupport _) (Irr.generic_ofSupport _)
      (by rwa [rank_regen]) (by rwa [rank_regen, rank_regen])

end Bichar
end OAI.NumberTheory.Langlands.FiniteRS
