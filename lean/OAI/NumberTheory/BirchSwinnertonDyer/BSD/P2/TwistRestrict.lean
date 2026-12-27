module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]

namespace SeamTuple
section Restrict

variable (s : SeamTuple I S) (f : J → I)

@[simp] theorem restrict_apply (i j : J) : s.restrict f i j = s (f i) (f j) := rfl
@[simp] theorem restrict_id : s.restrict id = s := rfl
@[simp] theorem restrict_restrict (g : K → J) : (s.restrict f).restrict g = s.restrict (f ∘ g) := rfl

def restrictHom : SeamTuple I S →+o SeamTuple J S where
  toFun s := s.restrict f
  monotone' := fun _ _ h _ _ => h _ _
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem restrictHom_apply (x : SeamTuple I S) : restrictHom f x = restrict x f := rfl

@[simp] theorem restrict_zero : restrict (0 : SeamTuple I S) f = 0 :=
  map_zero (restrictHom f)

@[simp] theorem restrict_add (x y : SeamTuple I S) :
    restrict (x + y) f = restrict x f + restrict y f :=
  map_add (restrictHom f) x y

@[simp] theorem restrict_neg (x : SeamTuple I S) :
    restrict (-x) f = -(restrict x f) :=
  map_neg (restrictHom f) x

@[simp] theorem restrict_sub (x y : SeamTuple I S) :
    restrict (x - y) f = restrict x f - restrict y f :=
  map_sub (restrictHom f) x y

@[simp] theorem restrict_sum {L : Type*} (s : Finset L) (x : L → SeamTuple I S) :
    restrict (∑ a ∈ s, x a) f = ∑ a ∈ s, restrict (x a) f :=
  map_sum (restrictHom f) _ _

theorem restrict_mono :
    Monotone (fun x : SeamTuple I S => restrict x f) :=
  (restrictHom f).monotone'

theorem restrict_nonneg {x : SeamTuple I S} (h : 0 ≤ x) :
    0 ≤ restrict x f :=
  map_nonneg (restrictHom f) h


@[simp] theorem restrict_pair (f : J ↪ I) (i j : J) (x : S) :
    (pair (f i) (f j) x).restrict f = pair i j x := by
  ext
  simp [pair_apply]
@[simp] theorem restrict_pair_outside {i j : I} (x : S)
    (h : i ∉ Set.range f ∨ j ∉ Set.range f) :
    (pair i j x).restrict f = 0 := by
  ext
  rw [restrict_apply, zero_apply]
  rcases h with h|h
  · exact pair_outside _ (fun e => h ⟨_,e.1⟩) (fun e => h ⟨_,e.2⟩)
  · exact pair_outside _ (fun e => h ⟨_,e.2⟩) (fun e => h ⟨_,e.1⟩)

end Restrict

variable (s t : SeamTuple I S) (f : I ↪ J)

@[simp] theorem extend_apply (i j : I) : s.extend f (f i) (f j) = s i j := by
  let hi : ∃ i', f i' = f i := ⟨_, rfl⟩
  let hj : ∃ j', f j' = f j := ⟨_, rfl⟩
  unfold extend
  rw [mk_apply, _root_.dite_eq_left hi, _root_.dite_eq_left hj,
    f.injective hi.choose_spec, f.injective hj.choose_spec]

@[simp] theorem extend_eq_zero_left {j} (hj : j ∉ Set.range f) (k) :
    s.extend f j k = 0 := by
  unfold extend
  rw [mk_apply, _root_.dite_eq_right (show ¬∃ _, _ from hj)]

@[simp] theorem extend_eq_zero_right (j) {k} (hk : k ∉ Set.range f) :
    s.extend f j k = 0 := by rw [← symm, extend_eq_zero_left _ _ hk, map_zero]

@[simp] theorem restrict_extend : (s.extend f).restrict f = s := by ext; simp

@[simp] theorem extend_refl : s.extend (.refl I) = s := by
  ext i j
  exact extend_apply _ (.refl I) _ _
theorem extend_eq {s : SeamTuple I S} {t : SeamTuple J S}
    (h : ∀ i j, s i j = t (f i) (f j))
    (ho : ∀ j ∉ Set.range f, ∀ k, t j k = 0) : s.extend f = t := by
  ext j k
  by_cases hj : j ∈ Set.range f
  · by_cases hk : k ∈ Set.range f
    · rcases hj with ⟨_,rfl⟩
      rcases hk with ⟨_,rfl⟩
      rw [extend_apply, h]
    · rw [extend_eq_zero_right _ _ _ hk, ← symm, ho _ hk, map_zero]
  · rw [extend_eq_zero_left _ _ hj, ho _ hj]

@[simp] theorem extend_extend (g : J ↪ K) :
    (s.extend f).extend g = s.extend (f.trans g) := by
  symm
  refine extend_eq _ (by simp) ?_
  intro k hk l
  by_cases h : k ∈ Set.range g
  · rcases h with ⟨j,rfl⟩
    have hj : j ∉ Set.range f := by rintro ⟨_,rfl⟩; exact hk ⟨_,rfl⟩
    by_cases hl : l ∈ Set.range g
    · rcases hl with ⟨_,rfl⟩
      simp [hj]
    · simp [hl]
  · simp [h]

def extendHom : SeamTuple I S →+o SeamTuple J S where
  toFun s := s.extend f
  monotone' := by
    intro _ _ h j k
    by_cases hj : j ∈ Set.range f
    · by_cases hk : k ∈ Set.range f
      · rcases hj with ⟨_,rfl⟩; rcases hk with ⟨_,rfl⟩
        simpa using h _ _
      · simp [hk]
    · simp [hj]

  map_zero' := extend_eq _ (by simp) (by simp)
  map_add' _ _ := extend_eq _ (by simp) (fun _ hj _ => by simp [hj])

@[simp] theorem extendHom_apply (x : SeamTuple I S) : extendHom f x = extend x f := rfl

@[simp] theorem extend_zero : extend (0 : SeamTuple I S) f = 0 :=
  map_zero (extendHom f)

@[simp] theorem extend_add (x y : SeamTuple I S) :
    extend (x + y) f = extend x f + extend y f :=
  map_add (extendHom f) x y

@[simp] theorem extend_neg (x : SeamTuple I S) :
    extend (-x) f = -(extend x f) :=
  map_neg (extendHom f) x

@[simp] theorem extend_sub (x y : SeamTuple I S) :
    extend (x - y) f = extend x f - extend y f :=
  map_sub (extendHom f) x y

@[simp] theorem extend_sum {L : Type*} (s : Finset L) (x : L → SeamTuple I S) :
    extend (∑ a ∈ s, x a) f = ∑ a ∈ s, extend (x a) f :=
  map_sum (extendHom f) _ _

theorem extend_mono :
    Monotone (fun x : SeamTuple I S => extend x f) :=
  (extendHom f).monotone'

theorem extend_nonneg {x : SeamTuple I S} (h : 0 ≤ x) :
    0 ≤ extend x f :=
  map_nonneg (extendHom f) h

@[simp] theorem extend_pair (i j : I) (x : S) :
    (pair i j x).extend f = pair (f i) (f j) x := by
  refine extend_eq _ (by simp [pair_apply]) ?_
  intro k hk l
  exact pair_outside _ (fun e => hk ⟨_,e.1.symm⟩) (fun e => hk ⟨_,e.1.symm⟩)

@[simp] theorem extend_le_extend_iff : s.extend f ≤ t.extend f ↔ s ≤ t :=
  ⟨fun h => by simpa using restrict_mono f h, fun h => extend_mono f h⟩

theorem extend_injective :
    Function.Injective (fun s : SeamTuple I S => s.extend f) :=
  fun _ _ h => by simpa using congrArg (restrictHom f) h

end SeamTuple
namespace Twist
section Restrict

variable (D : Twist I P S) (f : J → I)

omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem pole_restrict [AddCommGroup P] [PartialOrder P]
    (D : Twist I P S) (f : J → I) (j) : (D.restrict f).pole j = D.pole (f j) := rfl
omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem seam_restrict [AddCommGroup P] [PartialOrder P]
    (D : Twist I P S) (f : J → I) : (D.restrict f).seam = D.seam.restrict f := rfl
omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem restrict_id [AddCommGroup P] [PartialOrder P]
    (D : Twist I P S) : D.restrict id = D := rfl
omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem restrict_restrict [AddCommGroup P] [PartialOrder P]
    (D : Twist I P S) (f : J → I) (g : K → J) :
    (D.restrict f).restrict g = D.restrict (f ∘ g) := rfl

def restrictHom : Twist I P S →+o Twist J P S where
  toFun D := D.restrict f
  monotone' := fun _ _ h => ⟨fun _ => h.1 _, SeamTuple.restrict_mono f h.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem restrictHom_apply (x : Twist I P S) : restrictHom f x = restrict x f := rfl

@[simp] theorem restrict_zero : restrict (0 : Twist I P S) f = 0 :=
  map_zero (restrictHom f)

@[simp] theorem restrict_add (x y : Twist I P S) :
    restrict (x + y) f = restrict x f + restrict y f :=
  map_add (restrictHom f) x y

@[simp] theorem restrict_neg (x : Twist I P S) :
    restrict (-x) f = -(restrict x f) :=
  map_neg (restrictHom f) x

@[simp] theorem restrict_sub (x y : Twist I P S) :
    restrict (x - y) f = restrict x f - restrict y f :=
  map_sub (restrictHom f) x y

@[simp] theorem restrict_sum {L : Type*} (s : Finset L) (x : L → Twist I P S) :
    restrict (∑ a ∈ s, x a) f = ∑ a ∈ s, restrict (x a) f :=
  map_sum (restrictHom f) _ _

theorem restrict_mono :
    Monotone (fun x : Twist I P S => restrict x f) :=
  (restrictHom f).monotone'

theorem restrict_nonneg {x : Twist I P S} (h : 0 ≤ x) :
    0 ≤ restrict x f :=
  map_nonneg (restrictHom f) h

omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem restrict_rectangle [AddCommGroup P] [PartialOrder P]
    (f : J → I) (p : I → P) :
    (rectangle (S := S) p).restrict f = rectangle (p ∘ f) := rfl

@[simp] theorem restrict_unary (f : J ↪ I) (i : J) (p : P) :
    (unary (S := S) (f i) p).restrict f = unary i p := by
  ext <;> simp [pole_unary_apply]

@[simp] theorem restrict_unary_outside {i : I} (p : P)
    (h : i ∉ Set.range f) :
    (unary (S := S) i p).restrict f = 0 := by
  ext j
  · have : f j ≠ i := fun e => h ⟨_,e⟩
    simp [this]
  · simp

omit [PartialOrder P] in
@[simp] theorem restrict_pair [PartialOrder P] (f : J ↪ I) (i j : J) (x : S) :
    (pair (P := P) (f i) (f j) x).restrict f = pair i j x :=
  Twist.ext rfl (SeamTuple.restrict_pair _ _ _ _)

omit [PartialOrder P] in
@[simp] theorem restrict_pair_outside [PartialOrder P]
    (f : J → I) {i j : I} (x : S)
    (h : i ∉ Set.range f ∨ j ∉ Set.range f) :
    (pair (P := P) i j x).restrict f = 0 :=
  Twist.ext rfl (SeamTuple.restrict_pair_outside _ _ h)

end Restrict

variable (D E : Twist I P S) (f : I ↪ J) {i : I}

omit [PartialOrder P] in
theorem mem_support [PartialOrder P]
    (D : Twist I P S) {i : I} : i ∈ D.support ↔ D.pole i ≠ 0 ∨ ∃ j, D.seam i j ≠ 0 := Iff.rfl

theorem notMem_support : i ∉ D.support ↔ D.pole i = 0 ∧ ∀ j, D.seam i j = 0 := by
  simp [mem_support]

theorem pole_eq_zero (h : i ∉ D.support) : D.pole i = 0 :=
  ((notMem_support D).mp h).1

theorem seam_eq_zero_left (h : i ∉ D.support) (j) : D.seam i j = 0 :=
  ((notMem_support D).mp h).2 j

theorem seam_eq_zero_right (j) (h : i ∉ D.support) : D.seam j i = 0 := by
  rw [← D.seam.symm, seam_eq_zero_left D h, map_zero]

@[simp] theorem support_zero : (0 : Twist I P S).support = ∅ := by ext; simp [mem_support]

@[simp] theorem support_neg : (-D).support = D.support := by ext; simp [mem_support]
theorem support_add : (D + E).support ⊆ D.support ∪ E.support := by
  intro j
  contrapose
  simp [notMem_support]
  intros
  simp [*]

theorem support_sub : (D - E).support ⊆ D.support ∪ E.support := by
  simpa [sub_eq_add_neg] using support_add D (-E)

theorem support_sum (s : Finset K) (x : K → Twist I P S) :
    (∑ i ∈ s, x i).support ⊆ ⋃ i ∈ s, (x i).support := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (support_add _ _).trans (by simpa using Set.union_subset_union (Set.Subset.refl (x i).support) ih)

theorem support_subset_of_interval {D E F : Twist I P S} (h₁ : D ≤ E) (h₂ : E ≤ F) :
    E.support ⊆ D.support ∪ F.support := by
  intro j
  contrapose
  simp only [Set.mem_union, not_or, notMem_support]
  rintro ⟨⟨d₁,d₂⟩,⟨f₁,f₂⟩⟩
  exact ⟨le_antisymm ((h₂.1 j).trans f₁.le) (d₁.ge.trans (h₁.1 j)),
    fun k => le_antisymm ((h₂.2 j k).trans (f₂ k).le) ((d₂ k).ge.trans (h₁.2 j k))⟩

@[simp] theorem support_rectangle (p : I → P) :
    (rectangle (S := S) p).support = Function.support p := by ext; simp [mem_support]

theorem support_unary (i : I) (p : P) : (unary (S := S) i p).support ⊆ {i} := by
  intro j
  contrapose
  simp [notMem_support]
  exact pole_unary_ne _ _

theorem support_pair (i j : I) (x : S) : (pair (P := P) i j x).support ⊆ {i,j} := by
  intro k
  contrapose
  simp [notMem_support]
  intro h h' l
  exact SeamTuple.pair_outside _ (fun e => h e.1) (fun e => h' e.1)

theorem support_restrict (f : J → I) : (D.restrict f).support ⊆ f ⁻¹' D.support := by
  intro j
  contrapose
  simp [notMem_support]
  intros
  simp [*]

omit [PartialOrder P] in
@[simp] theorem pole_extend [PartialOrder P]
    (D : Twist I P S) (f : I ↪ J) (i : I) : (D.extend f).pole (f i) = D.pole i := by
  let hi : ∃ j, f j = f i := ⟨_, rfl⟩
  change dite _ _ _ = _
  rw [_root_.dite_eq_left hi, f.injective hi.choose_spec]

omit [PartialOrder P] in
@[simp] theorem pole_extend_outside [PartialOrder P]
    (D : Twist I P S) (f : I ↪ J) {j} (hj : j ∉ Set.range f) :
    (D.extend f).pole j = 0 :=
  _root_.dite_eq_right (show ¬∃ _, _ from hj)

omit [PartialOrder P] in
@[simp] theorem seam_extend [PartialOrder P]
    (D : Twist I P S) (f : I ↪ J) : (D.extend f).seam = D.seam.extend f := rfl

@[simp] theorem restrict_extend : (D.extend f).restrict f = D := by ext <;> simp

theorem mem_support_extend :
    f i ∈ (D.extend f).support ↔ i ∈ D.support := by
  refine ⟨?_,fun h => support_restrict (D.extend f) f (by simpa using h)⟩
  contrapose
  simp [notMem_support]
  intro h h'
  refine ⟨h,?_⟩
  intro j
  by_cases hj : j ∈ Set.range f
  · rcases hj with ⟨_,rfl⟩; simp [h']
  · simp [hj]
theorem support_extend_subset : (D.extend f).support ⊆ Set.range f := by
  intro j
  contrapose
  intro h
  simp [notMem_support, h]

@[simp] theorem support_extend : (D.extend f).support = f '' D.support := by
  apply Set.Subset.antisymm
  · intro j hj
    obtain ⟨i,rfl⟩ := support_extend_subset _ _ hj
    exact ⟨_, (mem_support_extend _ _).mp hj, rfl⟩
  · rintro _ ⟨_,h,rfl⟩
    exact (mem_support_extend _ _).mpr h

theorem extend_eq {D : Twist I P S} {E : Twist J P S}
    (h : D = E.restrict f) (ho : E.support ⊆ Set.range f) :
    D.extend f = E := by
  subst D
  apply Twist.ext
  · ext j
    by_cases hj : j ∈ Set.range f
    · rcases hj with ⟨_,rfl⟩; simp
    · rw [pole_extend_outside _ _ hj, E.pole_eq_zero (mt (@ho _) hj)]
  · exact SeamTuple.extend_eq f (by intros; rfl)
      (fun j hj => E.seam_eq_zero_left (mt (@ho _) hj))

theorem extend_eq_iff {D : Twist I P S} {E : Twist J P S} :
    D.extend f = E ↔ D = E.restrict f ∧ E.support ⊆ Set.range f :=
  ⟨by rintro rfl; exact ⟨by simp, support_extend_subset _ _⟩,
    fun h => extend_eq _ h.1 h.2⟩

@[simp] theorem extend_restrict {E : Twist J P S} (ho : E.support ⊆ Set.range f) :
    (E.restrict f).extend f = E := extend_eq _ rfl ho
@[simp] theorem extend_refl : D.extend (.refl I) = D :=
  extend_eq _ rfl (by intro i _; exact ⟨_,rfl⟩)

@[simp] theorem extend_extend (g : J ↪ K) :
    (D.extend f).extend g = D.extend (f.trans g) := by
  symm
  apply extend_eq
  · change D = (((D.extend f).extend g).restrict g).restrict f
    rw [restrict_extend, restrict_extend]
  · rw [support_extend, support_extend]
    rintro _ ⟨_,⟨_,_,rfl⟩,rfl⟩
    exact ⟨_,rfl⟩

def extendHom : Twist I P S →+o Twist J P S where
  toFun D := D.extend f
  monotone' := by
    intro _ _ h
    refine ⟨fun j => ?_, SeamTuple.extend_mono f h.2⟩
    by_cases hj : j ∈ Set.range f
    · rcases hj with ⟨_,rfl⟩; simpa using h.1 _
    · simp [hj]
  map_zero' := extend_eq _ rfl (by simp)
  map_add' _ _ := extend_eq _ (by simp) ((support_add _ _).trans
    (Set.union_subset (support_extend_subset _ _) (support_extend_subset _ _)))

@[simp] theorem extendHom_apply (x : Twist I P S) : extendHom f x = extend x f := rfl

@[simp] theorem extend_zero : extend (0 : Twist I P S) f = 0 :=
  map_zero (extendHom f)

@[simp] theorem extend_add (x y : Twist I P S) :
    extend (x + y) f = extend x f + extend y f :=
  map_add (extendHom f) x y

@[simp] theorem extend_neg (x : Twist I P S) :
    extend (-x) f = -(extend x f) :=
  map_neg (extendHom f) x

@[simp] theorem extend_sub (x y : Twist I P S) :
    extend (x - y) f = extend x f - extend y f :=
  map_sub (extendHom f) x y

@[simp] theorem extend_sum {L : Type*} (s : Finset L) (x : L → Twist I P S) :
    extend (∑ a ∈ s, x a) f = ∑ a ∈ s, extend (x a) f :=
  map_sum (extendHom f) _ _

theorem extend_mono :
    Monotone (fun x : Twist I P S => extend x f) :=
  (extendHom f).monotone'

theorem extend_nonneg {x : Twist I P S} (h : 0 ≤ x) :
    0 ≤ extend x f :=
  map_nonneg (extendHom f) h


@[simp] theorem extend_unary (i : I) (p : P) :
    (unary (S := S) i p).extend f = unary (f i) p :=
  extend_eq _ (by simp) ((support_unary _ _).trans (by simp))

@[simp] theorem extend_pair (i j : I) (x : S) :
    (pair (P := P) i j x).extend f = pair (f i) (f j) x :=
  extend_eq _ (by simp) ((support_pair _ _ _).trans (by simp [Set.insert_subset_iff]))
@[simp] theorem extend_le_extend_iff : D.extend f ≤ E.extend f ↔ D ≤ E :=
  ⟨fun h => by simpa using restrict_mono f h, fun h => extend_mono f h⟩

theorem extend_injective :
    Function.Injective (fun D : Twist I P S => D.extend f) :=
  fun _ _ h => by simpa using congrArg (restrictHom f) h

theorem range_extend :
    Set.range (fun D : Twist I P S => D.extend f) = {E | E.support ⊆ Set.range f} := by
  ext
  exact ⟨by rintro ⟨_,rfl⟩; exact support_extend_subset _ _,
    fun h => ⟨_,extend_restrict f h⟩⟩

theorem le_of_restrict_le {D E : Twist J P S} (hD : D.support ⊆ Set.range f)
    (hE : E.support ⊆ Set.range f) (h : D.restrict f ≤ E.restrict f) : D ≤ E := by
  simpa [hD,hE] using extend_mono f h

-- Restriction outside support is zero. Restricting to a coarser embedding commutes.
theorem restrict_eq_zero (f : J → I) (h : Disjoint (Set.range f) D.support) :
    D.restrict f = 0 := by
  ext j _k
  · exact D.pole_eq_zero (Set.disjoint_left.mp h ⟨_,rfl⟩)
  · exact D.seam_eq_zero_left (Set.disjoint_left.mp h ⟨_,rfl⟩) _

@[simp] theorem restrict_extend_trans (g : J ↪ K) :
    (D.extend (f.trans g)).restrict g = D.extend f := by
  rw [← extend_extend, restrict_extend]

@[simp] theorem restrict_trans_extend (g : J ↪ K) (E : Twist J P S) :
    (E.extend g).restrict (f.trans g) = E.restrict f := by ext <;> simp

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
