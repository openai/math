module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree

/-!
# Degree-one local charts
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

lemma end_pt {k : Type} [CommRing k] {X Y : Space k} (f : X ⟶ Y) :
    f ≫ Y.toPt = X.toPt := rfl

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
variable {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
variable {x : pt k ⟶ X}

/-- A point isolated in its fiber, with local degree one. -/
structure Op.CleanAt (a : Op f) (x : pt k ⟶ X) : Prop where
  isolated : IsolatedAt f x
  degree : a.localDegree x = 1

/-- The map takes the target orientation to the source orientation,
is isolated at x, and has local degree one. -/
def ChartAt (f : X ⟶ Y) (x : pt k ⟶ X) (a : Op X.toPt) (b : Op Y.toPt) : Prop :=
  ∃ t : Op f, b.thenAs t (end_pt _) = a ∧ t.CleanAt x

lemma ChartAt.isolated {a b} (c : ChartAt f x a b) : IsolatedAt f x :=
  c.choose_spec.2.isolated

variable [Good X] [Good Y] [Good Z]

lemma chartAt_iff {a b} {n} (hb : Op.Strong b n) {t : Op f} (e : b.thenAs t (end_pt _) = a) :
    ChartAt f x a b ↔ t.CleanAt x :=
  ⟨fun ⟨_,e',c⟩ => (hb.cancel (.of_good _) _ (e'.trans e.symm)) ▸ c,
    fun c => ⟨_,e,c⟩⟩

lemma chartAt_localDegree [ChowPointAPI k] {a b} {n} (hb : Op.Strong b n) :
    ChartAt f x a b ↔ IsolatedAt f x ∧
      localDegree f x (a.eval (ptClass _)) (b.eval (ptClass _)) = 1 := by
  obtain ⟨t, rfl, -⟩ := hb.exists_divide (.of_good f) (end_pt _) a
  rw [chartAt_iff hb rfl, Op.thenAs_eval _ _ _ (.of_good _),
    localDegree_eval ((pt_duality k).strong hb)]
  exact ⟨fun c => ⟨c.isolated,c.degree⟩,fun c => ⟨c.1,c.2⟩⟩

variable [LocalDegreeAPI k]

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Good X] [LocalDegreeAPI k] in
lemma IsolatedAt.id (x : pt k ⟶ X) : IsolatedAt (𝟙 X) x :=
  ⟨_,isOpen_univ,Set.mem_univ _,fun _ _ e => by simpa using e⟩

namespace Op

lemma cleanAt_unit (x : pt k ⟶ X) : (unit X).CleanAt x :=
  ⟨.id x, LocalDegreeAPI.degree_unit _⟩

lemma cleanAt_base {X' Y' : Space k} [Good X'] [Good Y']
    {u : X' ⟶ X} {v : Y' ⟶ Y} {f' : X' ⟶ Y'}
    (s : IsPullback u f' f v) (a : Op f) (x : pt k ⟶ X') :
    (a.base s).CleanAt x ↔ a.CleanAt (x ≫ u) := by
  have e := LocalDegreeAPI.isolated_base s x
  exact ⟨fun c => ⟨e.mp c.isolated, by rw [← LocalDegreeAPI.degree_base s a c.isolated,c.degree]⟩,
    fun c => ⟨e.mpr c.isolated,(LocalDegreeAPI.degree_base s a (e.mpr c.isolated)).trans c.degree⟩⟩

variable {a : Op f} {b : Op g}

lemma CleanAt.thenAs (hb : b.CleanAt (x ≫ f)) (ha : a.CleanAt x) (e : f ≫ g = h) :
    (b.thenAs a e).CleanAt x := by
  subst h
  refine ⟨ha.isolated.comp hb.isolated, (LocalDegreeAPI.degree_comp a b ha.isolated
    hb.isolated).trans ?_⟩
  rw [ha.degree,hb.degree,one_mul]

lemma CleanAt.follow (ha : a.CleanAt x) (e : f ≫ g = h) :
    (b.thenAs a e).CleanAt x ↔ b.CleanAt (x ≫ f) := by
  refine ⟨?_,fun c => c.thenAs ha _⟩
  subst h
  intro c
  have i := LocalDegreeAPI.isolated_descent c.isolated (α := a)
    (by rw [ha.degree]; exact one_ne_zero)
  refine ⟨i, ?_⟩
  have u := LocalDegreeAPI.degree_comp a b ha.isolated i
  rw [ha.degree,one_mul] at u
  exact u.symm.trans c.degree

lemma CleanAt.precede (hb : b.CleanAt (x ≫ f)) (e : f ≫ g = h) :
    (b.thenAs a e).CleanAt x ↔ a.CleanAt x := by
  refine ⟨?_,fun c => hb.thenAs c _⟩
  subst h
  intro c
  refine ⟨c.isolated.of_comp, ?_⟩
  have u := LocalDegreeAPI.degree_comp a b c.isolated.of_comp hb.isolated
  rw [hb.degree,mul_one] at u
  exact u.symm.trans c.degree

end Op

namespace ChartAt

variable {a : Op X.toPt} {b : Op Y.toPt} {c : Op Z.toPt} {m n : ℤ}

lemma id (a : Op X.toPt) (x : pt k ⟶ X) : ChartAt (𝟙 X) x a a :=
  ⟨_,Op.thenAs_unit _ (.of_good _),Op.cleanAt_unit _⟩

omit [Orientation k] [LocalDegreeAPI k] in
private lemma pair {s : Op f} {t : Op g} (h : b.thenAs s (end_pt _) = a)
    (k : c.thenAs t (end_pt _) = b) :
    c.thenAs (t.thenOp s) (end_pt _) = a := by
  subst b a
  exact (Op.assoc _ _ _ (.of_good _) (.of_good _) (.of_good _) _ _ rfl _).symm

lemma comp (h : ChartAt f x a b) (k : ChartAt g (x ≫ f) b c) :
    ChartAt (f ≫ g) x a c := by
  obtain ⟨s,h,hs⟩ := h
  obtain ⟨t,k,ht⟩ := k
  exact ⟨_,pair h k,ht.thenAs hs rfl⟩

lemma follow (h : ChartAt f x a b) (hc : c.Strong m) :
    ChartAt (f ≫ g) x a c ↔ ChartAt g (x ≫ f) b c := by
  obtain ⟨s,h,hs⟩ := h
  obtain ⟨t,k',-⟩ := hc.exists_divide (.of_good g) (end_pt _) b
  rw [chartAt_iff hc (pair h k'),chartAt_iff hc k']
  exact hs.follow rfl

lemma precede (h : ChartAt g (x ≫ f) b c) (hb : b.Strong m) (hc : c.Strong n) :
    ChartAt (f ≫ g) x a c ↔ ChartAt f x a b := by
  obtain ⟨s,e,-⟩ := hb.exists_divide (.of_good f) (end_pt _) a
  obtain ⟨t,h,ht⟩ := h
  rw [chartAt_iff hc (pair e h),chartAt_iff hb e]
  exact ht.precede rfl

end ChartAt
end OAI.NumberTheory.Langlands.AG
