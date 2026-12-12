import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions

/-!
Biproducts from split distinguished triangles and lifting the middle term along a fully faithful
functor.
-/

/-! ## Finite builds and extensions -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] perf inject

variable {S T : BundledCategory} {x y z a b : S}

section octahedron

open _root_.CategoryTheory Pretriangulated Triangulated

/-- Re-express a distinguished triangle in the notation with degrees. -/
lemma FormsTriangle.of_dist [S.HasConesAndShifts]
    {f : S.ob x ⟶ S.ob y} {g : S.ob y ⟶ S.ob z} {h : S.ob z ⟶ (S.ob x)⟦(1 : ℤ)⟧}
    (t : Triangle.mk f g h ∈ distTriang S.HomotopyCategory) :
    S.FormsTriangle x y z := by
  have hh : Homogeneous step ((S.suspensionIso x).inv ⋄ HomotopyCategory.val h) := by
    simpa using (S.suspensionIso x).grInv.mul (HomotopyCategory.gr h)
  have eq : S.tail hh = h := HomotopyCategory.ext (by
    rw [tail_val, ← cohomComp_assoc, (S.suspensionIso x).cancel.1, id_cohomComp]
    rfl)
  have w : S.Distinguished (HomotopyCategory.val f) (HomotopyCategory.val g) _ :=
    ⟨HomotopyCategory.gr f, HomotopyCategory.gr g, hh, by
    unfold triangleOfGraded
    change Triangle.mk f g (S.tail hh) ∈ _
    erw [eq]
    exact t⟩
  exact (perfectTriangle_iff.mpr w).formsTriangle

lemma Cofiber.octahedron {f : S.cohomology x y} {g : S.cohomology y z} {c : S}
    (p : S.Cofiber f a) (q : S.Cofiber g b) (r : S.Cofiber (g ⋄ f) c) :
    S.FormsTriangle a c b := by
  obtain ⟨_, _, u⟩ := p
  obtain ⟨_, _, v⟩ := q
  obtain ⟨_, _, w⟩ := r
  apply (FormsTriangle.strictFunctor_iff _ S.inject_fullyFaithful).mp
  apply FormsTriangle.of_dist
  exact (someOctahedron (by apply HomotopyCategory.ext; exact ((toQuasiFunctor S.inject).mapCohomology_mul g f).symm)
    (Distinguished.dist u) (Distinguished.dist v) (Distinguished.dist w)).mem

lemma FormsTriangle.rotate (p : S.FormsTriangle x y z) (u : S.ShiftedIso x a (-step)) :
    S.FormsTriangle y z a := by
  obtain ⟨_, _, _, t⟩ := p.perfectTriangle
  exact (t.rotate u).formsTriangle

lemma FormsTriangle.unrotate (p : S.FormsTriangle x y z) (u : S.ShiftedIso a z (-step)) :
    S.FormsTriangle a x y := by
  obtain ⟨_, _, _, t⟩ := p.perfectTriangle
  exact (t.unrotate u).formsTriangle

lemma FormsTriangle.octahedron (d : S.IsComplete) (p : S.FormsTriangle x y a)
    (q : S.FormsTriangle y z b) :
    ∃ c, S.FormsTriangle x z c ∧ S.FormsTriangle a c b := by
  obtain ⟨f, _, _, u⟩ := p.perfectTriangle
  obtain ⟨g, _, _, v⟩ := q.perfectTriangle
  obtain ⟨c, w⟩ := d.cofiber (f := g ⋄ f) (by simpa using v.gr₁.mul u.gr₁)
  exact ⟨c, w.formsTriangle, u.cofiber.octahedron v.cofiber w⟩

lemma FormsTriangle.fuse' (d : S.IsComplete) (p : S.FormsTriangle a x y)
    (q : S.FormsTriangle b y z) :
    ∃ c, S.FormsTriangle c x z ∧ S.FormsTriangle a c b := by
  let s := d.shift.some
  obtain ⟨c, t, r⟩ := (p.rotate (s.up a)).octahedron d (q.rotate (s.up b))
  exact ⟨_, t.unrotate (s.down c),
    r.shift (s.up a).symm (s.down c).symm (s.up b).symm⟩

end octahedron

namespace GeneratedInDegrees

variable {I J : Type*} {f : I → S} {g : J → S} {ok : I → Degree → Prop} {ok' : J → Degree → Prop}

lemma monotone (b : S.GeneratedInDegrees f ok x) {r : I → Degree → Prop}
    (h : ∀ i d, ok i d → r i d) :
    S.GeneratedInDegrees f r x := by
  induction b with
  | cell i d a _ c => exact .cell i d (h i d a) _ c
  | zero _ e => exact .zero _ e
  | retract r _ ih => exact .retract r ih
  | ext t _ _ i j => exact .ext t i j

lemma self (i) (h : ok i 0) : S.GeneratedInDegrees f ok (f i) :=
  .cell i _ h _ (.refl ..)

lemma isomorphic (b : S.GeneratedInDegrees f ok x) (e : S.Isomorphic x y) :
    S.GeneratedInDegrees f ok y :=
  .retract e.some.symm.retract b

lemma of_generators (s : S.Shift) (b : S.GeneratedInDegrees f ok x)
    (h : ∀ i d, ok i d → S.GeneratedInDegrees g (fun j e => ok' j (d+e)) (f i)) :
    S.GeneratedInDegrees g ok' x := by
  induction b with
  | cell i d a _ c => exact (h i d a).shift s (fun _ _ => id) c
  | zero _ e => exact .zero _ e
  | retract r _ ih => exact .retract r ih
  | ext t _ _ i j => exact .ext t i j

lemma push (F : S ⥤ₕ T) (b : S.GeneratedInDegrees f ok x) :
    T.GeneratedInDegrees (F.obj ∘ f) ok (F.obj x) := by
  induction b with
  | cell i d a _ c => exact .cell i d a _ (c.map F)
  | zero _ e => exact .zero _ (F.zero e)
  | retract r _ ih => exact .retract (r.map F) ih
  | ext t _ _ i j => exact .ext (t.map F) i j

end GeneratedInDegrees

namespace Biproduct

variable {I J : Type} [Fintype I] [Fintype J] {f : I → S}

def map (F : S ⥤ₕ T) (p : S.Biproduct f x) : T.Biproduct (F.obj ∘ f) (F.obj x) where
  pieces i := (p.pieces i).map F
  disj i j h := show F.mapCohomology _ ⋄ F.mapCohomology _ = 0 from by
    rw [← F.underlying.mapCohomology_mul, p.disj i j h, map_zero]
  total := by
    change ∑ i, F.mapCohomology (p.pieces i).inl ⋄ F.mapCohomology (p.pieces i).out = _
    simp_rw [← F.underlying.mapCohomology_mul]
    rw [← map_sum, p.total, F.underlying.mapCohomology_one]

def ofEmpty [IsEmpty I] (hx : S.one x = 0) : S.Biproduct f x where
  pieces i := isEmptyElim i
  disj i := isEmptyElim i
  total := by rw [hx, Finset.univ_eq_empty, Finset.sum_empty]

lemma zero [IsEmpty I] (p : S.Biproduct f x) : S.one x = 0 := by
  rw [← p.total, Finset.univ_eq_empty, Finset.sum_empty]

def reindex (p : S.Biproduct f x) (e : J ≃ I) : S.Biproduct (f ∘ e) x where
  pieces j := p.pieces (e j)
  disj _ _ h := p.disj _ _ (e.injective.ne h)
  total := (e.sum_comp (fun i => (p.pieces i).inl ⋄ (p.pieces i).out)).trans p.total

def transport (p : S.Biproduct f x) {f' : I → S}
    (r : ∀ i, S.Iso (f i) (f' i)) (e : S.Iso x y) : S.Biproduct f' y where
  pieces i := (p.pieces i).shift (r i).change e.change
  disj i j h := by
    change ((r i).val ⋄ (p.pieces i).out ⋄ e.inv) ⋄ (e.val ⋄ (p.pieces j).inl ⋄ (r j).inv) = 0
    rw [cohomComp_assoc, cohomComp_assoc, ← cohomComp_assoc e.inv, e.inverse_laws.2, id_cohomComp,
        ← cohomComp_assoc (p.pieces i).out,
      p.disj i j h, map_zero, LinearMap.zero_apply, map_zero]
  total := by
    change ∑ i, (e.val ⋄ (p.pieces i).inl ⋄ (r i).inv) ⋄
      ((r i).val ⋄ (p.pieces i).out ⋄ e.inv) = _
    calc
      _ = ∑ i, e.val ⋄ (((p.pieces i).inl ⋄ (p.pieces i).out) ⋄ e.inv) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [cohomComp_assoc, cohomComp_assoc, ← cohomComp_assoc (r i).inv, (r i).inverse_laws.2,
                id_cohomComp,
              ← cohomComp_assoc (p.pieces i).inl]
      _ = _ := by
            rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, p.total, id_cohomComp,
                e.inverse_laws.1]

def desc (p : S.Biproduct f x) (u : ∀ i, S.cohomology (f i) y) : S.cohomology x y :=
  ∑ i, u i ⋄ (p.pieces i).out

lemma gr_desc (p : S.Biproduct f x) {u : ∀ i, S.cohomology (f i) y} {d : Degree}
    (h : ∀ i, Homogeneous d (u i)) :
    Homogeneous d (p.desc u) :=
  Submodule.sum_mem _ fun i _ => add_zero d ▸ (h i).mul (p.pieces i).deg_out

lemma desc_inl (p : S.Biproduct f x) (u : ∀ i, S.cohomology (f i) y) (i : I) :
    p.desc u ⋄ (p.pieces i).inl = u i := by
  rw [desc, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [cohomComp_assoc, (p.pieces i).id, cohomComp_id]
  · intro j _ h
    rw [cohomComp_assoc, p.disj j i h, map_zero]
  · simp

lemma desc_ext (p : S.Biproduct f x) {u v : S.cohomology x y}
    (h : ∀ i, u ⋄ (p.pieces i).inl = v ⋄ (p.pieces i).inl) : u = v := by
  rw [← cohomComp_id u, ← cohomComp_id v]
  change u ⋄ S.one x = _ ⋄ S.one x
  rw [← p.total, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← cohomComp_assoc, h i, cohomComp_assoc]

def compare (p : S.Biproduct f x) (q : S.Biproduct f y) : S.Iso x y :=
  ⟨_, p.gr_desc (fun i => (q.pieces i).deg_inl),
   _, q.gr_desc (fun i => (p.pieces i).deg_inl),
   q.desc_ext (fun i => by rw [cohomComp_assoc, desc_inl, desc_inl, id_cohomComp]),
   p.desc_ext (fun i => by rw [cohomComp_assoc, desc_inl, desc_inl, id_cohomComp])⟩

lemma isomorphic (p : S.Biproduct f x) (q : S.Biproduct f y) : S.Isomorphic x y :=
  ⟨p.compare q⟩

end Biproduct

lemma PerfectTriangle.split_zero {f : S.cohomology x y} {g : S.cohomology y z}
    (t : S.PerfectTriangle f g 0) :
    ∃ (p : S.Retract x y) (q : S.Retract z y), p.inl = f ∧ q.out = g ∧
      p.out ⋄ q.inl = 0 ∧ p.idem + q.idem = S.one y := by
  obtain ⟨s, sg, e⟩ := (t.post z).gh.graded_zero (S.underlying.one_degree z) (cohomComp_id _)
  change g ⋄ s = _ at e
  have h : Homogeneous 0 (S.one y - s ⋄ g) :=
    Submodule.sub_mem _ (S.underlying.one_degree y) (show Homogeneous 0 _ from by simpa using sg.mul t.gr₂)
  obtain ⟨r, rg, a⟩ := (t.post y).fg.graded_zero h (by
    change g ⋄ (S.one y - s ⋄ g) = _
    rw [map_sub, cohomComp_id, ← cohomComp_assoc, e, id_cohomComp, sub_self])
  change f ⋄ r = _ at a
  have inj (w : S) : Function.Injective (S.underlying.mul (i := w) f) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨c, rfl⟩ := (t.post w).hf.lift hb
    change 0 ⋄ c = _
    rw [map_zero, LinearMap.zero_apply]
  have idr : r ⋄ f = S.one x := inj x (by
    rw [cohomComp_id, ← cohomComp_assoc, a, map_sub, LinearMap.sub_apply, id_cohomComp,
        cohomComp_assoc, t.gf,
      map_zero, sub_zero])

  refine ⟨⟨_, _, t.gr₁, rg, idr⟩, ⟨_, _, sg, t.gr₂, e⟩, rfl, rfl, ?_, ?_⟩
  · change r ⋄ s = 0
    apply inj z
    rw [map_zero, ← cohomComp_assoc, a, map_sub, LinearMap.sub_apply, id_cohomComp, cohomComp_assoc,
        e,
      cohomComp_id, sub_self]
  · change f ⋄ r + s ⋄ g = _
    rw [a, sub_add_cancel]

variable {I : Type} [Fintype I]

lemma IsComplete.optionBiproduct (d : S.IsComplete) {f : Option I → S}
    (q : S.Biproduct (f ∘ some) z) :
    ∃ y, S.FormsTriangle (f none) y z ∧ Nonempty (S.Biproduct f y) := by
  obtain ⟨y, _, _, t⟩ :=
    d.perfectTriangle_last (.zero : Homogeneous step (0 : S.cohomology z (f none)))
  obtain ⟨p, r, rfl, rfl, o, e⟩ := t.split_zero
  refine ⟨y, t.formsTriangle, ⟨{
    pieces := fun i => Option.rec p (fun j => ((q.pieces j).trans r)) i
    disj := ?_
    total := ?_ }⟩⟩
  · rintro (_|i) (_|j) h
    · cases h rfl
    · change p.out ⋄ (r.inl ⋄ _) = _
      rw [← cohomComp_assoc, o, map_zero, LinearMap.zero_apply]
    · change ((q.pieces i).out ⋄ r.out) ⋄ p.inl = _
      rw [cohomComp_assoc, t.gf, map_zero]
    · change ((q.pieces i).out ⋄ r.out) ⋄ (r.inl ⋄ (q.pieces j).inl) = _
      rw [cohomComp_assoc, ← cohomComp_assoc r.out, r.id, id_cohomComp,
          q.disj i j (fun x => h (congrArg _ x))]

  · rw [Fintype.sum_option, ← e]
    congr 1
    change ∑ i, (r.inl ⋄ (q.pieces i).inl) ⋄ ((q.pieces i).out ⋄ r.out) = _
    simp_rw [cohomComp_assoc, ← cohomComp_assoc _ _ r.out]
    rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, q.total, cohomComp_id]
    rfl

private lemma biproductOptionFlip {J : Type} [Fintype J]
    (d : S.IsComplete) {f : I → S} (e : Option J ≃ I)
    (q : S.Biproduct (fun j => f (e (some j))) z) :
    ∃ y, S.FormsTriangle (f (e none)) y z ∧ Nonempty (S.Biproduct f y) := by
  obtain ⟨y, t, ⟨b⟩⟩ := d.optionBiproduct (f := f ∘ e) q
  refine ⟨y, t, ⟨?_⟩⟩
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    using b.reindex e.symm

lemma IsComplete.biproduct (d : S.IsComplete) (f : I → S) : ∃ x, Nonempty (S.Biproduct f x) := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with _|⟨⟨i⟩⟩
    · exact ⟨_, ⟨.ofEmpty d.zero.choose_spec⟩⟩
    let e := Equiv.optionSubtypeNe i
    have lt : Fintype.card {j // j ≠ i} < n := by
      rw [← hn, ← Fintype.card_congr e, Fintype.card_option]
      exact Nat.lt_succ_self _
    obtain ⟨z, ⟨q⟩⟩ := ih _ lt (fun j => f (e (some j))) rfl

    obtain ⟨y, _, b⟩ := biproductOptionFlip (f := f) d e q
    exact ⟨y, b⟩

lemma Biproduct.splitOff (d : S.IsComplete) {f : I → S} (p : S.Biproduct f y) (i : I)
    [DecidablePred (· ≠ i)] :
    ∃ z, S.FormsTriangle (f i) y z ∧ Nonempty (S.Biproduct (fun j : {j // j ≠ i} => f j) z) := by
  classical
  obtain ⟨z, ⟨q⟩⟩ := d.biproduct (fun j : {j // j ≠ i} => f j)
  obtain ⟨y', t, ⟨b⟩⟩ := biproductOptionFlip (f := f) d (Equiv.optionSubtypeNe i) q
  exact ⟨z, t.isomorphic (.refl ..) (b.isomorphic p) (.refl ..), ⟨q⟩⟩

lemma GeneratedInDegrees.biproduct (d : S.IsComplete) {f : I → S} (p : S.Biproduct f y)
    {J : Type*} {g : J → S} {ok : J → Degree → Prop}
    (b : ∀ i, S.GeneratedInDegrees g ok (f i)) : S.GeneratedInDegrees g ok y := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I y with
  | h n ih =>
    rcases isEmpty_or_nonempty I with _|⟨⟨i⟩⟩
    · exact .zero y p.zero
    obtain ⟨z, t, ⟨q⟩⟩ := p.splitOff d i
    have lt : Fintype.card {j // j ≠ i} < n := by
      rw [← hn, ← Fintype.card_congr (Equiv.optionSubtypeNe i), Fintype.card_option]
      exact Nat.lt_succ_self _
    exact .ext t (b i) (ih _ lt q (fun j => b j) rfl)

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! ## Reflecting finite builds -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory} {F : S ⥤ₕ T}

lemma QuasiFunctor.liftMiddle (ff : F.underlying.FullyFaithful) (d : S.IsComplete)
    {a c : S} {y : T}
    (t : T.FormsTriangle (F.obj a) y (F.obj c)) :
    ∃ b : S, S.FormsTriangle a b c ∧ T.Isomorphic y (F.obj b) := by
  let r := d.shift.some.down c
  obtain ⟨b, s, l⟩ := F.exact.liftCone d ff (.refl ..) (.refl ..)
    (t.unrotate (r.map F))
  exact ⟨b, s.rotate r, l⟩

namespace GeneratedInDegrees
variable {I J : Type*} {f : I → T} {g : J → S} {p : I → Degree → Prop} {q : J → Degree → Prop}

lemma lift_rate (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) (d : S.IsComplete)
    (atoms : ∀ i e, p i e → ∃ j, q j e ∧ T.Isomorphic (f i) (F.obj (g j)))
    {x} (b : T.GeneratedInDegrees f p x) :
    ∃ a, S.GeneratedInDegrees g q a ∧ T.Isomorphic x (F.obj a) := by
  induction b with
  | cell i e h _ c =>
    obtain ⟨j, r, l⟩ := atoms i e h
    let v := d.shift.some.iso e (g j)
    exact ⟨_, .cell j e r _ v, ⟨c.compare
      (by simpa only [add_zero] using l.some.change.trans (v.map F))⟩⟩
  | zero _ h =>
    obtain ⟨a, e⟩ := d.zero
    exact ⟨a, .zero _ e, ⟨zeroIso h (F.zero e)⟩⟩
  | retract r _ ih =>
    obtain ⟨a, b, l⟩ := ih
    obtain ⟨u, ⟨s⟩, lu⟩ := d.liftRetract ff (r.trans l.some.retract)
    exact ⟨u, .retract s b, lu⟩
  | ext t _ _ i j =>
    obtain ⟨a, h, l⟩ := i
    obtain ⟨c, j, m⟩ := j
    obtain ⟨u, s, n⟩ := F.liftMiddle ff d (t.isomorphic l (.refl ..) m)
    exact ⟨u, .ext s h j, n⟩

lemma reflect_rate (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) (d : S.IsComplete)
    (atoms : ∀ i e, p i e → ∃ j, q j e ∧ T.Isomorphic (f i) (F.obj (g j)))
    {a} (b : T.GeneratedInDegrees f p (F.obj a)) : S.GeneratedInDegrees g q a := by
  obtain ⟨_, c, l⟩ := b.lift_rate F ff d atoms
  exact .retract (Retract.lift ff l.some.retract) c

variable {f' : I → S} {g' : J → T}

lemma push_rate (F : S ⥤ₕ T) (d : T.IsComplete)
    (atoms : ∀ i e, p i e → ∃ j, q j e ∧ T.Isomorphic (g' j) (F.obj (f' i)))
    {a} (b : S.GeneratedInDegrees f' p a) : T.GeneratedInDegrees g' q (F.obj a) := by
  apply (b.push F).of_generators d.shift.some
  intro i e h
  obtain ⟨j, r, l⟩ := atoms i e h
  exact (.cell j 0 (by simpa only [add_zero]) _ l.some.change)

end GeneratedInDegrees

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
