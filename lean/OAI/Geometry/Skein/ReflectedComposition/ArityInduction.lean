import OAI.Geometry.Skein.ReflectedComposition.MiddleSlot
import OAI.Geometry.Skein.ReflectedComposition.Transport

/-!
Symmetric diagrams admit reductions at unused or identified slots. A well-founded recursion on arity
extends constructions from the reduced diagrams.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction
variable {x y z : FixedIndex h Y}

variable {p : Topology.Prismᵒᵖ}

abbrev Color (h) (Y : I → Manifold.Collars.OrientedManifold 2) (p : Topology.Prismᵒᵖ) :=
  IndexedBoundary h .unspaced Y p

abbrev base (x : FixedIndex h Y) := (raw x).base

abbrev color (x : FixedIndex h Y) : slot x → Color h Y (base x) :=
  ReflectedComposition.color (raw x)

abbrev sequenceObj {d} (a : Fin d → Color h Y p) : UnspacedBoundaries h Y :=
  ⟨p, ⟨⟨d, a⟩, trivial⟩⟩

abbrev symmetricObj {d} (a : Fin d → Color h Y p) (ha : ∀ i, invert (a i.rev) = a i) :
    FixedIndex h Y :=
  ⟨⟨sequenceObj a, (fixed_obj _).mpr ha⟩⟩

lemma color_symm (x : FixedIndex h Y) (i : slot x) :
    invert (ArityReduction.color x i.rev) = ArityReduction.color x i :=
  (fixed_obj _).mp x.underlying.fixed i

lemma color_rev (x : FixedIndex h Y) (i : slot x) :
    ArityReduction.color x i.rev = invert (ArityReduction.color x i) :=
  congrArg invert (color_symm x i)

abbrev singleObj (a : Color h Y p) := sequenceObj (fun _ : Fin 1 => a)

def Piece (x : FixedIndex h Y) (a : Color h Y p) (s : Set (slot x)) :=
  ∃ g : raw x ⟶ singleObj a, VerticalPlain g ∧ live g = s

lemma install (e : base x = base y)
    (r : slot x → slot y) (hr : Monotone r) (rs : ∀ i, r i.rev = (r i).rev)
    (pieces : ∀ j, Piece x (ArityReduction.color y j) {i | r i = j}) :
    ∃ f : x ⟶ y, VerticalPlain (underlyingHom f) ∧ slotMap f = r := by
  choose g stroke support using pieces
  obtain ⟨f, b, parts⟩ := assemble (y := raw y) (eqToHom e) g
    (fun j => (stroke j).vertical.eq _) (by
      intro j k h
      rw [support, support]
      exact fun i (u : r i = j) i' (v : r i' = k) => hr.reflect_lt (by rw [u,v]; exact h))
  have sf : VerticalPlain f :=
    ⟨trivialGeometry_of_slices fun j => by rw [parts]; exact (stroke j).toTrivialGeometry, e, b⟩
  have w (i) : HasSlots.slotMap f i = some (r i) := by
    rw [← slice_live, parts, support]
    exact rfl
  let c : x.underlying ⟶ y.underlying := ⟨f, sf.toTrivialGeometry.fixed fun i => by rw [w, w, rs]; rfl⟩
  let F : x ⟶ y := ⟨c, (FixedSubcategory.active _).mpr fun i => ⟨_, w i⟩⟩
  exact ⟨F, sf, funext fun i => Option.some.inj ((wire_underlyingHom F i).symm.trans (w i))⟩

lemma single (x : FixedIndex h Y) (i : slot x) : Piece x (ArityReduction.color x i) {i} :=
  ⟨slice (raw x) i, verticalPlain_proj (projects_slice ..), live_slice ..⟩

abbrev unitColor (a : Color h Y p) : Color h Y p :=
  ⟨a.i, .unit a.x.tgt⟩

abbrev toBoundaryColor (a : Color h Y p) : MirrorComparison.Color h Y p.unop :=
  ⟨a.i, a.x⟩

lemma unitColor_eq (a : Color h Y p) (e : invert a = a) : unitColor a = a := by
  obtain ⟨i, a⟩ := a
  injection e with _ e
  refine congrArg (IndexedBoundary.mk i) (BoundaryPrism.ext fun t => Cylinder.Boundary.ext ?_ rfl)
  change (a.rev.get t).src = _
  exact congrArg (fun x => (BoundaryPrism.get x t).src) e

lemma create (x : FixedIndex h Y) (a : Color h Y (base x)) (e : invert a = a) : Piece x a ∅ := by
  rw [← unitColor_eq a e]
  let L := fixedCospan (toBoundaryColor a)
  obtain ⟨q, hq, _⟩ := projects_exists (x := raw x) (y := L.base.val) rfl
    Fin.elim0 (fun {i} => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨q ≫ L.pointMap.val, (verticalPlain_proj hq).comp (verticalPlain_unitOp _), ?_⟩
  rw [((FixedSubcategory.active _).mp L.pointMap_active).live_comp]
  exact Set.eq_empty_of_forall_notMem fun _ w => Fin.elim0 w.choose

lemma pair (x : FixedIndex h Y) (i : slot x) (h : i.rev < i) :
    Piece x (unitColor (ArityReduction.color x i)) {i.rev, i} := by
  let L := fixedCospan (toBoundaryColor (ArityReduction.color x i))
  let r := couple i.rev i
  have sr : StrictMono r := by
    intro a b lt
    fin_cases a <;> fin_cases b
    · cases lt.false
    · exact h
    · cases (Fin.not_lt_zero _ lt)
    · cases lt.false
  have hc : ∀ j : Fin 2, singleton (raw x) (r j) = singleton L.src.val j := by
    intro j
    fin_cases j
    · exact congrArg singleObj (color_rev x i)
    · rfl
  obtain ⟨q, hq, w⟩ := projects_exists (x := raw x) (y := L.src.val) rfl r sr hc
  refine ⟨q ≫ L.arrow.val, (verticalPlain_proj hq).comp (verticalPlain_stack _), ?_⟩
  rw [((FixedSubcategory.active _).mp L.active).live_comp]
  ext k
  change (∃ j : Fin 2, HasSlots.slotMap q k = some j) ↔ k = i.rev ∨ k = i
  simp only [w, Fin.exists_fin_two]
  rfl

end ArityReduction

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction
variable {x y z : FixedIndex h Y}

structure SymmetricSurjection (u v : ℕ) where
  s : Fin u → Fin v
  mono : Monotone s
  surj : Function.Surjective s
  rev (i) : s i.rev = (s i).rev
  collision {i k} : s k = s i → k = i ∨ k = i.rev

namespace SymmetricSurjection
variable {u v : ℕ}

private def contractAt (j : Fin v) (i : Fin (v + 1)) : Fin v :=
  ⟨if i.val ≤ j.val then i.val else i.val - 1, by split <;> omega⟩

private lemma contractAt_surj (j : Fin v) : Function.Surjective (contractAt j) := by
  intro k
  rcases le_or_gt k.val j.val with h|h
  · refine ⟨k.castSucc, Fin.ext ?_⟩
    simp [contractAt, h]
  · refine ⟨k.succ, Fin.ext ?_⟩
    simp [contractAt, show ¬ k.val + 1 ≤ j.val from by omega]

private lemma exists_contractAt (j : Fin v) (e : j.rev = j) :
    Nonempty (SymmetricSurjection (v + 1) v) := by
  rw [Fin.ext_iff, Fin.val_rev] at e
  refine ⟨⟨contractAt j, ?_, contractAt_surj j, ?_, ?_⟩⟩
  · intro i k h
    simp only [Fin.le_iff_val_le_val, contractAt]
    split_ifs <;> omega
  · intro i
    rw [Fin.ext_iff, Fin.val_rev]
    simp only [contractAt, Fin.val_rev]
    split_ifs <;> omega
  · intro i k h
    rw [Fin.ext_iff] at h
    simp only [contractAt] at h
    simp only [Fin.ext_iff, Fin.val_rev]
    split_ifs at h <;> omega

lemma exists_symmetricSurjection (e : u = v + 1) (hu : u % 2 ≠ 1) :
    Nonempty (SymmetricSurjection u v) := by
  subst u
  obtain ⟨j, r⟩ := (odd_iff_fixed v).mp (by omega)
  exact exists_contractAt j r

variable (p : SymmetricSurjection u v)

lemma lift (even : u % 2 ≠ 1) (j : Fin v) :
    ∃ i, p.s i = j ∧ (j.rev = j → i.rev < i) := by
  obtain ⟨i, e⟩ := p.surj j
  by_cases h : j.rev = j
  · rcases lt_trichotomy i.rev i with lt|eq|gt
    · exact ⟨i, e, fun _ => lt⟩
    · exact (even ((odd_iff_fixed _).mpr ⟨i, eq⟩)).elim
    · exact ⟨i.rev, by rw [p.rev, e, h], fun _ => by rwa [Fin.rev_rev]⟩
  · exact ⟨i, e, fun q => (h q).elim⟩

lemma unique {j : Fin v} (h : j.rev ≠ j) {i k} (wi : p.s i = j) (wk : p.s k = j) :
    k = i := by
  rcases p.collision (wk.trans wi.symm) with r|rfl
  · exact r
  · rw [p.rev, wi] at wk
    cases h wk

lemma exists_symmetricColors {d} (p : SymmetricSurjection (n x) d) (even : ¬ OddArity x) :
    ∃ a : Fin d → Color h Y (base x), (∀ j, invert (a j.rev) = a j) ∧
      ∀ j, Piece x (a j) {i | p.s i = j} := by
  choose t w r using p.lift even
  refine ⟨fun j => if j.rev = j then unitColor (ArityReduction.color x (t j)) else
      ArityReduction.color x (t j), ?_, ?_⟩
  · intro j
    dsimp only
    by_cases fix : j.rev = j
    · simp only [fix, ite_true]
      rfl
    have also : j.rev.rev ≠ j.rev := by rw [Fin.rev_rev]; exact Ne.symm fix
    have : t j.rev = (t j).rev :=
      p.unique also (by rw [p.rev, w]) (w _)
    rw [ite_eq_right fix, ite_eq_right also, this, color_symm]
  intro j
  dsimp only
  split
  next fix =>
    have : {i | p.s i = j} = {(t j).rev,t j} := by
      ext i
      change p.s i = j ↔ i = (t j).rev ∨ i = t j
      constructor
      · exact fun e => (p.collision (e.trans (w j).symm)).symm
      · rintro (rfl|rfl)
        · rw [p.rev, w, fix]
        · exact w j
    rw [this]
    exact pair x _ (r j fix)
  next ne =>
    have : {i | p.s i = j} = {t j} := by
      ext i
      change p.s i = j ↔ i = t j
      exact ⟨p.unique ne (w j), fun e => by rw [e, w]⟩
    rw [this]
    exact single x _

end SymmetricSurjection

lemma exists_contraction (hx : PositiveEvenArity x) : ∃ y, ∃ p : x ⟶ y, ContractMiddle p := by
  have d : n x = n x - 1 + 1 := by have := hx.2; omega
  obtain ⟨p⟩ := SymmetricSurjection.exists_symmetricSurjection d hx.1
  obtain ⟨a, rev, pieces⟩ := p.exists_symmetricColors hx.1
  obtain ⟨f, hf, w⟩ := install (x := x) (y := symmetricObj a rev) rfl p.s p.mono p.rev pieces
  refine ⟨_, f, hf, (onto _).mpr ?_, d, ?_⟩
  · rw [w]; exact p.surj
  · intro i k e
    rw [w] at e
    exact p.collision e

end ArityReduction

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction
variable {x y z : FixedIndex h Y}

lemma gap {d v} (e : v = d + 1) (j : Fin v) (fix : j.rev = j) :
    ∃ r : Fin d → Fin v, StrictMono r ∧
      (∀ i, r i.rev = (r i).rev) ∧ Set.range r = {j}ᶜ := by
  subst v
  exact ⟨j.succAbove, Fin.strictMono_succAbove j,
    fun i => by rw [Fin.succAbove_rev_right,fix],
    Fin.range_succAbove j⟩

lemma exists_insertion (hy : OddArity y) : ∃ x, ∃ p : x ⟶ y, InsertMiddle p := by
  obtain ⟨j, fix⟩ := e_iff.mp hy
  have d : n y = n y - 1 + 1 := by unfold OddArity at hy; omega
  obtain ⟨r, hr, rs, range⟩ := gap d j fix

  let x := symmetricObj (fun i => ArityReduction.color y (r i))
    (fun i => by rw [rs, color_symm])
  have pieces (k) : Piece x (ArityReduction.color y k) {i | r i = k} := by
    by_cases e : k = j
    · subst k
      have : {i | r i = j} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        intro i h
        have : j ∈ Set.range r := ⟨i, h⟩
        rw [range] at this
        exact this rfl
      rw [this]
      exact create x _ (by simpa only [fix] using color_symm y j)
    · obtain ⟨i,rfl⟩ : k ∈ Set.range r := by rw [range]; exact e
      have : {s | r s = r i} = {i} := Set.ext fun _ => hr.injective.eq_iff
      rw [this]
      exact single x i
  obtain ⟨p, hp, rp⟩ := install (x := x) (y := y) rfl r hr.monotone rs pieces

  obtain ⟨q, hq, w⟩ := projects_exists (x := raw y) (y := raw x) rfl r hr (fun _ => rfl)
  have l (k : slot y) : k ∈ live q ↔ k ≠ j :=
    calc
      _ ↔ k ∈ Set.range r := exists_congr fun i => (w k i).trans eq_comm
      _ ↔ _ := by rw [range]; rfl
  obtain ⟨_, fixed⟩ := FixedSubcategory.fixed_proj (x := y.underlying) q hq (by
    intro k; rw [perm, l, l]
    exact not_congr (by simpa only [fix] using (Fin.rev_injective.eq_iff
      (a := k) (b := j))))
  refine ⟨x, p, hp, d, ⟨q, fixed⟩, ⟨hq, ?_⟩, FixedSubcategory.Hom.ext ?_⟩
  · intro k ne
    exact (l k).mpr fun e => ne (e ▸ fix)
  · apply (hp.comp (verticalPlain_proj hq)).eq (verticalPlain_id _)
    intro i
    rw [HasSlots.slotMap_comp, wire_underlyingHom, rp, slotMap_id]
    exact (w _ i).mpr rfl

end ArityReduction

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction
variable {x y z : FixedIndex h Y}

open OAI.CategoryTheory.DG.RepLift

def recursion : Recursion (FixedIndex h Y) where
  CanPull := PositiveEvenArity
  CanPush := OddArity
  apart h := h.1
  trg h := (exists_contraction h).choose
  pullStep h := (exists_contraction h).choose_spec.choose
  src h := (exists_insertion h).choose
  pushStep h := (exists_insertion h).choose_spec.choose
  deg := n
  pull_decreases h := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (exists_contraction h).choose_spec.choose_spec.dims.symm
  push_decreases h := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (exists_insertion h).choose_spec.choose_spec.dims.symm

lemma contractMiddle (hx : recursion.CanPull x) : ContractMiddle (recursion.pullStep hx) :=
  (exists_contraction hx).choose_spec.choose_spec

lemma insertMiddle (hx : recursion.CanPush x) : InsertMiddle (recursion.pushStep hx) :=
  (exists_insertion hx).choose_spec.choose_spec

lemma recursion_base (x : FixedIndex h Y) : recursion.Base x ↔ n x = 0 := by
  change (¬ PositiveEvenArity x ∧ ¬ OddArity x) ↔ _
  unfold PositiveEvenArity OddArity; omega

variable {f : x ⟶ y}

private def kind : recursion.Rule f → ℕ
  | .base .. => 0
  | .target .. => 1
  | .source .. => 2
  | .pre .. => 3
  | .post .. => 4

private lemma kind_inj : Function.Injective (kind (f := f)) := by
  intro a b e
  cases a <;> cases b <;> cases e <;> try rfl
  · rename_i hx g w _ g' w'
    have := (contractMiddle hx).epi
    cases (cancel_epi _).mp (w.trans w'.symm)
    rfl
  · rename_i hy g w _ g' w'
    have := (insertMiddle hy).mono
    cases (cancel_mono _).mp (w.trans w'.symm)
    rfl

open Classical in
private lemma kind_eq (r : recursion.Rule f) :
    kind r =
      if OddArity y then
        if OddArity x then 2 else
        if HitsMiddle f then 3 else 4
      else if PositiveEvenArity y then 1 else 0 := by
  cases r with
  | base _ hy =>
    change ¬ PositiveEvenArity y ∧ ¬ OddArity y at hy
    rw [ite_eq_right hy.2, ite_eq_right hy.1]; rfl
  | target hy =>
    change PositiveEvenArity y at hy
    rw [ite_eq_right hy.1, ite_eq_left hy]; rfl
  | source hx =>
    change OddArity x at hx
    rw [ite_eq_left (inferE f hx), ite_eq_left hx]; rfl
  | pre hx g w =>
    change PositiveEvenArity x at hx
    have h := ((contractMiddle hx).factors_iff f).mp ⟨g, w⟩
    rw [ite_eq_left h.target, ite_eq_right hx.1, ite_eq_left h]; rfl
  | post hy g w =>
    change OddArity y at hy
    have h := ((insertMiddle hy).factors_iff f).mp ⟨g, w⟩
    rw [ite_eq_left hy, ite_eq_right (mt (hitsMiddle f) h), ite_eq_right h]; rfl

lemma good : (recursion (h := h) (Y := Y)).UniqueRules where
  has {x y} f := by
    by_cases hy : OddArity y
    · by_cases hx : OddArity x
      · exact ⟨.source hx⟩
      by_cases h : HitsMiddle f
      · have cx : recursion.CanPull x := ⟨hx, h.pos⟩
        obtain ⟨g, w⟩ := (contractMiddle cx).factor h
        exact ⟨.pre cx g w⟩
      · obtain ⟨g, w⟩ := (insertMiddle hy).factor h
        exact ⟨.post hy g w⟩
    by_cases cy : PositiveEvenArity y
    · exact ⟨.target cy⟩
    have b : recursion.Base y := ⟨cy, hy⟩
    exact ⟨.base ((recursion_base x).mpr (blank_source f ((recursion_base y).mp b))) b⟩
  eq a b := kind_inj ((kind_eq a).trans (kind_eq b).symm)

end ArityReduction

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction
variable {x y z : FixedIndex h Y}

open OAI.CategoryTheory.DG.RepLift

structure ElementarySurjection (f : x ⟶ y) : Prop where
  verticalPlain : VerticalPlain (underlyingHom f)
  onto : Onto (underlyingHom f)
  dims : n x ≤ n y + 1

structure ElementaryInjection (f : x ⟶ y) : Prop where
  verticalPlain : VerticalPlain (underlyingHom f)
  inj : Function.Injective (slotMap f)
  dims : n y ≤ n x + 1

variable {f : x ⟶ y}

lemma in_test (hx : recursion.CanPull x) : ElementarySurjection (recursion.pullStep hx) :=
  ⟨(contractMiddle hx).verticalPlain, (contractMiddle hx).onto, (contractMiddle hx).dims.le⟩

lemma out_test (hx : recursion.CanPush x) : ElementaryInjection (recursion.pushStep hx) :=
  ⟨(insertMiddle hx).verticalPlain, (insertMiddle hx).injective, (insertMiddle hx).dims.le⟩

lemma iso_onto (hf : VerticalPlain (underlyingHom f)) (s : Onto (underlyingHom f))
    (le : n x ≤ n y) :
    IsIso f := by
  have surj := (onto _).mp s
  apply verticalPlain_iso hf
  exact (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨surj, le_antisymm (by simpa [slot] using le) (Fintype.card_le_of_surjective _ surj)⟩

lemma iso_inj (hf : VerticalPlain (underlyingHom f)) (inj : Function.Injective (slotMap f))
    (le : n y ≤ n x) : IsIso f := by
  apply verticalPlain_iso hf
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, le_antisymm (Fintype.card_le_of_injective _ inj) (by simpa [slot] using le)⟩

lemma ElementarySurjection.contractRule (h : ElementarySurjection f) : recursion.PullClosure f := by
  by_cases le : n x ≤ n y
  · have := iso_onto h.verticalPlain h.onto le
    exact .iso f
  have d : n x = n y + 1 := by have := h.dims; omega
  obtain ⟨hx, hy⟩ := length_change f (.inl d)
  have cx : recursion.CanPull x := ⟨hx, by omega⟩
  obtain ⟨g, rfl⟩ := (contractMiddle cx).factor (hitsMiddle_onto h.onto hy)
  have : IsIso g := iso_onto
    ((contractMiddle cx).verticalPlain.down (contractMiddle cx).onto h.verticalPlain)
    (onto_of_comp (f := underlyingHom (recursion.pullStep cx)) h.onto)
    (by have := (contractMiddle cx).dims; omega)
  exact .comp (.c cx) (.iso g)

lemma ElementaryInjection.insertRule (h : ElementaryInjection f) : recursion.PushClosure f := by
  by_cases le : n y ≤ n x
  · have := iso_inj h.verticalPlain h.inj le
    exact .iso f
  have d : n y = n x + 1 := by have := h.dims; omega
  obtain ⟨hx, hy⟩ := length_change f (.inr d)
  obtain ⟨g, rfl⟩ := (insertMiddle hy).factor (f := f) (fun w => hx (w.source h.inj))
  have : IsIso g := by
    apply iso_inj ((insertMiddle hy).verticalPlain_left h.verticalPlain)
    · intro i j e
      exact h.inj (by rw [slotMap_comp, slotMap_comp, e])
    · have := (insertMiddle hy).dims; omega
  exact .comp (.iso g) (.e hy)

variable {a b : FixedIndex h Y} {g : a ⟶ b} {p : raw x ⟶ raw a} {q : raw y ⟶ raw b}

lemma live_sq (e : underlyingHom f ≫ q = p ≫ underlyingHom g) (i) :
    i ∈ live p ↔ slotMap f i ∈ live q := by
  rw [← (active g).live_comp p, ← e, mem_live_comp (wire_underlyingHom ..)]

lemma wire_sq (e : underlyingHom f ≫ q = p ≫ underlyingHom g) {i j}
    (w : HasSlots.slotMap p i = some j) :
    HasSlots.slotMap q (slotMap f i) = some (slotMap g j) := by
  have := congrArg (fun u => HasSlots.slotMap u i) e
  rw [HasSlots.slotMap_comp, HasSlots.slotMap_comp, wire_underlyingHom, w, Option.bind_some,
      Option.bind_some, wire_underlyingHom] at this
  exact this

lemma arity_raw (x : FixedIndex h Y) : arity (raw x) = n x :=
  Nat.card_fin _

lemma discarded (hp : Projects p) : n a + (live p)ᶜ.ncard = n x := by
  rw [← arity_raw a, ← arity_raw x, ← (HasProjections.proj_inert hp).ncard_live]
  exact Set.ncard_add_ncard_compl _

lemma whisk_raw (w : ProjectsOnto f g) :
    ∃ (p : raw x ⟶ raw a) (q : raw y ⟶ raw b),
      Projects p ∧ Projects q ∧ underlyingHom f ≫ q = p ≫ underlyingHom g :=
  let ⟨p, q, hp, hq, e⟩ := w
  ⟨p.val, q.val, hp, hq, congrArg FixedSubcategory.Hom.val e⟩

lemma verticalPlain_whisk (w : ProjectsOnto f g) (hf : VerticalPlain (underlyingHom f)) :
    VerticalPlain (underlyingHom g) := by
  obtain ⟨p, q, hp, hq, e⟩ := whisk_raw w
  apply (verticalPlain_proj hp).down (onto_projects hp)
  rw [← e]
  exact hf.comp (verticalPlain_proj hq)

lemma ElementarySurjection.whisk (h : ElementarySurjection f) (w : ProjectsOnto f g) :
    ElementarySurjection g := by
  obtain ⟨p, q, hp, hq, e⟩ := whisk_raw w
  refine ⟨verticalPlain_whisk w h.verticalPlain, onto_of_comp (f := p) ?_, ?_⟩
  · rw [← e]
    exact h.onto.comp (onto_projects hq)
  have sub : (live q)ᶜ ⊆ slotMap f '' (live p)ᶜ := by
    intro j miss
    obtain ⟨i, rfl⟩ := (ArityReduction.onto _).mp h.onto j
    exact ⟨i, mt (live_sq e i).mp miss, rfl⟩
  have le : (live q)ᶜ.ncard ≤ (live p)ᶜ.ncard :=
    (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  have := discarded hp
  have := discarded hq
  have := h.dims
  omega

lemma ElementaryInjection.whisk (h : ElementaryInjection f) (w : ProjectsOnto f g) :
    ElementaryInjection g := by
  obtain ⟨p, q, hp, hq, e⟩ := whisk_raw w
  refine ⟨verticalPlain_whisk w h.verticalPlain, ?_, ?_⟩
  · intro i j eq
    obtain ⟨k, s⟩ := onto_projects hp i
    obtain ⟨l, t⟩ := onto_projects hp j
    have u := wire_sq e s
    rw [eq] at u
    cases h.inj ((HasProjections.proj_inert hq _).unique u (wire_sq e t))
    exact Option.some.inj (s.symm.trans t)
  have le : (live p)ᶜ.ncard ≤ (live q)ᶜ.ncard :=
    Set.ncard_le_ncard_of_injOn (slotMap f) (fun i => mt (live_sq e i).mpr) h.inj.injOn
  have := discarded hp
  have := discarded hq
  have := h.dims
  omega

lemma wellFounded : (recursion (h := h) (Y := Y)).RespectsProjections where
  uniqueRules := good
  base x := (recursion_base x).trans (arity_zero_iff x)
  inert hx := (contractMiddle hx).inert
  section_e hx := by
    obtain ⟨q, _, e⟩ := (insertMiddle hx).retract
    exact ⟨q, e⟩
  projectsOnto_c hx := fun w => ((in_test hx).whisk w).contractRule
  projectsOnto_e hx := fun w => ((out_test hx).whisk w).insertRule

end ArityReduction

open ArityReduction

def arityRecursion (h) (Y : I → Manifold.Collars.OrientedManifold 2) : ArityRecursion h Y where
  recursion := recursion
  wellFounded := wellFounded
  contractRule f hf d s := ElementarySurjection.contractRule (f := f) ⟨hf, s, d.le⟩
  insertRule f hf d i := ElementaryInjection.insertRule (f := f) ⟨hf, (injective f).mp i, d.le⟩

end

end OAI.Geometry.Skein.ReflectedComposition
