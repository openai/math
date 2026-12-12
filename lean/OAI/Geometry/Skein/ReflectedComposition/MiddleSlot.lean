import OAI.Geometry.Skein.ReflectedComposition.SlotCompression

/-!
Inserting or contracting the middle slot of a symmetric diagram gives two factorization criteria,
according to whether the operation uses that slot.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction

abbrev FixedIndex (h) (Y : I → Manifold.Collars.OrientedManifold 2) := ActiveCat (FixedDiagrams h Y)

variable {x y z : FixedIndex h Y}

abbrev raw (x : FixedIndex h Y) := x.underlying.val

abbrev n (x : FixedIndex h Y) := len (raw x)

abbrev slot (x : FixedIndex h Y) := Fin (n x)

abbrev underlyingHom (f : x ⟶ y) : raw x ⟶ raw y := f.underlying.val

lemma underlyingHom_comp (f : x ⟶ y) (g : y ⟶ z) :
    underlyingHom (f ≫ g) = underlyingHom f ≫ underlyingHom g := rfl

lemma ext {f g : x ⟶ y} (h : underlyingHom f = underlyingHom g) : f = g :=
  ActiveCat.Hom.ext (FixedSubcategory.Hom.ext h)

lemma active (f : x ⟶ y) : Active (underlyingHom f) :=
  (FixedSubcategory.active _).mp f.active

def slotMap (f : x ⟶ y) (i : slot x) : slot y := (active f i).choose

lemma wire_underlyingHom (f : x ⟶ y) (i) :
    HasSlots.slotMap (underlyingHom f) i = some (slotMap f i) := (active f i).choose_spec

lemma mono (f : x ⟶ y) : Monotone (slotMap f) := by
  intro i j e
  exact le_of_not_gt (fun h => e.not_gt (wire_lt _ (wire_underlyingHom ..)
        (wire_underlyingHom ..) h))

lemma rev (f : x ⟶ y) (i : slot x) :
    slotMap f i.rev = (slotMap f i).rev := by
  apply Option.some.inj
  rw [← wire_underlyingHom]
  exact (fixedDiagrams_wire f.underlying i).trans (by rw [show HasSlots.slotMap f.underlying.val i = _ from wire_underlyingHom f i]; rfl)

lemma slotMap_comp (f : x ⟶ y) (g : y ⟶ z) (i) :
    slotMap (f ≫ g) i = slotMap g (slotMap f i) := by
  apply Option.some.inj
  rw [← wire_underlyingHom, underlyingHom_comp, HasSlots.slotMap_comp, wire_underlyingHom]
  exact wire_underlyingHom ..

lemma onto (f : x ⟶ y) : Onto (underlyingHom f) ↔ Function.Surjective (slotMap f) := by
  simp only [Onto, wire_underlyingHom, Option.some.injEq]
  rfl

lemma injective (f : x ⟶ y) :
    Function.Injective (HasSlots.slotMap (underlyingHom f)) ↔ Function.Injective (slotMap f) := by
  simp only [Function.Injective, wire_underlyingHom, Option.some.injEq]
  rfl

def OddArity (x : FixedIndex h Y) := n x % 2 = 1

def PositiveEvenArity (x : FixedIndex h Y) := ¬ OddArity x ∧ 0 < n x

def HitsMiddle (f : x ⟶ y) := ∃ i, (slotMap f i).rev = slotMap f i

lemma odd_iff_fixed (d : ℕ) : d % 2 = 1 ↔ ∃ i : Fin d, i.rev = i := by
  constructor
  · intro e
    refine ⟨⟨d / 2, by omega⟩, ?_⟩
    rw [Fin.ext_iff, Fin.val_rev]
    simp only
    omega
  · rintro ⟨i, e⟩
    rw [Fin.ext_iff, Fin.val_rev] at e
    omega

lemma e_iff : OddArity x ↔ ∃ i : slot x, i.rev = i := odd_iff_fixed _

lemma HitsMiddle.pos {f : x ⟶ y} (w : HitsMiddle f) : 0 < n x :=
  let ⟨i, _⟩ := w
  Nat.zero_lt_of_lt i.isLt

lemma HitsMiddle.target {f : x ⟶ y} (w : HitsMiddle f) : OddArity y :=
  let ⟨_, e⟩ := w
  e_iff.mpr ⟨_, e⟩

lemma hitsMiddle (f : x ⟶ y) (h : OddArity x) : HitsMiddle f :=
  let ⟨i, e⟩ := e_iff.mp h
  ⟨i, by rw [← rev, e]⟩

lemma inferE (f : x ⟶ y) (h : OddArity x) : OddArity y :=
  (hitsMiddle f h).target

lemma HitsMiddle.source {f : x ⟶ y} (w : HitsMiddle f)
    (inj : Function.Injective (slotMap f)) : OddArity x :=
  let ⟨i, e⟩ := w
  e_iff.mpr ⟨i, inj ((rev f i).trans e)⟩

lemma hitsMiddle_onto {f : x ⟶ y} (s : Onto (underlyingHom f)) (h : OddArity y) : HitsMiddle f := by
  obtain ⟨j, e⟩ := e_iff.mp h
  obtain ⟨i, rfl⟩ := (onto _).mp s j
  exact ⟨i, e⟩

lemma HitsMiddle.tail {f : x ⟶ y} {g : y ⟶ z} (h : HitsMiddle (f ≫ g)) : HitsMiddle g := by
  obtain ⟨i, w⟩ := h
  rw [slotMap_comp] at w
  exact ⟨_, w⟩

lemma HitsMiddle.comp {f : x ⟶ y} (h : HitsMiddle f) (g : y ⟶ z) : HitsMiddle (f ≫ g) := by
  obtain ⟨i, w⟩ := h
  exact ⟨i, by rw [slotMap_comp, ← rev, w]⟩

lemma blank_source (f : x ⟶ y) (h : n y = 0) : n x = 0 := by
  by_contra q
  have := (slotMap f ⟨0, Nat.pos_of_ne_zero q⟩).isLt
  omega

lemma arity_zero_iff (x : FixedIndex h Y) : n x = 0 ↔ IsEmpty (Slot x.underlying) := by
  constructor
  · intro e
    exact ⟨fun q => let ⟨i, _⟩ := x.underlying.orbitClass_surj q
                    have := (show i.val < n x from i.isLt)
                    by omega⟩
  · intro h
    by_contra q
    exact h.false (x.underlying.orbitClass ⟨0, Nat.pos_of_ne_zero q⟩)

lemma length_change (f : x ⟶ y)
    (D : n x = n y + 1 ∨ n y = n x + 1) : ¬ OddArity x ∧ OddArity y := by
  have := inferE f
  unfold OddArity at *
  omega

lemma verticalPlain_epi {p : x ⟶ y} (hp : VerticalPlain (underlyingHom p))
    (sp : Onto (underlyingHom p)) :
    Epi p := by
  have := hp.epi sp
  exact ⟨fun _ _ w => ext ((cancel_epi (underlyingHom p)).mp (congrArg underlyingHom w))⟩

lemma factor {p : x ⟶ y} (hp : VerticalPlain (underlyingHom p)) (sp : Onto (underlyingHom p))
    {f : x ⟶ z} (u : Uniform (underlyingHom p) (underlyingHom f)) :
    ∃ g : y ⟶ z, p ≫ g = f := by
  obtain ⟨g, e⟩ := hp.factor (active p) sp u
  have a : Active g := sp.active (by rw [e]; exact active f)
  refine ⟨⟨⟨g, ?_⟩, (FixedSubcategory.active _).mpr a⟩, ext e⟩
  have := hp.epi sp
  have ep : Epi ((reflectBoundaries h Y .unspaced).map p.underlying.val) := by
    have w : (reflectBoundaries h Y .unspaced).map p.underlying.val =
        eqToHom x.underlying.fixed ≫ underlyingHom p ≫ eqToHom y.underlying.fixed.symm := by
      rw [← Category.assoc]
      unfold underlyingHom
      rw [p.underlying.fixed, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [w]
    infer_instance
  change p.underlying.val ≫ g = f.underlying.val at e
  apply (cancel_epi ((reflectBoundaries h Y .unspaced).map p.underlying.val)).mp
  rw [← Category.assoc, ← p.underlying.fixed, Category.assoc, e,
    ← Category.assoc, ← Functor.map_comp, e, f.underlying.fixed]

lemma verticalPlain_iso {f : x ⟶ y} (hf : VerticalPlain (underlyingHom f))
    (b : Function.Bijective (slotMap f)) :
    IsIso f := by
  have s := (onto _).mpr b.2
  have u : Uniform (underlyingHom f) (underlyingHom (𝟙 x)) := by
    intro i i' w
    cases (injective _).mpr b.1 w
    exact fun _ _ => id
  obtain ⟨g, e⟩ := factor hf s u
  have := verticalPlain_epi hf s
  exact ⟨g, e, (cancel_epi f).mp (by rw [← Category.assoc, e, Category.id_comp, Category.comp_id])⟩

end ArityReduction

end

end OAI.Geometry.Skein.ReflectedComposition

/-! Through insertions are sections of a projection dropping the fixed slot. -/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction
variable {x y z : FixedIndex h Y}

lemma fixedDiagrams_zeroLog (f : x ⟶ y) {j : slot y} (e : j.rev = j) :
    (word (underlyingHom f) j).phaseLog = 0 := by
  have w := ((fixed_iff _).mp f.underlying.fixed).2 j
  rw [e] at w
  injection w with _ _ w
  funext p t u
  let K := (word (underlyingHom f) j).phaseLog
  have : (K p).rev = K p := congrFun w p
  rw [(word (underlyingHom f) j).valid.unspaced]
  change K p t 1 = 0
  have h := LogField.rev_east (K p) t
  rw [this] at h
  linarith

lemma fixedDiagrams_empty {f : x ⟶ y} (hf : ¬ HitsMiddle f) {j : slot y} (e : j.rev = j) :
    (word (underlyingHom f) j).tiles = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr (fun t m => hf ?_)
  have w := (wire_word (underlyingHom f) t.i j).mpr ((InputRect.mem_used ..).mpr ⟨t, m, rfl⟩)
  rw [wire_underlyingHom, Option.some.injEq] at w
  exact ⟨t.i, by rw [w, e]⟩

/-- Projection keeps every non-fixed slot. -/
structure PreservesOuter (y z : FixedIndex h Y) (q : y.underlying ⟶ z.underlying) : Prop where
  projects : Projects q.val
  keeps (j : slot y) : j.rev ≠ j → j ∈ live q.val

lemma PreservesOuter.active {q : y.underlying ⟶ z.underlying} (hq : PreservesOuter y z q)
    {f : x ⟶ y} (hf : ¬ HitsMiddle f) :
    Active (f.underlying ≫ q) := by
  apply (FixedSubcategory.active _).mpr
  intro i
  change i ∈ live (underlyingHom f ≫ q.val)
  rw [mem_live_comp (wire_underlyingHom ..)]
  exact hq.keeps _ fun e => hf ⟨i, e⟩

lemma PreservesOuter.eq {q : y.underlying ⟶ z.underlying} (hq : PreservesOuter y z q)
    {f g : x ⟶ y} (hf : ¬ HitsMiddle f) (hg : ¬ HitsMiddle g)
    (e : f.underlying ≫ q = g.underlying ≫ q) :
    f = g := by
  have w : underlyingHom f ≫ q.val = underlyingHom g ≫ q.val := congrArg FixedSubcategory.Hom.val e
  have b : (underlyingHom f).base = (underlyingHom g).base := by
    have := mono_base hq.projects
    exact (cancel_mono q.val.base).mp (congrArg OAI.CategoryTheory.DG.Grothendieck.Hom.base w)
  apply ext; apply slice_ext b
  intro j
  by_cases fix : j.rev = j
  · apply arrow_ext
    · exact b
    · intro k
      rw [word_comp_slice, word_comp_slice, fixedDiagrams_empty hf fix, fixedDiagrams_empty hg fix]
    · intro k
      rw [word_comp_slice, word_comp_slice, fixedDiagrams_zeroLog f fix,
          fixedDiagrams_zeroLog g fix]
  · obtain ⟨_, _, r⟩ := unitDecoration_slice hq.projects (hq.keeps j fix)
    rw [← r, ← Category.assoc, w, Category.assoc]

structure InsertMiddle (p : x ⟶ y) : Prop where
  verticalPlain : VerticalPlain (underlyingHom p)
  dims : n y = n x + 1
  retract : ∃ q, PreservesOuter y x q ∧ p.underlying ≫ q = 𝟙 _

namespace InsertMiddle
variable {p : x ⟶ y} (sp : InsertMiddle p)
include sp

lemma source : ¬ OddArity x :=
  (length_change p (.inr sp.dims)).1

lemma mono : Mono p := by
  obtain ⟨q, _, e⟩ := sp.retract
  constructor
  intro _ f g w
  have h := congrArg (fun a => a.underlying ≫ q) w
  simp only [ActiveCat.underlying_comp, Category.assoc, e, Category.comp_id] at h
  exact ActiveCat.Hom.ext h

lemma injective : Function.Injective (slotMap p) := by
  obtain ⟨q, _, e⟩ := sp.retract
  have r : underlyingHom p ≫ q.val = 𝟙 _ := congrArg FixedSubcategory.Hom.val e
  intro i j h
  apply Option.some.inj
  rw [← slotMap_id (x := raw x) i, ← slotMap_id (x := raw x) j, ← r,
    HasSlots.slotMap_comp, HasSlots.slotMap_comp, wire_underlyingHom, wire_underlyingHom, h]

lemma misses : ¬ HitsMiddle p :=
  fun h => sp.source (h.source sp.injective)

lemma avoids (f : z ⟶ x) : ¬ HitsMiddle (f ≫ p) :=
  fun h => sp.misses h.tail

lemma factor {f : z ⟶ y} (hf : ¬ HitsMiddle f) : ∃ g, g ≫ p = f := by
  obtain ⟨q, hq, e⟩ := sp.retract
  refine ⟨⟨_, hq.active hf⟩, hq.eq (sp.avoids _) hf ?_⟩
  change ((f.underlying ≫ q) ≫ p.underlying) ≫ q = _
  rw [Category.assoc, e, Category.comp_id]

lemma factors_iff (f : z ⟶ y) : (∃ g, g ≫ p = f) ↔ ¬ HitsMiddle f :=
  ⟨fun ⟨g, e⟩ => e ▸ sp.avoids g, sp.factor⟩

lemma verticalPlain_left {f : z ⟶ x} (hf : VerticalPlain (underlyingHom (f ≫ p))) :
    VerticalPlain (underlyingHom f) := by
  obtain ⟨q, hq, e⟩ := sp.retract
  have r : underlyingHom p ≫ q.val = 𝟙 _ := congrArg FixedSubcategory.Hom.val e
  have := hf.comp (verticalPlain_proj hq.projects)
  rwa [underlyingHom_comp, Category.assoc, r, Category.comp_id] at this

end InsertMiddle
end ArityReduction

end

end OAI.Geometry.Skein.ReflectedComposition

/-! These have surjective raw wire, injective on orbits. Factorization across them when the
center is hit. -/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

namespace ArityReduction
variable {x y z : FixedIndex h Y}

structure ContractMiddle (p : x ⟶ y) : Prop where
  verticalPlain : VerticalPlain (underlyingHom p)
  onto : Onto (underlyingHom p)
  dims : n x = n y + 1
  collision {i k : slot x} : slotMap p k = slotMap p i → k = i ∨ k = i.rev

lemma wire_pack (p : x ⟶ y) (i) :
    HasSlots.slotMap p.underlying (x.underlying.orbitClass i) = some (y.underlying.orbitClass
        (slotMap p i)) := by
  rw [FixedSubcategory.slotMap_orbitClass]
  change (HasSlots.slotMap (underlyingHom p) i).map _ = _
  rw [wire_underlyingHom, Option.map_some]

namespace ContractMiddle
variable {p : x ⟶ y} (mrg : ContractMiddle p)
include mrg

lemma inert : Inert p.underlying := by
  intro t
  obtain ⟨j, rfl⟩ := y.underlying.orbitClass_surj t
  obtain ⟨i, rfl⟩ := (ArityReduction.onto _).mp mrg.onto j
  refine ⟨x.underlying.orbitClass i, wire_pack p i, ?_⟩
  intro s w
  obtain ⟨k, rfl⟩ := x.underlying.orbitClass_surj s
  rw [wire_pack, Option.some.injEq, pack_eq] at w
  rw [pack_eq]
  rcases w with w|w
  · exact mrg.collision w
  · rw [← rev] at w
    simpa only [Fin.rev_rev] using (mrg.collision w).symm

lemma target : OddArity y :=
  (length_change p (.inl mrg.dims)).2

lemma hitsMiddle : HitsMiddle p :=
  hitsMiddle_onto mrg.onto mrg.target

lemma epi : Epi p := verticalPlain_epi mrg.verticalPlain mrg.onto

private lemma between {u i : slot x} (e : slotMap p i.rev = slotMap p i) :
    (u ≤ i ∧ i ≤ u.rev) ∨ (u.rev ≤ i ∧ i ≤ u) := by
  rcases lt_trichotomy (slotMap p u) (slotMap p i) with lt|eq|gt
  · refine .inl ⟨((mono p).reflect_lt lt).le, ?_⟩
    rw [← e] at lt
    simpa using Fin.rev_le_rev.mpr ((mono p).reflect_lt lt).le
  · rcases mrg.collision eq with rfl|rfl
    · simp; exact le_total _ _
    · simp; exact le_total _ _
  · refine .inr ⟨?_, ((mono p).reflect_lt gt).le⟩
    rw [← e] at gt
    simpa using Fin.rev_le_rev.mpr ((mono p).reflect_lt gt).le

lemma meet {f : x ⟶ z} (hf : HitsMiddle f) {i : slot x} (e : slotMap p i.rev = slotMap p i) :
    (slotMap f i).rev = slotMap f i := by
  obtain ⟨u, r⟩ := hf
  have same : slotMap f u = slotMap f i := by
    rcases mrg.between (u := u) e with ⟨l,h⟩|⟨l,h⟩
    · exact le_antisymm (mono f l) ((mono f h).trans_eq ((rev f u).trans r))
    · exact le_antisymm (by simpa only [rev, r] using mono f l) (mono f h)
  rwa [← same]

lemma factor {f : x ⟶ z} (hf : HitsMiddle f) : ∃ g, p ≫ g = f := by
  apply ArityReduction.factor mrg.verticalPlain mrg.onto
  intro i k w j τ h
  rw [wire_underlyingHom, wire_underlyingHom, Option.some.injEq] at w
  rcases mrg.collision w.symm with rfl|rfl
  · exact h
  cases Option.some.inj ((wire_underlyingHom ..).symm.trans h.wire)
  have := (((fixed_iff _).mp f.underlying.fixed).1 i (slotMap f i) τ).mpr h
  rw [h.rev_rectLabel, mrg.meet hf w.symm] at this
  exact this

lemma factors_iff (f : x ⟶ z) : (∃ g, p ≫ g = f) ↔ HitsMiddle f :=
  ⟨fun ⟨g, e⟩ => e ▸ mrg.hitsMiddle.comp g, mrg.factor⟩

end ContractMiddle

end ArityReduction

end

end OAI.Geometry.Skein.ReflectedComposition
