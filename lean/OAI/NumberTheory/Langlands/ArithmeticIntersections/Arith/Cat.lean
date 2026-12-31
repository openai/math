module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Fresh torsion

Fresh torsion for an arithmetic map is that which is tensor-disjoint from all
old torsion. It forms a Serre tensor ideal, supporting a specialization action
(see `Map.DisjSpec`).
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} {T U V : R.C}

theorem monic_iff_epic_of_deg_eq [IsTorsion T] [IsTorsion U]
    (f : Mor T U) (h : R.deg T = R.deg U) :
    f.Monic ↔ f.Epic := by
  constructor
  · intro hm
    rw [R.deg_exact ⟨hm, f.exact_range, f.range.proj_epic⟩] at h
    have hz : IsZeroA f.range.quot := R.deg_eq_zero.mp (by simpa using h.symm)
    exact f.exact_range.epic_iff.mpr (hz.eq_to _)
  · intro he
    rw [R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, he⟩] at h
    have hz : IsZeroA f.ker.obj := R.deg_eq_zero.mp (by simpa using h)
    exact f.exact_ker.monic_iff.mpr (hz.eq_from _)


/-- Tensor disjointness of torsions passes to subobjects, not just quotients.
Resolve `V` by bundles: then disjointness amounts to *monicity* on a single
bundle arrow, and bundles act by exact functors. -/
theorem disjoint_of_monic [IsTorsion U] [IsTorsion V]
    {f : Mor T U} (hf : f.Monic) (h : IsZeroA (U ⊗ₒ V)) :
    IsZeroA (T ⊗ₒ V) := by
  have := IsTorsion.of_monic hf
  obtain ⟨A, p, hA, hp⟩ := R.cover' V
  have : IsBundle A := ⟨hA⟩
  have hr := R.rk_exact ⟨p.ker.incl_monic, p.exact_ker, hp⟩
  rw [IsTorsion.rk_eq V, add_zero] at hr
  have key (X : R.C) [IsTorsion X] :=
    monic_iff_epic_of_deg_eq (aid X ⊗ₐ p.ker.incl) (by simp [hr])
  have hu := (key U).mpr ((R.rightExact_left U p.exact_ker hp).1.epic_iff.mpr (h.eq_to _))
  have hv : (aid T ⊗ₐ p.ker.incl ≫ₐ f ⊗ₐ aid A).Monic := by
    have hm : (f ⊗ₐ aid p.ker.obj).Monic := (R.exact_right _).map_monic hf
    simpa [tMap_seq_tMap] using hm.seq hu
  obtain ⟨he, he'⟩ := R.rightExact_left T p.exact_ker hp
  exact he'.cancel.mp (by rw [he.epic_iff.mp ((key T).mp hv.of_seq), Mor.zero_seq, Mor.zero_seq])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Map

variable {R S : Arith} (m : Map R S)

/-- Fresh torsion with respect to the map `m`: tensor-disjoint from all
old torsion. -/
structure IsFresh (T : S.C) : Prop extends IsTorsion T where
  zero_tensor (X : R.C) [IsTorsion X] : IsZeroA (T ⊗ₒ m.c X)

namespace IsFresh

variable {m} {T U V : S.C}

theorem of_isZero (h : IsZeroA T) : m.IsFresh T where
  toIsTorsion := IsTorsion.of_isZero h
  zero_tensor _ _ := (tRight _).map_isZero h

theorem of_monic (h : m.IsFresh U) {f : Mor T U} (hf : f.Monic) : m.IsFresh T := by
  have := h.toIsTorsion
  refine ⟨IsTorsion.of_monic hf, fun X _ => ?_⟩
  have : IsTorsion (m.c X) :=
    ⟨(m.g.map_isZero IsTorsion.zero).of_iso (m.fiber.app X)⟩
  exact disjoint_of_monic hf (h.zero_tensor X)

theorem of_epic (h : m.IsFresh T) {f : Mor T U} (hf : f.Epic) : m.IsFresh U := by
  have := h.toIsTorsion
  refine ⟨IsTorsion.of_epic hf, fun X _ => ?_⟩
  exact ((S.rightExact_right (m.c X)).map_epic hf).cancel.mp
    ((h.zero_tensor X).eq_from _ |>.trans ((h.zero_tensor X).eq_from _).symm)

theorem of_exact (h : m.IsFresh T) (h' : m.IsFresh V) {f : Mor T U} {g : Mor U V}
    (hs : ShortExactA f g) : m.IsFresh U := by
  have := h.toIsTorsion
  have := h'.toIsTorsion
  refine ⟨IsTorsion.of_exact hs, fun X _ => ?_⟩
  have ex := (S.rightExact_right (m.c X) hs.exact hs.epic).1
  exact (ex.epic_iff.mpr ((h'.zero_tensor X).eq_to _)).cancel.mp
    (((h.zero_tensor X).eq_from _).trans ((h.zero_tensor X).eq_from _).symm)

theorem tensor (h : m.IsFresh T) (U : S.C) : m.IsFresh (T ⊗ₒ U) := by
  have := h.toIsTorsion
  refine ⟨inferInstance, fun X _ => ?_⟩
  exact ((tLeft U).map_isZero (h.zero_tensor X)).of_iso
    (((tRight _).iso (tBraid T U)).trans (tAssoc ..))

end Map.IsFresh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S)

/-- Fresh torsion subcategory. -/
@[instance_reducible] def freshSub : FullSub S.C where
  mem := m.IsFresh
  zero := .of_isZero (IsZeroA.zero _)
  add h h' := h.of_exact h' (bip.short_inl ..)

instance : m.freshSub.Stable := by
  apply m.freshSub.stable_of_chosen
  · intro _ _ f h _
    exact IsFresh.of_monic h f.ker.incl_monic
  · intro _ _ f _ h
    exact IsFresh.of_epic h f.range.proj_epic

abbrev Disj : Ac := m.freshSub.cat
abbrev disjIncl : AF m.Disj S.C := m.freshSub.incl

theorem isFresh_disjIncl (X : m.Disj) : m.IsFresh (m.disjIncl X) := m.freshSub.incl_mem X

instance (X : m.Disj) : IsTorsion (m.disjIncl X) := (m.isFresh_disjIncl X).toIsTorsion

instance : Measured m.Disj where
  len := {
    toFun := fun X => S.deg (m.disjIncl X)
    zero := S.deg_zero
    add := fun h => S.deg_exact (m.freshSub.incl_exact h)
    nonneg := fun _ => S.deg_nonneg _
  }
  faithful := fun X h => (S.deg_eq_zero (X := m.disjIncl X)).mp h

theorem len_disj (X : m.Disj) :
    len m.Disj X = S.deg (m.disjIncl X) := rfl

@[instance_reducible] def disjTors : AF m.Disj S.Tors :=
  S.torsSub.lift m.disjIncl (fun _ => inferInstanceAs (IsTorsion _))

/-- Right action by all coherents over S. -/
def rawAction : ActionA m.Disj S.C :=
  m.freshSub.action (ActionA.regular _) fun h => IsFresh.tensor h

theorem rawGood : GoodAction m.rawAction := goodAction_sub _ _

/-- Action by old coherents. -/
def disjAction : ActionA m.Disj R.C := m.rawAction.restrict m.cT

theorem disjAction_obj (X : m.Disj) (A : R.C) :
    m.disjIncl (m.disjAction X A) = m.disjIncl X ⊗ₒ m.c A := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
