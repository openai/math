module

public import OAI.NumberTheory.Langlands.LMS.RestrictSlot.RestrictSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.LMS.Hom
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowShear

/-!
# Restriction along integral arrows

A pullback operation extending window preimage is detected by the shear.
Moreover it exists on evaluations, or more generally for any dense realization
of the raw lattice system.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] {v : R.Place} {A B : Row R.B}

structure ReadsPull (i : Mor A.bdl.obj B.bdl.obj) (r : v.system B → v.system A) : Prop where
  continuous : Continuous r
  grow (a b : ℝ) (Y : Sb (v.reduce a b B.bdl.obj)) :
    r (v.grow a b B.bdl Y).pt = (v.grow a b A.bdl (((v.reduce a b).map i).pull Y)).pt

namespace ReadsPull

omit [LMS.CompletionTheory] in
private lemma pair_grow {X Y : R.Bundle} (x : v.Lat X) (y : v.Lat Y) :
    ∃ a b s t, v.grow a b X s = x ∧ v.grow a b Y t = y := by
  obtain ⟨a, ha⟩ := x.exists_scalar_le
  obtain ⟨b, hb⟩ := x.exists_le_scalar
  obtain ⟨a', ha'⟩ := y.exists_scalar_le
  obtain ⟨b', hb'⟩ := y.exists_le_scalar
  obtain ⟨s, hs⟩ := (v.growEquiv (min a a') (max b b') X).surjective ⟨x,
    (Lat.scalar_mono ((min_le_left ..).trans (min_le_left ..))).trans ha,
    hb.trans (Lat.scalar_mono (le_max_left ..))⟩
  obtain ⟨t, ht⟩ := (v.growEquiv (min a a') (max b b') Y).surjective ⟨y,
    (Lat.scalar_mono ((min_le_left ..).trans (min_le_right ..))).trans ha',
    hb'.trans (Lat.scalar_mono (le_max_right ..))⟩
  exact ⟨_, _, s, t, congrArg Subtype.val hs, congrArg Subtype.val ht⟩

variable {i : Mor A.bdl.obj B.bdl.obj} {r : v.system B → v.system A}

lemma lat (hr : ReadsPull i r) (y : v.Lat B.bdl) :
    ∃ u : v.Lat A.bdl, r y.pt = u.pt := by
  obtain ⟨a, b, s, t, rfl, _⟩ := pair_grow y y
  exact ⟨_, hr.grow a b s⟩

local notation "s" => A.bdl_same B
local notation "σ" => Row.Iso.symm (Row.Iso.shear (A.bdl_same B) i)

section Hom

variable {S : LMS R.B} (f : v.raw.Hom S)
    (hf : ∀ A, DenseRange (f.toFun : v.raw A → S A))

include hf

lemma slot_hom (hr : ReadsPull i r) (y : v.Lat B.bdl)
    (u : v.Lat A.bdl) (hu : r y.pt = u.pt) :
    LMS.RestrictSlot s σ (f y.inRaw) (f u.inRaw) := by
  intro x
  refine (hf A).induction_on x ?_ ?_
  · let := BTMetric.topologicalLattice (S A)
    let := BTMetric.topologicalLattice (S (s).sum)
    have t : Continuous (fun x => S.sum s x (f y.inRaw)) :=
      (S.continuous_sum s).comp (continuous_id.prodMk continuous_const)
    exact isClosed_eq (t.comp (continuous_id.inf continuous_const))
      (t.inf ((S.continuous_act _).comp t))
  intro x
  obtain ⟨x, rfl⟩ := Lat.bijective_inRaw.2 x
  obtain ⟨a, b, X, Y, rfl, rfl⟩ := pair_grow x y
  rw [hr.grow, Lat.pt_inj] at hu
  subst u
  rw [← f.map_inf, ← f.map_sum, ← f.map_sum, ← f.map_act, ← f.map_inf]
  refine congrArg _ ?_
  rw [← Lat.inRaw_inf, ← grow_inf, Lat.sum_inRaw, Lat.sum_inRaw, Lat.act_inRaw,
    ← Lat.inRaw_inf]
  exact congrArg _ (v.grow_pull_shear a b A.bdl B.bdl i X Y)

lemma exists_slot_hom (hr : ReadsPull i r) (y : S B) :
    ∃ u, LMS.RestrictSlot s σ y u := by
  refine LMS.RestrictSlot.exists_all (Dense.mono ?_ (hf B)) _
  rintro _ ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := Lat.bijective_inRaw.2 x
  obtain ⟨u, hu⟩ := hr.lat x
  exact ⟨_, hr.slot_hom f hf x u hu⟩

end Hom

lemma slot (hr : ReadsPull i r) (y : v.system B) :
    LMS.RestrictSlot s σ y (r y) := by
  intro x
  refine (v.denseRange_pt B).induction_on y ?_ ?_
  · let := BTMetric.topologicalLattice (v.system A)
    let := BTMetric.topologicalLattice (v.system (s).sum)
    have t : Continuous (v.system.sum s x) :=
      (v.system.continuous_sum s).comp (continuous_const.prodMk continuous_id)
    exact isClosed_eq ((v.system.continuous_sum s).comp
      ((continuous_const.inf hr.continuous).prodMk continuous_id))
      (t.inf ((v.system.continuous_act _).comp t))
  intro y
  obtain ⟨u, hu⟩ := hr.lat y
  rw [hu]
  exact hr.slot_hom v.rawEmb.toHom v.denseRange_rawEmb y u hu x

end ReadsPull

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
