module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight
public import Mathlib.Algebra.Order.Pi

/-!
# Splice criterion

The canonical presentation of a modification. Etale comparison into a
column of copies of the original sheaf, for each clearance vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}
variable {d e : T}

section

variable {D : Type*} [Category* D] {F G H : T ⥤ C ⥤ D} {s : Type*}

/-- Test a column of saturated maps. -/
def testCol (f : s → Sat F G d) (r : D ⥤ AddCommGrpCat) :
    Map (test F r) ((test G r).arr s) :=
  piLift fun i => testMap (f i) r

@[simp] theorem proj_testCol (f : s → Sat F G d) (r : D ⥤ AddCommGrpCat) (x) (i) :
    proj i (testCol f r x) = testMap (f i) r x := rfl

theorem degree_testCol (f : s → Sat F G d) (r : D ⥤ AddCommGrpCat) :
    (testCol f r).Degree d :=
  degree_piLift fun _ => degree_testMap ..

theorem testCol_le (f : s → Sat F G d) {r r' : D ⥤ AddCommGrpCat} (h : r ⟶ r') (x) :
    testCol f r' (testLE F h x) = (testLE G h).arr s (testCol f r x) :=
  pi_ext fun i => testMap_le (f i) h x

theorem testCol_comp (f : Sat F G d) (g : s → Sat G H e) (r : D ⥤ AddCommGrpCat) :
    testCol (fun i => f.comp (g i)) r = (testCol g r).comp (testMap f r) :=
  Map.ext fun x => pi_ext fun i => Map.congr_fun (testMap_comp f (g i) r) x

theorem testCol_relax (f : s → Sat F G d) (h : d ≤ e) (r : D ⥤ AddCommGrpCat) :
    testCol (fun i => (f i).relax h) r =
      (((test G r).arr s).shift (Cut.ofLE h)).comp (testCol f r) :=
  Map.ext fun x => pi_ext fun i => Map.congr_fun (testMap_relax (f i) h r) x

variable [Fintype s]

/-- Test a row of saturated maps. -/
def testRow (f : s → Sat F G d) (r : D ⥤ AddCommGrpCat) :
    Map ((test F r).arr s) (test G r) :=
  piDesc fun i => testMap (f i) r

@[simp] theorem testRow_basis (f : s → Sat F G d) (r : D ⥤ AddCommGrpCat) (i) (x) :
    testRow f r ((test F r).basis i x) = testMap (f i) r x :=
  piDesc_single (fun i => testMap (f i) r) i x

theorem testRow_apply (f : s → Sat F G d) (r : D ⥤ AddCommGrpCat) (x) :
    testRow f r x = ∑ i, testMap (f i) r (proj i x) :=
  piDesc_apply ..

theorem degree_testRow (f : s → Sat F G d) (r : D ⥤ AddCommGrpCat) :
    (testRow f r).Degree d :=
  degree_piDesc fun _ => degree_testMap ..

theorem testRow_le (f : s → Sat F G d) {r r' : D ⥤ AddCommGrpCat} (h : r ⟶ r') (x) :
    testRow f r' ((testLE F h).arr s x) = testLE G h (testRow f r x) := by
  simp [testRow_apply, testMap_le]

theorem testRow_testCol [Preadditive D] (f : s → Sat F G d) (g : s → Sat G H e)
    (r : D ⥤ AddCommGrpCat) [r.Additive] :
    (testRow g r).comp (testCol f r) = testMap (∑ i, (f i).comp (g i)) r := by
  rw [← testMapAdd_apply, map_sum]
  ext x
  simp [testRow_apply, Map.sum_apply, testMap_comp]

end

open BSD.P2

variable {P : Type*} [Category* P] [Preadditive P] {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}
variable {H : T ⥤ C ⥤ Obj P}

theorem testCol_ext {s : Type*} {f g : s → Sat F G d}
    (h : ∀ r, testCol f (Obj.eval r) = testCol g (Obj.eval r)) : f = g :=
  funext fun i => testMap_ext fun r => Map.ext fun x => by
    rw [← proj_testCol, h]
    rfl

theorem exists_testCol_lift {s : Type*} (g : s → Sat G H e)
    (hi : ∀ r, Injective (testCol g (Obj.eval r)))
    (f : s → Sat F H (d + e))
    (h : ∀ r x, testCol f (Obj.eval r) x ∈ Set.range (testCol g (Obj.eval r))) :
    ∃ a : Sat F G d, ∀ i, a.comp (g i) = f i := by
  let a r := (testCol g (Obj.eval r)).lift (hi r) (testCol f (Obj.eval r)) (h r)
  have hd : TestDegree a d := by
    refine ⟨fun r => (degree_testCol ..).lift (hi r) (degree_testCol ..) _, ?_⟩
    intro r r' p x
    apply hi
    unfold a
    rw [Map.apply_lift, testCol_le, testCol_le, Map.apply_lift]
  refine ⟨ofTestMap a hd, ?_⟩
  apply congrFun
  apply testCol_ext
  intro r
  rw [testCol_comp, testMap_ofTestMap]
  exact Map.ext fun x => Map.apply_lift _ (hi r) _ (h r) x

theorem testCol_cancel {s : Type*} (g : s → Sat G H e)
    (hi : ∀ r, Injective (testCol g (Obj.eval r))) {f f' : Sat F G d}
    (h : ∀ i, f.comp (g i) = f'.comp (g i)) : f = f' :=
  testMap_ext fun r => Map.ext fun _ => hi r (by
    rw [← Map.comp_apply, ← Map.comp_apply, ← testCol_comp, ← testCol_comp, funext h])

variable [Finite I] {s : Type} [Fintype s] [DecidableEq s]

/-- A patch presentation with compatible clearances and window operators. -/
@[ext] structure Splice (u : Skylight N F) (v : Skylight N G) (B : Grid I N.P s) where
  out (k) : B.Clears k → s → Sat G F (N.cost k)
  relax_out {k k'} (h : k ≤ k') (hk : B.Clears k) (a) :
    (out k hk a).relax (N.cost_mono h) = out k' (hk.mono h) a
  respects_out (k hk a) : v.Respects u (out k hk a)
  patch (k hk r) : IsPatch (u.eval r) B k (testCol (out k hk) (Obj.eval r))

namespace Splice

variable {u : Skylight N F} {v : Skylight N G} {B : Grid I N.P s}
variable (η : Splice u v B)

/-- Assembled map at a test. -/
abbrev testOut (k) (hk : B.Clears k) (r : Obj P ⥤ AddCommGrpCat) :
    Map (test G r) ((test F r).arr s) :=
  testCol (η.out k hk) r

theorem respects_testOut (k) (hk : B.Clears k) (r : Obj P ⥤ AddCommGrpCat)
    [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] :
    (v.test r).RespectsArr (u.test r) (η.testOut k hk r) :=
  fun a => (η.respects_out k hk a).test r

theorem testOut_mono {k k'} (h : k ≤ k') (hk : B.Clears k) (r : Obj P ⥤ AddCommGrpCat) (x) :
    η.testOut k' (hk.mono h) r x =
      ((test F r).arr s).shift (Cut.diff (N.cost_mono h)) (η.testOut k hk r x) := by
  unfold testOut
  rw [← funext (η.relax_out h hk), testCol_relax]
  rfl

theorem testOut_add (k) (hk : B.Clears k) (l : I → ℕ) (r : Obj P ⥤ AddCommGrpCat) (x) :
    η.testOut (k + l) (hk.mono le_self_add) r x =
      ((test F r).arr s).shift (N.cost l) (η.testOut k hk r x) := by
  rw [η.testOut_mono (show k ≤ k+l from le_self_add) hk]
  congr 2
  exact Subtype.ext (by simp [N.cost_add])

theorem testOut_comm (k l) (hk : B.Clears k) (hl : B.Clears l)
    (r : Obj P ⥤ AddCommGrpCat) (x) :
    ((test F r).arr s).shift (N.cost l) (η.testOut k hk r x) =
      ((test F r).arr s).shift (N.cost k) (η.testOut l hl r x) := by
  rw [← testOut_add, ← testOut_add]
  congr 2
  exact add_comm ..

theorem out_ext (ζ : Splice u v B) (k) (hk : B.Clears k)
    (h : η.out k hk = ζ.out k hk) : η = ζ := by
  apply Splice.ext
  funext l hl
  apply testCol_ext
  intro r
  change η.testOut .. = ζ.testOut ..
  ext x
  have e' : η.testOut k hk (Obj.eval r) = ζ.testOut k hk (Obj.eval r) := by
    unfold testOut; rw [h]
  apply injective_shift_pi (fun _ => (u.eval r).box.cost k)
  rw [testOut_comm η l k hl hk, testOut_comm ζ l k hl hk, e']

theorem out_cancel (k) (hk : B.Clears k) {f g : Sat H G d}
    (h : ∀ a, f.comp (η.out k hk a) = g.comp (η.out k hk a)) : f = g :=
  testCol_cancel _ (fun r => (η.patch k hk r).injective) h

theorem lift (k) (hk : B.Clears k) (f : s → Sat H F (d + N.cost k))
    (h : ∀ i r x, (u.eval r).Pass hk i (testCol f (Obj.eval r) x)) :
    ∃ g : Sat H G d, ∀ a, g.comp (η.out k hk a) = f a :=
  exists_testCol_lift _ (fun r => (η.patch k hk r).injective) f fun r x =>
    ((η.patch k hk r).range _).mpr fun i => h i r x

theorem exists_back (l) (hl : Grid.Clears B⁻¹ l) (a : s) :
    ∃ f : Sat F G (N.cost l), ∀ k hk r x,
      η.testOut k hk (Obj.eval r) (testMap f (Obj.eval r) x) =
        ((test F (Obj.eval r)).arr s).shift (N.cost (k+l)) ((test F (Obj.eval r)).basis a x) := by
  obtain ⟨k, hk⟩ := B.clear
  let b r := ((η.patch k hk r).back hl).comp ((test F (Obj.eval r)).basis a)
  have e r x : η.testOut k hk (Obj.eval r) (b r x) =
      ((test F (Obj.eval r)).arr s).shift (N.cost (k+l)) ((test F (Obj.eval r)).basis a x) :=
    (η.patch k hk r).apply_back hl _
  have hd : TestDegree b (N.cost l) := by
    refine ⟨fun r => ((η.patch k hk r).degree_back hl).comp_zero (degree_single ..), ?_⟩
    intro r r' p x
    apply (η.patch k hk r').injective
    rw [testCol_le]
    change η.testOut k hk _ _ = ((testLE F _).arr s) (η.testOut k hk _ _)
    rw [e, e, ((testLE F _).arr s).map_shift, Map.arr_single]
  refine ⟨ofTestMap b hd, fun m hm r x => ?_⟩
  rw [testMap_ofTestMap]
  apply injective_shift_pi (fun _ => (u.eval r).box.cost k)
  rw [testOut_comm η m k hm hk, e, N.cost_add, N.cost_add,
    shift_add_apply, shift_add_apply, shift_comm _ (N.cost m)]

/-- Reverse comparison, component for one column. -/
def back (l) (hl : Grid.Clears B⁻¹ l) (a : s) : Sat F G (N.cost l) :=
  (η.exists_back l hl a).choose

abbrev testBack (l) (hl : Grid.Clears B⁻¹ l) (r : Obj P ⥤ AddCommGrpCat) :
    Map ((test F r).arr s) (test G r) :=
  testRow (η.back l hl) r

theorem testBack_eval (k) (hk : B.Clears k) (l) (hl : Grid.Clears B⁻¹ l) (r) :
    η.testBack l hl (Obj.eval r) = (η.patch k hk r).back hl := by
  apply pi_hom_ext
  intro a x
  apply (η.patch k hk r).injective
  rw [IsPatch.apply_back]
  change η.testOut k hk (Obj.eval r) (testRow _ _ ((test F (Obj.eval r)).basis a x)) = _
  rw [testRow_basis]
  exact (η.exists_back l hl a).choose_spec k hk r x

theorem back_out (l) (hl : Grid.Clears B⁻¹ l) (k) (hk : B.Clears k) (a b) :
    (η.back l hl a).comp (η.out k hk b) =
      if a = b then (Sat.id F).relax (add_nonneg (N.cost l).2 (N.cost k).2) else 0 := by
  refine testMap_ext fun r => Map.ext fun x => ?_
  have e := (η.exists_back l hl a).choose_spec k hk r x
  rw [testMap_comp]
  change proj b (η.testOut k hk (Obj.eval r)
    (testMap (η.exists_back l hl a).choose _ x)) = _
  rw [e, proj_shift]
  split
  · next he =>
      subst b
      rw [testMap_inc F (N.cost l + N.cost k), N.cost_add, add_comm, proj_single]
  · next he => rw [testMap_zero, Map.zero_apply, proj_single_of_ne (Ne.symm he), map_zero]

theorem out_back (k) (hk : B.Clears k) (l) (hl : Grid.Clears B⁻¹ l) :
    ∑ a, (η.out k hk a).comp (η.back l hl a) =
      (Sat.id G).relax (add_nonneg (N.cost k).2 (N.cost l).2) := by
  refine testMap_ext fun r => ?_
  rw [← testRow_testCol, testMap_inc G (N.cost k + N.cost l), ← N.cost_add]
  change (η.testBack ..).comp _ = _
  rw [η.testBack_eval k hk]
  exact Map.ext ((η.patch k hk r).back_apply hl)

theorem testBack_testOut (k) (hk : B.Clears k) (l) (hl : Grid.Clears B⁻¹ l)
    (r : Obj P ⥤ AddCommGrpCat) [r.Additive] (x) :
    η.testBack l hl r (η.testOut k hk r x) = (test G r).shift (N.cost (k+l)) x := by
  rw [← Map.comp_apply, testBack, testOut, testRow_testCol, out_back,
    testMap_inc G (N.cost k + N.cost l), N.cost_add]

theorem testOut_testBack (k) (hk : B.Clears k) (l) (hl : Grid.Clears B⁻¹ l)
    (r : Obj P ⥤ AddCommGrpCat) [r.Additive] (x) :
    η.testOut k hk r (η.testBack l hl r x) = ((test F r).arr s).shift (N.cost (k+l)) x := by
  rw [← Map.comp_apply]
  apply Map.congr_fun
  apply pi_hom_ext
  intro a y
  rw [Map.comp_apply, testBack, testRow_basis]
  apply pi_ext
  intro b
  rw [testOut, proj_testCol, ← Map.comp_apply, ← testMap_comp, back_out, proj_shift]
  split
  · next he =>
      subst b
      rw [testMap_inc F (N.cost l + N.cost k), N.cost_add, add_comm, proj_single]
  · next he => rw [testMap_zero, Map.zero_apply, proj_single_of_ne (Ne.symm he), map_zero]

theorem relax_back {l l'} (h : l ≤ l') (hl : Grid.Clears B⁻¹ l) (a) :
    (η.back l hl a).relax (N.cost_mono h) = η.back l' (hl.mono h) a := by
  obtain ⟨k, hk⟩ := B.clear
  refine testMap_ext fun r => Map.ext fun x => ?_
  apply (η.patch k hk r).injective
  rw [testMap_relax, Map.comp_apply, Map.map_shift]
  change ((test F _).arr s).shift _ (η.testOut k hk _ (testMap _ _ x)) =
    η.testOut k hk _ (testMap _ _ x)
  unfold back
  rw [(η.exists_back l hl a).choose_spec, (η.exists_back l' (hl.mono h) a).choose_spec,
    ← shift_add_apply, N.cost_add, N.cost_add]
  congr 2
  change Cut.diff (N.cost_mono h) + _ = _
  rw [add_left_comm, Cut.diff_add]

end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
