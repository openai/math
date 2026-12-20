module

public import OAI.NumberTheory.BSD.C02.Assign.CoreSlotsMat
public import OAI.NumberTheory.BSD.C02.Assign.LinearTray
public import OAI.NumberTheory.BSD.C02.Assign.Core
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra
import OAI.NumberTheory.BSD.C02.Win.Basic
import OAI.NumberTheory.BSD.C02.Win.Matrix

/-!
# Slot reads of representatives

Representatives in a `WOps.Realizer` are additive subgroups in the
realizer's row model `F`. We give the value groups a rational vector
space structure and read representatives as subspaces (`Rep`). For a
slot of copies, we also read them as subspaces of tuples (`SlotRep`).
Sums and row actions on representatives then give componentwise
descriptions of the stack and mix operations.

Instances on value groups here use `open scoped RowModel`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u} {K : Type} [Field K] [CharZero K] {a : Atmos I K} [a.Air]
variable {A B D : Row I}

namespace RowModel
variable (F : RowModel a)

omit [CharZero K] [a.Air] in
theorem sum_map {J : Type} [Fintype J] (f : J → Mat a A B) (x : F.V B) :
    F.map (∑ j, f j) x = ∑ j, F.map (f j) x :=
  map_sum (show Mat a A B →+ F.V A from
    ⟨⟨fun m => F.map m x, F.zero_map _⟩, fun _ _ => F.add_map ..⟩) _ _

scoped instance : SMul ℚ (F.V A) where
  smul q x := F.map (q • (1 : Mat a A A)) x

theorem smul_eq_map (q : ℚ) (x : F.V A) :
    q • x = F.map (q • (1 : Mat a A A)) x := rfl

theorem smul_map (q : ℚ) (m : Mat a A B) (x : F.V B) :
    F.map (q • m) x = q • F.map m x := by
  rw [smul_eq_map, ← F.mul_map, Mat.smul_mul, Mat.one_mul]

scoped instance : Module ℚ (F.V A) where
  one_smul x := by rw [smul_eq_map, one_smul, F.one_map]
  mul_smul q r x := by
    rw [smul_eq_map, mul_smul, F.smul_map, F.smul_map, F.one_map]
  smul_zero q := by rw [smul_eq_map, map_zero]
  smul_add q x y := by rw [smul_eq_map, map_add]; rfl
  add_smul q r x := by rw [smul_eq_map, add_smul, F.add_map]; rfl
  zero_smul x := by rw [smul_eq_map, zero_smul, F.zero_map]

def Stable.submodule {F : RowModel a} {X : F.Sub A} (h : F.Stable X) :
    Submodule ℚ (F.V A) where
  toAddSubmonoid := X.toAddSubmonoid
  smul_mem' q x hx := by
    apply h (Atmos.Air.rat q)
    rw [Mat.scalar_rat]
    exact ⟨x,hx,rfl⟩

def linear (m : Mat a B A) : F.V A →ₗ[ℚ] F.V B where
  toFun := F.map m
  map_add' := map_add _
  map_smul' := map_rat_smul _

def pick (f : ∀ i, A i → B i) : F.V B →ₗ[ℚ] F.V A :=
  F.linear (Mat.pick a f)

theorem pick_pick (f : ∀ i, A i → B i) (g : ∀ i, B i → D i) (x : F.V D) :
    F.pick f (F.pick g x) = F.pick (fun i j => g i (f i j)) x :=
  (F.mul_map ..).symm.trans (by rw [Mat.pick_mul_pick]; rfl)

theorem pick_id (x : F.V A) : F.pick (B := A) (fun _ => id) x = x :=
  F.one_map _

/-- Equivalence to tuples for a slot of copies. -/
def tiles (L : Slot) (A : Row I) : F.V (L.row * A) ≃ₗ[ℚ] (L → F.V A) where
  toFun := fun v j => F.linear (Mat.tile a L A j) v
  invFun := fun x => ∑ j, F.map (Mat.tile a L A j).transpose (x j)
  left_inv v := by
    change ∑ j, F.map _ (F.map (Mat.tile a L A j) v) = v
    simp_rw [← F.mul_map]
    rw [← F.sum_map, Mat.sum_tile, F.one_map]
  right_inv x := by
    classical
    funext i
    change F.map (Mat.tile a L A i) (∑ j, _) = _
    rw [map_sum]
    simp_rw [← F.mul_map, Mat.tile_mul_in]
    rw [Fintype.sum_eq_single i]
    · rw [ite_eq_left rfl, F.one_map]
    · intro j h
      rw [ite_eq_right (Ne.symm h), F.zero_map]
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

variable (L : Slot)

theorem tiles_pick (x : F.V (L.row * A)) (j : L) :
    F.tiles L A x j = F.pick (fun _ k => (j,k)) x := rfl

theorem tiles_linear (m : Mat a B A) (x : F.V (L.row * A)) (j : L) :
    F.tiles L B (F.linear (Mat.kron 1 m) x) j = F.linear m (F.tiles L A x j) := by
  change F.map (Mat.tile a L B j) (F.map (Mat.kron 1 m) x) = _
  rw [← F.mul_map, Mat.tile_prod, F.mul_map]
  rfl

theorem tiles_mix (g : L.GLQ) (x : F.V (L.row * A)) :
    F.tiles L A (F.linear (Change.mix a L A g).hom x) =
      Win.act (F.V A) (Win.mat L.slots g) (F.tiles L A x) := by
  funext j
  change F.map (Mat.tile a L A j) (F.map (Change.mix a L A g).hom x) = _
  rw [← F.mul_map, Mat.tile_mix, F.sum_map]
  simp_rw [F.smul_map]
  rfl

end RowModel

namespace WOps.Realizer
open scoped RowModel

variable {Site : Type} {C : Catalog Site}
variable {W : WOps a C} {R : Rack C} (M : W.Realizer R)

/-- Read representatives as subspaces. -/
def Rep (x : W R A) (X : Submodule ℚ (M.F.V A)) : Prop :=
  M.Rel x X.toAddSubgroup

theorem reps (x : W R A) : ∃ X, M.Rep x X := by
  obtain ⟨X,h⟩ := M.total x
  exact ⟨RowModel.Stable.submodule h.stable, h⟩

theorem reps_le {x y : W R A} (le : x ≤ y) :
    ∃ X Y, M.Rep x X ∧ M.Rep y Y ∧ X ≤ Y := by
  obtain ⟨X,Y,h,k,e⟩ := M.total_le le
  exact ⟨RowModel.Stable.submodule h.stable, RowModel.Stable.submodule k.stable, h, k, e⟩

namespace Rep
variable {M} {x y : W R A} {X Y : Submodule ℚ (M.F.V A)}

theorem eq (h : M.Rep x X) (k : M.Rep y Y) (e : X = Y) : x = y :=
  M.eq h k (congrArg _ e)

theorem inf (h : M.Rep x X) (k : M.Rep y Y) : M.Rep (x ⊓ y) (X ⊓ Y) :=
  M.rel_inf h k

theorem sup (h : M.Rep x X) (k : M.Rep y Y) : M.Rep (x ⊔ y) (X ⊔ Y) := by
  unfold Rep
  rw [Submodule.sup_toAddSubgroup]
  exact M.rel_sup h k

theorem act (h : M.Rep x X) (g : Change a A B) :
    M.Rep (W.act g x) (X.comap (M.F.linear g.inv)) := by
  have := M.rel_act g h
  rw [M.F.act_eq_pre] at this
  exact this

theorem perm (h : M.Rep x X) (p : A.Iso B) :
    M.Rep (W.perm p x) (X.comap (M.F.pick (fun i => p i))) :=
  h.act (.perm a p)

theorem perm_map (h : M.Rep x X) (p : A.Iso B) :
    M.Rep (W.perm p x) (X.map (M.F.pick (fun i => p.symm i))) :=
  M.rel_act (.perm a p) h

theorem sum (h : M.Rep x X) {z : W R B} {Z} (k : M.Rep z Z) (m : Row.Match a.U A B) :
    M.Rep (W.sum m x z)
      (X.comap (M.F.pick (fun _ => Sum.inl)) ⊓ Z.comap (M.F.pick (fun _ => Sum.inr))) := by
  have := M.rel_sum m h k
  rw [RowModel.sum, Mat.fst_eq_pick, Mat.snd_eq_pick] at this
  exact this

theorem pr {z : W R (A+B)} {Z} (h : M.Rep z Z) (m : Row.Match a.U A B) :
    M.Rep (W.pr m z) (Z.map (M.F.pick (fun _ => Sum.inl))) := by
  have := M.rel_pr m h
  rw [RowModel.pr, Mat.fst_eq_pick] at this
  exact this

theorem pr₂ {z : W R (A+B)} {Z} (h : M.Rep z Z) (m : Row.Match a.U A B) :
    M.Rep (W.pr₂ m z) (Z.map (M.F.pick (fun _ => Sum.inr))) := by
  have := Rel.pr₂ h m
  rw [Mat.snd_eq_pick] at this
  exact this

end Rep

/-- Read representatives on a slot of copies. -/
def SlotRep (L : Slot) (x : W R (L.row * A)) (X : Submodule ℚ (L → M.F.V A)) : Prop :=
  M.Rep x (X.comap (M.F.tiles L A).toLinearMap)

theorem slotReps (L : Slot) (x : W R (L.row * A)) : ∃ X, M.SlotRep L x X := by
  obtain ⟨X,h⟩ := M.reps x
  refine ⟨X.map (M.F.tiles L A).toLinearMap, ?_⟩
  rwa [SlotRep, Submodule.comap_map_eq_of_injective (hf := (M.F.tiles L A).injective)]

namespace SlotRep
variable {M} {L : Slot}
variable {x y : W R (L.row * A)} {X Y : Submodule ℚ (L → M.F.V A)}

theorem rep (h : M.SlotRep L x X) :
    M.Rep x (X.comap (M.F.tiles L A).toLinearMap) := h

theorem le (h : M.SlotRep L x X) (k : M.SlotRep L y Y) (e : X ≤ Y) : x ≤ y :=
  M.sep h.rep k.rep (fun _ hi => e hi)

theorem eq (h : M.SlotRep L x X) (k : M.SlotRep L y Y) (e : X = Y) : x = y :=
  le_antisymm (h.le k e.le) (k.le h e.ge)

theorem inf (h : M.SlotRep L x X) (k : M.SlotRep L y Y) :
    M.SlotRep L (x ⊓ y) (X ⊓ Y) := h.rep.inf k.rep

theorem sup (h : M.SlotRep L x X) (k : M.SlotRep L y Y) :
    M.SlotRep L (x ⊔ y) (X ⊔ Y) := by
  unfold SlotRep
  convert h.rep.sup k.rep using 1
  simp only [Submodule.comap_equiv_eq_map_symm, Submodule.map_sup]

/-- Lift an intermediate point into given representative bounds. -/
theorem interval (h : M.SlotRep L x X) (k : M.SlotRep L y Y)
    (le : X ≤ Y) {z} (lo : x ≤ z) (hi : z ≤ y) :
    ∃ Z, M.SlotRep L z Z ∧ X ≤ Z ∧ Z ≤ Y := by
  obtain ⟨Z,hz⟩ := M.slotReps L z
  refine ⟨X ⊔ Z ⊓ Y, ?_, le_sup_left, sup_le le inf_le_right⟩
  simpa only [inf_eq_left.mpr hi, sup_eq_right.mpr lo] using h.sup (hz.inf k)

open Assign

theorem mix (h : M.SlotRep L x X) (g : L.GLQ) :
    M.SlotRep L (W.act (.mix a L A g) x) (LinearTray.mix L.slots g X) := by
  unfold SlotRep
  convert h.rep.act _ using 1
  apply Submodule.ext
  intro v
  rw [Submodule.mem_comap, LinearTray.mix, Win.Box.mem_mix]
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe]
  rw [show (Change.mix a L A g).inv = (Change.mix a L A g.symm).hom from rfl, M.F.tiles_mix]

theorem perm (h : M.SlotRep L x X) (J : Slot) (p : L ≃ J) :
    M.SlotRep J (W.perm (Row.copyPerm L J A p) x)
      ((Win.Box.subspaces (M.F.V A)).perm L.slots J.slots p X) := by
  unfold SlotRep
  convert h.rep.perm _ using 1
  apply Submodule.ext
  intro v
  rw [Submodule.mem_comap, Win.Box.mem_perm]
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe]
  apply iff_of_eq
  apply congrArg (· ∈ X)
  funext i
  rw [M.F.tiles_pick, M.F.tiles_pick, M.F.pick_pick]
  rfl

end SlotRep

open Assign

/-- Semantics of a stack is the direct sum on representatives. -/
theorem rep_stackTree (L : Slot) (T : L.Tree) {x : L → W R A}
    {X : L → Submodule ℚ (M.F.V A)} (h : ∀ i, M.Rep (x i) (X i)) :
    M.SlotRep L (W.stackTree L T x) (LinearTray.stack L.slots X) := by
  induction T with
  | one =>
    rw [stackTree, SlotRep]
    convert (h ()).perm _ using 1
    apply Submodule.ext
    intro v
    rw [Submodule.mem_comap, LinearTray.mem_stack, Submodule.mem_comap]
    exact ⟨fun hx => hx (), fun hx _ => hx⟩
  | @add L J T U ih ih' =>
    have l := ih (fun i => h (.inl i))
    have r := ih' (fun j => h (.inr j))
    rw [stackTree, SlotRep]
    convert (l.rep.sum r.rep _).perm _ using 1
    apply Submodule.ext
    intro v
    simp only [Submodule.mem_comap, Submodule.mem_inf, LinearEquiv.coe_coe]
    rw [LinearTray.mem_stack, LinearTray.mem_stack, LinearTray.mem_stack]
    simp only [RowModel.tiles_pick, RowModel.pick_pick]
    exact Sum.forall
  | @via L J p T ih =>
    have l := ih (fun i => h (p i))
    rw [stackTree, SlotRep]
    convert l.rep.perm _ using 1
    apply Submodule.ext
    intro v
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe]
    rw [LinearTray.mem_stack, LinearTray.mem_stack]
    simp only [RowModel.tiles_pick, RowModel.pick_pick]
    exact p.surjective.forall

theorem rep_stack (L : Slot) {x : L → W R A}
    {X : L → Submodule ℚ (M.F.V A)} (h : ∀ i, M.Rep (x i) (X i)) :
    M.SlotRep L (W.stack L x) (LinearTray.stack L.slots X) :=
  M.rep_stackTree L _ h

theorem rep_block (L J : Slot) {x : L → W R (J.row * A)}
    {X} (h : ∀ i, M.SlotRep J (x i) (X i)) :
    M.SlotRep (L*J) (W.perm (Row.prodAssoc L.row J.row A).symm (W.stack L x))
      ((Win.Box.subspaces (M.F.V A)).block L.slots J.slots X) := by
  unfold SlotRep
  convert (M.rep_stack L (fun i => (h i).rep)).rep.perm _ using 1
  apply Submodule.ext
  intro v
  rw [Submodule.mem_comap, Win.Box.mem_block, Submodule.mem_comap, Submodule.mem_comap,
    LinearTray.mem_stack]
  refine forall_congr' (fun i => ?_)
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe]
  apply iff_of_eq
  apply congrArg (· ∈ X i)
  funext j
  simp only [RowModel.tiles_pick, RowModel.pick_pick]
  rfl

private theorem map_pick_map (f : ∀ i, A i → B i) (g : ∀ i, B i → D i)
    (X : Submodule ℚ (M.F.V D)) :
    (X.map (M.F.pick g)).map (M.F.pick f) =
      X.map (M.F.pick (fun i j => g i (f i j))) := by
  rw [← Submodule.map_comp]
  exact congrArg (fun t : M.F.V D →ₗ[ℚ] M.F.V A => X.map t)
    (LinearMap.ext (fun x => M.F.pick_pick f g x))

/-- Projection to a component also lifts. Follow projections of gradings
down a binary tree. -/
private theorem project_tree (L : Slot) (T : L.Tree)
    {x : W R (L.row * A)} {X} (h : M.Rep x X) (i : L) :
    ∃ y : W R A, M.Rep y (X.map (M.F.pick (fun _ k => (i,k)))) := by
  induction T with
  | one =>
    exact ⟨_, h.perm_map (Row.unitProd A)⟩
  | @add L J T U ih ih' =>
    have k := h.perm_map (Row.sumProd L.row J.row A)
    have m := (Row.Match.const (U := a.U) L J).mul_right A
    cases i with
    | inl i =>
      obtain ⟨y,hy⟩ := ih (k.pr m) i
      rw [M.map_pick_map, M.map_pick_map] at hy
      exact ⟨y,hy⟩
    | inr i =>
      obtain ⟨y,hy⟩ := ih' (k.pr₂ m) i
      rw [M.map_pick_map, M.map_pick_map] at hy
      exact ⟨y,hy⟩
  | @via L J p T ih =>
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨y,hy⟩ := ih (h.perm_map (Row.copyPerm J L A p.symm)) i
    rw [M.map_pick_map] at hy
    exact ⟨y,hy⟩

private theorem SlotRep.lift {M : W.Realizer R} {L : Slot}
    {x : W R (L.row * A)} {X} (h : M.SlotRep L x X) :
    ∃ Y, M.Rep x Y ∧ Y.map (M.F.tiles L A).toLinearMap = X :=
  ⟨_, h.rep, Submodule.map_comap_eq_of_surjective
    (f := (M.F.tiles L A).toLinearMap) (M.F.tiles L A).surjective X⟩

private theorem Rep.slot {M : W.Realizer R} {L : Slot}
    {x : W R (L.row * A)} {X} (h : M.Rep x X) :
    M.SlotRep L x (X.map (M.F.tiles L A).toLinearMap) := by
  rwa [SlotRep, Submodule.comap_map_eq_of_injective (hf := (M.F.tiles L A).injective)]

theorem SlotRep.project {M : W.Realizer R} {L : Slot}
    {x : W R (L.row * A)} {X} (h : M.SlotRep L x X) (i : L) :
    ∃ y : W R A, M.Rep y (X.map (LinearMap.proj i)) := by
  obtain ⟨Y,k,rfl⟩ := h.lift
  rw [← Submodule.map_comp]
  exact M.project_tree L L.tree k i

end WOps.Realizer

namespace Assign.LinearTray
open HeckeWeil.G

/-- Read the i-th block in tuples. -/
def proj {V : Type*} [AddCommGroup V] [Module ℚ V] (L J : Slots) (i : L) :
    (L.prod J → V) →ₗ[ℚ] (J → V) :=
  LinearMap.pi fun j => LinearMap.proj (i,j)

end Assign.LinearTray

namespace WOps.Realizer
open scoped RowModel
open Assign

variable {Site : Type} {C : Catalog Site}
variable {W : WOps a C} {R : Rack C} (M : W.Realizer R)

theorem SlotRep.project_block {M : W.Realizer R} {L J : Slot}
    {x : W R ((L*J).row * A)} {X} (h : M.SlotRep (L*J) x X) (i : L) :
    ∃ y, M.SlotRep J y (X.map (LinearTray.proj L.slots J.slots i)) := by
  obtain ⟨Y,k,rfl⟩ := h.lift
  obtain ⟨y,hy⟩ := M.project_tree L L.tree (k.perm_map (Row.prodAssoc L.row J.row A)) i
  rw [M.map_pick_map] at hy
  refine ⟨y, ?_⟩
  convert hy.slot using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  apply congrArg (fun f => Y.map f)
  apply LinearMap.ext
  intro v
  funext j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [M.F.tiles_pick, M.F.pick_pick]
  rfl

theorem rep_only (L : Slot) (i : L) {x y : W R A} {X Y}
    (h : M.Rep x X) (k : M.Rep y Y) :
    M.SlotRep L (W.stack L (L.slots.only i x y))
      (LinearTray.stack L.slots (L.slots.only i X Y)) := by
  refine M.rep_stack _ fun j => ?_
  unfold HeckeWeil.G.Slots.only
  split
  · exact h
  · exact k

theorem rep_pair {x y : W R A} {X Y}
    (h : M.Rep x X) (k : M.Rep y Y) :
    M.SlotRep RowWeb.duo (W.stack RowWeb.duo (LinearTray.twin x y)) (LinearTray.pair X Y) :=
  M.rep_stack _ fun
  | false => h
  | true => k

end WOps.Realizer

/-! ## Stack laws -/

namespace WOps
open scoped RowModel
open RowWeb Assign

variable {Site : Type} {C : Catalog Site} (W : WOps a C) [WAlgebra W]
variable {R : Rack C}

theorem stackTree_eq_stack (L : Slot) (T : L.Tree) (x : L → W R A) :
    W.stackTree L T x = W.stack L x := by
  let M := W.model R
  choose X h using fun i => M.reps (x i)
  exact (M.rep_stackTree L T h).eq (M.rep_stack L h) rfl

theorem stack_inf (L : Slot) (x y : L → W R A) :
    W.stack L (fun i => x i ⊓ y i) = W.stack L x ⊓ W.stack L y := by
  let M := W.model R
  choose X h using fun i => M.reps (x i)
  choose Y k using fun i => M.reps (y i)
  exact (M.rep_stack L (fun i => (h i).inf (k i))).eq
    ((M.rep_stack L h).inf (M.rep_stack L k)) (LinearTray.stack_inf ..)

theorem stack_sup (L : Slot) (x y : L → W R A) :
    W.stack L (fun i => x i ⊔ y i) = W.stack L x ⊔ W.stack L y := by
  let M := W.model R
  choose X h using fun i => M.reps (x i)
  choose Y k using fun i => M.reps (y i)
  exact (M.rep_stack L (fun i => (h i).sup (k i))).eq
    ((M.rep_stack L h).sup (M.rep_stack L k)) (LinearTray.stack_sup ..)

theorem fuse_stack (L J : Slot) (x : L → J → W R A) :
    W.perm (Row.prodAssoc L.row J.row A).symm (W.stack L (fun i => W.stack J (x i))) =
      W.stack (L*J) (fun p => x p.1 p.2) := by
  let M := W.model R
  choose X h using fun i j => M.reps (x i j)
  apply (M.rep_block L J (fun i => M.rep_stack J (h i))).eq
    (M.rep_stack (L*J) (fun p => h p.1 p.2))
  apply Submodule.ext
  intro v
  rw [Win.Box.mem_block, LinearTray.mem_stack]
  exact (forall_congr' (fun _ => LinearTray.mem_stack ..)).trans
    ⟨fun k p => k p.1 p.2, fun k i j => k (i,j)⟩

theorem perm_stack (L J : Slot) (p : L ≃ J) (e : L → A.Iso B) (x : L → W R A) :
    W.perm (Row.copyIso L J p e) (W.stack L x) =
      W.stack J (fun j => W.perm (e (p.symm j)) (x (p.symm j))) := by
  let M := W.model R
  choose X h using fun i => M.reps (x i)
  apply ((M.rep_stack L h).rep.perm _).eq
    (M.rep_stack J (fun j => (h (p.symm j)).perm (e (p.symm j)))).rep
  apply Submodule.ext
  intro v
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_comap, LinearTray.mem_stack,
    LinearTray.mem_stack]
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, RowModel.tiles_pick, RowModel.pick_pick]
  refine Equiv.forall_congr p (fun i => ?_)
  rw [p.symm_apply_apply]
  rfl

theorem act_stack (L : Slot) (g : Change a A B) (x : L → W R A) :
    W.act ((Change.refl a L.row).prod g) (W.stack L x) =
      W.stack L (fun i => W.act g (x i)) := by
  let M := W.model R
  choose X h using fun i => M.reps (x i)
  apply ((M.rep_stack L h).rep.act _).eq (M.rep_stack L (fun i => (h i).act g)).rep
  apply Submodule.ext
  intro v
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_comap, LinearTray.mem_stack,
    LinearTray.mem_stack]
  refine forall_congr' (fun i => ?_)
  change M.F.tiles L A (M.F.linear (Mat.kron 1 g.inv) v) i ∈ X i ↔ _
  rw [M.F.tiles_linear]
  rfl

theorem stack_duo (x : duo → W R A) :
    W.stack duo x = W.perm (Row.duoIso A) (W.sum (.refl A) (x false) (x true)) := by
  let M := W.model R
  choose X h using fun i => M.reps (x i)
  apply (M.rep_stack duo h).rep.eq (((h false).sum (h true) _).perm _)
  apply Submodule.ext
  intro v
  rw [Submodule.mem_comap, LinearTray.mem_stack]
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearEquiv.coe_coe, RowModel.pick_pick]
  exact Bool.forall_bool

theorem mix_stack_const (L : Slot) (g : L.GLQ) (x : W R A) :
    W.act (.mix a L A g) (W.stack L (fun _ => x)) = W.stack L (fun _ => x) := by
  let M := W.model R
  obtain ⟨X,h⟩ := M.reps x
  have k := M.rep_stack L (fun _ => h)
  exact (k.mix g).eq k (LinearTray.mix_diag ..)

theorem mix_stack_only (L : Slot) (g : L.GLQ) (i j : L) (hg : L.slots.Single g i j)
    (x u : W R A) (h : u ≤ x) :
    W.act (.mix a L A g) (W.stack L (L.slots.only i x u)) = W.stack L (L.slots.only j x u) := by
  let M := W.model R
  obtain ⟨U,X,hu,hx,le⟩ := M.reps_le h
  exact ((M.rep_only L i hx hu).mix g).eq (M.rep_only L j hx hu)
    (LinearTray.mix_only _ _ _ _ hg _ _ le)

theorem duo_shear_elim (x y u v : W R A) (h₁ : u ≤ y) (h₂ : x ≤ v) :
    let pair := fun p q : W R A => W.stack duo (LinearTray.twin p q)
    let z := W.act (.mix a duo A HeckeWeil.G.Slots.boolShear) (pair x y)
    z ⊓ pair v u = pair (x ⊓ y) u ∧ z ⊔ pair v u = pair v (x ⊔ y) := by
  let M := W.model R
  obtain ⟨U,Y,hu,hy,le₁⟩ := M.reps_le h₁
  obtain ⟨X,V,hx,hv,le₂⟩ := M.reps_le h₂
  have hz := (M.rep_pair hx hy).mix HeckeWeil.G.Slots.boolShear
  have hp := M.rep_pair hv hu
  exact ⟨(hz.inf hp).eq (M.rep_pair (hx.inf hy) hu) (LinearTray.shear_inf _ _ _ _ le₁ le₂),
    (hz.sup hp).eq (M.rep_pair hv (hx.sup hy)) (LinearTray.shear_sup _ _ _ _ le₁ le₂)⟩

theorem stack_mono (L : Slot) : Monotone (W.stack L (R := R) (A := A)) := by
  intro x y h
  rw [← inf_eq_left, ← W.stack_inf]
  exact congrArg _ (funext fun i => inf_eq_left.mpr (h i))

theorem stack_axis (L : Slot) (i : L) {x y : W R A} {z : W R (L.row * A)}
    (h : W.stack L (fun _ => x) ≤ z) (k : z ≤ W.stack L (L.slots.only i y x)) :
    ∃ p, W.stack L (L.slots.only i p x) = z := by
  let M := W.model R
  obtain ⟨X,Y,hx,hy,le⟩ := M.reps_le (show x ≤ x ⊔ y by simp)
  have k' : z ≤ W.stack L (L.slots.only i (x ⊔ y) x) := by
    refine k.trans <| W.stack_mono L fun j => ?_
    unfold HeckeWeil.G.Slots.only
    split
    · exact le_sup_right
    · exact le_rfl
  have s : LinearTray.diag L.slots X ≤ LinearTray.stack L.slots (L.slots.only i Y X) := by
    intro v hv
    rw [LinearTray.mem_stack]
    intro j
    have := (LinearTray.mem_diag ..).mp hv j
    unfold HeckeWeil.G.Slots.only
    split
    · exact le this
    · exact this
  obtain ⟨Z,hz,lo,hi⟩ := (M.rep_stack L (fun _ => hx)).interval (M.rep_only L i hy hx) s h k'
  obtain ⟨p,hp⟩ := hz.project i
  exact ⟨p, (M.rep_only L i hp hx).eq hz (LinearTray.axis _ i _ _ _ lo hi)⟩

end WOps
end OAI.NumberTheory.BSD.C02
