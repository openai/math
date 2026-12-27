module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestTowerSat

/-!
# The window basis at any test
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

section
variable {D : Type*} [Category* D] [Abelian D]
variable {F G : T ⥤ C ⥤ D}

omit [Abelian D] in
theorem testMap_cut (f : F ⟶ G) (c : Cut T) (r : D ⥤ AddCommGrpCat) :
    testMap ((Sat.ofNat f).relax c.2) r = ((test _ _).shift c).comp (testNat f r) := by
  have e : Cut.ofLE c.2 = c := Subtype.ext (sub_zero _)
  rw [testMap_relax, e, testMap_ofNat]

variable {s : Type*} (r : D ⥤ AddCommGrpCat) [r.Additive]

theorem testMap_sum {d : T} (L : Finset s) (f : s → Sat F G d) :
    testMap (∑ i ∈ L, f i) r = ∑ i ∈ L, testMap (f i) r :=
  map_sum (testMapAdd r) _ _

theorem testNat_sum (L : Finset s) (f : s → (F ⟶ G)) :
    testNat (∑ i ∈ L, f i) r = ∑ i ∈ L, testNat (f i) r :=
  map_sum (testNatAdd r) _ _

end

open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}
open QSlot (Live)

namespace Splice.Strip
variable {η : Splice u v B} {i : I} (w : η.Strip i)


def towerπ (a : s) : TowerSat G F [N.c i] 0 :=
  ⟨fun q p => Sat.ofNat ((w.parts _ p q).π a), by
    intro ps qs q p hq hp
    apply LeftInverse.injective Sat.ofNat_nat
    rw [← cancel_epi (QSlot.res G _ _ hq), Sat.res_descend_nat, Sat.nat_ofNat, Sat.nat_ofNat,
      w.res_π p q hp hq]⟩

def towerι (a : s) : TowerSat F G [N.c i] 0 :=
  ⟨fun p q => Sat.ofNat ((w.parts _ p q).ι a), by
    intro ps qs p q hp hq
    apply LeftInverse.injective Sat.ofNat_nat
    rw [← cancel_epi (QSlot.res F _ _ hp), Sat.res_descend_nat, Sat.nat_ofNat, Sat.nat_ofNat,
      w.res_ι p q hp hq]⟩

variable (r : Obj P ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r]
variable {ps} (p : Live F [N.c i] ps) (q : Live G [N.c i] ps)

def π (a : s) : Map ((test G r).compAt (N.c i)) ((test F r).compAt (N.c i)) :=
  testTowerSat (w.towerπ a) r

def ι (a : s) : Map ((test F r).compAt (N.c i)) ((test G r).compAt (N.c i)) :=
  testTowerSat (w.towerι a) r

theorem degree_π (a) : (w.π r a).Degree 0 := degree_testTowerSat ..
theorem degree_ι (a) : (w.ι r a).Degree 0 := degree_testTowerSat ..


theorem winπ_π (a x) :
    winπ F r p (w.π r a x) = testNat ((w.parts _ p q).π a) r (winπ G r q x) :=
  winπ_testTowerSat (w.towerπ a) r q p x

theorem winπ_ι (a x) :
    winπ G r q (w.ι r a x) = testNat ((w.parts _ p q).ι a) r (winπ F r p x) :=
  winπ_testTowerSat (w.towerι a) r p q x

variable [r.Additive]

theorem π_ι (a b x) : w.π r a (w.ι r b x) = if b = a then x else 0 := by
  refine lev_ext fun n => ?_
  unfold levπ
  rw [w.winπ_π _ _ (live_at G _ n), w.winπ_ι _ (live_at F _ n),
    ← Map.comp_apply, ← testNat_comp]
  split_ifs with h
  · subst b; simp
  · rw [Parts.ι_π_ne _ h, testNat_zero, Map.zero_apply, map_zero]


theorem sum_ι_π (x) : ∑ a, w.ι r a (w.π r a x) = x := by
  refine lev_ext fun n => ?_
  unfold levπ
  let p := live_at F (N.c i) n
  let q := live_at G (N.c i) n
  have e : ∑ a, (w.parts _ p q).π a ≫ (w.parts _ p q).ι a = 𝟙 _ :=
    Parts.total _ (by simp)
  simpa only [map_sum, w.winπ_ι _ p, w.winπ_π _ p q, testNat_sum, Map.sum_apply,
    testNat_comp, Map.comp_apply, testNat_id, Map.id_apply] using
    congrArg (fun f => testNat f r (winπ G r q x)) e

theorem π_ext {x y} (h : ∀ a, w.π r a x = w.π r a y) : x = y := by
  rw [← w.sum_ι_π r x, ← w.sum_ι_π r y]; simp_rw [h]

theorem π_bijective : Bijective (fun x a => w.π r a x) := by
  refine ⟨fun _ _ h => w.π_ext r (congrFun h), fun y => ⟨∑ a, w.ι r a (y a), ?_⟩⟩
  funext a
  simp [map_sum, π_ι]


end Splice.Strip

namespace Skylight
variable (u)
variable (r : Obj P ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r]
variable [r.Additive]

omit [Finite I] in
theorem winπ_act {i ps} (p : Live F [N.c i] ps) (y x) :
    winπ F r p ((((u.test r).w i).act y) x) =
      testNat (u.act i p y) r (winπ F r p x) :=
  winπ_testTower F r p (u.op i y) x

end Skylight
namespace Splice.Strip

variable {η : Splice u v B} {i : I} (w : η.Strip i)
variable (r : Obj P ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r]
variable [PreservesFiniteColimits r] [r.Additive]

theorem π_act (a y x) :
    w.π r a ((((v.test r).w i).act y) x) =
      ((u.test r).w i).act y (w.π r a x) := by
  refine lev_ext fun n => ?_
  unfold levπ
  rw [w.winπ_π _ _ (live_at G _ n), Skylight.winπ_act, Skylight.winπ_act,
    w.winπ_π _ _ (live_at G _ n), ← Map.comp_apply, ← testNat_comp]
  erw [w.act_π _ _ _ (live_at F _ n), testNat_comp, Map.comp_apply]

theorem ι_act (a y x) :
    w.ι r a ((((u.test r).w i).act y) x) =
      ((v.test r).w i).act y (w.ι r a x) := by
  refine w.π_ext r fun b => ?_
  rw [π_ι, π_act, π_ι]
  split <;> simp


theorem dvd_iff (y x) :
    (∃ t, ((v.test r).w i).act y t = x) ↔
      ∀ a, ∃ z, ((u.test r).w i).act y z = w.π r a x := by
  constructor
  · rintro ⟨t,rfl⟩ a
    exact ⟨_, (w.π_act r a y t).symm⟩
  · intro h
    choose z hz using h
    obtain ⟨t,rfl⟩ := (w.π_bijective r).2 z
    exact ⟨t, w.π_ext r fun a => (w.π_act r a y t).trans (hz a)⟩

theorem π_formula (k hk a y) (m : s → N.P.A)
    (e : ∀ b, N.P.incl (m b) = N.P.incl y * (B i)⁻¹.val a b) (x) :
    ((test F r).compAt _).shift (N.cost k)
        (((u.test r).w i).act y (w.π r a x)) =
      ∑ b, ((u.test r).w i).act (m b)
        ((testMap (η.out k hk b) r).compAt (N.c i) x) := by
  refine lev_ext fun n => ?_
  let p := live_at F (N.c i) n
  let q := live_at G (N.c i) n
  unfold levπ
  simp only [map_sum, Map.map_shift, Skylight.winπ_act, w.winπ_π _ p q, winπ_map _ q p]
  simpa only [testMap_cut, testNat_comp, Map.comp_apply, testMap_sum, Map.sum_apply,
    testMap_append] using congrArg (fun f => testMap f r (winπ G r q x))
      (w.π_eq p q k hk a y m e)


theorem out_formula (k hk b y) (m : s → N.P.A)
    (e : ∀ a, N.P.incl (m a) = N.P.incl y * (B i).val b a) (x) :
    ((u.test r).w i).act y ((testMap (η.out k hk b) r).compAt (N.c i) x) =
      ((test F r).compAt _).shift (N.cost k)
        (∑ a, ((u.test r).w i).act (m a) (w.π r a x)) := by
  refine lev_ext fun n => ?_
  let p := live_at F (N.c i) n
  let q := live_at G (N.c i) n
  unfold levπ
  rw [Map.map_shift, map_sum]
  -- avoid distributing the outer shift
  simp only [Skylight.winπ_act, w.winπ_π _ p q, winπ_map _ q p]
  simpa only [testMap_cut, testNat_comp, Map.comp_apply, testNat_sum, Map.sum_apply,
    testMap_append] using congrArg (fun f => testMap f r (winπ G r q x))
      (w.out_eq p q k hk b y m e)

end Splice.Strip
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
