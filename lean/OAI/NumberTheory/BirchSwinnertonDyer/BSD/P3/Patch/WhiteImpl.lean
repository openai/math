module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestTowerSat

/-!
# White coordinates for unary splices

Use normalized coordinates on completion, dividing out the cleared
matrix. Transport the resulting decomposition to every live slot.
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

namespace Space.Desk

variable {X : Space.{u} C T} {a c : Cut T} {P : Period}
variable {s : Type} [Fintype s]
variable (d : Desk X a P) (A : Matrix s s P.L)

/-- The Laurent relation y = shift • A x. -/
def Writes (c : Cut T) (x y : X.arr s) : Prop :=
  (X.toAway a).arr s y =
    ((X.away a).arr s).shift c (action d.extend A ((X.toAway a).arr s x))

variable {d A}

theorem Writes.exchange {n : ℕ} {x y y'}
    (h : d.Writes A (n • a) x y)
    (he : (X.arr s).shift (n • a) y' = (X.arr s).shift c y) :
    d.Writes A c x y' := by
  rw [Writes] at *
  apply injective_shift_pi (fun _ => injective_shift_nsmul (X.isAway a).unit.1 n)
  rw [← ((X.toAway a).arr s).map_shift, he, ((X.toAway a).arr s).map_shift, h, shift_comm]

theorem Writes.single {j : s} {x y}
    (h : d.Writes A c (X.basis j x) y) (i) (r m : P.A)
    (e : P.incl m = P.incl r * A i j) :
    d.act r (proj i y) = X.shift c (d.act m x) := by
  apply d.injective_toAway
  rw [Writes, basis] at h
  rw [← Map.away_toAway, ← Map.proj_arr, h, Map.arr_single, proj_shift, proj_action,
    (X.toAway a).map_shift, ← Map.away_toAway (d.act m),
    ← extend_incl, ← extend_incl, Finset.sum_eq_single j, proj_single,
    e, map_mul, Map.mul_apply, Map.map_shift]
  · intro t _ ht; rw [proj_single_of_ne ht, map_zero]
  · simp

variable [DecidableEq s] {B : (Matrix s s P.L)ˣ}

theorem Writes.inv {x y} (h : d.Writes B.val c x y) :
    action d.extend B⁻¹.val ((X.toAway a).arr s y) =
      ((X.away a).arr s).shift c ((X.toAway a).arr s x) := by
  rw [Writes] at h
  rw [h, (action ..).map_shift, ← action_mul_apply, Units.inv_mul, action_one]
  rfl

theorem Writes.reverse {n : ℕ} {x y z} (h : d.Writes B.val (n • a) x y)
    (he : y = (X.arr s).shift (n • a + c) z) :
    d.Writes B⁻¹.val c z x := by
  apply injective_shift_pi (fun _ => injective_shift_nsmul (X.isAway a).unit.1 n)
  rw [← h.inv, he, ((X.toAway a).arr s).map_shift, (action ..).map_shift, shift_add_apply]

theorem Writes.read {x y} (h : d.Writes B.val c x y) (i) (r) (m : s → P.A)
    (e : ∀ j, P.incl (m j) = P.incl r * B⁻¹.val i j) :
    X.shift c (d.act r (proj i x)) = ∑ j, d.act (m j) (proj j y) := by
  apply d.injective_toAway
  rw [← (d.act r).map_shift, ← Map.away_toAway, (X.toAway a).map_shift,
    ← Map.proj_arr, ← (proj (V := fun _ => X.away a) i).map_shift, ← h.inv, proj_action, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Map.proj_arr, ← (d.act _).away_toAway, ← extend_incl, ← extend_incl, e, map_mul, Map.mul_apply]

end Space.Desk

end

open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}

namespace Splice

variable (η : Splice u v B)
variable {i : I} {k : I → ℕ} (hk : B.Clears k)

/-- On completion at i, column of the given clearance. -/
def evalOut (hk : B.Clears k) (r : TestAb P) (i) :
    Map ((test G (Obj.eval r)).compAt (N.c i)) (((test F (Obj.eval r)).compAt (N.c i)).arr s) :=
  piLift fun b => (testMap (η.out k hk b) (Obj.eval r)).compAt (N.c i)

theorem evalOut_eq (r : TestAb P) (i) :
    η.evalOut hk r i =
      (compPi _ _).comp ((η.testOut k hk (Obj.eval r)).compAt (N.c i)) := by
  ext x; apply pi_ext; intro b
  rw [Map.comp_apply, proj_compPi, ← Map.comp_apply ((proj b).compAt _), ← Map.compAt_comp]
  rfl

theorem evalOut_comm {l} (hl : B.Clears l) (r i x) :
    (((test F (Obj.eval r)).compAt (N.c i)).arr s).shift (N.cost l) (η.evalOut hk r i x) =
      (((test F (Obj.eval r)).compAt (N.c i)).arr s).shift (N.cost k) (η.evalOut hl r i x) := by
  let X := (test F (Obj.eval r)).arr s
  have e : (X.shift (N.cost l)).comp (η.testOut k hk (Obj.eval r)) =
      (X.shift (N.cost k)).comp (η.testOut l hl (Obj.eval r)) :=
    Map.ext (η.testOut_comm _ _ hk hl _)
  rw [evalOut_eq, evalOut_eq, Map.comp_apply, Map.comp_apply, ← (compPi ..).map_shift,
    ← (compPi ..).map_shift, ← Map.compAt_shift, ← Map.compAt_shift,
    ← Map.comp_apply ((X.shift (N.cost l)).compAt _), ← Map.compAt_comp, e,
    Map.compAt_comp, Map.comp_apply]

theorem evalOut_back {l} (hl : Grid.Clears B⁻¹ l) (r i a x) :
    η.evalOut hk r i ((testMap (η.back l hl a) (Obj.eval r)).compAt (N.c i) x) =
      (((test F (Obj.eval r)).compAt (N.c i)).arr s).shift (N.cost k + N.cost l)
        (((test F (Obj.eval r)).compAt (N.c i)).basis a x) := by
  apply pi_ext
  intro b
  rw [proj_shift]
  change (testMap (η.out k hk b) _).compAt _ _ = _
  rw [← Map.comp_apply, ← Map.compAt_comp, ← testMap_comp, back_out, add_comm (N.cost k)]
  split
  · next e =>
      subst b
      rw [testMap_inc F (N.cost l + N.cost k), Map.compAt_shift, proj_single]
  · next e => simp [basis, proj_single_of_ne (Ne.symm e)]

abbrev evalNorm (hk : B.Clears k) (r : TestAb P) (i) :=
  (η.patch k hk r).norm i

theorem evalNorm_natural {r t} (h : r ⟶ t) (i x) :
    η.evalNorm hk t i ((testLE G (evalMap h)).compAt (N.c i) x) =
      ((testLE F (evalMap h)).compAt (N.c i)).arr s (η.evalNorm hk r i x) := by
  have hr : ((u.eval r).desk i).Respects ((u.eval t).desk i)
      ((testLE F (evalMap h)).compAt (N.c i)) := u.respects_testLE _ i
  apply ((u.eval t).desk i).injective_cleared (hk i)
  rw [← hr.cleared]
  apply pi_ext
  intro b
  rw [Map.proj_arr, evalNorm, evalNorm, IsPatch.proj_cleared_norm, IsPatch.proj_cleared_norm,
    ← Map.comp_apply, ← Map.comp_apply, ← Map.compAt_comp, ← Map.compAt_comp]
  exact Map.congr_fun (congrArg (Map.compAt · (N.c i))
    (Map.ext (testMap_le (η.out k hk b) (evalMap h)))) x

theorem evalNorm_writes (r i x) :
    ((u.eval r).desk i).Writes (B i).val (k i • N.c i)
      (η.evalNorm hk r i x) (η.evalOut hk r i x) := by
  rw [evalNorm, evalOut_eq, Map.comp_apply]
  exact (η.patch k hk r).cleared_norm i x ▸ ((u.eval r).desk i).toAway_cleared (hk i) _

/-- Characterization on tests of the white coordinates on completion. -/
structure Whites (η : Splice u v B) (i : I) where
  map (r : TestAb P) : Map ((test G (Obj.eval r)).compAt (N.c i))
    (((test F (Obj.eval r)).compAt (N.c i)).arr s)
  degree (r) : (map r).Degree 0
  natural {r t} (h : r ⟶ t) (x) :
    map t ((testLE G (evalMap h)).compAt (N.c i) x) =
      ((testLE F (evalMap h)).compAt (N.c i)).arr s (map r x)
  bijective (r) : Bijective (map r)
  cross (r a j x) :
    WCross ((proj (V := fun _ : s => (test F (Obj.eval r)).compAt (N.c i)) a).comp (map r)) (((v.eval r).w j).act x) (((u.eval r).w j).act x)
  writes {k : I → ℕ} (hk : B.Clears k) (r x) :
    ((u.eval r).desk i).Writes (B i).val (N.cost k)
      (map r x) (η.evalOut hk r i x)
  reverse {l} (hl : Grid.Clears B⁻¹ l) (r a x) :
    ((u.eval r).desk i).Writes (B i)⁻¹.val (N.cost l)
      (((test F (Obj.eval r)).compAt (N.c i)).basis a x)
      (map r ((testMap (η.back l hl a) (Obj.eval r)).compAt (N.c i) x))

theorem whites (hi : B.Unary i) : Nonempty (Whites η i) := by
  classical
  obtain ⟨k,h⟩ := hi.clear
  have hz j (he : j ≠ i) : (Pi.single i k : I → ℕ) j = 0 := Pi.single_eq_of_ne he _
  have e : N.cost (Pi.single i k) = (Pi.single i k : I → ℕ) i • N.c i := by simp
  refine ⟨{
    map := fun r => η.evalNorm h r i
    natural := fun _ _ => η.evalNorm_natural h _ i _
    bijective := fun r => (η.patch _ h r).bijective_norm hi hz
    cross := fun r => (η.patch _ h r).cross_norm hi hz (η.respects_testOut _ h _)
    degree := fun r => ?_
    writes := fun hg r x => (η.evalNorm_writes h r i x).exchange (by
      rw [← e]; exact η.evalOut_comm hg h _ _ _)
    reverse := fun hl r a x => (η.evalNorm_writes h r i _).reverse (by
      rw [← e]; exact η.evalOut_back h hl r i a x)
  }⟩
  have he := (η.patch _ h r).degree_norm i
  rw [N.off_eq_zero (by simpa)] at he
  exact he

namespace Whites

variable {η} (w : η.Whites i)

def insertMap (a : s) (r : TestAb P) :
    Map ((test F (Obj.eval r)).compAt (N.c i)) ((test G (Obj.eval r)).compAt (N.c i)) :=
  ((w.map r).inverse (w.bijective r)).comp (((test F (Obj.eval r)).compAt (N.c i)).basis a)

def projectMap (a : s) (r : TestAb P) :
    Map ((test G (Obj.eval r)).compAt (N.c i)) ((test F (Obj.eval r)).compAt (N.c i)) :=
  (proj (V := fun _ => (test F (Obj.eval r)).compAt (N.c i)) a).comp (w.map r)

theorem map_insert (a r x) : w.map r (w.insertMap a r x) =
    ((test F (Obj.eval r)).compAt (N.c i)).basis a x :=
  Map.apply_inverse _ (w.bijective r) _

theorem degree_insert (a) : WinDegree (w.insertMap a) 0 where
  degree r := ((w.degree r).inverse_zero (w.bijective r)).comp_zero (degree_single ..)
  natural h x := (w.bijective _).1 (by rw [w.map_insert, w.natural, w.map_insert,
    basis, basis, Map.arr_single])

theorem degree_project (a) : WinDegree (w.projectMap a) 0 where
  degree r := (degree_proj ..).comp_zero (w.degree r)
  natural h x := by simp [projectMap, w.natural]

open QSlot

variable {ps qs : List (Cut T)} (p : Live F [N.c i] ps) (q : Live G [N.c i] ps)

def incl (a : s) : QSlot F ps ⟶ QSlot G ps :=
  ((ofTestTowerSat _ (w.degree_insert a)).slot p q).nat

def cut (a : s) : QSlot G ps ⟶ QSlot F ps :=
  ((ofTestTowerSat _ (w.degree_project a)).slot q p).nat

theorem incl_winπ (a r x) :
    testNat (w.incl p q a) (Obj.eval r) (winπ F _ p x) =
      winπ G (Obj.eval r) q (w.insertMap a r x) := by
  rw [incl, testNat_nat, ← winπ_testTowerSat, testTowerSat_ofTestTowerSat]

theorem cut_winπ (a r x) :
    testNat (w.cut p q a) (Obj.eval r) (winπ G _ q x) =
      winπ F (Obj.eval r) p (proj a (w.map r x)) := by
  rw [cut, testNat_nat, ← winπ_testTowerSat, testTowerSat_ofTestTowerSat]; rfl

theorem incl_cut (a b) : w.incl p q a ≫ w.cut p q b = if a = b then 𝟙 _ else 0 := by
  refine testNat_ext fun r => Map.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (isSlot_winπ F (Obj.eval r) p).surjective x
  rw [testNat_comp, Map.comp_apply, incl_winπ, cut_winπ, map_insert]
  split
  · next h => subst b; simp [basis]
  · next h => simp [basis, proj_single_of_ne (Ne.symm h)]

theorem sum : ∑ a, w.cut p q a ≫ w.incl p q a = 𝟙 _ := by
  refine testNat_ext fun r => Map.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (isSlot_winπ G (Obj.eval r) q).surjective x
  have h : ∑ a, w.insertMap a r (proj a (w.map r x)) = x := (w.bijective r).1 (by
    simp [map_insert, basis, sum_single])
  rw [← testNatAdd_apply, map_sum]
  simp [Map.sum_apply, testNat_comp, cut_winπ, incl_winπ, ← map_sum, h]

def parts : Parts (fun _ : s => QSlot F ps) (QSlot G ps) where
  ι := w.incl p q
  π := w.cut p q
  ι_π _ := by rw [incl_cut, _root_.ite_eq_left rfl]
  ι_π_ne he := by rw [incl_cut, _root_.ite_eq_right he]
  sum_id := ⟨_, w.sum p q⟩

theorem res_cut (hp : Restr F ps qs) (hq : Restr G ps qs) (a) :
    QSlot.res G _ _ hq ≫ w.cut (p.res hp) (q.res hq) a =
      w.cut p q a ≫ QSlot.res F _ _ hp := by
  apply NatTrans.ext
  funext x
  exact (ofTestTowerSat _ (w.degree_project a)).res_slot q p hq hp x x (by simp)

omit [Finite I] in
private theorem eval_act (r : TestAb P) (x) :
    testNat (u.act i p x) (Obj.eval r) =
      (test_isSlot F (Obj.eval r) ps).eval (testSlot_complete _ _ p) (((u.eval r).desk i).act x) :=
  (eval_testTower _ _ p (u.op i x)).symm

theorem act_cut (j : I) (pj : Live F [N.c j] ps) (qj : Live G [N.c j] ps) (x a) :
    v.act j qj x ≫ w.cut p q a = w.cut p q a ≫ u.act j pj x := by
  obtain ⟨m,hp,hq⟩ := pj.exists_common_level qj
  refine testNat_ext fun r => Map.ext fun z => ?_
  rw [testNat_comp, testNat_comp, Map.comp_apply, Map.comp_apply]
  rw [eval_act, eval_act]
  have bp : Killed (QSlot F ps) (m • N.c j) := hp _ (by simp [QSlot.level])
  have bq : Killed (QSlot G ps) (m • N.c j) := hq _ (by simp [QSlot.level])
  exact (w.cross r a j x).eval (test_isSlot G (Obj.eval r) _) (test_isSlot F (Obj.eval r) _)
    (testSlot_complete _ _ q) (testSlot_complete _ _ p)
    (test_shift_zero _ _ _ bq) (test_shift_zero _ _ _ bp) _ (w.cut_winπ p q a r) z

omit [Finite I] in
private theorem act_winπ (r : TestAb P) (x y) :
    testNat (u.act i p x) (Obj.eval r) (winπ F _ p y) =
      winπ F (Obj.eval r) p (((u.eval r).desk i).act x y) :=
  (winπ_testTower F _ p (u.op i x) y).symm

private theorem out_winπ (r b y) :
    testMap ((η.out k hk b).qslot ps) (Obj.eval r) (winπ G _ q y) =
      winπ F (Obj.eval r) p (proj b (η.evalOut hk r i y)) :=
  (winπ_map _ q p _ _).symm

omit [Finite I] in
private theorem test_relax (f : G ⟶ F) (c : Cut T) (r) :
    testMap ((Sat.ofNat f).relax c.2) (Obj.eval r) =
      ((test F (Obj.eval r)).shift c).comp (testNat f (Obj.eval r)) := by
  rw [testMap_relax, testMap_ofNat, show Cut.ofLE c.2 = c from Subtype.ext (by simp)]

include w in
def toStrip : η.Strip i where
  parts _ := w.parts
  act_π := w.act_cut
  res_π := w.res_cut
  ι_out {ps} p q k hk a b x m e := by
    refine testMap_ext fun r => Map.ext fun z => ?_
    obtain ⟨z,rfl⟩ := (isSlot_winπ F (Obj.eval r) p).surjective z
    change testMap (((_ : Sat _ _ _).prepend (w.incl p q a)).append _) _ _ = _
    rw [testMap_append, testMap_prepend, Map.comp_apply, Map.comp_apply, incl_winπ,
      out_winπ hk p, test_relax, Map.comp_apply, act_winπ, act_winπ, ← (winπ F _ p).map_shift]
    have h := w.writes hk r (w.insertMap a r z)
    rw [map_insert] at h
    rw [h.single b x m e]
  π_eq {ps} p q k hk a x m e := by
    refine testMap_ext fun r => Map.ext fun z => ?_
    obtain ⟨z,rfl⟩ := (isSlot_winπ G (Obj.eval r) q).surjective z
    change testMap ((Sat.ofNat (w.cut p q a ≫ _)).relax _) _ _ = _
    rw [test_relax, testNat_comp, Map.comp_apply, Map.comp_apply, cut_winπ, act_winπ,
      ← (winπ F _ p).map_shift, (w.writes hk r z).read a x m e, map_sum,
      ← testMapAdd_apply, map_sum, Map.sum_apply]
    exact Finset.sum_congr rfl fun b _ => by
      rw [testMapAdd_apply, testMap_append, Map.comp_apply, out_winπ hk p, act_winπ]
  back_π {ps} p q l hl a b x m e := by
    refine testMap_ext fun r => Map.ext fun z => ?_
    obtain ⟨z,rfl⟩ := (isSlot_winπ F (Obj.eval r) p).surjective z
    change testMap ((_ : Sat _ _ _).append (w.cut p q b ≫ _)) _ _ = _
    rw [test_relax, testMap_append, testNat_comp, Map.comp_apply, Map.comp_apply,
      Map.comp_apply, ← winπ_map _ p q, cut_winπ, act_winπ, act_winπ, ← (winπ F _ p).map_shift,
      (w.reverse hl r a z).single b x m e]

end Whites
end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
