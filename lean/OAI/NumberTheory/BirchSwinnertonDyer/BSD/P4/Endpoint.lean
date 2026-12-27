module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Release
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole

/-!
# Archived endpoint lines

In tier zero of a fleet we keep the entire residual quotient:
exactly, we use the arithmetic endpoint objects, archived.
There are two versions of residuals on a full star, which might not
be the same projector:

* static wheel weight, split through the archived endpoint;
* residual of the rope system, giving the paired recurrence.

Even if the paddle used for computing the wheel weight were made
available as a label of the fleet, the bridge's chosen words may
of course use other labels for removal.

The insertions are common, being at fixed center, so in the image
of the centerwise arithmetic arrows. Thus the rope residual is
fixed by precomposing with the wheel weight: one minus this weight
maps into insertion images, which the residual kills. This suffices
to use the lines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Depth P2 P3.Vol Wide Shore Rope

/-- Additive version of weight_post.
The only postcompositions needed are with insertion. -/
lemma Wheel.weight_via {C : Type*} [Category* C] [Preadditive C]
    {D : Type*} [AddCommGroup D] (X : Wheel C) {a : Petal}
    (f : (X.obj a ⟶ X.obj a) →+ D)
    (h : ∀ {b j} (e : Petal.Add b a j) (m), f (m ≫ X.ins e) = 0) :
    f (X.weight a) = f (𝟙 _) := by
  suffices ∀ l, (∀ i ∈ l, i ∈ a.leaves) → f (X.spool a l) = f (𝟙 _) from
    this _ (fun _ => Finset.mem_toList.mp)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro hl
    rw [spool_cons, Preadditive.comp_sub, Category.comp_id,
      X.tap_eq (Petal.add (hl i (by simp))), ← Category.assoc, map_sub, h, sub_zero]
    exact ih (fun j hj => hl j (by simp [hj]))

namespace OpenPort
variable {R : Realization} (S : Finset Nat.Primes)
    {X Y Z : Calm R}

/-- Fixed-cutoff Y, made static in the PM category. -/
@[instance_reducible]
def flash (S : Finset Nat.Primes) (X : Calm R) : WetCat R :=
  (mist R).obj (archY X.toShore (opens S) 0 (arch_mem_opens S))

def flashMap (f : X ⟶ Y) : flash S X ⟶ flash S Y :=
  (mist R).map (litYMap (opens S) 0 0 (arch_mem_opens S) (f.sea 0))

lemma flashMap_id (X : Calm R) : flashMap S (𝟙 X) = 𝟙 _ := by
  rw [flashMap,Calm.id_sea,litYMap_id]
  exact (mist R).map_id _

lemma flashMap_add (f g : X ⟶ Y) :
    flashMap S (f + g) = flashMap S f + flashMap S g := by
  rw [flashMap,Calm.add_sea,litYMap_add,Functor.map_add]; rfl

def flashAdd : (X ⟶ Y) →+ (flash S X ⟶ flash S Y) :=
  AddMonoidHom.mk' (flashMap S) (flashMap_add S)

lemma flashMap_zero : flashMap S (0 : X ⟶ Y) = 0 :=
  map_zero (flashAdd S)

lemma flashMap_sum {I : Type*} (t : Finset I) (f : I → (X ⟶ Y)) :
    flashMap S (∑ i ∈ t, f i) = ∑ i ∈ t, flashMap S (f i) :=
  map_sum (flashAdd S) f t

variable {S}

lemma flashMap_comp {g : Y ⟶ Z} (hg : g.carry.In S) (f : X ⟶ Y) :
    flashMap S (f ≫ g) = flashMap S f ≫ flashMap S g := by
  rw [flashMap,Calm.comp_sea, ← litYMap_comp _ (hg.free.atRep (g.rep _)),
    Functor.map_comp]
  rfl

variable (S)

lemma archY_flash (y : Good Y.toShore) (f : X ⟶ Y) :
    (mist R).map (archYMap (opens S) 0 0 (arch_mem_opens S) f.carry) =
      flashMap S f := by
  rw [archY_eq _ _ _ _ y (f.rep 0)]; rfl

variable {B : Basin}

namespace Cove
variable (c : Cove B)

lemma pmYCoeff_flash {U V : Entries c.S} (f : U ⟶ V) (a : c.Test) :
    (c.pmYCoeff f).app a = flashMap c.S (B.cCoeff f.hom (c.bay a)) :=
  archY_flash _ (c.good V.obj a) _

lemma pmY_arr_flash (U : Entries c.S) {a b : c.Test} (h : a ≤ b)
    (e : a.center = b.center) :
    (c.pmY U).arr h =
      flashMap c.S (B.cArr U.obj (a := c.bay a) (b := c.bay b) h e) := by
  refine ((c.keepY U).twist_arr_same h e).trans ?_
  change (mist B.R).map
    (archYMap _ _ _ _ ((B.pond U.obj).arr (a := c.bay a) (b := c.bay b) h)) = _
  rw [B.pond_arr_fixed U.obj _ e]
  exact archY_flash _ (c.good U.obj b) _

end Cove

namespace Fleet
variable (F : Fleet B) (U : Entries F.S)

@[instance_reducible]
def sys : Sys F.P (WetCat B.R) :=
  F.bridge.sys (F.cove.pmY U)

lemma laws : (F.sys U).Laws := F.valid (F.cove.pmY_laws U)

lemma split : (F.sys U).toSlice.Split :=
  (F.cove.pmY_split U).rename _

@[instance_reducible]
def lane (n : ℤ) : WetCat B.R :=
  flash F.S (B.hub F.d U.obj n)

@[instance_reducible]
def lines : Lines (F.sys U) (F.lane U) where
  give _ i := flashMap F.S (B.give F.d U.obj i)
  take _ i := flashMap F.S (B.take F.d U.obj i)

lemma arr_insert {a b : Petal} {j} (e : a.Add b j) :
    (F.sys U).arr (e.graft F.P).le =
      flashMap F.S (B.insertLeaf F.d U.obj e) :=
  F.cove.pmY_arr_flash U ((e.graft F.P).rename F.route).le
    ((e.graft F.P).rename F.route).center.symm

lemma take_in {n} (i : Center n) : (B.take F.d U.obj i).carry.In F.S := by
  apply (B.fits_take F.d U.obj i).carry_in
  intro p _
  simp [Design.bill]

lemma residual_insert {n} (i : Center n) {a j} (e : Petal.Add a (.cell n i) j) :
    flashMap F.S (B.insertLeaf F.d U.obj e) ≫ (F.sys U).residual 0 n i = 0 :=
  (congrArg (· ≫ (F.sys U).residual 0 n i) (F.arr_insert U e).symm).trans
    ((F.laws U).insert_residual (e.rem F.P))

lemma residual_weight (n : ℤ) (i : Center n) (v) :
    flashMap F.S (B.weight F.d U.obj v (.cell n i)) ≫ (F.sys U).residual 0 n i =
      (F.sys U).residual 0 n i := by
  let X := B.spur F.d U.obj 0 i
  let r : flash F.S X ⟶ flash F.S X := (F.sys U).residual 0 n i
  change flashMap F.S _ ≫ r = r
  refine Eq.trans (b := flashMap F.S (𝟙 X) ≫ r) ?_ (by rw [flashMap_id, Category.id_comp])
  refine (B.wheel F.d U.obj v).weight_via (a := .cell n i)
    ((Preadditive.rightComp _ r).comp (flashAdd F.S)) ?_
  intro a j e m
  change flashMap F.S (m ≫ B.insertLeaf F.d U.obj e) ≫ r = 0
  have z : flashMap F.S (B.insertLeaf F.d U.obj e) ≫ r = 0 :=
    F.residual_insert U i e
  rw [flashMap_comp (B.fits_insert F.d U.obj e).strict_in,Category.assoc,z,Limits.comp_zero]

lemma full : (F.lines U).Full where
  total n := by
    have h := congrArg (flashMap F.S) (B.take_total F.d U.obj n)
    rw [flashMap_sum,flashMap_id] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    exact fun i _ => (flashMap_comp (B.fits_give F.d U.obj i).strict_in _).symm
  off {_ i j} ne := by
    have h := congrArg (flashMap F.S) (B.give_take_ne F.d U.obj ne)
    rw [flashMap_comp (F.take_in U j),flashMap_zero] at h
    exact h
  diag n i := by
    rw [← Category.assoc]
    have h := congrArg (flashMap F.S) (B.give_take F.d U.obj i)
    rw [flashMap_comp (F.take_in U i)] at h
    exact (congrArg (· ≫ (F.sys U).residual 0 n i) h).trans (F.residual_weight U n i _)

lemma misses {n} {i : Center n} {a : Petal} {j}
    (e : a.Add (.cell n i) j) :
    (F.sys U).arr (e.graft F.P).le ≫ (F.lines U).give n i = 0 := by
  rw [F.arr_insert U e]
  have h := congrArg (flashMap F.S) (B.insert_give F.d U.obj e)
  rw [flashMap_comp (B.fits_give _ _ _).strict_in,flashMap_zero] at h
  exact h

variable {U} {V W : Entries F.S}

abbrev coeff (f : U ⟶ V) : F.sys U ⟶ F.sys V :=
  F.bridge.hom (F.cove.pmYCoeff f)

lemma coeff_cell (f : U ⟶ V) {n} (i : Center n) :
    (F.coeff f).app (F.P.cell 0 n i) = flashMap F.S (B.spurCoeff F.d f.hom 0 i) :=
  F.cove.pmYCoeff_flash f (F.cell 0 n i)

def laneCoeff (f : U ⟶ V) (n : ℤ) : F.lane U n ⟶ F.lane V n :=
  flashMap F.S (B.hubCoeff F.d f.hom n)

lemma laneCoeff_id (U) (n) : F.laneCoeff (𝟙 U) n = 𝟙 _ :=
  (congrArg (flashMap F.S) (B.hubCoeff_id F.d U.obj n)).trans (flashMap_id ..)

lemma laneCoeff_comp (f : U ⟶ V) (g : V ⟶ W) (n) :
    F.laneCoeff (f ≫ g) n = F.laneCoeff f n ≫ F.laneCoeff g n :=
  (congrArg (flashMap F.S) (B.hubCoeff_comp F.d f.hom g.hom n)).trans
    (flashMap_comp (B.fits_hubCoeff F.d g.hom n).strict_in _)

lemma laneCoeff_add (f g : U ⟶ V) (n) :
    F.laneCoeff (f + g) n = F.laneCoeff f n + F.laneCoeff g n :=
  (congrArg (flashMap F.S) (B.hubCoeff_add F.d f.hom g.hom n)).trans (flashMap_add ..)

lemma inter (f : U ⟶ V) :
    (F.lines U).Inter (F.lines V) (F.coeff f) (F.laneCoeff f) where
  give n i := by
    rw [coeff_cell]
    have h := congrArg (flashMap F.S) (B.give_coeff F.d f.hom i)
    rw [flashMap_comp (B.fits_hubCoeff F.d f.hom n).strict_in,
        flashMap_comp (B.fits_give F.d _ i).strict_in] at h
    exact h
  take n i := by
    rw [coeff_cell]
    have h := congrArg (flashMap F.S) (B.coeff_take F.d f.hom i)
    have c : (B.spurCoeff F.d f.hom 0 i).carry.In F.S :=
      (B.fits_cCoeff f.hom _).strict_in
    rw [flashMap_comp (F.take_in _ i),flashMap_comp c] at h
    exact h.symm

end Fleet
end OpenPort
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
