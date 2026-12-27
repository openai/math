module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bottom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Slice

/-!
# Cohomology in one degree
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X Y : Land} {A B C : Box X} {i j k n : ℤ}
  {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}

/-- One cohomology sheaf as a degree-zero box. -/
abbrev Hi (A : Box X) (i : ℤ) : Box X := A.H.slice i

theorem Hi_stalk (x) : (A.Hi i).stalk x = DG.single ((A.stalk x).Hi i) := rfl
theorem pull_Hi (p : Y ⟶ X) : pull p (A.Hi i) = (pull p A).Hi i := rfl

theorem rawSingle_Hi (A : Box X) (i : ℤ) : (A.Hi i).RawSingle 0 :=
  A.H.rawSingle_slice i

theorem single_Hi (A : Box X) (i : ℤ) : (A.Hi i).Single 0 :=
  (A.rawSingle_Hi i).derived

theorem zeroD_Hi (A : Box X) (i : ℤ) : (A.Hi i).RawZeroD :=
  (A.rawSingle_Hi i).zeroD

def HiMap (i j : ℤ) : (A ⟶ B) →+ (A.Hi i).raw (B.Hi j) :=
  (sliceMap i j).comp Hmap

theorem closed_HiMap (i j) (f : A ⟶ B) : (HiMap i j f).Closed 0 :=
  closed_sliceMap ..

theorem val_HiMap (df : Deg n f) (e : i+n=j) (x a) :
    (HiMap i j f x a).val = Hmap f x a.val :=
  val_sliceMap df.deg_Hmap e x a

@[simp] theorem HiMap_id : HiMap i i (𝟙 A) = rid (A.Hi i) := by simp [HiMap]

theorem HiMap_comp (df : Deg n f) (e : i+n=j) :
    HiMap i k (f ≫ g) = (HiMap j k g).comp (HiMap i j f) := by
  simp only [HiMap,AddMonoidHom.comp_apply,Hmap_comp]
  exact sliceMap_comp_right df.deg_Hmap e

theorem HiMap_comp' (dg : Deg n g) (e : j+n=k) :
    HiMap i k (f ≫ g) = (HiMap j k g).comp (HiMap i j f) := by
  simp only [HiMap,AddMonoidHom.comp_apply,Hmap_comp]
  exact sliceMap_comp_left dg.deg_Hmap e

theorem HiMap_pb (p : Y ⟶ X) : HiMap i j (pb p f) = rp p (HiMap i j f) := by
  simp only [HiMap,AddMonoidHom.comp_apply,Hmap_pb]; rfl

theorem bij_HiMap (df : Deg n f) (e : i+n=j) [IsIso f] : (HiMap i j f).Bij :=
  (bij_Hmap f).slice df.deg_Hmap e

theorem Exact.hi {m} (s : Exact f g) (df : Deg n f) (dg : Deg m g)
    (e : i+n=j) (e' : j+m=k) :
    (HiMap i j f).Exact (HiMap j k g) :=
  (s.hmap df).slice df.deg_Hmap dg.deg_Hmap e e'

theorem Cut.hi (s : Cut i f g h) (n) : (HiMap n n f).SES (HiMap n n g) :=
  s.ses.slice _

theorem vanishes_iff_Hi : A.Vanishes i ↔ ∀ x, Subsingleton ((A.Hi i).stalk x) := by
  constructor
  · intro h x
    exact ⟨fun a b ↦ Subtype.ext ((h x a.prop).trans (h x b.prop).symm)⟩
  · intro h x a d
    exact congrArg Subtype.val ((h x).allEq (⟨a,d⟩ : (A.Hi i).stalk x) 0)

theorem Cut.bijL (s : Cut i f g h) (e : n ≤ i) : (HiMap n n f).Bij := by
  refine (s.hi n).monic.bij (fun x a ↦ ((s.hi n).exact x a).mp ?_)
  exact (vanishes_iff_Hi.mp (s.boundR.vanishes (by omega)) x).allEq _ _

theorem Cut.bijR (s : Cut i f g h) (e : i < n) : (HiMap n n g).Bij := by
  intro x
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (s.hi n).epic x⟩
  intro a z
  obtain ⟨b,rfl⟩ := ((s.hi n).exact x a).mp z
  rw [(vanishes_iff_Hi.mp (s.boundL.vanishes e) x).allEq b 0,map_zero]

/-! ## Extreme maps -/

namespace LE

variable (a : A.LE i)

/-- The canonical top projection in the derived category. -/
def toHi (a : A.LE i) : A ⟶ A.Hi i :=
  a.realize (A.single_Hi i).ge ((A.zeroD_Hi i).classIso.comp (A.H.sliceProj i))

theorem deg_toHi : Deg (-i) a.toHi :=
  (a.deg_realize (A.single_Hi i).ge _).cast (zero_sub _)

theorem Hmap_toHi :
    Hmap a.toHi = (A.zeroD_Hi i).classIso.comp (A.H.sliceProj i) := by
  rw [toHi,Hmap_realize,zero_sub]
  exact ((A.zeroD_Hi i).closed_classIso.comp_left
    (A.zeroD_H.closed_sliceProj i)).deg

@[reassoc] theorem toHi_nat (b : B.LE j) (df : Deg k f) (e : i+k=j) :
    f ≫ b.toHi = a.toHi ≫ dcl (HiMap i j f) := by
  apply ((df.comp b.deg_toHi).cast (show k + -j = -i by omega)).ext_Hmap
    (a.deg_toHi.compR (closed_HiMap ..).deg_dcl) a (B.single_Hi j).ge (by omega)
  rw [Hmap_comp,Hmap_comp,Hmap_toHi,Hmap_toHi,← raw.comp_assoc (Hmap (dcl _)),
    (A.zeroD_Hi i).Hmap_dcl_classIso (B.zeroD_Hi j),raw.comp_assoc,raw.comp_assoc]
  exact congrArg _ (sliceMap_sliceProj df.deg_Hmap e).symm

theorem pb_toHi (p : Y ⟶ X) : pb p a.toHi = (a.pull p).toHi := by
  apply (a.deg_toHi.pb p).ext_Hmap (a.pull p).deg_toHi
    (a.pull p) ((Box.pull p A).single_Hi i).ge (by omega)
  rw [Hmap_pb, Hmap_toHi]
  exact ((a.pull p).Hmap_toHi).symm

end LE

namespace GE

variable (a : A.GE i)

/-- The canonical bottom inclusion in the derived category. -/
def fromHi (a : A.GE i) : A.Hi i ⟶ A :=
  (A.single_Hi i).le.realize a ((A.H.sliceIn i).comp (A.zeroD_Hi i).unclass)

theorem deg_fromHi : Deg i a.fromHi :=
  ((A.single_Hi i).le.deg_realize a _).cast (sub_zero _)

theorem Hmap_fromHi :
    Hmap a.fromHi = (A.H.sliceIn i).comp (A.zeroD_Hi i).unclass := by
  rw [fromHi,LE.Hmap_realize,sub_zero]
  exact ((A.zeroD_H.closed_sliceIn i).comp_right
    (A.zeroD_Hi i).closed_unclass).deg

@[reassoc] theorem fromHi_nat (b : B.GE j) (df : Deg k f) (e : i+k=j) :
    a.fromHi ≫ f = dcl (HiMap i j f) ≫ b.fromHi := by
  apply ((a.deg_fromHi.comp df).cast e).ext_Hmap
    ((closed_HiMap ..).deg_dcl.compL b.deg_fromHi) (A.single_Hi i).le b (by omega)
  rw [Hmap_comp,Hmap_comp,Hmap_fromHi,Hmap_fromHi,raw.comp_assoc,
    (A.zeroD_Hi i).unclass_Hmap_dcl (B.zeroD_Hi j),← raw.comp_assoc,← raw.comp_assoc]
  exact congrArg (fun u : (A.Hi i).raw B.H ↦ u.comp (A.zeroD_Hi i).unclass)
    (sliceIn_sliceMap df.deg_Hmap e).symm

theorem pb_fromHi (p : Y ⟶ X) : pb p a.fromHi = (a.pull p).fromHi := by
  apply (a.deg_fromHi.pb p).ext_Hmap (a.pull p).deg_fromHi
    ((Box.pull p A).single_Hi i).le (a.pull p) (by omega)
  rw [Hmap_pb, Hmap_fromHi]
  exact ((a.pull p).Hmap_fromHi).symm

end GE

namespace Single
variable (a : A.Single i)

@[reassoc] theorem to_fromHi : a.le.toHi ≫ a.ge.fromHi = 𝟙 A := by
  apply ((a.le.deg_toHi.comp a.ge.deg_fromHi).cast (neg_add_cancel i)).ext_Hmap
    (deg_id _) a.le a.ge (by omega)
  rw [Hmap_comp,LE.Hmap_toHi,GE.Hmap_fromHi,Hmap_id, raw.comp_assoc,
    ← raw.comp_assoc (A.zeroD_Hi i).unclass,
    (A.zeroD_Hi i).unclass_comp_classIso,raw.rid_comp,sliceIn_sliceProj]
  exact singlepart_rid.mpr a.raw

@[reassoc] theorem from_toHi : a.ge.fromHi ≫ a.le.toHi = 𝟙 (A.Hi i) := by
  apply ((a.ge.deg_fromHi.comp a.le.deg_toHi).cast (add_neg_cancel i)).ext_Hmap
    (deg_id _) (A.single_Hi i).le (A.single_Hi i).ge (by omega)
  rw [Hmap_comp,LE.Hmap_toHi,GE.Hmap_fromHi,Hmap_id, raw.comp_assoc,
    ← raw.comp_assoc (A.H.sliceProj i),sliceProj_sliceIn,raw.rid_comp,
    (A.zeroD_Hi i).classIso_comp_unclass]

theorem iso_toHi : IsIso a.le.toHi :=
  ⟨_, a.to_fromHi, a.from_toHi⟩

theorem iso_fromHi : IsIso a.ge.fromHi :=
  ⟨_, a.from_toHi, a.to_fromHi⟩

end Single

theorem Hmap_extreme (a : A.LE i) (b : B.GE j) (u : (A.Hi i).raw (B.Hi j)) :
    Hmap (a.toHi ≫ dcl u ≫ b.fromHi) = (B.H.sliceIn j).comp (u.comp (A.H.sliceProj i)) := by
  rw [Hmap_comp,Hmap_comp,LE.Hmap_toHi,GE.Hmap_fromHi,raw.comp_assoc,raw.comp_assoc,
    ← raw.comp_assoc (Hmap (dcl u)), (A.zeroD_Hi i).Hmap_dcl_classIso (B.zeroD_Hi j),
    raw.comp_assoc, ← raw.comp_assoc (B.zeroD_Hi j).unclass,
    (B.zeroD_Hi j).unclass_comp_classIso,raw.rid_comp]

theorem HiMap_extreme (a : A.LE i) (b : B.GE j) (u : (A.Hi i).raw (B.Hi j)) :
    HiMap i j (a.toHi ≫ dcl u ≫ b.fromHi) = u := by
  simp only [HiMap,AddMonoidHom.comp_apply,Hmap_extreme]
  change (B.H.sliceProj j).comp (RawMap.comp _ (A.H.sliceIn i)) = _
  rw [raw.comp_assoc,raw.comp_assoc,sliceProj_sliceIn,raw.comp_rid,← raw.comp_assoc,
    sliceProj_sliceIn,raw.rid_comp]

@[reassoc] theorem Deg.extreme_HiMap (df : Deg k f) (a : A.LE i) (b : B.GE j) (e : i+k=j) :
    a.toHi ≫ dcl (HiMap i j f) ≫ b.fromHi = f := by
  apply ((a.deg_toHi.comp ((closed_HiMap ..).deg_dcl.compL b.deg_fromHi)).cast
    (show -i+j=k by omega)).ext_Hmap df a b e.le
  rw [Hmap_extreme]
  exact raw.ext' (raw_top_bottom df.deg_Hmap a.raw b.raw e.le)

theorem Deg.ext_HiMap {f' : A ⟶ B} (df : Deg k f) (df' : Deg k f')
    (a : A.LE i) (b : B.GE j) (e : i+k=j) (p : HiMap i j f = HiMap i j f') :
    f = f' := by
  rw [← df.extreme_HiMap a b e,p,df'.extreme_HiMap a b e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
