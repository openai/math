module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.ArchBuoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

/-!
# Static star systems at open ports

On arithmetic objects satisfying the cutoff property,
there are additive archival realization functors on the
Laurent spaces, and—adding finite-pole conditions—on Y.
They give static star systems on each cove,
on actual cutoff-zero Laurent and Y objects.
Everything takes place over the reals.

In particular these systems have split shrinking.
Also, the β maps intertwine with the archimedean Laurent
system of the shadow template.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Depth P2 P3.Vol Log Wide Shore
local notation "Places" => Place ℚ

lemma arch_mem_opens (S : Finset Nat.Primes) : arch ∈ opens S :=
  infinite_mem_opens ..

lemma Shore.Hom.In.free {R : Realization} {S : Finset Nat.Primes}
    {X Y : Shore R} {f : X ⟶ Y} (h : f.In S) :
    f.Free (opens S) 0 0 := by
  rw [Shore.Hom.free_zero_iff,show {p : Nat.Primes | Place.finite p ∈ opens S} =
    (S : Set Nat.Primes) from Set.ext fun p => finite_mem_opens p]
  exact h

namespace OpenPort

variable (R : Realization) (S : Finset Nat.Primes)

abbrev StaticCat := PropCat (Ban ℝ R.P.up)

abbrev SoundShore := OnObj (fun X : Shore R => Good X)
abbrev SoundAt := OnObj (fun X : Restrict R S => Good X.toShore)

@[instance_reducible]
def unrestrict : SoundAt R S ⥤ SoundShore R :=
  OnObj.lift _ (OnObj.forget _ ⋙ Restrict.forget R S) (fun X => X.property)

instance : (unrestrict R S).Additive where map_add := rfl

@[instance_reducible]
def archLFun (v : Places) : SoundShore R ⥤ StaticCat R where
  obj X := archL X.obj v
  map f := archLMap v (OnObj.hom f)
  map_id X := archLMap_id v X.property
  map_comp {_ Y _} f g := archLMap_comp v Y.property (OnObj.hom f) (OnObj.hom g)

instance (v) : (archLFun R v).Additive where
  map_add {_ _ f g} := archLMap_add v (OnObj.hom f) (OnObj.hom g)

@[instance_reducible]
def archYFun : SoundAt R S ⥤ StaticCat R where
  obj X := archY X.obj.toShore (opens S) 0 (arch_mem_opens S)
  map f := archYMap (opens S) 0 0 (arch_mem_opens S) (OnObj.hom f).under
  map_id X := archYMap_id _ _ _ X.property
  map_comp {_ Y _} f g :=
    archYMap_comp _ Y.property (OnObj.hom g).mem.free _ (OnObj.hom f).under

instance : (archYFun R S).Additive where
  map_add {_ _ f g} := archYMap_add _ _ _ _ (OnObj.hom f).under (OnObj.hom g).under

@[instance_reducible]
def archProjNat (v : opens S) : unrestrict R S ⋙ archLFun R v ⟶ archYFun R S where
  app X := archProj X.obj.toShore (opens S) 0 (arch_mem_opens S) v
  naturality _ _ f := (archProj_map _ (OnObj.hom f).mem.free v).symm

variable {R} {X Y : Shore R} {f : X ⟶ Y}

lemma archL_split (y : Good Y) (h : f.Crest) (v) :
    IsSplitEpi (archLMap v f) := by
  rw [archL_eq _ y (h.reaches 0).spec]
  have := h.localMap 0 v
  unfold litLMap
  infer_instance

lemma archY_split (y : Good Y) (h : f.Crest) (s : Finset Places) (a) (hs : arch ∈ s) :
    IsSplitEpi (archYMap s a a hs f) := by
  rw [archY_eq _ _ _ _ y (h.reaches 0).spec]
  have := h.actY 0 s a hs
  unfold litYMap
  infer_instance

end OpenPort

namespace Context

variable (C : Context) {M : Type}

instance : C.ponds.Additive where
  map_add := Pond.hom_ext fun a => C.pondCoeff_add _ _ a

instance (h : ℝ) (p : M → Paddle C.R.b) : (C.beaches h p).Additive where
  map_add := Pond.hom_ext fun a => C.pondCoeff_add _ _ (C.bay a)

instance {h : ℝ} (p : M → Paddle C.R.b) {S : Set Nat.Primes} (sp : Spaced h S)
    (ok : ∀ m, (p m).Allowed S) : (C.shortPonds p sp ok).Additive where
  map_add := Pond.hom_ext fun a => Restrict.ext (C.pondCoeff_add _ _ (C.bay a))

end Context

namespace OpenPort.Cove

variable {B : Basin} (c : Cove B)

abbrev bay (a : c.Test) : B.Coast := B.bay a

/-- Step as an unrestricted, fully labelled pond step. -/
def edge {a b : c.Test} (e : c.Step a b) :
    Pond.Step B.stars.Valid B.oars (c.bay a) (c.bay b) :=
  (e.relabel c.paddle).restrict c.domain_le

abbrev Systems (D : Type*) [Category* D] := Pond c.domain c.W D

@[instance_reducible]
def bares : Primary ⥤ c.Systems (Shore B.R) :=
  B.beaches c.h c.paddle

instance : c.bares.Additive :=
  show (B.beaches c.h c.paddle).Additive from inferInstance

abbrev bare (Y : Primary) := c.bares.obj Y

@[instance_reducible]
def bounds : Entries c.S ⥤ c.Systems (Restrict B.R c.S) :=
  B.shortPonds c.paddle c.spaced c.allowed

instance : c.bounds.Additive :=
  show (B.shortPonds c.paddle c.spaced c.allowed).Additive from inferInstance

abbrev bound (Y : Entries c.S) := c.bounds.obj Y

variable {a b : c.Test}

lemma bare_step (Y) (e : c.Step a b) :
    (c.bare Y).step e = (B.pond Y).step (c.edge e) := by cases e <;> rfl

lemma bound_step (Y) (e : c.Step a b) :
    ((c.bound Y).step e).under = (c.bare Y.obj).step e :=
  B.shortPond_step c.paddle c.spaced c.allowed Y.property e

lemma good (Y : Primary) (a : c.Test) : Good ((c.bare Y).obj a) :=
  B.good_buoy Y (c.bay a)

lemma crest (Y : Primary) (h : a.Shrink b) : ((c.bare Y).arr h.le).Crest :=
  B.pond_crest Y (h.incl c.domain_le)

@[instance_reducible]
def sounds : Primary ⥤ c.Systems (SoundShore B.R) :=
  Pond.liftFullFunctor _ c.bares c.good

instance : c.sounds.Additive := by unfold sounds; infer_instance

abbrev sound (Y : Primary) := c.sounds.obj Y

@[instance_reducible]
def soundAts : Entries c.S ⥤ c.Systems (SoundAt B.R c.S) :=
  Pond.liftFullFunctor _ c.bounds (fun Y => c.good Y.obj)

instance : c.soundAts.Additive := by unfold soundAts; infer_instance

abbrev soundAt (Y : Entries c.S) := c.soundAts.obj Y

lemma sound_laws (Y) : (c.sound Y).Laws :=
  (B.beach_laws c.paddle).liftFull ..

lemma soundAt_laws (Y) : (c.soundAt Y).Laws :=
  (B.shortPond_laws c.paddle c.spaced c.allowed Y.property).liftFull ..

lemma sound_step (Y) (e : c.Step a b) :
    OnObj.hom ((c.sound Y).step e) = (c.bare Y).step e :=
  Pond.liftFull_step ..

lemma soundAt_step (Y) (e : c.Step a b) :
    (OnObj.hom ((c.soundAt Y).step e)).under = (c.bare Y.obj).step e := by
  cases e <;> rfl

@[instance_reducible]
def pondLs (v : Places) : Primary ⥤ c.Systems (StaticCat B.R) :=
  c.sounds ⋙ Pond.post _ _ (archLFun B.R v)

instance (v) : (c.pondLs v).Additive := by unfold pondLs; infer_instance

@[instance_reducible]
def pondYs : Entries c.S ⥤ c.Systems (StaticCat B.R) :=
  c.soundAts ⋙ Pond.post _ _ (archYFun B.R c.S)

instance : c.pondYs.Additive := by unfold pondYs; infer_instance

/-- The static archival Laurent system. -/
@[instance_reducible]
def pondL (Y : Primary) (v : Places) := (c.pondLs v).obj Y

/-- The static archival Y system. -/
@[instance_reducible]
def pondY (Y : Entries c.S) := c.pondYs.obj Y

lemma pondL_laws (Y v) : (c.pondL Y v).Laws :=
  (c.sound_laws Y).map _

lemma pondY_laws (Y) : (c.pondY Y).Laws :=
  (c.soundAt_laws Y).map _

lemma pondL_step (Y v) (e : c.Step a b) :
    (c.pondL Y v).step e = archLMap v ((c.bare Y).step e) := by cases e <;> rfl

lemma pondY_step (Y) (e : c.Step a b) :
    (c.pondY Y).step e =
    archYMap (opens c.S) 0 0 (arch_mem_opens _) ((c.bare Y.obj).step e) := by cases e <;> rfl

lemma pondL_split (Y v) : (c.pondL Y v).toSlice.Split :=
  fun _ _ h => archL_split (c.good Y _) (c.crest Y h) v

lemma pondY_split (Y) : (c.pondY Y).toSlice.Split :=
  fun _ _ h => archY_split (c.good Y.obj _) (c.crest Y.obj h) _ _ _

abbrev pondLCoeff (v) {Y Z : Primary} (f : Y ⟶ Z) : c.pondL Y v ⟶ c.pondL Z v :=
  (c.pondLs v).map f

abbrev pondYCoeff {Y Z : Entries c.S} (f : Y ⟶ Z) : c.pondY Y ⟶ c.pondY Z :=
  c.pondYs.map f

@[instance_reducible]
def pondProj (Y : Entries c.S) (v : opens c.S) : c.pondL Y.obj v ⟶ c.pondY Y :=
  Pond.Hom.ofNat (c.soundAt Y) (archProjNat _ _ v)

@[reassoc]
lemma pondProj_natural (v : opens c.S) {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pondLCoeff v f.hom ≫ c.pondProj Z v =
    c.pondProj Y v ≫ c.pondYCoeff f :=
  (Pond.postNat _ _ (archProjNat _ _ v)).naturality (c.soundAts.map f)

/-- Shadow operation at the infinite place equals the realized
Betti operation. -/
lemma pondL_shadow (Y : Primary) (e : c.Step a b) :
    (c.pondL Y.shadow arch).step e =
      archBettiMap ((c.bare Y).step e) := by
  rw [pondL_step,bare_step,bare_step]
  have h := B.shadow_reaches Y (c.edge e) 0
  exact (archL_eq _ (B.good_buoy _ _) h.spec).trans
    (congrArg (lit B.R.W).map (B.betti_step Y (c.edge e)).symm)

@[instance_reducible]
def pondBeta (Y : Primary) : c.pondL Y arch ⟶ c.pondL Y.shadow arch where
  app a := archBeta ((c.bare Y).obj a)
  naturality e := by
    rw [pondL_shadow,pondL_step]
    exact (archBeta_natural (c.good Y _) _).symm

lemma pondLCoeff_shadow {Y Z : Primary} (f : Y ⟶ Z) (a : c.Test) :
    (c.pondLCoeff arch (glassCoeff f)).app a =
      archBettiMap ((c.bares.map f).app a) :=
  (archL_eq arch (c.good Z.shadow a) ((B.cCoeff (glassCoeff f) (c.bay a)).rep 0)).trans
    (congrArg (lit B.R.W).map ((B.rock_valid (c.bay a)).carry_coeff_betti f).symm)

@[reassoc]
lemma pondBeta_natural {Y Z : Primary} (f : Y ⟶ Z) :
    c.pondLCoeff arch f ≫ c.pondBeta Z =
    c.pondBeta Y ≫ c.pondLCoeff arch (glassCoeff f) := by
  refine Pond.hom_ext fun a => ?_
  rw [Pond.comp_app,Pond.comp_app,pondLCoeff_shadow]
  exact (archBeta_natural (c.good Z a) _).symm

end OpenPort.Cove
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
