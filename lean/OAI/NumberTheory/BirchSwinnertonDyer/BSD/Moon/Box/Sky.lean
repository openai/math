module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Assoc

/-!
# Product skyscrapers

`sky` is the DG-enriched right adjoint to taking stalk families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z : Land} {A : Box X}

/-- Uniform bound below. -/
abbrev FamBdd (S : X.Pt → DG) : Prop :=
  ∃ i, ∀ x, (S x).GE i

variable (S : X.Pt → DG) (b : FamBdd S)
variable {f : Y ⟶ X}

@[instance_reducible]
def skyPre : Pre X where
  obj _ f _ := DG.prodAll (fun y ↦ S (f y))
  res _ _ _ _ g _ := DG.prodAll.lift (fun z ↦ DG.prodAll.eval _ (g z))
  res_id _ _ _ _ := rfl
  res_comp _ _ _ _ _ _ _ _ _ _ := rfl
  bdd := b.imp fun _ h _ f _ ↦ DG.prodAll.ge fun y ↦ h (f y)

/-- Product skyscraper for a bounded family. -/
def sky : Box X := (skyPre S b).assoc

theorem rawGE_sky {i} (h : ∀ x, (S x).GE i) : (sky S b).RawGE i :=
  (skyPre S b).display.ge i (fun _ f _ ↦ DG.prodAll.ge fun y ↦ h (f y))

theorem rawLE_sky {i} (h : ∀ x, (S x).LE i) : (sky S b).RawLE i :=
  (skyPre S b).display.le i (fun _ f _ ↦ DG.prodAll.le fun y ↦ h (f y))

theorem rawSingle_sky {i} (h : ∀ x, (S x).Single i) : (sky S b).RawSingle i :=
  (skyPre S b).display.single i (fun _ f _ ↦ DG.prodAll.single_deg fun y ↦ h (f y))

def skyRead (hf : Et f) :
    (DG.prodAll (fun y ↦ S (f y))).Hom (pull f (sky S b)).sec :=
  (skyPre S b).display.read f hf

theorem skyRead_natural (hf : Et f) (g : Z ⟶ Y) (hg : Et g)
    (s : DG.prodAll (fun y ↦ S (f y))) :
    skyRead S b (hg.comp hf) ⟨_, (DG.prodAll.joint s).comp g⟩ =
      (pull f (sky S b)).res g (skyRead S b hf s) :=
  (skyPre S b).display.natural f hf g hg s

theorem exists_skyEval :
    ∃ v : ∀ x, ((sky S b).stalk x).Hom (S x),
      ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s y,
        v (f y) (skyRead S b hf s y) = s y := by
  let D : Display (skyPre S b) (sky S b) := (skyPre S b).display
  obtain ⟨v, h⟩ := D.exists_stalkMap S (fun _ f _ s y ↦
    (show DG.prodAll (fun y ↦ S (f y)) from s) y) (by intros; rfl)
  have add : ∀ x a c, v x (a+c) = v x a + v x c := by
    refine D.germ_ind₂ _ fun _ f hf s t y ↦ ?_
    rw [← sec.add_apply, ← map_add, h,h,h]
    rfl
  refine ⟨fun x ↦ ⟨⟨⟨v x, ?_⟩, add x⟩, ?_, ?_⟩, h⟩
  · simpa using add x 0 0
  · refine DG.ofDeg_zero.mpr (fun i ↦ D.germ_ind_deg i
      (fun x a ↦ (S x).Deg i (v x a)) ?_ x)
    intro Y f hf s d y
    rw [h]
    exact (DG.prodAll.deg_iff _).mp d y
  · refine D.germ_ind
      (fun x a ↦ (S x).d (v x a) = v x (((sky S b).stalk x).d a)) ?_ x
    intro Y f hf s y
    erw [h, ← sec.d_apply (D.read f hf s) y, DG.Hom.d_apply₀, h]
    rfl

/-- Counit on stalks. -/
def skyEval (x) : ((sky S b).stalk x).Hom (S x) :=
  (exists_skyEval S b).choose x

@[simp] theorem skyEval_skyRead (hf : Et f) (s y) :
    skyEval S b (f y) (skyRead S b hf s y) = s y :=
  (exists_skyEval S b).choose_spec f hf s y

/-- Evaluation on sections. -/
def skySample (f : Y ⟶ X) :
    (pull f (sky S b)).sec.Hom (DG.prodAll (fun y ↦ S (f y))) :=
  DG.prodAll.lift fun y ↦ (skyEval S b (f y)).comp ((pull f (sky S b)).eval y)

@[simp] theorem skySample_apply (f : Y ⟶ X) (t y) :
    skySample S b f t y = skyEval S b (f y) (t y) := rfl

theorem skySample_skyRead (hf : Et f) (s) :
    skySample S b f (skyRead S b hf s) = s :=
  DG.prodAll.ext (skyEval_skyRead S b hf s)

theorem skySample_injective (hf : Et f) :
    Function.Injective (skySample S b f) := by
  refine (injective_iff_map_eq_zero _).mpr (fun t ht ↦ sec.ext ?_)
  let D : Display (skyPre S b) (sky S b) := (skyPre S b).display
  refine D.local_surj hf t (fun y ↦ t y = 0) ?_
  rintro Z a ha ⟨s,e⟩ z
  have hs : s = 0 := by
    have e' : skyRead S b (ha.comp hf) s = _ := e
    rw [← skySample_skyRead S b (ha.comp hf) s, e']
    exact DG.prodAll.ext fun z ↦ DFunLike.congr_fun ht (a z)
  rw [hs, map_zero] at e
  exact DFunLike.congr_fun e.symm z

@[simp] theorem skyRead_skySample (hf : Et f) (t) :
    skyRead S b hf (skySample S b f t) = t :=
  skySample_injective S b hf (skySample_skyRead ..)

theorem skySample_bijective (hf : Et f) : Function.Bijective (skySample S b f) :=
  ⟨skySample_injective S b hf, fun _ ↦ ⟨_, skySample_skyRead S b hf _⟩⟩

theorem skyRead_bijective (hf : Et f) : Function.Bijective (skyRead S b hf) :=
  ⟨Function.LeftInverse.injective (skySample_skyRead S b hf),
    fun _ ↦ ⟨_, skyRead_skySample ..⟩⟩

theorem skyRead_restrict (hf : Et f) {g : Z ⟶ X} (hg : Et g)
    (a : Z ⟶ Y) (h : a ≫ f = g) (s : DG.prodAll (fun y ↦ S (f y)))
    (t : DG.prodAll (fun z ↦ S (g z)))
    (e : ∀ z, t z = alongDG S (atPt h z) (s (a z))) :
    skyRead S b hg t = (sky S b).restrict a h (skyRead S b hf s) := by
  cases h
  rw [restrict_rfl]
  refine Eq.trans ?_ (skyRead_natural S b hf a (.of_comp hg hf) s)
  exact congrArg _ (DG.prodAll.ext e)

/-- Taking stalk maps. -/
def skyAdj : (A.raw (sky S b)).Hom (DG.prodAll fun x ↦ (A.stalk x).iHom (S x)) :=
  DG.prodAll.lift fun x ↦ ((germ x).uncurry.post (skyEval S b x)).curry

@[simp] theorem skyAdj_apply (u : A.raw (sky S b)) (x a) :
    skyAdj S b u x a = skyEval S b x (u x a) := rfl

theorem skyAdj_injective : Function.Injective (skyAdj (A := A) S b) :=
  fun _ _ h ↦ A.display.raw_ext (fun _ _ hf _ ↦ skySample_injective S b hf (DG.prodAll.ext fun _ ↦
    DFunLike.congr_fun (DFunLike.congr_fun h _) _))

/-- Act by stalk maps on sections. -/
def skyPair (hf : Et f) :
    (DG.prodAll fun x ↦ (A.stalk x).iHom (S x)).Pair
      (pull f A).sec (pull f (sky S b)).sec :=
  (DG.prodAll.liftPair fun y ↦ (DG.iHom.eval _ _).comp
    (DG.prodAll.eval _ (f y)) ((pull f A).eval y)).post (skyRead S b hf)

theorem skyEval_pair (hf : Et f) (m) (s : (pull f A).sec) (y) :
    skyEval S b (f y) (skyPair S b hf m s y) = m (f y) (s y) :=
  skyEval_skyRead ..

theorem skyAdj_bijective : Function.Bijective (skyAdj (A := A) S b) := by
  refine ⟨skyAdj_injective S b, DG.Hom.surjective_of_deg _ ?_⟩
  intro i m dm
  have nat {Y} (f : Y ⟶ X) (hf : Et f) {Z} (a : Z ⟶ Y) (ha : Et a) s :
      skyPair S b (ha.comp hf) m ((pull f A).res a s) =
        (pull f (sky S b)).res a (skyPair S b hf m s) :=
    skySample_injective S b (ha.comp hf) (DG.prodAll.ext fun z ↦
      (skyEval_pair S b (ha.comp hf) m _ z).trans (skyEval_pair S b hf m s (a z)).symm)
  obtain ⟨u, -, h⟩ := A.display.exists_raw i (fun _ _ hf ↦ skyPair S b hf m)
    (fun _ _ _ ↦ map_add _) (fun _ _ _ ↦ DG.Pair.ofDeg_left _ dm) @nat
  refine ⟨u, DG.prodAll.ext (fun x ↦ DG.iHom.ext (A.display.germ_ind
    (fun x a ↦ skyAdj S b u x a = m x a) ?_ x))⟩
  intro _ f hf s y
  have e := skyEval_pair S b hf m s y
  rw [← h] at e
  exact e

/-- Make a raw map by specifying stalk maps. -/
def skyLift :
    (DG.prodAll fun x ↦ (A.stalk x).iHom (S x)).Hom (A.raw (sky S b)) :=
  (skyAdj S b).inverse₀ (skyAdj_bijective S b)

@[simp] theorem skyAdj_lift (m) : skyAdj (A := A) S b (skyLift S b m) = m :=
  (skyAdj S b).apply_inverse₀ _ _

@[simp] theorem skyEval_lift (m) (x a) :
    skyEval S b x (skyLift (A := A) S b m x a) = m x a :=
  DFunLike.congr_fun (DFunLike.congr_fun (skyAdj_lift S b m) x) a

theorem sky_ext {u v : A.raw (sky S b)}
    (h : ∀ x a, skyEval S b x (u x a) = skyEval S b x (v x a)) : u = v :=
  skyAdj_injective S b (DG.prodAll.ext (fun x ↦ DG.iHom.ext (h x)))

variable {k : ℤ}

def skyLiftHom (u : ∀ x, (A.stalk x).Hom (S x) k) :
    A.raw (sky S b) :=
  skyLift S b ⟨_, DG.joint_of_deg k (fun x ↦ DG.iHom.deg_ofHom (u x))⟩

@[simp] theorem skyEval_liftHom (u : ∀ x, (A.stalk x).Hom (S x) k) (x a) :
    skyEval S b x (skyLiftHom S b u x a) = u x a :=
  skyEval_lift ..

theorem closed_skyLiftHom (u : ∀ x, (A.stalk x).Hom (S x) k) :
    (skyLiftHom S b u).Closed k :=
  ⟨(skyLift S b).deg₀ ((DG.prodAll.deg_iff _).mpr fun x ↦ DG.iHom.deg_ofHom (u x)),
   (skyLift S b).cycle ((DG.prodAll.cycle_iff _).mpr fun x ↦ DG.iHom.cycle_ofHom (u x))⟩

/-- Simultaneous product skyscraper. -/
def skyUnit (A : Box X) : A.raw (sky A.stalk A.bdd) :=
  skyLiftHom _ _ (fun x ↦ (A.stalk x).id)

theorem closed_skyUnit (A : Box X) : (skyUnit A).Closed 0 :=
  closed_skyLiftHom ..

@[simp] theorem skyEval_unit (x a) : skyEval _ _ x (skyUnit A x a) = a :=
  skyEval_liftHom ..

theorem monic_skyUnit (A : Box X) : (skyUnit A).Monic :=
  fun x ↦ Function.LeftInverse.injective (skyEval_unit x)

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
