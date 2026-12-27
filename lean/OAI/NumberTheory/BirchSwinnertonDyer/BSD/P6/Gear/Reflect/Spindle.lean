module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Produce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SeedTest
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FKar.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Compare

/-!
# Computing all invariant cohomology

One seed captures the cohomology of each invariant subquotient in
each degree through the chosen range, provided global cohomology is
modelled by stars which locally appear as the reference spark.
This is an iso test (not merely a vanishing implication), and
works at *all* precision/disk pairs simultaneously. Further we
may ensure cohomology vanishes in higher degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Gear.Reflect

open _root_.CategoryTheory CategoryTheory Limits SharedCat Depth P3 P3.Stars P3.Vol Precision Germ P4
open Epoch Route

attribute [local instance] Abelian.hasFiniteBiproducts

lemma low {ι : Type} [LinearOrder ι] {C : Type*} [Category* C] [Abelian C]
    (X : Finset ι ⥤ C) (s : Finset ι)
    (n : ℤ) (hn : n ≤ 0) :
    IsZero (((faceCochain 0 s).obj X).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply ShortComplex.exact_of_isZero_X₂
  rw [IsZero.iff_id_eq_zero]
  refine faceCochain.π_ext _ _ _ fun t ht => ?_
  have := Finset.card_pos.mpr t.property.2
  omega

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (X : Entries S)

variable (W : FlagOn B.R.W.arch)

def Carries : Prop :=
  ∀ {s}, B.Zone s → (B.RS s : Set _) ⊆ flagOps W.bundle

variable (cw : Carries B W) (i : Index) (D : Disk)

abbrev Fiber := (i.site B.R.sat).RAb

abbrev project : EntCat (FlagBan ℝ B.R.sat) ⥤ Pro (Fiber B i) :=
  Seed.extend B.R.sat ⋙ growth (O i D) ⋙ Pro.const

abbrev point {s} (z : B.Zone s) :
    PCat ((B.epoch S hs X).base s Bgt.spark) ⥤ Pro (Fiber B i) :=
  Seed.point W.bundle (cw z) ⋙ FKar.extend (project B i D)

abbrev film {s} (z : B.Zone s) :=
  (B.epoch S hs X).spark z none 0 ⋙ point B S hs X W cw i D z

/-- A modelled cohomology object. -/
def Models (n : ℤ) (H : Fiber B i) : Prop :=
  ∃ (Y : Subtype (B.stars.Short (1/2)) ⥤ Pro (Fiber B i)), Subdivision Y ∧
    (∀ {s} (z : B.Zone s), Nonempty (film B S hs X W cw i D z ≅
      (restrict z.epoch_le).obj Y)) ∧
    ∀ F : FaceLimit ((reroute B).stars ⋙ Y),
      Nonempty (((cube ℕ).cochain F.diagram).homology n ≅ Pro.const.obj H)


-- Keep TC search cheap.
attribute [local irreducible] FlagBan.instPreadditive

section
variable {B S hs X W cw i D} {n : ℤ} {H : Fiber B i}

lemma Models.mode (h : Models B S hs X W cw i D n H)
    {r : ℕ} (hr : n < r) :
    ∃ F : FaceLimit (film B S hs X W cw i D (sample_zone B r)),
      Nonempty ((((faceCochain 0 (sample B r)).obj F.diagram).homology n) ≅
        Pro.const.obj H) := by
  have reg := (steady _ (sample_zone B r) (point B S hs X W cw i D (sample_zone B r))).regular
  let F := FaceLimit.chosen reg.domain reg.subdiv
  obtain ⟨Y,s,iso,c⟩ := h
  obtain ⟨F',⟨e⟩⟩ := via_zone S hs X s (point B S hs X W cw i D) (fun _ => inferInstance)
    (fun z => (iso z).some) hr (Iso.refl _) F
  exact ⟨F,⟨e.symm ≪≫ (c F').some⟩⟩


theorem Models.outside (h : Models B S hs X W cw i D n H)
    (hn : n ≤ 0 ∨ boundary + 1 < n) : IsZero H := by
  let r := n.toNat + 2 + boundary
  obtain ⟨F,⟨e⟩⟩ := h.mode (r := r) (by omega)
  suffices hz : IsZero (Pro.const.obj H) by
    rw [IsZero.iff_id_eq_zero]
    exact Pro.const.map_injective (hz.eq_of_src _ _)
  rw [← e.isZero_iff]
  rcases hn with hn|hn
  · exact low _ _ _ hn
  · exact (B.epoch S hs X).high (sample_zone B r)
      W (cw (sample_zone ..)) _ le_rfl 0 n (by omega) (by rw [sample_card]; omega)
      (FKar.map (DNCat.ι _) ⋙ FKar.extend (project B i D)) F

end

theorem spindle (k : ℤ) (hk : 1 ≤ k) (r : ℕ) (hr : k+9 + 2 ≤ r) :
    ∃ (A : CochainComplex (PCat ((B.epoch S hs X).base (sample B r) Bgt.spark)) ℤ)
      (p : PMor (k+9) A A) (seed : Seed A p),
    (∀ n, ((A.X n).l ()).Thin) ∧
    Nonempty (Plenty B.toContext (sample B r) (seed.aim k (by omega))) ∧
    ∀ (m : ℤ) (hm : m + 1 ≤ k+9) (W : FlagOn B.R.W.arch) (cw : Carries B W)
      i D (H : Fiber B i),
        Models B S hs X W cw i D (m+1) H →
        Nonempty ((Seed.minor W.bundle (cw (sample_zone ..)) seed m hm).packet i D ≅ H) := by
  have z := sample_zone B r
  obtain ⟨A,p,seed,t,g,f⟩ := produce.{0,1} (B.epoch S hs X) z k hk
    (by rw [sample_card]; omega)
  refine ⟨A,p,seed,t,g,?_⟩
  intro m hm W cw i D H v
  obtain ⟨F,⟨e⟩⟩ := v.mode (r := r) (by omega)
  obtain ⟨s⟩ := f (point B S hs X W cw i D z) F _ hm
  obtain ⟨u⟩ := seed.test W.bundle (cw z) m hm i D Pro.const
    (FKar.extend (project B i D)) (FKar.extendIso _)
  exact ⟨Pro.const.preimageIso (u.symm ≪≫ s ≪≫ e)⟩

end BSD.P6.Gear.Reflect

/-! ## Modelled objects from Mirror -/

namespace BSD.P6.Gear.Reflect

open _root_.CategoryTheory CategoryTheory Limits SharedCat Depth P3 P3.Vol Precision Germ P3.Paired
open P4 Invariant Route
open P3.Stars Epoch

lemma compare_pair
    {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (A : Pair D ℤ) (K : D ⥤ E) [K.Additive] [K.PreservesHomology] (n : ℤ) :
    Nonempty ((A.map K).complex.homology n ≅ K.obj (A.complex.homology n)) :=
  ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((Pair.complexCompare ℤ K).app A).symm ≪≫
    (A.complex.sc n).mapHomologyIso K⟩

variable {B : Basin} (S : Finset Nat.Primes) (hs : Guarded S) (X : Entries S) (d : Datum B)

attribute [local irreducible] FlagBan.instPreadditive

lemma carries : Carries B d.base :=
  fun z => Mirror.adheres d _ z

lemma models (i D n) :
    Models B S hs X d.base (carries d) i D n
      ((Pair.map (growth (O i D)) ((analyticY d S hs).obj X)).complex.homology n) := by
  refine ⟨starsLift d S hs X ⋙ project B i D, starsLift_subdivision .., ?_, ?_⟩
  · intro s z
    obtain ⟨e⟩ := Mirror.spark_flag_iso d S hs X z
    exact ⟨Functor.isoWhiskerRight e (FKar.extend (project B i D)) ≪≫
      Functor.isoWhiskerLeft ((restrict _).obj _) (FKar.extendIso _)⟩
  · intro F
    obtain ⟨e⟩ := starsY_compare d S hs X (growth (O i D) ⋙ Pro.const) F n
    obtain ⟨u⟩ := compare_pair (Pair.map (growth (O i D)) ((analyticY d S hs).obj X)) Pro.const n
    exact ⟨e ≪≫ u⟩

end BSD.P6.Gear.Reflect

end OAI.NumberTheory.BirchSwinnertonDyer
