module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Keel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Strong

/-!
# Rational implementation of arithmetic `depth`

Given a complete torsion-free realization of the integral depth matrices,
we extend to a keel on **strong** rational matrices; we prove the lattice
bound for strong arithmetic estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat Adic Frac
open Subobject

variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]

open Preadditive Depth

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime}
  [T.Law] [T.RankComplete] [T.integral.RankComplete]

/-- A complete torsion-free realization. -/
structure Stow (p : ℕ) (F : ICat T r ⥤ C) : Prop where
  prime : p.Prime
  tf (X) : TF p (F.obj X)
  complete (X) : Adic.Complete p (F.obj X)

namespace Stow

abbrev lower (X : SCat T r) : ICat T r := ⟨X.out⟩
variable {X Y Z : SCat T r}

lemma lifts (f : X ⟶ Y) (hf : f.mat.Integral) :
    ∃ g : lower X ⟶ lower Y, (ICat.strong T r).map g = f :=
  let ⟨_,h⟩ := f.srbound
  ⟨⟨f.mat, ⟨_, h.toRWt.integral h.source_int h.target_int (fun _ => hf)⟩⟩, rfl⟩

lemma clear (f : X ⟶ Y) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : lower X ⟶ lower Y, (ICat.strong T r).map g = d • f := by
  obtain ⟨_,h⟩ := f.srbound
  obtain ⟨d,hd,hf⟩ := h.clear.at_index ()
  exact ⟨d,hd,lifts _ hf⟩

section Extend
variable {A : Type*} [Category* A] [Preadditive A] {F : ICat T r ⥤ A} [F.Additive]
variable (loc : ∀ X, IsLocal none (F.obj X))
include loc

omit [T.RankComplete] [F.Additive] in
lemma cancel {d : ℕ} (hd : 0 < d) {X : ICat T r} {B : A} {f g : B ⟶ F.obj X}
    (h : d • f = d • g) : f = g := by
  have := (isLocal_none_iff _).mp (loc X) d hd
  rw [← cancel_mono (d • 𝟙 (F.obj X)),comp_nsmul,comp_nsmul,comp_id,comp_id]
  exact h

lemma exists_extend (f : X ⟶ Y) :
    ∃ u, ∀ (d : ℕ) (g : lower X ⟶ lower Y), (ICat.strong T r).map g = d • f →
      d • u = F.map g := by
  obtain ⟨e,he,h,hh⟩ := clear f
  have := (isLocal_none_iff _).mp (loc (lower Y)) e he
  refine ⟨F.map h ≫ inv (e • 𝟙 _), ?_⟩
  intro d g hg
  apply cancel loc he
  have a : d • h = e • g := (ICat.strong T r).map_injective (by
    rw [Functor.map_nsmul,Functor.map_nsmul,hg,hh,smul_comm])
  have b : e • (F.map h ≫ inv (e • 𝟙 _)) = F.map h := by
    rw [← comp_id (F.map h ≫ _),← comp_nsmul,assoc,IsIso.inv_hom_id,comp_id]
  rw [smul_comm, b, ← Functor.map_nsmul,a,Functor.map_nsmul]

def map (f : X ⟶ Y) := (exists_extend loc f).choose

lemma map_spec (f : X ⟶ Y)
    {d : ℕ} (g : lower X ⟶ lower Y) (hg : (ICat.strong T r).map g = d • f) :
    d • map loc f = F.map g := (exists_extend loc f).choose_spec d g hg

lemma map_one (f : X ⟶ Y) (g : lower X ⟶ lower Y) (hg : (ICat.strong T r).map g = f) :
    map loc f = F.map g := by
  simpa using map_spec loc f (d := 1) g (by simpa)

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map loc (f ≫ g) = map loc f ≫ map loc g := by
  obtain ⟨d,hd,a,ha⟩ := clear f
  obtain ⟨e,he,b,hb⟩ := clear g
  apply cancel loc (Nat.mul_pos hd he)
  rw [map_spec loc (f ≫ g) (a ≫ b) (by rw [Functor.map_comp,ha,hb,nsmul_comp,comp_nsmul,mul_smul]),
    F.map_comp, ← map_spec loc f a ha,← map_spec loc g b hb, nsmul_comp,comp_nsmul,mul_smul]

lemma map_add (f g : X ⟶ Y) : map loc (f+g) = map loc f + map loc g := by
  obtain ⟨d,hd,a,ha⟩ := clear f
  obtain ⟨e,he,b,hb⟩ := clear g
  apply cancel loc (Nat.mul_pos hd he)
  rw [map_spec loc (f+g) (e • a + d • b) (by
    rw [Functor.map_add,Functor.map_nsmul,Functor.map_nsmul,ha,hb,smul_comm,
      ← mul_smul, ← mul_smul,← smul_add])]
  rw [F.map_add,Functor.map_nsmul,Functor.map_nsmul,← map_spec loc f a ha,← map_spec loc g b hb,
    smul_comm,smul_add,mul_smul,mul_smul]

/-- Extending scalars-objectwise. -/
def extend : SCat T r ⥤ A where
  obj X := F.obj (lower X)
  map f := map loc f
  map_id X := by rw [map_one loc (𝟙 X) (𝟙 _) (by rw [(ICat.strong T r).map_id]), F.map_id]
  map_comp := map_comp loc

instance : (extend loc).Additive where
  map_add := map_add loc _ _

end Extend

variable {p : ℕ} {F : ICat T r ⥤ C} [F.Additive]
variable (s : Stow p F)

omit [T.RankComplete] [F.Additive] in
lemma loc (s : Stow p F) (X) : IsLocal none ((F ⋙ Frac.functor (some p)).obj X) :=
  (s.complete X).local_frac s.prime

def rational : SCat T r ⥤ C := extend s.loc

instance : s.rational.Additive := inferInstanceAs (extend s.loc).Additive

def pole (X : SCat T r) : F.obj (lower X) ⟶ s.rational.obj X :=
  Frac.ι (some p) _

lemma pole_hull (X) : Hull (some p) (s.pole X) := hull_ι _ _

variable [HasExactColimitsOfShape ℕ C]

instance (X) : Mono (s.pole X) :=
  mono_ι (p := some p) (fun _ => s.tf _)

/-- Keel from the integral evaluation via extension. -/
def keel : Keel C (SCat T r) p where
  rev := s.rational
  add := inferInstance
  wt X := Subobject.mk (s.pole X)
  hull X := ((s.pole_hull X).mk_spans _).hull (s.pole_hull X).loc
  complete X := by
    let e := Subobject.underlyingIso (s.pole X)
    exact (s.complete _).transport e.symm

lemma pole_tie (X) : s.keel.Tie (X := X) (s.pole X) :=
  ⟨inferInstanceAs (Mono (s.pole X)), imageSubobject_mono (s.pole X)⟩

/-- Compatibility of the integral realization with the keel. -/
def moor : s.keel.Moor (ICat.strong T r) F where
  tie :=
    { app := fun X => s.pole ((ICat.strong T r).obj X)
      naturality := by
        intro X Y f
        change _ = _ ≫ map s.loc _
        rw [map_one s.loc _ f rfl]
        exact (ι_map (p := some p) (f := F.map f)).symm }
  tied _ := s.pole_tie _

lemma integral {f : X ⟶ Y} (h : f.mat.Integral) : s.keel.Int f := by
  obtain ⟨g,rfl⟩ := lifts f h
  exact s.moor.integral g

end Stow

namespace Keel
variable {p : ℕ} (K : Keel C (SCat T r) p)

/-- Lattice control via entrywise integrality. -/
structure Obeys : Prop where
  prime : p.Prime
  integral {X Y : SCat T r} {f : X ⟶ Y} : f.mat.Integral → K.Int f

namespace Obeys
variable {K} (s : K.Obeys)
include s

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I : Type} {M N : I → SCat T r}

/-- From common denominators (through all depths) to lattice control. -/
lemma safe_clearance {u : I → ℝ} {f : ∀ i, M i ⟶ N i}
    (h : Clearance u (fun i d => (d • (f i).mat).Integral)) :
    K.Safe u f := by
  obtain ⟨g,hg⟩ := h
  choose d hd he hc using fun i => hg _ (abs_nonneg (u i))
  refine K.safe_poly u s.prime d hd ?_ (fun i => s.integral (hc i i le_rfl))
  exact ⟨g, fun i => by simpa [abs_of_nonneg (ell_nonneg _)] using he i⟩

lemma safe {u : I → ℝ} {f : ∀ i, M i ⟶ N i} {l : I → Label}
    (h : SRWt T r u l (fun i => (f i).mat)) :
    K.Safe u f :=
  s.safe_clearance h.clear

lemma rational (X : SCat T r) : IsLocal none (K.rev.obj X) :=
  ((K.complete X).local_frac s.prime).of_iso (K.hull X).iso

end Obeys

/-- Singleton eligible as a strong object. -/
abbrev FitsCore (T : TameSys D) (X : D) : Prop :=
  RSeq T.integral (.core X)

/-- Singleton strong object. -/
abbrev solo (r : Regime) (X : D) (h : FitsCore T X) : SCat T r :=
  SCat.of (.core X) h

variable (R : D ⥤ C) {U : D → C} (u : ∀ X, U X ⟶ R.obj X)

/-- Calibration of core objects against another rational realization with unit lattices.
Naturality even for rational (strong) arrows. -/
structure Calibration where
  iso (X : D) (h : FitsCore T X) : R.obj X ≅ K.rev.obj (solo r X h)
  tie X h : K.Tie (u X ≫ (iso X h).hom)
  naturality {X Y : D} {hX hY} (f : solo r X hX ⟶ solo r Y hY) :
    R.map (f.mat () ()) ≫ (iso Y hY).hom = (iso X hX).hom ≫ K.rev.map f

attribute [reassoc] Calibration.naturality

/-- Integral comparison input. -/
structure Sample where
  tie (X : D) (h : FitsCore T X) : U X ⟶ K.rev.obj (solo r X h)
  tied X h : K.Tie (tie X h)
  hull X : Hull (some p) (u X)
  natural {X Y : D} {hX : FitsCore T X} {hY : FitsCore T Y}
    (f : solo r X hX ⟶ solo r Y hY) (hf : f.mat.Integral) :
    ∃ g, g ≫ tie Y hY = tie X hX ≫ K.rev.map f ∧ g ≫ u Y = u X ≫ R.map (f.mat () ())

namespace Sample
variable {K R u} (s : K.Sample R u)

def iso (X : D) (h : FitsCore T X) : R.obj X ≅ K.rev.obj (solo r X h) :=
  (s.hull X).iso.symm ≪≫ (s.tied X h).hull.iso

@[reassoc]
lemma iso_tie (X : D) (h : FitsCore T X) :
    u X ≫ (s.iso X h).hom = s.tie X h := by
  simp [iso,Hull.iso_inv_assoc]

variable {X Y : D} {hX : FitsCore T X} {hY : FitsCore T Y}

lemma naturality_int (f : solo r X hX ⟶ solo r Y hY) (hf : f.mat.Integral) :
    R.map (f.mat () ()) ≫ (s.iso Y hY).hom = (s.iso X hX).hom ≫ K.rev.map f := by
  obtain ⟨g,e,e'⟩ := s.natural f hf
  apply (s.hull X).ext (K.local_obj _)
  rw [← assoc,← e',assoc,iso_tie,e,iso_tie_assoc]

lemma naturality [R.Additive] (k : K.Obeys) (f : solo r X hX ⟶ solo r Y hY) :
    R.map (f.mat () ()) ≫ (s.iso Y hY).hom = (s.iso X hX).hom ≫ K.rev.map f := by
  obtain ⟨_,h⟩ := f.srbound
  obtain ⟨d,hd,hf⟩ := h.clear.at_index ()
  have e := s.naturality_int (d • f) hf
  have := (isLocal_none_iff _).mp (k.rational (solo r Y hY)) d hd
  apply (cancel_mono (d • 𝟙 _)).mp
  rw [comp_nsmul,comp_nsmul,comp_id,comp_id,← nsmul_comp,← comp_nsmul,
    ← Functor.map_nsmul,← Functor.map_nsmul]
  exact e

def calibration [R.Additive] (k : K.Obeys) : K.Calibration R u where
  iso := s.iso
  tie X h := by rw [s.iso_tie]; exact s.tied X h
  naturality f := s.naturality k f

end Sample

end Keel

lemma Stow.obeys {p : ℕ} {F : ICat T r ⥤ C} [F.Additive] [HasExactColimitsOfShape ℕ C] (s : Stow p F) :
    s.keel.Obeys := ⟨s.prime,s.integral⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
