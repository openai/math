module

public import OAI.NumberTheory.Langlands.EquivDefs
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Equivalences

`AF.Full.lift` lifts a functor along a fully faithful one, given the lift on objects.
`EquivA.ofCounit` given fully faithful, inverse, counit.
`AF.IsEquiv.equiv` by choosing object preimages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac}

namespace AF

variable {F : AF C D}

theorem Faithful.iso_inj (h : F.Faithful) {X Y} {e e' : IsoA X Y} :
    F.iso e = F.iso e' ↔ e = e' :=
  ⟨fun he => IsoA.ext (h (congrArg IsoA.hom he)), congrArg _⟩

theorem Faithful.post_inj (h : F.Faithful) {P Q : AF E C} {α β : AT P Q} :
    α.post F = β.post F ↔ α = β :=
  ⟨fun he => AT.ext fun X => h (congrArg (·.app X) he), fun h => congrArg (·.post F) h⟩

theorem EssSurj.pre_inj (h : F.EssSurj) {P Q : AF D E} {α β : AT P Q} :
    α.pre F = β.pre F ↔ α = β := by
  refine ⟨fun he => AT.ext fun X => ?_, congrArg _⟩
  obtain ⟨Y, ⟨e⟩⟩ := h X
  have he' : α.app (F Y) = β.app (F Y) := congrArg (·.app Y) he
  apply (P.map_isIso e.hom_isIso).cancel_left.mp
  rw [α.natural, β.natural, he']

namespace Full

variable (hf : F.Full) (hh : F.Faithful)

theorem map_preimageIso_hom {X Y} (e : IsoA (F X) (F Y)) :
    F.map (hf.preimageIso hh e).hom = e.hom := hf.map_preimage e.hom

theorem map_preimageIso_inv {X Y} (e : IsoA (F X) (F Y)) :
    F.map (hf.preimageIso hh e).inv = e.inv := hf.map_preimage e.inv

variable {P Q : AF E C}

/-- Lift a natural transformation. -/
def preimageAT (α : AT (P.seq F) (Q.seq F)) : AT P Q where
  app X := hf.preimage (α.app X)
  natural f := hh (by simpa using α.natural f)

@[simp] theorem post_preimageAT (α : AT (P.seq F) (Q.seq F)) :
    (hf.preimageAT hh α).post F = α :=
  AT.ext fun _ => hf.map_preimage _

/-- Lift a natural isomorphism. -/
def preimageAI (α : AI (P.seq F) (Q.seq F)) : AI P Q where
  app X := hf.preimageIso hh (α.app X)
  natural f := (hf.preimageAT hh α.hom).natural f

@[simp] theorem post_preimageAI (α : AI (P.seq F) (Q.seq F)) :
    (hf.preimageAI hh α).post F = α :=
  AI.ext fun _ => hf.map_preimage _

variable (H : AF E D) (s : E → C) (e : ∀ X, IsoA (F (s X)) (H X))

/-- Lift a functor along a fully faithful functor, given a lift on objects. -/
@[instance_reducible] def lift : AF E C where
  obj := s
  map {X Y} f := hf.preimage ((e X).hom ≫ₐ H.map f ≫ₐ (e Y).inv)
  map_aid X := hh (by simp)
  map_seq f g := hh (by simp)
  map_add f g := hh (by simp [Mor.add_seq, Mor.seq_add])

@[simp] theorem lift_obj (X) : hf.lift hh H s e X = s X := rfl

theorem map_lift_map {X Y} (f : Mor X Y) :
    F.map ((hf.lift hh H s e).map f) = (e X).hom ≫ₐ H.map f ≫ₐ (e Y).inv :=
  hf.map_preimage _

def liftIso : AI ((hf.lift hh H s e).seq F) H where
  app := e
  natural f := by simp [map_lift_map]

@[simp] theorem liftIso_app (X) : (hf.liftIso hh H s e).app X = e X := rfl

end Full

namespace IsEquiv

theorem id (C : Ac) : (AF.id C).IsEquiv :=
  ⟨.id _, .id _, .id _⟩

theorem seq {G : AF D E} (h : F.IsEquiv) (h' : G.IsEquiv) : (F.seq G).IsEquiv :=
  ⟨h.full.seq h'.full, h.faithful.seq h'.faithful, h.essSurj.seq h'.essSurj⟩

theorem of_iso {G : AF C D} (h : F.IsEquiv) (α : AI F G) : G.IsEquiv :=
  ⟨h.full.of_iso α, h.faithful.of_iso α, h.essSurj.of_iso α⟩

theorem of_inverse {G : AF D C}
    (η : AI (AF.id C) (F.seq G)) (ε : AI (G.seq F) (AF.id D)) : F.IsEquiv :=
  have h := (id C).of_iso η
  have h' := (id D).of_iso ε.symm
  ⟨h.full.of_seq h'.faithful.of_seq, h.faithful.of_seq, h'.essSurj.of_seq⟩

end IsEquiv

end AF

namespace EquivA

variable (e : EquivA C D)

theorem isEquiv : e.functor.IsEquiv := .of_inverse e.unit e.counit
theorem full : e.functor.Full := e.isEquiv.full
theorem faithful : e.functor.Faithful := e.isEquiv.faithful
theorem essSurj : e.functor.EssSurj := e.isEquiv.essSurj

theorem triangle_iso (X : C) :
    e.functor.iso (e.unit.app X) = (e.counit.app (e.functor X)).symm :=
  IsoA.ext (e.triangle X)

theorem triangle_inv (X : C) :
    e.functor.map (e.unit.app X).inv = (e.counit.app (e.functor X)).hom :=
  congrArg IsoA.inv (e.triangle_iso X)

theorem triangle' (Y : D) :
    e.inverse.map (e.counit.app Y).hom = (e.unit.app (e.inverse Y)).inv := by
  apply e.faithful
  rw [triangle_inv]
  exact (e.counit.app Y).hom_isIso.cancel_right.mp (e.counit.natural _)

theorem triangle_iso' (Y : D) :
    e.inverse.iso (e.counit.app Y) = (e.unit.app (e.inverse Y)).symm :=
  IsoA.ext (e.triangle' Y)

theorem triangle_inv' (Y : D) :
    e.inverse.map (e.counit.app Y).inv = (e.unit.app (e.inverse Y)).hom :=
  congrArg IsoA.inv (e.triangle_iso' Y)

@[instance_reducible] def refl (C : Ac) : EquivA C C :=
  ⟨.id C, .id C, .refl _, .refl _, fun _ => rfl⟩

@[instance_reducible] def symm : EquivA D C :=
  ⟨e.inverse, e.functor, e.counit.symm, e.unit.symm, e.triangle_inv'⟩

variable (e' : EquivA D E)

@[instance_reducible] def trans : EquivA C E where
  functor := e.functor.seq e'.functor
  inverse := e'.inverse.seq e.inverse
  unit := e.unit.trans ((e'.unit.pre e.functor).post e.inverse)
  counit := ((e.counit.pre e'.inverse).post e'.functor).trans e'.counit
  triangle X := by
    simpa [triangle] using congrArg e'.functor.map
      (e.counit.inv_natural (e'.unit.app (e.functor X)).hom).symm

@[simp] theorem refl_functor : (refl C).functor = .id C := rfl
@[simp] theorem refl_inverse : (refl C).inverse = .id C := rfl
@[simp] theorem symm_functor : e.symm.functor = e.inverse := rfl
@[simp] theorem symm_inverse : e.symm.inverse = e.functor := rfl
@[simp] theorem symm_symm : e.symm.symm = e := rfl
@[simp] theorem trans_functor : (e.trans e').functor = e.functor.seq e'.functor := rfl
@[simp] theorem trans_inverse : (e.trans e').inverse = e'.inverse.seq e.inverse := rfl

/-- Construct equivalence data from a fully faithful functor with right inverse.
Unit chosen to satisfy triangle. -/
@[instance_reducible] def ofCounit {F : AF C D} (hf : F.Full) (hh : F.Faithful) (G : AF D C)
    (ε : AI (G.seq F) (.id D)) : EquivA C D where
  functor := F
  inverse := G
  unit := hf.preimageAI hh (ε.symm.pre F)
  counit := ε
  triangle _ := hf.map_preimage _

end EquivA

namespace AF.IsEquiv

variable {F : AF C D} {G : AF D E}

/-- Promote property to data of an equivalence. -/
@[instance_reducible] def equiv (h : F.IsEquiv) : EquivA C D :=
  .ofCounit h.full h.faithful _
    (h.full.liftIso h.faithful (.id D) h.essSurj.preimage h.essSurj.iso)

@[simp] theorem equiv_functor (h : F.IsEquiv) : h.equiv.functor = F := rfl

theorem of_seq_left (h : (F.seq G).IsEquiv) (hg : G.IsEquiv) : F.IsEquiv :=
  (h.seq hg.equiv.symm.isEquiv).of_iso (hg.equiv.unit.symm.pre F)

theorem of_seq_right (h : (F.seq G).IsEquiv) (hf : F.IsEquiv) : G.IsEquiv :=
  (hf.equiv.symm.isEquiv.seq h).of_iso (hf.equiv.counit.post G)

end AF.IsEquiv

end OAI.NumberTheory.Langlands
