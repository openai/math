module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Fold

/-!
# Comparing child and actual station complexes

Tags are on the actual systems, faces and complexes (after
embedding). Each child is definitionally the system, faces or complex
of our child construction.

`Relates` means that the given actual and child arrows are compatible
through all flag edges. In particular the actual map takes kernel
into kernel, bounded into bounded; on formal quotient it induces
the .f map. Child arrows satisfying this are unique.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat

variable {C : P4.Context} {n m : Node} {S : Finset Nat.Primes}

namespace Station

variable (X : Station n) (D : Sheet C)

/-- Flags on station systems, in IP. -/
abbrev systemTag : Tags (incl C) (X.system D) :=
  (D.venueTag n).system X.transport

abbrev foldTag : FoldTag (incl C) (X.system D) where
  system := X.systemTag D
  fold := X.fold D
  child c := X.foldC c D
  regular := X.regularC _ D

/-- Flags on the faces. -/
abbrev facesTag : Tags (castOut C) (X.faces D) :=
  (X.foldTag D).faces

/-- Flags on the complex, in PIP. -/
abbrev complexTag (J) : CTags (castOut C) (X.complex D J) :=
  FTag.faces (X.facesTag D) (-1) J

section
variable (c : Child)

theorem systemTag_child : (X.systemTag D).child c = X.systemC c D := rfl
theorem facesTag_child : (X.facesTag D).child c = X.facesC c D := rfl
theorem complexTag_child (J) : (X.complexTag D J).child c = X.complexC c D J := rfl

end

theorem split_ι_relates (a : Wheel C n) :
    ((X.systemTag D).app a).Relates (D.tag a X.A)
      ((incl C).map (X.transport.split (D.venue n) a).ι)
      (fun c => (X.transport.split (D.venueC c n) a).ι) :=
  (D.venueTag n).split_ι X.transport a

theorem split_π_relates (a : Wheel C n) :
    (D.tag a X.A).Relates ((X.systemTag D).app a)
      ((incl C).map (X.transport.split (D.venue n) a).π)
      (fun c => (X.transport.split (D.venueC c n) a).π) :=
  (D.venueTag n).split_π X.transport a

theorem proj_relates {s} (a : Wheel C n) (ha : s ⊆ a.val.face) :
    ((X.facesTag D).app s).Relates (((X.systemTag D).app a).outer (E := incl C))
      ((castOut C).map (X.proj D a ha)) (fun c => X.projC c D a ha) :=
  (X.foldTag D).proj_relates a ha

theorem complex_π_relates (J) (i) (s : Faces J) :
    ((X.complexTag D J).term i).Relates ((X.facesTag D).app s.val)
      ((castOut C).map (faceCochain.π (-1) J (X.faces D) i s))
      (fun c => faceCochain.π (-1) J (X.facesC c D) i s) :=
  (X.facesTag D).faces_π (-1) J i s

theorem omit_relates {I J} (h : I ⊆ J) :
    (X.complexTag D J).Relates (X.complexTag D I)
      (((castOut C).mapHomologicalComplex _).map (X.omit D h))
      (fun c => X.omitC c D h) :=
  (X.facesTag D).faces_res (-1) J h

end Station

namespace Route

variable {X : Station n} {Y : Station m} (r : Route X Y) (D : Sheet C)

theorem systemMap_relates (a : Wheel C n) :
    ((X.systemTag D).app a).Relates ((Y.systemTag D).app (a.up r.change.le))
      ((incl C).map ((r.systemMap D).app a))
      (fun c => (r.systemMapC c D).app a) :=
  (D.flow_relates r.change.le).app r.transport a

theorem faceMap_relates :
    (X.facesTag D).Relates (Y.facesTag D)
      (Functor.whiskerRight (r.faceMap D) (castOut C)) (fun c => r.faceMapC c D) :=
  (X.foldTag D).map_relates (Y.foldTag D) r.change.le (r.systemMap D)
    (fun c => r.systemMapC c D) (r.systemMap_relates D)

theorem complexMap_relates (J) :
    (X.complexTag D J).Relates (Y.complexTag D J)
      (((castOut C).mapHomologicalComplex _).map (r.complexMap D J))
      (fun c => r.complexMapC c D J) :=
  (r.faceMap_relates D).faces (-1) J

end Route

/-! ### Principal tags -/

namespace Station

variable (X : Station (.glob S)) (D : Sheet C)

/-- Flags on station systems, in IP. -/
abbrev systemYTag : Tags (incl C) (X.systemY D) :=
  (D.venueYTag S).system X.transport

abbrev foldYTag : FoldTag (incl C) (X.systemY D) where
  system := X.systemYTag D
  fold := X.foldY D
  child c := X.foldYC c D
  regular := X.regularYC _ D

/-- Flags on the faces. -/
abbrev facesYTag : Tags (castOut C) (X.facesY D) :=
  (X.foldYTag D).faces

/-- Flags on the complex, in PIP. -/
abbrev complexYTag (J) : CTags (castOut C) (X.complexY D J) :=
  FTag.faces (X.facesYTag D) (-1) J

section
variable (c : Child)

theorem systemYTag_child : (X.systemYTag D).child c = X.systemYC c D := rfl
theorem facesYTag_child : (X.facesYTag D).child c = X.facesYC c D := rfl
theorem complexYTag_child (J) : (X.complexYTag D J).child c = X.complexYC c D J := rfl

end

theorem splitY_ι_relates (a : Wheel C (.glob S)) :
    ((X.systemYTag D).app a).Relates (D.tagY a X.A)
      ((incl C).map (X.transport.split (D.venueY S) a).ι)
      (fun c => (X.transport.split (D.venueYC c S) a).ι) :=
  (D.venueYTag S).split_ι X.transport a

theorem splitY_π_relates (a : Wheel C (.glob S)) :
    (D.tagY a X.A).Relates ((X.systemYTag D).app a)
      ((incl C).map (X.transport.split (D.venueY S) a).π)
      (fun c => (X.transport.split (D.venueYC c S) a).π) :=
  (D.venueYTag S).split_π X.transport a

theorem projY_relates {s} (a : Wheel C (.glob S)) (ha : s ⊆ a.val.face) :
    ((X.facesYTag D).app s).Relates (((X.systemYTag D).app a).outer (E := incl C))
      ((castOut C).map (X.projY D a ha)) (fun c => X.projYC c D a ha) :=
  (X.foldYTag D).proj_relates a ha

theorem complexY_π_relates (J) (i) (s : Faces J) :
    ((X.complexYTag D J).term i).Relates ((X.facesYTag D).app s.val)
      ((castOut C).map (faceCochain.π (-1) J (X.facesY D) i s))
      (fun c => faceCochain.π (-1) J (X.facesYC c D) i s) :=
  (X.facesYTag D).faces_π (-1) J i s

theorem omitY_relates {I J} (h : I ⊆ J) :
    (X.complexYTag D J).Relates (X.complexYTag D I)
      (((castOut C).mapHomologicalComplex _).map (X.omitY D h))
      (fun c => X.omitYC c D h) :=
  (X.facesYTag D).faces_res (-1) J h

end Station

namespace Route

variable {X : Station (.glob S)} {Y : Station (.glob S)} (r : Route X Y) (D : Sheet C)

theorem systemMapY_relates (a : Wheel C (.glob S)) :
    ((X.systemYTag D).app a).Relates ((Y.systemYTag D).app a)
      ((incl C).map ((r.systemMapY D).app a))
      (fun c => (r.systemMapYC c D).app a) :=
  (D.flowY_relates S).app r.transport a

theorem faceMapY_relates :
    (X.facesYTag D).Relates (Y.facesYTag D)
      (Functor.whiskerRight (r.faceMapY D) (castOut C)) (fun c => r.faceMapYC c D) :=
  (X.foldYTag D).map_relates (Y.foldYTag D) r.change.le (r.systemMapY D)
    (fun c => r.systemMapYC c D) (r.systemMapY_relates D)

theorem complexMapY_relates (J) :
    (X.complexYTag D J).Relates (Y.complexYTag D J)
      (((castOut C).mapHomologicalComplex _).map (r.complexMapY D J))
      (fun c => r.complexMapYC c D J) :=
  (r.faceMapY_relates D).faces (-1) J

end Route

namespace Station

variable (X : Station (.glob S)) (D : Sheet C)

theorem isZero_systemTag_k : IsZero (X.systemTag D).k :=
  (D.venueTag (.glob S)).system_zero X.transport _ fun a => D.k_glob a _

theorem isZero_facesTag_k : IsZero (X.facesTag D).k :=
  (X.foldTag D).faces_zero _ (X.isZero_systemTag_k D)

theorem isZero_complexTag_k (J) : IsZero (X.complexTag D J).k :=
  (faceCochain (-1) J).map_isZero (X.isZero_facesTag_k D)

theorem isIso_systemYTag_ba : IsIso (X.systemYTag D).ba :=
  (D.venueYTag S).system_ba X.transport fun a => D.ba_Y a _

theorem isIso_facesYTag_ba : IsIso (X.facesYTag D).ba :=
  (X.foldYTag D).faces_ba (X.isIso_systemYTag_ba D)

theorem isIso_complexYTag_ba (J) : IsIso (X.complexYTag D J).ba :=
  (X.facesYTag D).faces_ba (-1) J (X.isIso_facesYTag_ba D)

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
