module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelFun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-!
Implementation: the vector and frame bundles are representable and locally
trivial with fibers Ga, Gm.
-/

open AlgebraicGeometry CategoryTheory Limits

variable {R : Type} [CommRing R]
variable {X Y Z : Sch R}

namespace LineBundle

variable (L : LineBundle X)

/-- Representability of frames by the nonvanishing locus on the vector scheme. -/
theorem framesRepresentable_impl :
    Nonempty (SchemeModel (fun f => L.Total f) (fun i h => L.mapTotal i h)) := by
  refine SchemeModel.of_equiv L.taut.basicOpen.obj (fun f => ?_) ?_
  · exact {
      toFun := fun z => ⟨⟨z.point,z.frame.val⟩,z.frame.spans⟩
      invFun := fun z => ⟨z.val.point,⟨z.val.val,z.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · intros; rfl

namespace Props

-- Defeq to the definitions in Frames (not imported here to avoid a cycle).
@[instance_reducible]
def frames (L : LineBundle X) : Sch R where
  pt := L.Total
  map := L.mapTotal
  representable := L.framesRepresentable_impl

def proj : frames L ⟶ X where
  app _ z := z.point
  naturality _ _ _ := rfl

def pullFrame (u : Y ⟶ X) : frames (L.pull u) ⟶ frames L where
  app _ z := ⟨u.app _ z.point,z.frame⟩
  naturality i h z := Total.mapTo_eq (L := L) ⟨u.app _ z.point,z.frame⟩ i h (point_naturality u rfl)

lemma frame_pb (u : Y ⟶ X) :
    Sch.PtPullback (pullFrame L u) (proj (L.pull u)) (proj L) u where
  w := rfl
  ext := by
    rintro _ _ _ ⟨x,a⟩ ⟨y,b⟩ e (rfl : x = y)
    exact congrArg _ ((TotalRaw.mk.inj e).2.eq)
  lift := by
    rintro _ _ _ ⟨x,a⟩ y (rfl : x = _)
    exact ⟨⟨y,a⟩,rfl,rfl⟩

lemma vector_pb (u : Y ⟶ X) :
    Sch.PtPullback (L.vectorPull u) (L.pull u).vectorProj L.vectorProj u where
  w := rfl
  ext := by
    rintro _ _ _ ⟨x,a⟩ ⟨y,b⟩ e (rfl : x = y)
    exact congrArg _ ((VecRaw.mk.inj e).2.eq)
  lift := by
    rintro _ _ _ ⟨x,a⟩ y (rfl : x = _)
    exact ⟨⟨y,a⟩,rfl,rfl⟩

variable {S : Type} [CommRing S] {f : R →+* S}

def terminal : X ⟶ (GS.trivial R).space where
  app _ _ := ⟨⟩
  naturality _ _ _ := rfl

variable {L} (e : L.Iso 1)

def vecCoord : L.vectors ⟶ (GS.Ga R).space where
  app _ z := e.app z.point z.val
  naturality i h z := (e.naturality i h rfl z.val).symm

lemma vec_prod :
    Sch.PtPullback (vecCoord e) L.vectorProj (0 : GS.Ga R ⟶ GS.trivial R).space terminal where
  w := rfl
  ext := by
    rintro _ _ _ ⟨x,a⟩ ⟨y,b⟩ p (rfl : x = y)
    exact congrArg _ ((e.app x).injective p)
  lift a x _ := ⟨⟨x,(e.app x).symm a⟩,(e.app x).apply_symm_apply a,rfl⟩

lemma coord_unit (z : L.Total f) : IsUnit (e.app z.point z.frame.val : S) :=
  (LineMod.isFrame_one _).mp (z.frame.map (e.app z.point)).spans

def frameCoord : frames L ⟶ (GS.Gm R).space where
  app _ z := Additive.ofMul (coord_unit e z).unit
  naturality i h z :=
    Additive.toMul.injective (Units.ext (e.naturality i h rfl z.frame.val).symm)

lemma frame_prod :
    Sch.PtPullback (frameCoord e) (proj L) (0 : GS.Gm R ⟶ GS.trivial R).space terminal where
  w := rfl
  ext := by
    rintro S _ _ ⟨x,a⟩ ⟨y,b⟩ p (rfl : x = y)
    refine congrArg _ (LineMod.Frame.ext ((e.app x).injective ?_))
    exact congrArg (fun z : Additive Sˣ => z.toMul.val) p
  lift := by
    intro S _ f a x _
    change Additive Sˣ at a
    let w : (1 : LineMod S).Frame := ⟨a.toMul.val, (LineMod.isFrame_one _).mpr a.toMul.isUnit⟩
    exact ⟨⟨x,w.map (e.app x).symm⟩,
      Additive.toMul.injective (Units.ext ((e.app x).apply_symm_apply w.val)),rfl⟩

variable (L) (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]

lemma of_trivializations (q : Y ⟶ X)
    (h : ∀ {Z : Sch R} (u : Z ⟶ X), (L.pull u).Iso 1 →
      ∃ (W : Sch R) (a : W ⟶ Y) (b : W ⟶ Z), Sch.PtPullback a b q u ∧ P b.scheme.left) :
    P q.scheme.left := by
  obtain ⟨I,c,hc,ec⟩ := L.exists_trivial_atlas
  let C : X.scheme.left.OpenCover :=
    Scheme.Cover.mkOfCovers I _ (fun i => (c i).hom.scheme.left)
      (fun p => by
        change ∃ j, p ∈ Set.range (c j).hom.scheme.left
        simp only [Sch.AffChart.range_hom]
        exact hc p)
  refine IsZariskiLocalAtTarget.of_openCover (P := P) C fun i => ?_
  obtain ⟨W,a,b,s,hb⟩ := h (c i).hom (ec i).some
  change P (pullback.snd q.scheme.left (c i).hom.scheme.left)
  rw [← P.cancel_left_of_respectsIso s.scheme.isoPullback.hom, s.scheme.isoPullback_hom_snd]
  exact hb

variable [P.IsStableUnderBaseChange]

lemma vector_prop (h : P (0 : GS.Ga R ⟶ GS.trivial R).scheme.left) :
    P L.vectorProj.scheme.left :=
  of_trivializations L P L.vectorProj fun u e =>
    ⟨_,_,_,vector_pb L u,P.of_isPullback (vec_prod e).scheme h⟩

lemma frame_prop (h : P (0 : GS.Gm R ⟶ GS.trivial R).scheme.left) :
    P (proj L).scheme.left :=
  of_trivializations L P (proj L) fun u e =>
    ⟨_,_,_,frame_pb L u,P.of_isPullback (frame_prod e).scheme h⟩

lemma vector_properties :
    Smooth L.vectorProj.scheme.left ∧
    Surjective L.vectorProj.scheme.left ∧
    IsAffineHom L.vectorProj.scheme.left := by
  have h := GS.SmoothExact.left (GS.Ga R)
  refine ⟨vector_prop L _ h.smooth, vector_prop L _ h.surjective, vector_prop L _ ?_⟩
  apply (GS.prop_to_trivial _ _).mpr
  apply (Sch.prop_model_iff _ (GS.Ga.model R) _).mp
  change IsAffineHom (spMap _)
  infer_instance

end Props

theorem frames_properties_impl :
    Smooth (Props.proj L).scheme.left ∧
    Surjective (Props.proj L).scheme.left ∧
    IsAffineHom (Props.proj L).scheme.left := by
  have h := GS.SmoothExact.left (GS.Gm R)
  refine ⟨Props.frame_prop L _ h.smooth, Props.frame_prop L _ h.surjective,
    Props.frame_prop L _ ?_⟩
  apply (GS.prop_to_trivial _ _).mpr
  apply (Sch.prop_model_iff _ (GS.Gm.model R) _).mp
  change IsAffineHom (spMap _)
  infer_instance

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
