module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Map

/-!
# Induced functor of propagator categories

A continuous additive functor preserving coefficient weights
(optionally transforming the auxiliary label) preserves propagation
estimates and induces a functor of depth categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [∀ A B : C, TopologicalSpace (A ⟶ B)]
  [∀ A B : D, TopologicalSpace (A ⟶ B)]
  {R R' : Type} (S : WSys.{w} C R) (T : WSys.{w} D R')

/-- A compatibility property sufficient for lifting a functor to depth categories. -/
structure WSys.Preserves (P : C ⥤ D) (ρ : R → R') : Prop where
  continuous : ∀ A B, Continuous (P.map (X := A) (Y := B))
  good {I : Type w} {A B : I → C} {F : ∀ i, A i ⟶ B i} {u r w}
    (h : S.Good u r w F) :
    T.Good u (fun i => ρ (r i)) w (fun i => P.map (F i))

variable {S T} {P : C ⥤ D} {ρ : R → R'}

lemma DWt.map {I : Type w} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {u l r w} (hf : DWt S u l r w F) (hp : S.Preserves T P ρ) :
    DWt T u l (fun i => ρ (r i)) w (fun i => (F i).map P) :=
  ⟨hf.source, hf.target, hf.regular, hp.good hf.entries⟩

lemma DBound.map {X Y : DSeq C} {F : Mat X Y} {l r}
    (hf : DBound S l r F) (hp : S.Preserves T P ρ) :
    DBound T l (ρ r) (F.map P) :=
  DWt.map hf hp

lemma IsPropagator.map {X Y : DSeq C} {F : Mat X Y}
    (hf : IsPropagator S F) (hp : S.Preserves T P ρ) :
    IsPropagator T (F.map P) := by
  obtain ⟨l, r, h⟩ := hf
  exact ⟨l, ρ r, h.map hp⟩

variable [Preadditive C] [Preadditive D] [P.Additive]
  [IsTopCat C] [IsTopCat D]
  [AddCommMonoid R] [AddCommMonoid R'] [SemilatticeSup R] [SemilatticeSup R']
  [S.Law] [T.Law]

namespace WSys.Preserves

variable (hp : S.Preserves T P ρ)

/-- Induced functor of propagator categories. -/
abbrev lift : DCat S ⥤ DCat T where
  obj X := ⟨X.seq.map P.obj⟩
  map f := ⟨f.mat.map P, IsPropagator.map f.good hp⟩
  map_id _ := MatSystem.hom_ext (Mat.map_id P)
  map_comp f g := MatSystem.hom_ext (Mat.map_comp P hp.continuous (f.pair g))

instance : hp.lift.Additive where
  map_add := MatSystem.hom_ext (Mat.map_add ..)

instance (𝕜 : Type*) [NormedField 𝕜] [Linear 𝕜 C] [Linear 𝕜 D] [P.Linear 𝕜]
    [S.LawLinear 𝕜] [T.LawLinear 𝕜] : hp.lift.Linear 𝕜 where
  map_smul _ _ := MatSystem.hom_ext (Mat.map_smul ..)

variable {X Y : DCat S}

lemma obj_seq (X : DCat S) : (hp.lift.obj X).seq = X.seq.map P.obj := rfl

lemma map_mat (f : X ⟶ Y) : (hp.lift.map f).mat = f.mat.map P := rfl

instance [P.Faithful] : hp.lift.Faithful where
  map_injective h :=
    MatSystem.hom_ext (Mat.map_injective P (congrArg MatSystem.Hom.mat h))

end WSys.Preserves

lemma Delayed.map {X Y : DCat S} {f : X ⟶ Y} {a : ℝ}
    (hf : Delayed a f) (hp : S.Preserves T P ρ) :
    Delayed a (hp.lift.map f) := by
  obtain ⟨l, r, ha, h⟩ := hf
  exact ⟨l, ρ r, ha, h.map hp⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
