module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Concerto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Projective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Plot

variable {I : Type} {R : Type*} [Ring R]
variable (L : Plot R) (b : Budget I) (S : I → Subring R)

/-- Tame matrices of exponential size. `ice_fits`: the Size condition is exactly exp(O(u)). -/
@[instance_reducible]
def trimBounds : Bounds (fun _ : I => R) where
  Size := b.ice.Fits
  size_zero := Budget.Fits.zero _
  size_one := Budget.Fits.one _
  size_add := Budget.Fits.add
  Good {m n} a := (L.bounds b S).Good a ∧ b.ice.Fits m ∧ b.ice.Fits n
  size_of_good h := h.2
  good_bit hm hn ha :=
    ⟨(L.bounds b S).good_bit (hm.mono b.ice_le.le) (hn.mono b.ice_le.le) ha, hm, hn⟩
  good_sub h k := ⟨(L.bounds b S).good_sub h.1 k.1, h.2⟩
  good_mul h k := ⟨(L.bounds b S).good_mul h.1 k.1, h.2.1, k.2.2⟩

abbrev trimControl := (L.trimBounds b S).strict

/-- Concrete idempotent matrices and arrows between them. -/
abbrev Trim := Proj (L.trimControl b S)

/- Inclusion in VP, as in Virtual. -/

@[instance_reducible]
def trimObj (X : L.Trim b S) : VP L b S :=
  .concrete (fun i => (Proj.eval _ i).obj X) X.good.1.2 X.good.1.1

lemma trimObj_concrete (X) : (L.trimObj b S X).IsConcrete := rfl

@[instance_reducible]
def ofTrim : L.Trim b S ⥤ VP L b S where
  obj := L.trimObj b S
  map f := ⟨fun i => (Proj.eval _ i).map f, f.good.1.2,
    (VP.good_iff_concrete (trimObj_concrete ..) (trimObj_concrete ..) _).mpr f.good.1.1⟩
  map_id _ := VP.Hom.ext fun i => (Proj.eval _ i).map_id _
  map_comp _ _ := VP.Hom.ext fun i => (Proj.eval _ i).map_comp _ _

instance : (L.ofTrim b S).Additive where
  map_add := VP.Hom.ext fun i => (Proj.eval _ i).map_add

instance : (L.ofTrim b S).Faithful where
  map_injective h :=
    Proj.Hom.ext <| MF.ext fun i => congrArg (fun f => (VP.Hom.raw f i).matrix) h

instance : (L.ofTrim b S).Full where
  map_surjective {X Y} f := by
    let rep : Proj.Rep X Y := {
      mat := VP.matrices f.raw
      good := ⟨⟨(VP.good_iff_concrete (trimObj_concrete ..) (trimObj_concrete ..) _).mp f.good,
        f.over⟩, Y.size, X.size⟩
      right := .of_eq Y.size X.size (MF.ext fun i => (f.raw i).right_matrix)
      left := .of_eq Y.size X.size (MF.ext fun i => (f.raw i).left_matrix) }
    refine ⟨rep.arrow, VP.Hom.ext fun i => Proj.Hom.ext_matrix ?_⟩
    exact congrArg (fun a => a i) rep.mat_arrow

variable {L b S}

/-- Lift any trim VP. -/
lemma ofTrim_lift {X : VP L b S} (hx : X.Trim) :
    (L.ofTrim b S).essImage X := by
  obtain ⟨p,h,o,m⟩ := hx
  have g := (VP.good_iff_compatible h h _).mp (VP.Hom.good (𝟙 X))
  let s := b.ice_fits.mpr m
  let Y : L.Trim b S := {
    n i := (p i).n
    e i := (p i).matrix
    good := ⟨⟨g, fun i => by
      dsimp
      rw [Presentation.matrix_eq]
      exact (o i).2.comp (o i).1⟩, s, s⟩
    idem := Control.Rel.of_eq s s <| MF.ext fun i => (p i).matrix_idem }
  refine ⟨Y, ⟨(Iso.symm ?_)⟩⟩
  have k := VP.Licensed.compatible (L.trimObj_concrete b S Y)
  exact {
    hom := ⟨fun i => (p i).iso.hom, fun i => (o i).1,
      (VP.good_iff_compatible h k _).mpr <| g.congr fun i => (p i).encode_iso_hom.symm⟩
    inv := ⟨fun i => (p i).iso.inv, fun i => (o i).2,
      (VP.good_iff_compatible k h _).mpr <| g.congr fun i => (p i).encode_iso_inv.symm⟩
    hom_inv_id := VP.Hom.ext fun i => (p i).iso.hom_inv_id
    inv_hom_id := VP.Hom.ext fun i => (p i).iso.inv_hom_id }

end BSD.Log.Plot

namespace BSD.P4
open Log P2

variable {R : Realization} [R.World]
variable {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}

/-- House's exponential-size concrete model. -/
abbrev TrimHouse (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :=
  R.plot.Trim b fun i => R.live.atSet (B i).s

abbrev fromTrim (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :
    TrimHouse R b B ⥤ House R b B :=
  R.plot.ofTrim b _

variable [Finite I] [LinearOrder I]

/-- **Wide sections** as a tame diagram of idempotents of exponential size,
naturally presenting the sections of the integral model.
It is itself a projective frame; hence we retain the guarantee for all
additive tests, now at the level of this concrete smaller-size category. -/
theorem Model.exists_wide_matrix (M : Model R) {w} (hw : M.Valid b B w) :
    ∃ W : {D : OTb b I // D.WideWith hw.margin} ⥤ TrimHouse R b B,
      IsProjectiveFrame hw.margin hw.margin FrameRule W ∧
      Nonempty (W ⋙ fromTrim R b B ⋙ reps (House R b B) ≅
        includePred _ ⋙ Γ (M.X b B w)) := by
  let inc := includePred (fun D : OTb b I => D.WideWith hw.margin)
  let G := inc ⋙ Γ (M.X b B w)
  let F := fromTrim R b B ⋙ reps (House R b B)
  have h (D) : F.essImage (G.obj D) := by
    obtain ⟨A,t,⟨e⟩⟩ := M.trim hw D.property
    obtain ⟨X,⟨j⟩⟩ := Plot.ofTrim_lift t
    exact ⟨X,⟨(reps _).mapIso j ≪≫ e⟩⟩
  let e := Functor.essImage.liftFunctorCompIso G F h
  refine ⟨_, .of_fully_faithful (fromTrim R b B) ?_, ⟨e⟩⟩
  exact ⟨_, M.frame hw, ⟨Functor.isoWhiskerLeft inc (ΓzeroIso _) ≪≫ e.symm⟩⟩

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
