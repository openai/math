module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ScaleCost


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits
open Depth BSD.Bound SharedCat P3.Stars
open Wide


namespace Wide.Band.Hom

lemma pushes_of_bound {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {X Y : Band C} {f : X ⟶ Y} {a K : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → f.Allows x (Real.exp a * x - K))
    (c : X.Coords) (d : Y.Coords) :
    (f.laurent c d).mat.Pushes a := by
  refine ⟨0, K+1, ?_⟩
  intro y x ne hx
  have e := f.laurent_bound c d (h x hx) ne
  change Real.exp a * (x : ℤ) - _ ≤ (y : ℤ)
  linarith

lemma pushes_of_fits {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {X Y : Band C} {f : X ⟶ Y} {t : Toll} {a b K : ℝ}
    (r : f.Fits t) (le : a ≤ b)
    (h : ∀ x : ℝ, t x ≤ max (Real.exp a * x) (Real.exp b * x) + K)
    (c : X.Coords) (d : Y.Coords) :
    (f.laurent c d).mat.Pushes a := by
  refine pushes_of_bound (K:=K) (fun x hx => (r x).mono le_rfl ?_) c d
  specialize h (-x)
  rw [max_eq_left (mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr le) (by simpa))] at h
  unfold Toll.edge
  linarith

end Wide.Band.Hom


open Shore

namespace Shore

variable {R : P2.Realization}

abbrev spindle (X : Shore R) : Roll R.W.tameA := ⟨X.B.out⟩

/-- Forget Betti to maximal (tame localization regime). -/
abbrev swells (R : P2.Realization) : Shore R ⥤ RCat R.W.tameA .G :=
  betti R ⋙ RCat.up _ (Regime.L_le _)

abbrev Hom.rot {X Y : Shore R} (f : X ⟶ Y)
    (l : f.betti.mat.Literal) {a : ℝ} (p : f.betti.mat.Pushes a) :
    X.spindle ⟶ Y.spindle :=
  ⟨f.betti.mat, l, ⟨_, p⟩, ((swells R).map f).rbound⟩

end Shore

namespace Calm

variable {R : P2.Realization}

lemma carry_push {X Y : Calm R} (f : X ⟶ Y) :
    f.carry.betti.mat.Pushes 0 := by
  obtain ⟨a, hf⟩ := f.exists_good
  exact Mat.Drop.pushes ((hf.flat ()).bettiLA)

abbrev spindle (R : P2.Realization) : Calm R ⥤ Roll R.W.tameA where
  obj X := X.toShore.spindle
  map f := f.carry.rot f.bettiLA.literal (carry_push f)
  map_id X := Roll.gust.map_injective (((carry R) ⋙ swells R).map_id X)
  map_comp f g := Roll.gust.map_injective (((carry R) ⋙ swells R).map_comp f g)

instance : (spindle R).Additive :=
  ⟨fun {_ _ f g} => Roll.gust.map_injective (((carry R) ⋙ swells R).map_add (f:=f) (g:=g))⟩

end Calm


namespace Ribbon.Valid

variable {C : Context} {X Y : Ribbon}
    (hx : X.Valid C) (hy : Y.Valid C) (h : X.Via Y) (A : Primary)

lemma pushes_ferry :
    (hx.ferry hy h A).betti.mat.Pushes (X.star.connector Y.star).lo :=
  Band.Hom.pushes_of_fits
    (hx.fits_passage hy h (q:=0) (r:=0) (A := .template A.obj)
      (.inr A.obj.kTrivial_template) Shore.arch)
    (hy.arithmetic.connector h.star).lo_le_hi
    (Spoke.primaryFee_le _ _ _)
    (hx.shore A).basis.coords (hy.shore A).basis.coords

end Ribbon.Valid

namespace Context

variable (C : Context) (Y : Primary)

abbrev rotor : C.Coast ⥤ Roll C.R.W.tameA where
  obj a := ((C.pond Y).obj a).spindle
  map {a b} f := ((C.pond Y).arr (leOfHom f)).rot
    ((C.rock_valid a).spyLA (C.rock_valid b) Y).literal
    ((C.rock_valid a).pushes_ferry (C.rock_valid b) (C.rock_via (leOfHom f)) Y)
  map_id a := Roll.gust.map_injective
    ((congrArg (swells C.R).map ((C.pond_laws Y).arr_refl a)).trans
      ((swells C.R).map_id _))
  map_comp f g := Roll.gust.map_injective
    ((congrArg (swells C.R).map ((C.pond_laws Y).arr_trans (leOfHom f) (leOfHom g))).trans
      ((swells C.R).map_comp _ _))

lemma rotor_empty (a : C.Coast) (e : a.val.mask = ∅) :
    IsZero ((C.rotor Y).obj a) := by
  have n : a.times = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨t,h⟩
    obtain ⟨x,hx,_⟩ := (a.val.positive_iff (t := t) (g := fun _ => ())).mp h
    exact Set.not_nonempty_empty (e ▸ (⟨x,hx⟩ : a.val.mask.Nonempty))
  rw [IsZero.iff_id_eq_zero]
  apply Roll.gust.map_injective
  exact ((C.pond_laws Y).toLaws.isZero n |> (swells C.R).map_isZero).eq_of_tgt ..  -- uses map_id

lemma rotor_timed : Timed (C.rotor Y) := by
  intro a b f d hd
  obtain e|n := b.val.mask.eq_empty_or_nonempty
  · rw [(rotor_empty C Y b e).eq_of_tgt ((C.rotor Y).map f) 0]
    exact .zero
  · exact ((C.rock_valid a).pushes_ferry (C.rock_valid b)
        (C.rock_via (leOfHom f)) Y).mono (Rect.le_spoke_delay (leOfHom f) n hd)

variable {Y} {Z : Primary}

abbrev rotorCoeff (f : Y ⟶ Z) : C.rotor Y ⟶ C.rotor Z where
  app a := (Calm.spindle _).map (C.cCoeff f a)
  naturality a b e := by
    apply Roll.gust.map_injective
    have h := CommSq.mk ((C.pondCoeff f).naturality (.arr (leOfHom e)))
    exact (h.map (swells C.R)).w

end Context

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
