module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Stage.Basic

/-!
# Basic pencils on a stage

The degree-two pencils on the individual factors (or via level one if divided).
We specify by `SetupAPI` that these have ample sum, and have the good properties
of `Pos.Defs` for extending pencil actions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

namespace Curve

open Classical in
/-- Pencil in degree two. See `pencil_s`, `pencil_t`. -/
@[irreducible]
def pencil (E : Geo) : Line.Pencil ((2:ℕ) • θ E) :=
  if h : CoordAPI ∧ ThetaSpec (θ E) (Z E) (X E) (Y E) then
    { s := Z E ^ 2
      t := X E
      hs := h.2.section_z.pow 2
      ht := h.2.section_x
      gen x := by
        have := h.1
        by_cases hz : IsUnit (Z E x)
        · exact Or.inl (hz.pow 2)
        · exact Or.inr ((coord x).nonunit hz).1 }
  else
    have hθ : θ E = 0 := (θ_cases E).resolve_left h
    { s := 1
      t := 1
      hs := by rw [hθ, smul_zero]; exact .one
      ht := by rw [hθ, smul_zero]; exact .one
      gen _ := Or.inl isUnit_one }

theorem pencil_s [CoordAPI] [ThetaAPI] (E : Geo) : (pencil E).s = Z E ^ 2 := by
  rw [pencil, dite_eq_left ⟨‹_›, ThetaAPI.spec E⟩]

theorem pencil_t [CoordAPI] [ThetaAPI] (E : Geo) : (pencil E).t = X E := by
  rw [pencil, dite_eq_left ⟨‹_›, ThetaAPI.spec E⟩]

end Curve

namespace stage

section
variable (E : Geo) (A : Type) [CommRing A] (t : Bool) (J : Scope)

/-- The basic system on a stage. -/
def setup : Line.Setup (stage E A t J) (↥J) where
  d i := ((2:ℕ) • Curve.θ (i.val.color.geo E)).pull (coord E A t J i.val)
  pen i := (Curve.pencil _).pull (coord E A t J i.val)

theorem setup_d (i : ↥J) :
    (setup E A t J).d i =
      (2:ℕ) • (Curve.θ (i.val.color.geo E)).pull (coord E A t J i.val) :=
  Line.nsmul_pull ..

theorem setup_pen_s [Curve.CoordAPI] [Curve.ThetaAPI] (i : ↥J) :
    ((setup E A t J).pen i).s =
      ((coord E A t J i.val).val (Curve.Z (i.val.color.geo E))) ^ 2 := by
  change (coord E A t J i.val).val (Curve.pencil _).s = _
  rw [Curve.pencil_s, map_pow]

theorem setup_pen_t [Curve.CoordAPI] [Curve.ThetaAPI] (i : ↥J) :
    ((setup E A t J).pen i).t =
      (coord E A t J i.val).val (Curve.X (i.val.color.geo E)) := by
  change (coord E A t J i.val).val (Curve.pencil _).t = _
  rw [Curve.pencil_t]

end

variable {E : Geo} {A B : Type} [CommRing A] [CommRing B]
variable {s t : Bool} {I J : Scope} {i : Axis}

section
variable {f : Hom (stage E B s I) (stage E A t J)}

theorem setup_d_pull (hi : i ∈ I) (hj : i ∈ J)
    (h : (coord E A t J i).comp f = coord E B s I i) :
    ((setup E A t J).d ⟨i,hj⟩).pull f = (setup E B s I).d ⟨i,hi⟩ := by
  rw [setup_d, setup_d, Line.nsmul_pull, ← Line.pull_comp, h]

theorem setup_pen_s_pull (hi : i ∈ I) (hj : i ∈ J)
    (h : (coord E A t J i).comp f = coord E B s I i) :
    f.val (((setup E A t J).pen ⟨i,hj⟩).s) = ((setup E B s I).pen ⟨i,hi⟩).s :=
  congrArg (fun k => k.val (Curve.pencil _).s) h

theorem setup_pen_t_pull (hi : i ∈ I) (hj : i ∈ J)
    (h : (coord E A t J i).comp f = coord E B s I i) :
    f.val (((setup E A t J).pen ⟨i,hj⟩).t) = ((setup E B s I).pen ⟨i,hi⟩).t :=
  congrArg (fun k => k.val (Curve.pencil _).t) h

end

theorem setup_d_resize (hi : i ∈ I) (hj : i ∈ J) :
    ((setup E A t J).d ⟨i,hj⟩).pull (resize E A t I J) =
      (setup E A t I).d ⟨i,hi⟩ :=
  setup_d_pull hi hj (coord_comp_resize hj)

theorem setup_d_change (φ : A →+* B) (j : ↥J) :
    ((setup E A t J).d j).pull (stage.change E φ t J) = (setup E B t J).d j := rfl

theorem setup_d_proj_one (j : ↥J) :
    ((setup E A false J).d j).pull (proj E A J 1) = (setup E A true J).d j :=
  setup_d_pull j.property j.property coord_comp_proj_one

class SetupAPI : Prop where
  setup_good (E : Geo) (A : Type) [CommRing A] [Smooth E A] (t : Bool) (J : Scope) :
    (setup E A t J).Good
  setup_ample (E : Geo) (A : Type) [CommRing A] [Smooth E A] (t : Bool) (J : Scope) :
    (∑ i, (setup E A t J).d i).Ample

export SetupAPI (setup_good setup_ample)

end stage

end OAI.NumberTheory.BSD.AG
