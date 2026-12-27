module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BoxOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# The rectangular scalar
-/

namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {G : Layout I P S r}

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

namespace Rep.Cert

variable (c : ρ.Cert L M)

variable (g : G.FastBoxes)

/-- Scalar by pole boxes; seams ignored. -/
@[instance_reducible]
def scalar : Scalar G L M where
  toScalarOps := c.ops g
  laws := c.laws g
  lift_mul x _ _ _ d e f h :=
    VP.Hom.liftWith (c.mul x (g.fits d) (g.fits e) (g.fits f) (fun i => (h i).1))
      (fun u => c.iso_mul x (g.fits d) (g.fits e) (g.fits f)
        (fun i => pole_injective (congrArg Twist.pole (u i))))
  lift_unit d h :=
    VP.Hom.liftWith (c.unit (g.fits d) (fun i => (h i).1))
      (fun u => c.iso_unit (g.fits d) (fun i => pole_injective (congrArg Twist.pole (u i))))

lemma scalar_raw {D} (d : G.Good D) : (c.scalar g).raw d = ρ.rect.obj (G.box d) := rfl

lemma scalar_rawMap {D E} (d : G.Good D) (e : G.Good E) (h : D ≤ E) :
    (c.scalar g).rawMap d e h = inc ρ.rect (G.box_le d e h) := rfl

lemma scalar_obj {D} (d : G.Fits b Ω D) : (c.scalar g).obj d = c.obj (g.fits d) := rfl

lemma scalar_map {D E} (d : G.Fits b Ω D) (e : G.Fits b Ω E) (h : D ≤ E) :
    (c.scalar g).map d e h = c.map (g.fits d) (g.fits e) (fun i => (h i).1) := rfl

lemma scalar_mul {s t z : ι → Set I} (x : ∀ i, Forked (s i) (t i) (z i)) {D E F}
    (d : G.Fits b s D) (e : G.Fits b t E) (f : G.Fits b z F)
    (h : ∀ i, (D i).boxplus r (E i) ≤ F i) :
    (c.scalar g).mul x d e f h =
      c.mul x (g.fits d) (g.fits e) (g.fits f) (fun i => (h i).1) := rfl

lemma scalar_unit {D} (d : G.Fits b Ω D) (h : ∀ i, Twist.base r ≤ D i) :
    (c.scalar g).unit d h = c.unit (g.fits d) (fun i => (h i).1) := rfl

variable (S) [Controls S] [Controls P] [ControlsMass P]

/-- The rectangular scalar system. -/
abbrev rectangular : Scalar (RectLayout I S r) L M :=
  c.scalar Layout.fastBoxes_rect

end Rep.Cert
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
