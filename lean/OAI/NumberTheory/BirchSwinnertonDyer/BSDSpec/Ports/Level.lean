module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Evaluates

/-!
# Growth-level realization, curvature and lengths

Square-root speed levels on lanes (`Dock.lane`, `Dock.Emits`).
We form the disk functor `grow` using a colimit over all positive
speeds. E.g., for an object with coordinates at nonnegative depths,
these are precisely the growth germs: a germ locally bounded by
some growth level. Transition maps are not assumed injective.

For the curvature formula on all disks we package the entire system
of disk functors, for entire series as well as growth (`Spray` included).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal


variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

namespace Disk

abbrev Speed := {s : ℝ // 0 < s}

section
variable (C : Canvas B) (D : Dock B)

/-- Lane, in entire series category. -/
abbrev deck (X : D.Obj) : C.C :=
  C.base.symm (D.lane X)

/-- Entire series represents the indicated matrix of series from
speed s to speed t. -/
def Levels {X Y : D.Obj} (f : X ⟶ Y) (s t : Speed)
    (g : deck C D X ⟶ deck C D Y) : Prop :=
  ∀ n, D.Emits f s t n
    (eqToHom (C.base.apply_symm_apply (D.lane X)).symm ≫
      C.coeff g n ≫ eqToHom (C.base.apply_symm_apply (D.lane Y)))

end
variable (D : Dock B)

/-- System of growth realizations. -/
structure Storm extends Spray B where
  /-- Transition map (represents identity of the depth array
  from speed s to larger speed t). -/
  lift (X : D.Obj) (s t : Speed) (h : s ≤ t) : deck C D X ⟶ deck C D X
  scales (X s t h) : Levels C D (𝟙 X) s t (lift X s t h)

  grow (i : Index) (d : Closed) : D.Obj ⥤ (W i).Q.Δ
  [additive (i : Index) (d : Closed) : (grow i d).Additive]
  enter (i : Index) (d : Closed) (X : D.Obj) (s : Speed) :
    ((germ i).O d).obj (deck C D X) ⟶ (grow i d).obj X
  enter_lift (i d X s t h) :
    ((germ i).O d).map (lift X s t h) ≫ enter i d X t = enter i d X s
  colimit (i d X) (Z : (W i).Q.Δ)
      (a : Speed → (((germ i).O d).obj (deck C D X) ⟶ Z))
      (ha : ∀ s t h, ((germ i).O d).map (lift X s t h) ≫ a t = a s) :
    ∃! b, ∀ s, enter i d X s ≫ b = a s

  /-- Action from each level: realized by the series to
  every sufficiently high level. -/
  promotes {X Y : D.Obj} (f : X ⟶ Y) (s : Speed) :
    ∀ᶠ t in atTop, ∃ g, Levels C D f s t g ∧
      ∀ i d, enter i d X s ≫ (grow i d).map f =
        ((germ i).O d).map g ≫ enter i d Y t

attribute [instance] Storm.additive

variable {D}

/-- Disk theorem on the spray and curvature-length identity on
growth realizations. For the latter, one also has validity of
the prescription for the potential from `Dock.Stable`. -/
def Records (S : Storm D) : Prop :=
  Evaluates S.toSpray ∧
  ∀ Q : Pair D, Q.Jumps →
    ∃ μ, Curvature Q.potential μ ∧
      ∀ i d, Reads (S.W i) Q.toBPair (S.grow i d) (μ.val d.set)

end Disk

/-- Disk realization and curvature formula, also on growth levels. -/
def DiskResult (D : Dock B) : Prop :=
  ∃ S : Disk.Storm D, Disk.Records S

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
