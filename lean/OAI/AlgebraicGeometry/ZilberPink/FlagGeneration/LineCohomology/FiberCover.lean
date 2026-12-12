module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CurveFamily
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.MarkedFibers

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# A fixed view onto the line

We use two covers: full fiber of `Mark` over p, and for interior p
the chosen fiber over a marking. Package for working with either.
-/

open Set _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
variable {B : BoundaryPair E ι} {G : Geometry B}

def plane (G : Geometry B) (p : B.H.Pt) : Set ℂ := {z | (G.eval p).eval z ≠ 0}

structure View (G : Geometry B) (p : B.H.Pt) (Y : Type) [TopologicalSpace Y] where
  geom : G.Good
  see : C(Y,G.H.Mark)
  z : Y → ℂ
  base (y) : G.base.pt (G.H.loc (see y)) = p
  coord (y) : G.H.loc (see y) G.z = z y
  plane_cover : IsCoveringMapOn z (plane G p)
  ne : Nonempty Y

namespace View
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

include V in
lemma monic : (G.eval p).Monic := V.geom.monic.map _

lemma mem (y) : V.z y ∈ plane G p := by
  have h := G.good_coord (G.H.loc (V.see y))
  rw [V.base,V.coord] at h
  exact h

lemma nz (y) : V.z y ≠ 0 := fun h => V.mem y (by
  rw [h, ← coeff_zero_eq_eval_zero, Plain.Strip.eval, coeff_map, V.geom.zero, map_zero])

def proj (y : Y) : plane G p := ⟨V.z y,V.mem y⟩

lemma covering : IsCoveringMap V.proj := by
  exact (V.plane_cover.isCoveringMap_restrictPreimage _).comp_homeomorph
    { toFun := fun y => ⟨y,V.mem y⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma range_z : Set.range V.z = plane G p := by
  have c : PathConnectedSpace (plane G p) := isPathConnected_iff_pathConnectedSpace.mp
    (G.isPathConnected_good V.monic.ne_zero)
  refine Set.Subset.antisymm (range_subset_iff.mpr V.mem) (fun z hz => ?_)
  let y := V.ne.some
  obtain ⟨x,e⟩ := V.covering.monodromy
    (.mk (PathConnectedSpace.somePath (V.proj y) ⟨z,hz⟩)) ⟨y,rfl⟩
  exact ⟨x,congrArg (Subtype.val (p := (· ∈ plane G p))) e⟩

lemma finite : (Set.range V.z)ᶜ.Finite := by
  rw [V.range_z]; exact G.finite_bad V.monic.ne_zero

lemma lh : IsLocalHomeomorph V.z :=
  fun y => V.plane_cover.isLocalHomeomorphOn y (V.mem y)

lemma loc_eq {x y} (h : V.z x = V.z y) :
    G.H.loc (V.see x) = G.H.loc (V.see y) :=
  G.ext_pt (by rw [V.base,V.base]) (by rw [V.coord,V.coord,h])

end View

namespace Geometry

def fullSet (G : Geometry B) (p : B.H.Pt) : Set G.H.Mark :=
  {s | G.base.pt (G.H.loc s) = p}

def fullView (h : G.Good) (p : B.H.Pt) : View G p (fullSet G p) where
  geom := h
  see := ⟨_,continuous_subtype_val⟩
  z y := G.H.loc y G.z
  base y := y.prop
  coord _ := rfl
  plane_cover := slice G.toStrip p _ (fun _ hx => hx)
    (fun _ hg _ w _ => hg w)
  ne := by
    have m : (G.eval p).Monic := h.monic.map _
    obtain ⟨z,hz⟩ := (G.isPathConnected_good m.ne_zero).nonempty
    obtain ⟨s,e⟩ := G.H.surjective (G.make p z hz)
    exact ⟨⟨s,show G.base.pt _ = p by rw [e]; exact G.make_base ..⟩⟩

lemma open_over : G.Over G.open B.loc G.interior.incl :=
  G.shrink_over (bedShrinks B)

end Geometry

def place (B : BoundaryPair E ι) (b : B.U.Mark) : B.H.Pt := B.loc.pt (B.U.loc b)

lemma place_off (b : B.U.Mark) : ¬ Geometry.Edge (place B b) := by
  change B.coord _ none ≠ 0
  rw [place,B.coord_loc]
  exact ((B.good_open _).mp (B.open.good_coord _)).2

namespace Geometry.Choice.Good
variable {M : G.Choice} (h : M.Good)
include h

lemma base_open (s) : G.open.base.pt (G.U.loc s) = B.U.loc (M.openBase.lift s) := by
  rw [Pass.loc_lift,h.base]

lemma loc_base {b} {s} (hs : s ∈ M.Fiber b) :
    G.open.base.pt (G.U.loc s) = B.U.loc b :=
  (h.base_open s).trans (congrArg _ hs)

lemma base_lift (s) :
    G.base.pt (G.H.loc (M.lift.lift s)) = place B (M.openBase.lift s) := by
  rw [Pass.loc_lift,h.incl, open_over.base_pt, h.base_open]; rfl

lemma z_lift (s) : G.H.loc (M.lift.lift s) G.z = G.U.loc s G.open.z := by
  rw [Pass.loc_lift,h.incl]; exact open_over.z_pt _

def view (m : G.Good) (b : B.U.Mark) : View G (place B b) (M.Fiber b) where
  geom := m
  see := ⟨_,M.lift.lift.continuous.comp continuous_subtype_val⟩
  z y := G.U.loc y G.open.z
  base y := (h.base_lift y).trans (congrArg _ y.prop)
  coord y := h.z_lift y
  plane_cover := by
    have e : G.eval (place B b) = G.open.eval (B.U.loc b) :=
      (G.shrink_eval (bedShrinks B) _).symm
    rw [plane,e]
    apply slice G.open _ _ (fun _ hx => h.loc_base hx)
    intro V _ g hg z w hz
    have l t := (h.base_open _).symm.trans (hg t)
    exact (B.U.covering.const_of_comp
      (M.openBase.lift.continuous.comp g.continuous)
      (fun a a' => (l a).trans (l a').symm) w z).trans hz
  ne := by have := h.simple b; infer_instance
