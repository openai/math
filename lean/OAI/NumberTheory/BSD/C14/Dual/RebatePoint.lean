module

public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Central.Point.Regular
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
public import OAI.NumberTheory.BSD.C14.Dual.Rebate
import OAI.NumberTheory.BSD.Central.Point.RegularOps

/-!
# Rebate at points

Specialization loss for a regular map. At points of places, we transport
the dual fee inequality for integral maps into this notation. Weight is
place weight times duration (lengths at a point are normalized).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]

namespace Point

variable (P : A.Point) (B D : A.Bundle)

/-- Loss of a regular map, restricted to X modulo Y: increase in kernel length.
Dual orientation as throughout C14 (thus X at the codomain of f). -/
def dloss (f : B.fiber ⟶ₒ D.fiber) (X : D.DCut) (Y : B.DCut) : ℝ :=
  len (P.dspec D X ⊓ (P.rhom B D f).dcomap (P.dspec B Y)) -
    len (X ⊓ f.dcomap Y)

theorem dloss_gap (f : B.fiber ⟶ₒ D.fiber) (X : D.DCut) (Y : B.DCut) :
    P.dloss B D f X Y =
      gap X (f.dcomap Y) - gap (P.dspec D X) ((P.rhom B D f).dcomap (P.dspec B Y)) := by
  rw [gap_eq,gap_eq,P.len_dspec,sub_sub_sub_cancel_left]
  rfl

theorem dloss_image (f : B.fiber ⟶ₒ D.fiber) (X : D.DCut) (Y : B.DCut) :
    P.dloss B D f X Y =
      len (Y ⊔ f.dmap X) - len (P.dspec B Y ⊔ (P.rhom B D f).dmap (P.dspec D X)) := by
  rw [dloss_gap, ← Hom.gap_dmap, ← Hom.gap_dmap, gap_eq_sup, gap_eq_sup, P.len_dspec,
      sub_sub_sub_cancel_right, sup_comm Y, sup_comm (P.dspec B Y)]

variable {B D}

theorem dloss_fiber (f : B ⟶ᵦ D) (X : D.DCut) (Y : B.DCut) :
    P.dloss B D f.fiber X Y =
      len (P.dspec D X ⊓ (P.map f).dcomap (P.dspec B Y)) -
        len (X ⊓ f.fiber.dcomap Y) := by
  rw [dloss,rhom_fiber]

theorem dloss_nonneg {f : B.fiber ⟶ₒ D.fiber} (hf : P.Regular B D f) (X : D.DCut) (Y : B.DCut) :
    0 ≤ P.dloss B D f X Y := by
  unfold dloss
  rw [sub_nonneg, ← P.len_dspec D (X ⊓ f.dcomap Y)]
  exact len_mono (le_inf (P.spec_mono D le_sup_left) (hf.sync.respect le_sup_right))

/-- Loss only increases on postcomposition with a regular map carrying X' to X (dually). -/
theorem dloss_comp_ge {D' : A.Bundle}
    {f : B.fiber ⟶ₒ D.fiber} (hf : P.Regular B D f)
    {g : D.fiber ⟶ₒ D'.fiber} (hg : P.Regular D D' g) (X' : D'.DCut) (Y : B.DCut) :
    P.dloss B D f (g.dmap X') Y ≤ P.dloss B D' (g ∘ₒ f) X' Y := by
  have h : (P.rhom D D' g).dmap (P.dspec D' X') ≤ P.dspec D (g.dmap X') :=
    Hom.dmap_le_iff_le_dcomap.mpr (hg.sync.respect (Hom.dmap_le_iff_le_dcomap.mp le_rfl))
  rw [dloss_image,dloss_image,hg.rhom_comp hf,Hom.comp_dmap,Hom.comp_dmap]
  exact sub_le_sub le_rfl (len_mono (sup_le_sup le_rfl ((P.rhom B D f).dmap_mono h)))

end Point

namespace Place

variable [A.TorsionComplete] [BarePlace.EvalGap] (v : A.Place) (t : ℝ) (ht : 0 < t) {B D : A.Bundle}

theorem dloss_bridge (f : B ⟶ᵦ D) (X : D.DCut) (Y : B.DCut) :
    t * (v.point t ht).dloss B D f.fiber X Y =
      v.deficit t f X Y := by
  rw [deficit, Point.dloss_fiber, mul_sub, v.len_dspec, max_eq_left ht.le]
  congr 1
  set Z := v.dspec t D X ⊓ ((v.redL t).map f.obj).dcomap (v.dspec t B Y)
  change t * len (v.dcutK t D Z) = len Z
  rw [BarePlace.len_dcutK, mul_div_cancel₀ _ ht.ne']

theorem point_rebate (f : B ⟶ᵦ D)
    {X : D.DCut} {Y : B.DCut} (hx : D.DGood X) (hy : B.DGood Y) :
    D.fee (X ⊓ f.fiber.dcomap Y) + B.fee (Y ⊔ f.fiber.dmap X) +
      v.n * t * (v.point t ht).dloss B D f.fiber X Y ≤ D.fee X + B.fee Y := by
  rw [mul_assoc, v.dloss_bridge]
  exact v.rebate t f hx hy

theorem sum_point_rebate {ι : Type*} (v : ι → A.Place) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (f : B ⟶ᵦ D)
    {X : D.DCut} {Y : B.DCut} (hx : D.DGood X) (hy : B.DGood Y)
    (S : Finset ι) (hc : (S : Set ι).Pairwise fun i j => (v i).coprime (v j)) :
    D.fee (X ⊓ f.fiber.dcomap Y) + B.fee (Y ⊔ f.fiber.dmap X) +
      ∑ i ∈ S, (v i).n * t i * ((v i).point _ (ht i)).dloss B D f.fiber X Y ≤
        D.fee X + B.fee Y := by
  simp_rw [mul_assoc, dloss_bridge]
  exact sum_rebate v t f hx hy S hc

end Place
end OAI.NumberTheory.BSD.AC
