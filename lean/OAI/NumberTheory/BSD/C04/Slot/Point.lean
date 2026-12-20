module

public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C07.Pair.BoxLaw
import OAI.NumberTheory.BSD.Central.Point.Surjective
import OAI.NumberTheory.BSD.Central.Point.Sum
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C04.Slot.Extra

/-! Slot box laws and specialization to points. -/

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} {pr : Set Nat.Primes}

open OrderDual
open scoped HeckeWeil.AR.DualLen

variable [A.Tensor] {V : PlaceEnv A pr}
  {P : A.Point} {X : RDiag A pr} {B C D : Box}

private theorem point_bijective
    {B C : A.Bundle} (f : B ⟶ᵦ C)
    (hf : Bijective f.fiber) (hs : Surjective (P.map f)) :
    Bijective (P.map f) := by
  refine ⟨Hom.rk_eq_src.mp ?_,hs⟩
  rw [Hom.rk_eq_tgt.mpr hs,P.vol_obj,P.vol_obj]
  exact (Hom.vol_eq hf).symm

namespace BDiag
omit [A.Tensor] in
theorem good_slotCut (X : RDiag A pr) (B : Box) (w : ℝ) (C : Box) :
    (X.slot B w).DGood (X.slotCut B w C) := by
  unfold slotCut
  split
  · exact Bundle.Hom.good_ker _
  · exact (X.slot B w).good_top

namespace Pre
variable [SlotAPI] (hx : X.Pre V)
include hx

theorem len_slotCut (h : C ≤ B) (w : ℝ) :
    len (X.slotCut B w C) = X.rho * C.m := by
  rw [X.slotCut_eq h, DCut.len_def, ofDual_toDual, ← hx.slot_rank C w]
  rw [Bundle.rank, ← Hom.rk_eq_tgt.mpr (hx.res_fiber_surjective h w)]
  exact (Hom.rk_eq_sub _).symm

variable (hp : P.Good V.place)
section
include hp

theorem res_point_surjective (h : C ≤ B) (w : ℝ) :
    Surjective (P.map (X.res h w)) :=
  hp.surjective _ (hx.res_fiber_surjective h w)
    (fun p t _ => hx.res_red_surjective p h w t)

theorem dspec_slotCut (h : C ≤ B) (w : ℝ) :
    P.dspec _ (X.slotCut B w C) = toDual (P.map (X.res h w)).ker := by
  rw [X.slotCut_eq h, Point.dspec, ofDual_toDual,
    ← Hom.comap_bot, ← P.comap_spec_of_surjective (hx.res_point_surjective hp h w),
    P.spec_bot, Hom.comap_bot]

section pi
variable {ι : Type} {C : ι → Box}
  (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
include ha

theorem jointRes_point_surjective [Finite ι] (w : ℝ) :
    Surjective (P.map (X.jointRes h w)) :=
  hp.surjective _ (hx.jointRes_fiber_surjective h ha w)
    (fun p t _ => hx.jointRes_red_surjective h ha p w t)

theorem res_pi_point_surjective [Finite ι] (w : ℝ) :
    Surjective (Obj.Hom.pi fun i => P.map (X.res (h i) w)) := by
  rw [← P.piIso_pi]
  exact (P.piIso _).surjective.comp (hx.jointRes_point_surjective hp h ha w)

variable [Fintype ι] (hm : ∑ i, (C i).m = B.m)
include hm

theorem jointRes_point_bijective (w : ℝ) :
    Bijective (P.map (X.jointRes h w)) :=
  point_bijective _ (hx.jointRes_fiber_bijective h ha hm w)
    (hx.jointRes_point_surjective hp h ha w)

theorem res_pi_point_bijective (w : ℝ) :
    Bijective (Obj.Hom.pi fun i => P.map (X.res (h i) w)) := by
  rw [← P.piIso_pi]
  exact (P.piIso _).bijective.comp (hx.jointRes_point_bijective hp h ha hm w)

end pi

section prod
variable (h : C ≤ B) (g : D ≤ B) (ha : C.Apart D)
include ha

private theorem prod_surjective (w : ℝ) :
    Surjective (P.map ((X.res h w).prod (X.res g w))) :=
  hp.surjective _ (hx.res_prod_fiber_surjective h g ha w)
    (fun p t _ => ((V.place p).red_prod_surjective t _ _).mpr
      (hx.res_prod_red_surjective h g ha p w t))

theorem res_prod_point_surjective (w : ℝ) :
    Surjective ((P.map (X.res h w)).prod (P.map (X.res g w))) := by
  rw [← P.prodIso_prod]
  exact (P.prodIso _ _).surjective.comp (hx.prod_surjective hp h g ha w)

theorem res_prod_point_bijective (hm : C.m + D.m = B.m) (w : ℝ) :
    Bijective ((P.map (X.res h w)).prod (P.map (X.res g w))) := by
  rw [← P.prodIso_prod]
  exact (P.prodIso _ _).bijective.comp (point_bijective _
    (hx.res_prod_fiber_bijective h g ha hm w) (hx.prod_surjective hp h g ha w))

end prod

theorem boxLaw_dspec (B : Box) (w : ℝ) :
    BoxLaw B (fun C => P.dspec _ (X.slotCut B w C)) where
  mono h g := by
    rw [hx.dspec_slotCut hp (h.trans g), hx.dspec_slotCut hp g,
      ← hx.res_comp h g, P.map_comp, Hom.ker_comp]
    exact Hom.ker_le_comap _ _
  apart {C D} h g ha := by
    rw [hx.dspec_slotCut hp h, hx.dspec_slotCut hp g, disjoint_iff]
    let i := P.map (X.res h w)
    let j := P.map (X.res g w)
    change i.ker ⊔ j.ker = ⊤
    have surj : Surjective (i.prod j) := hx.res_prod_point_surjective hp h g ha w
    apply top_unique
    intro x _
    obtain ⟨y,e⟩ := surj (i x,0)
    change (i y,j y) = _ at e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    refine Cut.mem_sup.mpr ⟨x-y,?_,y, Hom.mem_ker.mpr h₂, sub_add_cancel x y⟩
    rw [Hom.mem_ker, map_sub, h₁, sub_self]
  law h := by
    rw [P.len_dspec, hx.len_slotCut h, DCut.total_dcut, P.vol_obj, hx.slot_rank,
      mul_assoc, mul_div_cancel₀ _ B.m_pos.ne']

end

theorem boxLaw (B : Box) (w : ℝ) : BoxLaw B (X.slotCut B w) :=
  hx.boxLaw_dspec (genPoint_good A V.place) B w


include hp in
theorem res_point_dmap (g : C ≤ B) (w : ℝ) (U : (X.slot C w).DCut) :
    (P.map (X.res g w)).dmap (P.dspec _ U) =
      P.dspec _ ((X.res g w).fiber.dmap U) :=
  congrArg toDual (P.comap_spec_of_surjective (hx.res_point_surjective hp g w) (ofDual U))

omit [SlotAPI] in
theorem srad_slotCut (g : C ≤ B) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (X.srad B p h).fiber.dmap (X.slotCut B b C) = X.slotCut B a C := by
  rw [X.slotCut_eq g, X.slotCut_eq g]
  apply congrArg toDual
  change (X.srad B p h).fiber.comap (X.res g b).fiber.ker = _
  rw [← Hom.ker_comp, ← Bundle.Hom.comp_fiber, hx.res_rad, Bundle.Hom.comp_fiber,
    Hom.ker_comp, Hom.ker_eq_bot.mpr (hx.sharp C p h).bijective.injective, Hom.comap_bot]

end Pre
omit [A.Tensor] in
theorem RLaw.res_slotCut (hx : X.RLaw) (g : C ≤ B) (h : D ≤ C) (w : ℝ) :
    (X.res g w).fiber.dmap (X.slotCut C w D) = X.slotCut B w D := by
  rw [X.slotCut_eq h, X.slotCut_eq (h.trans g), ← hx.res_comp h g, Bundle.Hom.comp_fiber,
    Hom.ker_comp]
  rfl

end BDiag
end OAI.NumberTheory.BSD
