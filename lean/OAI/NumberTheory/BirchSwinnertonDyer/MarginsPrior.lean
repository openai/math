module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Register

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.LocalImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex

/-!
# Margins around the trace classes

Diagram and equations, local and global, already before determining
the whole of Sha.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open BSDSpec.Quintic BSDSpec.Quintic.Margins
open Common CategoryTheory Wheel

attribute [local instance] quad field

open BSDSpec.Abelian in
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

open P6.Three89 (F1 R)
open Opening hiding L

attribute [local instance] Opening.field

public abbrev turns := res B key lamp
abbrev whole := res Y.X key lamp

open BSDSpec.Abelian
open scoped Classical

public lemma dim : F'.dim = 1 := (same_dim _ _ right.e.symm).trans F1.dim_eq_one

lemma ten : whole.X.dim = 10 := by
  rw [whole,width,Y,width,dim]

lemma ppav :
    ∃ P : BiLine whole.X.spec whole.X.spec, P.IsDuality ∧ P.IsPolarization (-𝟙 _) := by
  obtain ⟨S,h⟩ := EC.exists_seal ⟨F',dim⟩
  let P := whole.PX (Y.PX S)
  refine ⟨P.spec, (Biext.spec_isDuality ..).mpr
      (whole.px_isDuality (Y.px_isDuality h.dual)),
    (P.spec_isPolarization_linear (-𝟙 _) P.linear_isAdjoint).mpr ?_⟩
  simpa using positive whole (positive Y h.polar)

public lemma surj : Function.Surjective (turns.diag.onPts ℚ) :=
  left.diagonal p setup.twice

public lemma places (v : Place ℚ) :
    Function.Surjective (turns.aug.onPts v.Completion) := by
  rcases v with q|u
  · change Nat.Primes at q
    obtain ⟨d⟩ := pulse lamp ℚ_[q]
    refine left.trace_all d (fun r hr hs => ?_)
    by_cases h : q.val = 2
    · obtain rfl : q = ⟨2, by decide⟩ := Subtype.ext h
      exact Fiber.Dyad.second d.c r hr hs
    · exact Fiber.Local.local_second q F1 d.c (P6.Three89.tamagawa ..) h r hr hs
  · obtain ⟨d⟩ := pulse lamp ℝ
    refine left.trace_all d (fun r _ _ => ⟨0,by simp, fun g => ?_⟩)
    let y := Real.sqrt 11
    have h : d.c.u ^ 2 = (algebraMap ℝ _ y)^2 := by
      rw [d.c.sq,← map_pow,Real.sq_sqrt (by norm_num), map_ofNat]
    rw [Twist.mark,map_zero,sub_zero,_root_.ite_eq_left]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e <;> simp [e] <;> exact g.commutes y

lemma places_spec (C : Completions ℚ) (w) :
    Function.Surjective (turns.aug.onPts (C.atPlace w).F) := by
  obtain ⟨v,rfl⟩ := placeEquivIndex.surjective w
  let e : (C.atPlace (placeEquivIndex v)).F ≃ₐ[ℚ] v.Completion :=
    {(C.localEquiv v).toRingEquiv with commutes' := by intro; simp}
  intro x
  obtain ⟨z,hz⟩ := places v (B.mapPts e.toAlgHom x)
  refine ⟨turns.X.mapPts e.symm.toAlgHom z, ?_⟩
  rw [GS.NatHom.onPts_mapPts,hz,GS.mapPts_mapPts, AlgEquiv.symm_comp, GS.mapPts_id]

public lemma scene : Scene D R T where
  av := F'.spec_isAV
  avB := B.spec_isAV
  ppav := ⟨whole.X.spec_isAV,whole.X.spec_dim.trans ten,ppav⟩
  localTrace C w := ⟨Fiber.localTrace C w,places_spec C w⟩
  quintic := setup.globalTrace
  stable := Twist.stable surj
  quadratic := Twist.trace_iff surj
  compositum := compositum
  equations := ⟨equations⟩

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins.prior : BSDSpec.Quintic.Margins.Prior :=
  ⟨field,H,Opening.field,inferInstance,Opening.labeling,fieldData,F1.spec,F'.spec,Fiber.shape,
    b,b',Fiber.kernel,T,D,R,F1.spec_isAV,Opening.A.spec_isAV,Fiber.coord_R,
    linkage,Fiber.optimal _,scene⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin
