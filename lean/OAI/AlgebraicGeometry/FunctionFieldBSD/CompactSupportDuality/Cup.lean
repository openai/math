module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Circ
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameAPI
import Mathlib.Algebra.Category.Grp.Injective

/-!
# From a degree map to a trace calibrated on cup operations

Start with degree on Weil degree two, vanishing on the arithmetic
image. Extend its negative up the boundary to a rational-valued
functional on degree three of the fiber of `hs`. Reduce modulo one
and descend to the arithmetic degree three. We check calibration by
a cochain chase.
-/

open OAI.NumberTheory.Transcendence Cx Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open Sel

section
open Cx.fiber

/-- A simultaneous lift in two fiber sequences. -/
private lemma lift_both {X : Cx} {Y : Cx} (f : X ⟶ₖ Y) (n : ℕ) (a : (X.mf n).H 3) (z : Y.H 2)
    (e : (f.mf n).H 3 a = δ _ (j := 3) rfl z) :
    ∃ t : (fiber f).H 3, (π f).H 3 t = (π _).H 3 a ∧ δ f (j := 3) rfl z = -(n • t) := by
  have h : (2 : ℤ) + 1 = 3 := rfl
  obtain ⟨a,ha,rfl⟩ := cl_surj a
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  rw [Hom.H_cl _ ha,δ_cl h hz,cl_eq_cl (ha.map _) (cycle_δ_mk h hz),bdry_iff h] at e
  obtain ⟨u,hu⟩ := e

  let t : (fiber f).E 3 := fiber.mk (fst a) (fst u)
  have ht : (fiber f).Cycle t := (cycle_mk ..).mpr ⟨cycle_fst ha,by
    simpa [Hom.mf] using! congrArg fst hu.symm⟩
  refine ⟨(fiber f).cl t, ?_, ?_⟩
  · rw [Hom.H_cl _ ha,Hom.H_cl _ ht]; rfl
  rw [← natCast_zsmul,← cl_zsmul _ ht,← cl_neg (ht.zsmul _),δ_cl h hz,
    cl_eq_cl (cycle_δ_mk h hz) (ht.zsmul _).neg, bdry_iff h]
  refine ⟨fiber.mk (snd a) (-snd u), fiber.ext ?_ ?_⟩
  · simp [t]
    exact ((fiber.cycle_iff _).mp ha).2.symm
  · have e : n • fst u - Y.d (sub_add_cancel _ _) (snd u) = f.f 2 (snd a) - -z :=
      congrArg snd hu
    change f.f 2 (snd a) - Y.d (sub_add_cancel _ _) (-snd u) = -z - -((n : ℤ) • fst u)
    rw [map_neg,natCast_zsmul,sub_eq_iff_eq_add'.mp e]
    abel


end

section

variable {X Y D : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup D]

public lemma factor (f : X →+ Y) (g : X →+ D) (hs : Surjective f)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ u : Y →+ D, ∀ x, u (f x) = g x := by
  obtain ⟨u,hu⟩ := (f.liftOfSurjective hs).symm.surjective ⟨g,fun x => h x⟩
  exact ⟨u,DFunLike.congr_fun (congrArg Subtype.val hu)⟩

private lemma factor_div [DivisibleBy D ℤ] (f : X →+ Y) (g : X →+ D)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ u : Y →+ D, ∀ x, u (f x) = g x := by
  obtain ⟨u,hu⟩ := factor f.rangeRestrict g f.rangeRestrict_surjective
    (fun x hx => h x (congrArg Subtype.val hx))
  obtain ⟨t,rfl⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom
    _ f.range.subtype_injective u
  exact ⟨t,hu⟩

end


open Cx.fiber

public theorem trace_of_degree {F : Frame} (h : F.Good)
    (deg : F.W.H 2 →+ ℤ) (hd : ∀ x, deg (F.hs.H 2 x) = 0) :
    ∃ tr : F.ar.H 3 →+ Circ, ∀ (n : ℕ) [NeZero n] (x : F.ar.H 1),
      tr (Frame.cup h n (j := 3) rfl x) =
        Circ.frac n (deg (δ _ (j := 2) rfl (F.res.H 1 x))) := by
  have hj : (2 : ℤ) + 1 = 3 := rfl
  obtain ⟨u,hu⟩ := factor_div (δ F.hs hj) (-((Int.castAddHom ℚ).comp deg)) (by
    intro x hx
    obtain ⟨x,rfl⟩ := ((les F.hs).right hj x).mp hx
    simp [hd])
  change ∀ x, u (δ F.hs hj x) = -(deg x : ℚ) at hu
  obtain ⟨tr,htr⟩ := factor_div ((π F.hs).H 3)
    (((QuotientAddGroup.mk' _ : ℚ →+ Circ)).comp u) (by
      intro x hx
      obtain ⟨x,rfl⟩ := ((les F.hs).left hj x).mp hx
      rw [AddMonoidHom.comp_apply,hu]
      exact (AddCircle.coe_eq_zero_iff _).mpr ⟨-deg x,by simp⟩)
  refine ⟨tr,fun n _ x => ?_⟩
  let z := δ (j := 2) rfl (F.res.H 1 x) (f := Hom.id _ - F.Φ)
  obtain ⟨t,e,k⟩ := lift_both F.hs n _ z (Frame.hs_cupMod h n (j := 3) rfl x)

  have p := hu z
  rw [k,map_neg,map_nsmul,nsmul_eq_mul,neg_inj,mul_comm] at p
  rw [Frame.cup,AddMonoidHom.comp_apply,← e,htr,Circ.frac_intCast]
  exact congrArg (fun q : ℚ => (q : Circ))
    ((eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne n))).mpr p)

public lemma cup_killed {F : Frame} (h : F.Good) (n : ℕ) [NeZero n]
    {i j : ℤ} (e : i + 2 = j) (x : F.ar.H i) :
    n • Frame.cup h n e x = 0 := by
  have a : (n • Hom.id F.ar).H j = nsmulAddMonoidHom n := by
    generalize n = k
    induction k with
    | zero => simp; ext; simp
    | succ k ih => rw [succ_nsmul,Hom.add_H,ih]; ext; simp [succ_nsmul]
  change nsmulAddMonoidHom n _ = 0
  rw [← a,Frame.cup,AddMonoidHom.comp_apply]
  exact ((les _).mid j).apply_apply_eq_zero _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
