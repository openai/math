module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.LengthBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalSpec
public import OAI.NumberTheory.Langlands.LocalExactTensor
public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor
import OAI.CategoryTheory.Langlands.SaturatedDown
import OAI.NumberTheory.Langlands.Sb.SbTensorLength

/-!
# Tensor compatibility of local generic specialization

For a local tensor passage h consider the tensor functor
R.B → FB → FG. We show the map on generic cuts `spGen` is lax monoidal.
It follows that it is strictly monoidal when rank preserving into
multiplicative ranks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac
open BF BL

section
variable {D : Ac} [Abel D] [Tau D] {A B : FB D}

theorem sends_ofSb (d : ℝ) (S : Sb (win d A)) (T : Sb (win d B)) (u : Mor A B) :
    Sends ((bd D).map u) (ofSb S) (ofSb T) ↔ ((win d).map u).Sends S T := by
  constructor
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := exists_residue z
    rw [map_residue u d hx]
    exact (h x ⟨hx,hz⟩).2
  · intro h x hx
    refine ⟨map_base u hx.1, ?_⟩
    change residue d (Tube.map u x) ∈ T
    rw [← map_residue u d hx.1]
    exact h hx.2

theorem sends_base_ofSb (d : ℝ) (T : Sb (win d B)) (u : Mor A B) :
    Sends ((bd D).map u) (base A) (ofSb T) ↔ ((win d).map u).range ≤ T := by
  simpa [Mor.sends_iff_push] using sends_ofSb d ⊤ T u

end

section
variable [GenericKit.{0}] {D : Ac.{0}} [Abel D] [TauDepth D]
    [Measured D] [LengthComplete D] [LocalCore D] [SemTensor D] [TailTensor D]
variable {A B Z : FB D}

private theorem gen_tensor_range (S : Sb (gen D A)) (T : Sb (gen D B)) (V : Sb (gen D Z))
    (f : Mor (A ⊗ₒ B) Z)
    (h : ∀ d : ℝ, 0 ≤ d →
      Sends ((bd D).map f) ((ofSb (genRed d S)).tensor (ofSb (genRed d T)))
        (ofSb (genRed d V))) :
    ((gen D).map f).push (S.tensor T) ≤ V := by
  obtain ⟨_,_,i,_,s,rfl⟩ := gen_lift_cut S
  obtain ⟨_,_,j,_,t,rfl⟩ := gen_lift_cut T
  suffices ((gen D).map (i ⊗ₐ j ≫ₐ f)).range ≤ V by
    rw [AF.map_seq,Mor.range_seq,gen_tensor] at this
    exact (show ((gen D).map i ⊗ₐ (gen D).map j).range =
      (((gen D).map i).range.tensor ((gen D).map j).range)
      from Mor.range_tensor ..) ▸ this
  rw [← range_le_genRed_iff]
  intro d
  rcases le_total d 0 with e|e
  · exact (sb_win_nonpos e ..).le
  rw [← sends_base_ofSb,AF.map_seq]
  have k := h d e
  rw [genRed_range s.mono,genRed_range t.mono] at k
  refine Sends.seq ?_ k
  rw [bd_tensor, ← BL.tensor_base]
  exact ((sends_base_ofSb ..).mpr le_rfl).tensor ((sends_base_ofSb ..).mpr le_rfl)
end

namespace ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {v : R.Place} [v.Central] (s : Specialization v) [s.Good]
variable [GenericKit.{0}] {D : Ac.{0}} [Abel D] [TauDepth D]
    [Measured D] [LengthComplete D] [LocalCore D] [SemTensor D] [TailTensor D]
variable [SlopeTensor R] {F : STFun v.Tors D} (h : F.LocalTensor)
variable (A B : R.Bundle) (X : A.Cut) (Y : B.Cut)

/-- Tensor functor specializing bundles. -/
@[instance_reducible] def formalTarget
    (h : F.LocalTensor) : TFun R.B (FB D) :=
  v.formalT.seq h.fbT

@[instance_reducible] def genTarget
    (h : F.LocalTensor) : TFun R.B (FG D) :=
  (formalTarget h).seq (Langlands.genT D)

theorem bl_strip (d : ℝ) (hd : 0 ≤ d) :
    h.bl (v.formalLat _ (s.strip (-d) 0 A X)) =
      ofSb (genRed d (s.spGen h.toLocalExact A X)) := by
  rw [strip,v.formalLat_grow hd,h.toLocalExact.bl_ofSb hd,s.genRed_spGen]
  rfl

private theorem strip_sends (d : ℝ) (hd : 0 ≤ d) :
    Sends ((bd D).map ((formalTarget h).mul A.inB B.inB).hom)
      ((ofSb (genRed d (s.spGen h.toLocalExact A X))).tensor
        (ofSb (genRed d (s.spGen h.toLocalExact B Y))))
      (ofSb (genRed d (s.spGen h.toLocalExact (A.tensor B) (X.tensor Y)))) := by
  rw [← s.bl_strip h _ _ _ hd, ← s.bl_strip h _ _ _ hd, ← s.bl_strip h _ _ _ hd]
  have l := s.strip_tensor_strip 0 0 d A B X Y
  rw [add_zero,zero_sub] at l
  have m := (v.formalLat _).monotone l
  rw [v.formalLat_tensor, act_le] at m
  have n := h.toLocalExact.sends m
  change Sends (h.bmap ((bd _).map (v.formalT.mul _ _).hom)) _ _ at n
  rw [AF.LocalExact.bmap_bd,h.bl_tensor] at n
  change Sends ((bd _).map (_ ≫ₐ _)) _ _
  rw [AF.map_seq]
  exact Sends.seq (sends_act (h.mulIso _ _) _) n

theorem spGen_tensor_le :
    ((genTarget h).mul A.inB B.inB).hom.push
      ((s.spGen h.toLocalExact A X).tensor (s.spGen h.toLocalExact B Y)) ≤
      s.spGen h.toLocalExact (A.tensor B) (X.tensor Y) := by
  have e : ((genTarget h).mul A.inB B.inB).hom =
      (Langlands.gen D).map ((formalTarget h).mul A.inB B.inB).hom :=
    Mor.aid_seq ((Langlands.gen D).map ((formalTarget h).mul A.inB B.inB).hom)
  -- rewrite across definally equal object types
  rw [e]
  exact gen_tensor_range _ _ _ _ (s.strip_sends h A B X Y)

theorem spGen_tensor [TensorMeasured (FG D)] (r : s.SpGenRank h.toLocalExact) :
    ((genTarget h).mul A.inB B.inB).hom.push
      ((s.spGen h.toLocalExact A X).tensor (s.spGen h.toLocalExact B Y)) =
      s.spGen h.toLocalExact (A.tensor B) (X.tensor Y) := by
  refine eq_of_le_of_rk_ge (s.spGen_tensor_le h _ _ _ _) (le_of_eq ?_)
  exact ((r _ _).trans (X.len_sb_tensor Y)).trans
    ((((len _).sb_push_monic (IsoA.hom_isIso _).monic _).trans (Sb.len_sb_tensor _ _)).trans
      (congrArg₂ (· * ·) (r A X) (r B Y))).symm

end ArithmeticIntersections.Arith.Specialization
end OAI.NumberTheory.Langlands
