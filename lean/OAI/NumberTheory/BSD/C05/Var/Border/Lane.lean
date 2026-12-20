module
public import OAI.NumberTheory.BSD.C05.Var.Border.Hue
import OAI.NumberTheory.BSD.C05.Var.Border.Calc
import OAI.NumberTheory.BSD.C05.Var.Call.Lanewise
import OAI.NumberTheory.BSD.C05.Var.Scope
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C04.Face.Split
import OAI.NumberTheory.BSD.C04.Herm.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lane slope and mass

Via a tangent basis the shifted determinant of a lane near zero
is given by its slope, a Schur complement. Consequently slopes
can be computed equally at any lot.
-/

public noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05

open Resolvent Variation Term Paints

namespace Resolvent
open Matrix Classical

private theorem det_update {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : Herm ι ℝ} (hA : A.PD) (C : Matrix ι κ ℝ) {D X : Herm κ ℝ} (h : Ok D X) :
    j D X * (A - (P D X).push C).det =
      A.det * j (D - A⁻¹.push Cᵀ) X := by
  let V := (P D X).mat * Cᵀ
  have hu : IsUnit A.mat.det := A.det_eq ▸ hA.isUnit_det
  have h₁ : (A - (P D X).push C).mat = A.mat + (-C) * V := by
    simp [V, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, sub_eq_add_neg]
  have h₂ : M D X * (1 + V * A.mat⁻¹ * -C) = M (D - A⁻¹.push Cᵀ) X := by
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [V, ← Matrix.mul_assoc, h.M_P]
    simp [M, conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_assoc, ← sub_eq_add_neg, add_sub_assoc]
  rw [Herm.det_eq, h₁, det_add_mul _ _ hu, mul_left_comm, j, ← det_mul, h₂, j, Herm.det_eq]

end Resolvent

namespace Cell
variable {ι κ : Type} [Fintype ι] [Fintype κ]
    (B : Cell ι κ)
    (f : Face ι ℝ) (E : Herm ι ℝ)

private theorem cap_shade
    (h : f.PD (B.A + E)) {X : Herm κ ℝ} (hx : Ok B.D X)
    (k : f.PD (B.shade X + E)) :
    j B.D X * f.cap (B.shade X + E) =
      f.cap (B.A + E) * j (B.faceSlope f E) X := by
  have he :
      f.eff (B.shade X + E) = f.eff (B.A + E) - (P B.D X).push (f.tangent ℝ * B.C) := by
    rw [shade, sub_add_eq_add_sub, Face.eff, Herm.push_sub, Herm.push_push]
    rfl
  rw [k.cap_eq_val, h.cap_eq_val, Face.val, Face.val, he, mul_left_comm,
    det_update h _ hx, mul_assoc]
  rfl

end Cell

variable {κ : Bool → Type} [∀ b, Fintype (κ b)]
local notation "Pal" => Paint.pair κ

namespace Border
variable {ι : Bool → Type} [∀ b, Fintype (ι b)]
    (B : Border ι κ) (x : Vtx ι)

private theorem pd_near
    (h : x.face.val.PD (B.A + x.width)) :
    ∀ᶠ z in 𝓝 0, x.face.val.PD (B.shade z + x.width) := by
  refine eventually_all.mpr fun b => ?_
  let f := x.face.val b
  have c : Tendsto (fun z => f.eff ((B.shade z + x.width) b))
      (𝓝 0) (𝓝 (f.eff ((B.A + x.width) b))) := by
    have ce : Continuous (fun A : DWidth ι => f.eff ((A + x.width) b)) := by
      unfold Face.eff; fun_prop
    apply (ce.tendsto _).comp
    simpa only [shade_zero] using B.continuousAt_shade.tendsto
  exact c.eventually (Resolvent.pd_near (h b))

private theorem cap_shade
    (h : x.face.val.PD (B.A + x.width)) {z : DWidth κ} (hz : B.Good z)
    (k : x.face.val.PD (B.shade z + x.width)) :
    B.jac z * x.face.val.cap (B.shade z + x.width) =
      x.face.val.cap (B.A + x.width) * factor (P := Pal) (B.slope x) z := by
  have hb (b) := (B b).cap_shade (x.face.val b) (x.width b) (h b) (hz b) (k b)
  rw [jac, DFace.cap, Fintype.prod_bool, mul_comm (j ..), mul_mul_mul_comm]
  simp only [Pi.add_apply, shade]
  rw [hb false, hb true, mul_mul_mul_comm, factor, Fintype.prod_bool]
  rw [mul_comm (j ..)]
  rfl

end Border

namespace Setting

open Plot
variable {M : MarkAlg} {C : Stage}

/-- Volume law for the underlying ground diagrams. -/
@[expose] def Capacity (W : Ground M C) : Prop :=
  ∀ {ι : Bool → Type} [∀ b, Finite (ι b)] (x : Vtx ι),
    ((W ι).obj x).vol = x.face.val.cap x.width

variable {W : Ground M C} (S : Setting W κ) (s : S.Lot) (i : S.Lane)

/-- Offset lifted to lot axes. -/
@[expose] def mark : Vtx s.ax :=
  (S.lane i).offset.carry (subaxes s.base_le)

theorem mark_bot : S.mark ⊥ i = (S.lane i).offset :=
  (S.lane i).offset.carry_refl

variable [C.Tensor]

theorem bead_vol [C.TensorVol] (c : Capacity W) {σ : Site} (x : Vtx σ.ax)
    {e : DInc s.ax σ.ax} (via : σ.Via s.scope e) :
    let z := x.merge ((S.mark s i).carry e)
    ((S.bead i).obj ⟨σ,x⟩).vol = (S.lane i).coeff.vol * z.face.val.cap z.width := by
  have via' : σ.Via S.base ((subaxes s.base_le).trans e) := via.mono s.base_le
  dsimp only
  rw [bead_obj]
  dsimp only
  rw [TensorVol.vol_tens, via'.shift, mark, FVtx.carry_carry, c]

theorem stain_lane (ax : Axial W) {z} (hz : S.Good z) :
    S.stain z (S.piece {i}) = (s.spot z).μ * ((S.bead i).obj (s.whereAt z)).vol := by
  rw [stain_eq ax hz (S.piece_here _ s), Lot.ink, piece_val, S.len_stripe_singleton]

section
variable [C.TensorVol] (c : Capacity W) (ax : Axial W)
include c ax

theorem stain_lane_cap {z} (hz : S.Good z) :
    S.stain z (S.piece {i}) =
      (s.μ * s.B.jac z) * ((S.lane i).coeff.vol *
        (S.mark s i).face.val.cap (s.B.shade z + (S.mark s i).width)) := by
  rw [S.stain_lane s i ax hz, Lot.whereAt, Lot.world,
    S.bead_vol s i c _ (Site.via_own s.scope)]
  simp only [FVtx.carry_refl, FVtx.merge_face, FVtx.merge_width, face_vx, width_vx, DFace.bot_merge]
  rfl

theorem stain_lane_zero : S.stain 0 (S.piece {i}) = S.w i := by
  rw [S.stain_lane_cap ⊥ i c ax S.good_zero, Border.jac_zero, mul_one, Border.shade_zero,
    Lot.bot_B, Lot.bot_μ, mark_bot, S.w_eq]

theorem w_lot : S.w i = s.μ * ((S.lane i).coeff.vol *
    (S.mark s i).face.val.cap (s.B.A + (S.mark s i).width)) := by
  rw [← S.stain_lane_zero i c ax, S.stain_lane_cap s i c ax S.good_zero,
    Border.jac_zero, mul_one, Border.shade_zero]

theorem pd_lot : (S.mark s i).face.val.PD (s.B.A + (S.mark s i).width) := by
  by_contra h
  exact (S.w_pos i).ne' (by rw [S.w_lot s i c ax, DFace.cap_of_not h, mul_zero, mul_zero])

private theorem lane_near :
    ∀ᶠ z in 𝓝[Set.Ici 0] 0, S.stain z (S.piece {i}) =
      S.w i * Variation.factor (P := Pal) (s.B.slope (S.mark s i)) z := by
  have pd := S.pd_lot s i c ax
  filter_upwards [S.good_near, (s.B.pd_near _ pd).filter_mono nhdsWithin_le_nhds] with z hz k
  rw [S.stain_lane_cap s i c ax hz, S.w_lot s i c ax, mul_assoc s.μ, mul_left_comm (s.B.jac z),
    s.B.cap_shade _ pd (s.good hz) k, ← mul_assoc _ _ (Variation.factor ..), ← mul_assoc]

private theorem lane_near_base :
    ∀ᶠ z in 𝓝[Set.Ici 0] 0, S.stain z (S.piece {i}) =
      S.w i * Variation.factor (P := Pal) (S.g i) z := by
  simpa only [Lot.bot_B, mark_bot, g_slope] using S.lane_near ⊥ i c ax

theorem slope_lot : s.B.slope (S.mark s i) = S.g i := by
  apply (Pal).eq_of_probe
  intro b q
  let z := (Pal).probe b q
  have h := tendsto_ray ((Pal).probe_nonneg b q)
  have d := (factor_deriv (S.g i) z).hasDerivWithinAt (s := Set.Ici 0)
  rw [← (factor_deriv (s.B.slope (S.mark s i)) z).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici _)]
  refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ici _)
  apply d.congr_of_eventuallyEq
  · filter_upwards [h.eventually (S.lane_near s i c ax), h.eventually (S.lane_near_base i c ax)]
      with t h₁ h₂
    exact mul_left_cancel₀ (S.w_pos i).ne' (h₁.symm.trans h₂)
  · simp [factor_zero]

end

/-- Shift admissibility, uniformly over cuts. -/
structure Valid (z : (Pal).Swatch) : Prop where
  good : S.Good z
  pos (i : S.Lane) : 0 < Variation.factor (P := Pal) (S.g i) z
  lane (i : S.Lane) : S.stain z (S.piece {i}) = S.w i * Variation.factor (P := Pal) (S.g i) z

theorem valid_near [C.TensorVol] (c : Capacity W) (ax : Axial W) :
    ∀ᶠ z in 𝓝[Set.Ici 0] 0, S.Valid z := by
  have h (i) := ((factor_lip (P := Pal) (S.g i)).continuous.tendsto 0).eventually_const_lt
    (by rw [factor_zero]; exact zero_lt_one)
  filter_upwards [S.good_near, (eventually_all.mpr h).filter_mono nhdsWithin_le_nhds,
    eventually_all.mpr (fun i => S.lane_near_base i c ax)] with z hg hp hl
  exact ⟨hg,hp,hl⟩

end Setting

private theorem Cell.cap_append {ι κ ν : Type} [Fintype ι] [Fintype κ] [Finite ν]
    (B : Cell ι κ) (f : Face ι ℝ) (g : Face ν ℝ) (E : Herm ι ℝ)
    (Z : Matrix κ ν ℝ) (w : Herm ν ℝ) :
    (f.block g).cap (B.append Z w + E.pad .inl) =
      f.cap (B.A + E) * g.cap (w + (B.faceSlope f E).push Zᵀ) := by
  have h :
      B.append Z w + E.pad .inl =
        (B.A + E).fromBlocks (B.C * Z) (w + B.D.push Zᵀ) := by
    apply Herm.ext
    intro i j
    simp only [append, Herm.pad_inl, Herm.mat_add, Herm.mat_block, Herm.mat_fromBlocks,
      Matrix.fromBlocks_add, add_zero, Herm.mat_zero]
  rw [h, (f.isTangent_tangent ℝ).cap_fromBlocks, faceSlope, Herm.push_sub,
    Herm.push_push, ← Matrix.mul_assoc, Matrix.transpose_mul, Face.eff, add_sub_assoc]

private theorem Border.cap_append {ι ν : Bool → Type}
    [∀ b, Fintype (ι b)] [∀ b, Finite (ν b)]
    (B : Border ι κ) (x : Vtx ι) (g : DFace ν) (Z : DCols κ ν) (w : DWidth ν) :
    (x.face.val.block g).cap (B.append Z w + x.width.carry .inl) =
      x.face.val.cap (B.A + x.width) * g.cap (w + Z.gram (B.slope x)) := by
  simp only [DFace.cap, DFace.block_apply, Pi.add_apply, Border.append_apply,
    DWidth.carry_eq_pad, DWidth.pad_apply, DInc.inl_apply, Cell.cap_append,
    DCols.gram_apply, Border.A_apply, Border.slope_apply]
  exact mul_mul_mul_comm ..

open Plot Lot

theorem Setting.ap_bead {M : MarkAlg} {C : Stage} [C.Tensor] [C.TensorVol]
    {W : Ground M C} (S : Setting W κ) (c : Capacity W) (ax : Axial W)
    (s : S.Lot) {ι : Bool → Type} [∀ b, Finite (ι b)]
    (Z : DCols κ ι) (x : Vtx ι) (i : S.Lane) :
    s.μ * ((S.bead i).obj (s.ap Z x)).vol =
      S.w i * x.face.val.cap (x.width + Z.gram (S.g i)) := by
  rw [ap, S.bead_vol s i c _ (s.site_via ι)]
  simp only [FVtx.merge_face, FVtx.merge_width, FVtx.carry_face, FVtx.carry_width,
    face_apV, width_apV]
  rw [DFace.merge_comm, ← DFace.block_eq_carry, Border.cap_append, S.w_lot s i c ax,
    S.slope_lot s i c ax, mul_assoc, mul_assoc]

end OAI.NumberTheory.BSD.C05
