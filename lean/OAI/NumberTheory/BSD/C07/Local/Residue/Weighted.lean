module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Pred
import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.C07.Local.Residue.API
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Tensor lengths against fixed factors

If a sequence of reduced objects has uniform cover and limiting
weight, tensoring against a fixed object multiplies weight by its
density.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place.Germ

open ShaFiniteness Stage Obj Function Filter BarePlace
open scoped Topology

variable {A : AC} [A.Tensor] {v : A.BarePlace}

variable {ω : v.Eval} {Y : A.C.Obj}

/-- A sequence with uniformly bounded cover rank and an asymptotic
weight. -/
structure Weighted (ω : v.Eval) (Z : ℕ → A.C.Obj) (c : ℝ) : Prop where
  killed (n) : v.Killed (tick n) (Z n)
  bound : ∃ K : ℝ, ∀ n, ∃ (B : A.Bundle) (f : B.obj ⟶ₒ Z n), Surjective f ∧ B.rank ≤ K
  has : Has (fun n => ω.slice.wt (Z n)) c

namespace Weighted

variable {Z : ℕ → A.C.Obj} {c d : ℝ} (h : Weighted ω Z c)
include h

theorem ok (n : ℕ) : v.IsLocal (Z n) :=
  (h.killed n).isLocal

variable (V : ∀ n, (Z n).Cut) (hd : Has (fun n => ω.slice.len (V n)) d)
include hd in
theorem quot : Weighted ω (fun n => (V n).quot) (c - d) where
  killed n := (h.killed n).quot _
  bound := by
    obtain ⟨K,hK⟩ := h.bound
    refine ⟨K,fun n => ?_⟩
    obtain ⟨B,f,hf,hB⟩ := hK n
    exact ⟨B,(V n).proj ∘ₒ f,(V n).proj_surjective.comp hf,hB⟩
  has := (h.has.sub hd).congr fun n => (ω.slice.wt_quot (h.ok n) _).symm

include hd in
theorem sub : Weighted ω (fun n => (V n).sub) d where
  killed n := (h.killed n).sub _
  bound := by
    obtain ⟨K,hK⟩ := h.bound
    refine ⟨K,fun n => ?_⟩
    obtain ⟨B,f,hf,hB⟩ := hK n
    let U := f.comap (V n)
    let B' : A.Bundle := .mkObj A U.sub (B.free.sub U)
    refine ⟨B',f.subMap U (V n) (f.gc.l_u_le _),?_,?_⟩
    · intro y
      obtain ⟨x,hx⟩ := hf ((V n).incl y)
      have hx' : x ∈ U := by
        change f x ∈ V n
        rw [hx]
        exact (V n).incl_mem y
      exact ⟨⟨x,hx'⟩,(V n).incl_injective hx⟩
    · apply le_trans _ hB
      rw [← B.vol_obj, ← B'.vol_obj]
      change U.sub.vol ≤ _
      rw [U.vol_sub]
      exact U.len_le_vol
  has := hd

omit h in
private theorem scale {s x z t r e : ℝ} (hs : 0 < s)
    (h : |s * t - x * z| ≤ 3 * s * r * e) :
    |t / s - x / s * (z / s)| ≤ 3 * r * (e / s) := by
  rw [show t / s - x / s * (z / s) = (s * t - x * z) / s^2 by field_simp,
    abs_div, abs_of_pos (sq_pos_of_pos hs), div_le_iff₀ (sq_pos_of_pos hs)]
  exact h.trans_eq (by field_simp)

omit h in
private theorem err {f g e : ℕ → ℝ} {x : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, |g n - f n| ≤ e n) : Tendsto g atTop (𝓝 x) := by
  have hl := hf.sub he
  have hu := hf.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · linarith only [(abs_le.mp (h n)).1]
  · linarith only [(abs_le.mp (h n)).2]

variable [EvalGap] [v.IsMonoidal]

/-- Asymptotic tensor length against a fixed object. -/
theorem tens (X : A.C.Obj) :
    Has (fun n => ω.slice.wt (X ⊗ₒ Z n)) (dens ω X * c) := by
  obtain ⟨K,hK⟩ := h.bound
  have defect : Has (fun n =>
      v.midDefect ω.slice.wt (tick n) ((R v n).obj X)) 0 := by
    simp only [Has, R, tick_eq]
    exact ω.baseLaw.tendsto_midDefect ω.midLaw.increasingDensity X zero_lt_one
  have e := Tendsto.const_mul (3 * K) defect
  rw [mul_zero] at e
  refine err (Tendsto.mul (has_dens ω X) h.has) e fun n => ?_
  obtain ⟨B,f,hf,hB⟩ := hK n
  let g := (h.killed n).desc f
  have hg : Surjective g := by
    intro z
    obtain ⟨x,rfl⟩ := hf z
    exact ⟨_,(h.killed n).desc_proj f x⟩
  apply scale (tick_pos n)
  let i : X ⊗ₒ Z n ≅ₒ ((R v n).obj X) ⊗ₒ Z n := ⟨_,(h.killed n).proj_tens X⟩
  dsimp only
  rw [ω.wt_iso i]
  refine (ω.midpoint (tick_pos n) (v.killed_red _ _) (h.killed n) B g hg).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
    (mul_nonneg (by norm_num) (tick_pos n).le))
    (ω.midDefect_nonneg (tick_pos n) (v.killed_red _ _))

/-- Kernel length after tensoring a test. -/
theorem tens_ker (U : Test ω Y) :
    Has (fun n => ω.slice.len (U.f ⊗ₕ (Z n).id).ker) (U.wt * c) := by
  rw [Test.wt, sub_mul, sub_mul]
  refine ((h.tens Y).sub ((h.tens U.target).sub (h.tens U.f.range.quot))).congr fun n => ?_
  exact (ker_len ω.slice ((h.ok n).tens' _) ((h.ok n).tens' _)
    (U.f.rexact_range.tens_id (Z n))).symm

end Weighted

variable [EvalGap] [v.IsMonoidal]

theorem weighted (ω : v.Eval) (Y : A.C.Obj) :
    Weighted ω (fun n => (R v n).obj Y) (dens ω Y) where
  killed _ := v.killed_red _ _
  bound := by
    obtain ⟨X,hX,f,hf⟩ := A.exists_cover Y
    let B := Bundle.mkObj A X hX
    exact ⟨B.rank,fun n =>
      ⟨B,v.proj (tick n) Y ∘ₒ f,(v.proj_surjective _ _).comp hf,le_rfl⟩⟩
  has := has_dens ω Y

theorem dens_tens (ω : v.Eval) (X Y : A.C.Obj) :
    dens ω (X ⊗ₒ Y) = dens ω X * dens ω Y :=
  (has_dens ω _).eq ((weighted ω Y).tens X) fun _ =>
    ω.wt_iso (v.redRight _ X Y)

theorem Test.wt_rexact (U : Test ω Y) {Z : A.C.Obj} {g : U.target ⟶ₒ Z}
    (h : U.f.RExact g) :
    U.wt = dens ω Y - (dens ω U.target - dens ω Z) :=
  U.has_wt.eq ((has_dens ω Y).sub ((has_dens ω U.target).sub (has_dens ω Z))) fun n =>
    ker_len ω.slice (v.isLocal_red _ _) (v.isLocal_red _ _) ((R v n).map_rexact h)

theorem dens_bundle (ω : v.Eval) (B : A.Bundle) :
    dens ω B.obj = B.rank :=
  tendsto_nhds_unique (has_dens ω B.obj) (tendsto_const_nhds.congr fun n => by
    change B.rank = ω.slice.wt (v.R (tick n) B) / tick n
    rw [ω.wt_R, max_eq_left (tick_pos n).le, mul_div_cancel_left₀ _ (tick_pos n).ne'])

end OAI.NumberTheory.BSD.AC.Place.Germ
