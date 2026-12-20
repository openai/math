module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Wing
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Grade
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import Mathlib.Tactic.LinearCombination

/-!
# Geometry of rectangle kernels

Here we derive the geometric bounds from the rectangular rank data.
Putting these with the forcing condition yields the diagonal estimate.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Zonal] {E : Curve} (D : Duo W E)
  {X X' Y Y' : W.G.Cut} {u v : ℝ} {P : E.Point KB}

theorem gen_eq : D.gen = D.V.gen * D.H.gen := W.η.ob_mulT ..

theorem bundle : W.Bundle D.amb := D.v.bundle.mul D.h.bundle

theorem reg_cross (hx : W.Reg D.V.amb X) (hy : W.Reg D.H.amb Y) :
    W.Reg D.amb (D.cross X Y) :=
  (hx.mul hy.bundle.reg_full).sup (hx.bundle.reg_full.mul hy)

theorem cross_mono (hx : X ≤ X') (hy : Y ≤ Y') :
    D.cross X Y ≤ D.cross X' Y' :=
  Ob.cross_mono _ _ hx hy

theorem cross_full (hy : Y ≤ D.H.gen.full) :
    D.cross D.V.gen.full Y = D.gen.full :=
  D.gen_eq.symm ▸ Ob.cross_full_left _ hy

theorem cross_full' (hx : X ≤ D.V.gen.full) :
    D.cross X D.H.gen.full = D.gen.full :=
  D.gen_eq.symm ▸ Ob.cross_full_right hx _

theorem cross_inf (hx : X ≤ D.V.gen.full) (hx' : X' ≤ D.V.gen.full)
    (hy : Y ≤ D.H.gen.full) :
    D.cross (X ⊓ X') Y = D.cross X Y ⊓ D.cross X' Y :=
  Ob.cross_inf_left hx hx' hy

theorem flag_eq (u) : D.flag u = D.cross (D.V.age u) ⊥ :=
  (Ob.cross_bot_right ..).symm

theorem flag_zero : D.flag 0 = D.gen.full := by
  rw [flag_eq, D.v.age_zero, D.cross_full bot_le]

theorem flag_end : D.flag D.B.h = ⊥ := by simp [flag, D.v.age_end]

theorem flag_anti : AntitoneOn D.flag D.region := by
  intro u hu v hv huv
  rw [flag_eq, flag_eq]
  exact D.cross_mono (D.v.anti_age hu hv huv) le_rfl

theorem reg_dual (hp : P ∈ E.labels) (y z) : W.Reg D.amb (D.dual P y z) :=
  D.reg_cross (D.v.reg hp _) (D.h.reg ..)

theorem reg_rect (hu : u ∈ D.region) (hp : P ∈ E.labels) (y z) :
    W.Reg D.amb (D.rect u P y z) :=
  D.reg_cross ((D.v.reg_age hu).sup (D.v.reg hp _)) (D.h.reg ..)

theorem rect_eq (u P y z) : D.flag u ⊔ D.dual P y z = D.rect u P y z := by
  rw [flag_eq]
  exact (Ob.cross_sup_sup ..).symm.trans (by rw [bot_sup_eq]; rfl)

theorem small_horizontal (P) {z : ℝ} (hz : z ≤ 0) :
    D.H.pkt P z = D.H.gen.full := by
  refine eq_of_len (D.h.reg P z).le ?_
  exact sub_nonpos.mp ((D.h.size ..).trans (max_le hz le_rfl))

private theorem cod_cross (hx : X ≤ D.V.gen.full) (hy : Y ≤ D.H.gen.full) :
    D.gen.codim (D.cross X Y) = D.V.cod X * D.H.gen.codim Y := by
  have he := len_val (X * D.H.gen.full) (D.V.gen.full * Y)
  rw [Cut.exchange hx hy, Cut.len_mul hx hy, Cut.len_mul hx le_rfl,
    Cut.len_mul le_rfl hy] at he
  rw [D.gen_eq]
  unfold Kite.cod Ob.codim cross Ob.qprod
  rw [Ob.rk_mul]
  unfold Ob.rk
  linear_combination -he

private theorem geometry (hu : D.V.Uniform D.B) (hb : 0 < D.B.h) :
    ∃ ρ, Geometry D.B D.a D.c ρ len D.flag (fun i : E.dyadic => D.dual i.val) := by
  have ha := D.v.apos
  let ρ := D.V.rank / D.B.h / D.a
  have hρ : 0 ≤ ρ := div_nonneg (div_nonneg D.V.rank_nonneg hb.le) ha.le
  have hage {u} (h : u ∈ D.region) : D.V.cod (D.V.age u) = ρ * D.a * u := by
    apply mul_right_cancel₀ hb.ne'
    rw [hu u h]
    dsimp only [ρ]
    rw [div_mul_cancel₀ _ ha.ne', mul_right_comm, div_mul_cancel₀ _ hb.ne']
  have hr := hage (u := D.B.h) ⟨hb.le, le_rfl⟩
  rw [D.v.age_end, D.V.cod_bot] at hr
  refine ⟨ρ, ⟨ha, D.h.pos, hρ, len_val, len_mono, D.flag_anti, D.flag_end,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i y z
    rw [D.flag_zero]
    exact (D.reg_dual (E.dyadic_labels i.property) y z).le
  · intro i y y' z z' hy hz
    exact D.cross_mono (D.v.anti (E.dyadic_labels i.property) hy) (D.h.anti _ hz)
  · intro u h
    have hv : len (D.V.age u) = D.V.rank - D.V.cod (D.V.age u) :=
      (sub_sub_cancel ..).symm
    rw [flag, Cut.len_mul (D.v.reg_age h).le le_rfl, hv,
      show len D.H.gen.full = _ from D.h.rank, hage h, hr]
    ring
  · intro i y z hz u t h1 h2 h3
    let m := D.H.gen.codim (D.H.pkt i.val z)
    have hi := E.dyadic_labels i.property
    have eq {u} (h : u ∈ D.region) :
        D.gen.codim (D.flag u ⊔ D.dual i.val y z) =
          ρ * m * (u * (D.a * unitCut (y/D.a))) := by
      rw [D.rect_eq, rect, D.cod_cross ((D.v.reg_age h).sup (D.v.reg hi y)).le (D.h.reg ..).le,
        D.v.size hi _ u h, hage h]
      dsimp only [m]; ring
    rw [← sub_sub_sub_cancel_left _ _ D.gen.rk]
    change D.gen.codim _ - D.gen.codim _ ≤ _
    rw [eq ⟨h1.trans h2,h3⟩, eq ⟨h1,h2.trans h3⟩, ← mul_sub, ← sub_mul]
    have hm : m ≤ z := (D.h.size ..).trans (max_le le_rfl hz)
    have hp : 0 ≤ D.a * unitCut (y/D.a) :=
      mul_nonneg ha.le (le_min zero_le_one (le_max_right ..))
    have hy : D.a * unitCut (y/D.a) ≤ max y 0 := by
      rw [← le_div_iff₀' ha, ← max_div_div_right ha.le, zero_div]
      exact min_le_right ..
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm hρ)
      (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h2))
      (mul_nonneg (sub_nonneg.mpr h2) hp) (mul_nonneg hρ hz)

theorem provideDuo [ForceTheory] : DuoTheory where
  result D hu hb := by
    obtain ⟨ρ,g⟩ := D.geometry hu hb
    simpa only [Result, D.flag_zero, D.rect_eq] using
      estimate g (ForceTheory.forces D) (fun _ => True)

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo
