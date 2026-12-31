module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Shake
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-! # Shear at an evaluation for neutral-bundle arrows -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {v : R.Place} {X Y : R.N}
variable (v) (t : ℝ)

/-- Window reduction functor. -/
@[instance_reducible] def red : AF R.N R.C := R.nObj.seq (v.reduce 0 t)

lemma red_exact : (red v t).Exact :=
  fun _ _ _ _ _ h => v.short_reduce 0 t (R.exact_nObj h)

/-- See a subobject as a lattice in the window. -/
def inspect (p : Sb X) : v.Lat (R.ofN X) :=
  v.grow 0 t _ ((red v t).sub p)

lemma inspect_inf (p q : Sb X) :
    inspect v t (p ⊓ q) = inspect v t p ⊓ inspect v t q := by
  rw [inspect, (red_exact v t).sub_inf, v.grow_inf]
  rfl

lemma inspect_integral {p : Sb X} {q : Sb Y} (f : Mor X Y) (h : f.push p ≤ q) :
    (inspect v t p).form.Integral (inspect v t q).form (R.nGen.map f) := by
  apply (v.integral_grow_iff ..).mpr
  change ((red v t).map f).push _ ≤ _
  rw [← (red_exact v t).sub_push]
  exact (red v t).sub_mono h

open Arith Arith.Place

lemma inspect_prod (p : Sb X) (q : Sb Y) :
    inspect v t (p.prod q) = (inspect v t p).bip (inspect v t q) := by
  apply Lat.ext
  rw [Lat.form_bip]
  apply le_antisymm
  · rw [Form.le_bip_iff]
    constructor
    · rw [← R.gen_map_fst (R.nIncl X) (R.nIncl Y)]
      exact inspect_integral v t bip.fst (Sb.push_fst_prod ..).le
    · rw [← R.gen_map_snd (R.nIncl X) (R.nIncl Y)]
      exact inspect_integral v t bip.snd (Sb.push_snd_prod ..).le
  · rw [Form.bip_le_iff]
    constructor
    · rw [← R.gen_map_inl (R.nIncl X) (R.nIncl Y)]
      exact inspect_integral v t bip.inl (by rintro _ ⟨z,h,rfl⟩; simpa)
    · rw [← R.gen_map_inr (R.nIncl X) (R.nIncl Y)]
      exact inspect_integral v t bip.inr (by rintro _ ⟨z,h,rfl⟩; simpa)

lemma act_inspect (p : Sb X) (i : IsoA X Y) :
    Lat.act (R.nIncl.iso i) (inspect v t p) = inspect v t (i.hom.push p) := by
  apply Lat.ext
  rw [Lat.form_act, Form.reframe_eq_iff]
  exact ⟨inspect_integral v t i.hom le_rfl,
    inspect_integral v t i.inv (by simp [← Mor.seq_push])⟩

variable {v t} (e : v.Eval)

lemma value_inspect (ht : 0 ≤ t) (p : Sb X) :
    e.value (inspect v t p) = Ranked.rk p * t := by
  let f := (red v t).map p.incl
  have m : f.factor.Monic :=
    Mor.Monic.of_seq (g := f.range.incl) (by
      rw [f.factor_incl]; exact (red_exact v t).map_monic p.incl_monic)
  rw [inspect, Eval.value_grow, min_eq_left ht, mul_zero, zero_add]
  apply (e.isState.iso (m.isIso f.factor_epic).iso).symm.trans
  have h := e.isState.reduce 0 t (R.ofN p.obj)
  rwa [width, sub_zero, max_eq_left ht] at h

variable [LMS.RevalueAPI.{0}]

@[instance_reducible] def hold (h : 0 < NumberTheory.Langlands.len R.N X) : Row R.B := ⟨R.nIncl X, (), h⟩

lemma shake_eval (hx : 0 < NumberTheory.Langlands.len R.N X) (hy : 0 < NumberTheory.Langlands.len R.N Y)
    (f : Mor X Y) (ht : 0 ≤ t) :
    shake e.system ((hold hx).bdl_same (hold hy)) (R.nIncl.map f) t =
      (NumberTheory.Langlands.len R.N).rk f * t := by
  let h := (hold hx).bdl_same (hold hy)
  let read (p : Sb (bip X Y)) : e.system h.sum := e.pt (inspect v t p)
  have k (p) : h.sum.dim * Ranked.rk (read p) = Ranked.rk p * t := by
    unfold read
    rw [Eval.rank_pt, mul_div_cancel₀ _ h.sum.dim_ne_zero]
    exact value_inspect e ht p
  have a : read (axis X Y) = split e.system h t := by
    unfold read axis
    rw [inspect_prod]
    rw [← e.sum_pt (A := hold hx) (B := hold hy) _ _ h]
    unfold inspect split
    rw [(red v t).sub_top, (red v t).sub_bot, grow_top, grow_bot, min_eq_left ht]
    congr 1
    · exact e.pt_scalarLat ..
    · exact (e.pt_scalarLat (A := hold hy) 0).trans (shift_zero _)
  have b (p) : e.system.act (.shear h (R.nIncl.map f)) (read p) =
      read ((bip.shear f).hom.push p) := by
    unfold read
    rw [Eval.act_pt, ← act_inspect]
    congr 2
  have c (p q) : read p ⊓ read q = read (p ⊓ q) := by
    unfold read; rw [inspect_inf, Eval.pt_inf]
  rw [shake, ← a, b, gap, c, mul_sub, k, k, ← sub_mul, ← gap_axis]
  rfl

end OAI.ArithmeticGeometry.Langlands.LAND.Local
