module
public import OAI.NumberTheory.BSD.RADCOM.C13.Center.Width
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Row
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.MixedRank
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Doubling
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Cost

/-!
# Vertical doubling rows

* The rank at diagonal widths holds more generally at all widths
  with diagonal marker block.
* The doubling row is an isomorphism generically and locally.
* The cost comparison follows by a width bound at doubled marker
  widths; this only needs the rank and degree laws for uncentered widths.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Center
open Sheet

variable {T : Tower} [T.Laws] [Pen.Steps] {W : Coh}
variable {d : ℕ} {Y : Fin d → ℕ} {l : ℕ}
variable {F : Pen T W.C} {ρ D c : ℝ}
variable {Q R : HMat ℕ} {a : Fin d → ℚ}

namespace Vertical

variable (e : Vertical Y l F ρ D c)
include e

omit [T.Laws] [Pen.Steps] in
lemma mem (h : Q ∈ dom Y l) : Q ∈ F.dom :=
  e.dom_eq.symm.subset h

omit [T.Laws] [Pen.Steps] in
lemma width_mem (ha : Pos a) (t r) : width Y l a t r ∈ F.dom :=
  e.mem ((e.frame.block ha t r).mem e.frame)

omit [T.Laws] [Pen.Steps] in
lemma diag_mem (ha : Pos a) : diagWidth Y a ∈ F.dom :=
  e.mem ((block_diag Y l ha).mem e.frame)

lemma rank_block (h : Block Y l Q a) : W.r (F.obj Q) = volume a * ρ := by
  have m : F.gen.MixedEx (mkrs Y) {l} 0 := ⟨e.toEx.gen,e.supp,e.dom_eq⟩
  exact (m.rank_eq F.gen.isLocal_loc (e.mem (h.mem e.frame)) (e.diag_mem h.pos)
    (h.diag.trans (block_diag Y l h.pos).diag.symm)).trans (e.rank h.pos)

lemma rank_width (ha : Pos a) (t r) : W.r (F.obj (width Y l a t r)) = volume a * ρ :=
  e.rank_block (e.frame.block ha t r)

private lemma ray (h : Double Y l Q R) :
    F.gen.ZeroRay (Length.loc W.G) (Q-(R-Q)) (R-Q) := by
  obtain ⟨m,hr⟩ := h.ray
  have rank (q : ℚ) (hq : 0 < q) :
      W.r (F.obj (Q-(R-Q)+q • (R-Q))) = q * m * ρ := by
    obtain ⟨a,b,hv⟩ := hr q hq
    rw [e.rank_block b, hv]
  refine ⟨h.step, fun hq => ?_, fun {q} hq => ?_⟩
  · obtain ⟨a,b,_⟩ := hr _ hq
    exact e.mem (b.mem e.frame)
  · change W.r _ = _ * W.r _
    have hi := rank 1 one_pos
    rw [one_smul, Rat.cast_one, one_mul] at hi
    rw [rank q hq, hi, mul_assoc]

variable [W.Strict] {s t : T.A}

omit e [T.Laws] [Pen.Steps] in
lemma eta_row (F : Pen T W.C) (Q R s t) :
    W.η.arr (F.rowMap Q R s t) = F.gen.rowMap Q R s t := by
  rwₒ [Pen.rowMap, Pen.rowMap, W.η.arr_copair, W.η.arr_neg]
  rfl

lemma iso_row (h : Double Y l Q R) (hp : T.Pencil (R-Q) s t) :
    (W.η.arr (F.rowMap Q R s t)).Iso := by
  rw [eta_row, Pen.rowMap_eq_row]
  exact (e.ray h).row_iso e.toLex.gen F.gen.isLocal_loc hp

lemma d_le (h : Double Y l Q R) :
    2 * W.d (F.obj Q) ≤ W.d (F.obj R) := by
  obtain ⟨s,t,p⟩ := T.exists_pencil h.step
  have b := e.bun (e.mem (h.left e.frame))
  rw [two_mul, ← W.d_plus]
  exact (b.plus b).d_le (F.rowMap_on ..) (e.iso_row h p)

omit e [T.Laws] [Pen.Steps] in
lemma red_row (v : W.Place) (z) (b : W.Bundle (F.obj Q)) (R s t) :
    v.redArr z (F.rowMap Q R s t) = (F.red v z).rowMap Q R s t := by
  rw [Pen.rowMap, Pen.rowMap, v.redArr_copair, v.redArr_neg]
  · rfl
  · rw [Arr.src_neg, Pen.src_map]; exact b.live v
  · rw [Pen.src_map]; exact b.live v
  · wt

private lemma red_ray (v : W.Place) {z : ℝ} (hz : 0 ≤ z) (h : Double Y l Q R) :
    (F.red v z).ZeroRay W.charge.loc (Q-(R-Q)) (R-Q) where
  step := h.step
  mem := (e.ray h).mem
  rank hq := by
    have r := e.ray h
    change W.d (v.red z _) = _ * W.d (v.red z _)
    rw [v.d_red hz (e.bun (r.mem hq)), v.d_red hz (e.bun r.mem_one),
      show W.r _ = _ * W.r _ from r.rank hq, mul_left_comm]

lemma red_iso_row (v : W.Place) {z : ℝ} (hz : 0 ≤ z)
    (h : Double Y l Q R) (hp : T.Pencil (R-Q) s t) :
    (v.redArr z (F.rowMap Q R s t)).Iso := by
  rw [red_row v z (e.bun (e.mem (h.left e.frame))), Pen.rowMap_eq_row]
  exact (e.red_ray v hz h).row_iso (e.toEx.red v z e.bun).toLex (F.red_isLocal v hz) hp

/-! ## Cost -/

omit [W.Strict] in
lemma cost [W.Metric] {X} (reg : F.RegCut X) (lex : F.gen.LexCut X)
    (ha : Pos a) (hp : (W.slope (F.obj (diagWidth Y (fun i => 2 * a i)))).put 0 = 0)
    (t) :
    F.qdeg X (centerWidth Y (fun _ => l) a t) ≤
      F.qdeg X (diagWidth Y (fun i => 2 * a i)) +
        (∏ i, 2 * (a i : ℝ)) * c * (∑ i, 2 * (a i : ℝ) * (t i : ℝ)^2) := by
  let b := fun i => 2 * a i
  let r := ∑ i, 2 * a i * (t i)^2
  have hb : Pos b := fun i => mul_pos zero_lt_two (ha i)
  have h0 : centerWidth Y (fun _ => l) a t ∈ F.dom := by
    simpa [width] using e.width_mem ha t 0
  have hv : diagWidth Y b ≤ width Y l b 0 r := by
    rw [width, centerWidth_zero]
    exact le_add_of_nonneg_right (smul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (hb i).le (sq_nonneg _)) (QMat.sq_nonneg _))
  refine (lex.qdeg_bound e.toLex.toSeparated reg h0 (e.diag_mem hb) (e.width_mem hb 0 r)
    (width_upper Y l ha t) hv ((e.rank hb).trans (e.rank_width hb 0 r).symm) hp).trans_eq ?_
  have eq := e.deg hb 0
  rw [zero_smul, add_zero] at eq
  rw [width, centerWidth_zero, e.deg hb r, eq]
  dsimp only [b, r]
  push_cast
  ring

end Vertical
end OAI.NumberTheory.BSD.RADCOM.C13.Center
