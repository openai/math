module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke
public import OAI.NumberTheory.Langlands.AR.Clasp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.FaceValue
public import OAI.NumberTheory.Langlands.AR.LooseQuo

/-! # Saturated slot images as actual objects -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n

/-- Ranks, degrees, windows, arrows. Rational intervals of the first arithmetic. -/
@[implicit_reducible] def L : AR (fun v : FinPlace K => v.toPlace.weight) :=
  (y.M.ar n).loose .all

@[implicit_reducible] def embed : AF o.plan.rows y.L.C :=
  (y.M.ar n).includeWhole .all (by simp)

@[implicit_reducible] def carrier (W : o.Width) : y.L.C :=
  y.embed (tape K y.m W)

/-- A radix on the carrier. -/
def rod (U W : o.Width) (i : Ix) : Mor (y.carrier U) (y.carrier W) :=
  y.embed.map (rad K y.m U W i)

lemma rod_id (W : o.Width) : y.rod W W 0 = aid _ := by
  rw [rod,rad_id,AF.map_aid]
  rfl

variable {U V W : o.Width} {i j : Ix}

lemma rod_comp (h : Rise U.w V.w i) (g : Rise V.w W.w j) :
    y.rod U V i ≫ₐ y.rod V W j = y.rod U W (i+j) := by
  rw [rod,rod,← AF.map_seq,rad_comp _ _ _ _ _ h.nn g.nn g.le]
  rfl

structure Wick (f : Piece K) (W : o.Width) where
  obj : y.L.C
  inc : Mor obj (y.carrier W)
  snug : y.L.Snug inc
  range : (y.L.gen.map inc).range = y.cut f W
  lift {X} (a : Mor X (y.carrier W)) :
    (y.L.gen.map a).range ≤ y.cut f W → ∃ g, g ≫ₐ inc = a

def wick (f : Piece K) (W : o.Width) : y.Wick f W :=
  Classical.choice <| by
    have fin : y.L.d (y.carrier W) (y.cut f W) ≠ ⊥ := by
      have h : -y.L.d (y.carrier W) (y.cut f W) < ⊤ := y.full.slot_fin f.step
      intro e
      rw [e] at h
      simp at h
    obtain ⟨x,i,h,m,r,l⟩ := (y.M.ar n).loose_sub .all _ _ fin (by simp)
    exact ⟨⟨x,i,⟨h,m⟩,r,l⟩⟩

/-- Saturated slot image. -/
abbrev tail (f : Piece K) (W : o.Width) : y.L.C := (y.wick f W).obj

/-- Saturated inclusion on the carrier. -/
abbrev inc (f : Piece K) (W : o.Width) : Mor (y.tail f W) (y.carrier W) :=
  (y.wick f W).inc

variable {f : Piece (T.K n)}

lemma wick_range (f : Piece K) (W : o.Width) :
    (y.L.gen.map (y.inc f W)).range = y.cut f W := (y.wick f W).range

lemma tail_size (h : f.f.mass ≤ W.w) :
    y.L.spanLen (y.tail f W) = y.m.r K * f.f.mass := by
  have k : rk (y.L.gen.map (y.inc f W)).range = y.L.spanLen (y.tail f W) :=
    (len _).rk_monic (y.wick f W).snug.monic
  rw [← k,y.wick_range]
  exact y.rank h

lemma tail_price (h : f.f.mass < W.w) :
    -y.L.deg (y.tail f W) = Machine.faceValue y.m f.f W.w := by
  have k := (y.wick f W).snug.range
  rw [← EReal.coe_eq_coe_iff,EReal.coe_neg, ← k, (y.wick f W).range]
  exact y.bill.wide y.m W f.f f.step h

lemma reach_win (v : FinPlace K) {a b : ℝ}
    (h : Rise U.w W.w i) (hf : f.f.mass ≤ U.w)
    (hz : i v.p = 0) (hab : a ≤ b) :
    (((y.L.winAt v a b).map (y.inc f U ≫ₐ y.rod U W i))).range = y.image f W v a b := by
  rw [AF.map_seq,Mor.range_seq, ← (y.wick f U).snug.strict.sp_range, (y.wick f U).range]
  exact y.reach v h hf hz hab

lemma reach_gen (f : Piece K) (h : Rise U.w W.w i) :
    (y.L.gen.map (y.inc f U ≫ₐ y.rod U W i)).range = y.cut f W := by
  rw [AF.map_seq,Mor.range_seq,y.wick_range]
  exact y.rise h f

lemma image_range (v : FinPlace K) {a b : ℝ}
    (h : f.f.mass ≤ W.w) (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.inc f W)).range = y.image f W v a b := by
  rw [← (y.wick f W).snug.strict.sp_range, (y.wick f W).range]
  exact y.strip v h hab

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
