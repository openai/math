module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Pool

/-! # Coordinates through depth changes -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
open OrdFrame Mixed
open scoped Ac
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ}
local notation "K" => T.K n


namespace Yoke
variable (y : Yoke o T n) (v : FinPlace (T.K n)) {a b : ℝ} (hab : a ≤ b)
variable {c d : Chart (T.K n)} {U V W : o.Width}

/-- A change of window, e.g. by cutting or translating. -/
structure Tide (a b e f : ℝ) where
  F : AF (y.L.L v) (y.L.L v)
  ch X : Mor (F (y.L.winAt v a b X)) (y.L.winAt v e f X)
  nat {X Y} (k : Mor X Y) :
    F.map ((y.L.winAt v a b).map k) ≫ₐ ch Y =
      ch X ≫ₐ (y.L.winAt v e f).map k

def cutTide {e f : ℝ} (h : a ≤ e) (k : b ≤ f) : y.Tide v a b e f where
  F := .id _
  ch X := (y.L.win v X).ch _ _ _ _
  nat l := (((y.L.win v).map l).seg_nat h k).symm

def shiftTide (s : y.L.Stationary) (t a b : ℝ) : y.Tide v a b (a+t) (b+t) where
  F := s.shift v t
  ch X := ((s.iso v t).app X).hom.seg a b
  nat l := congrArg (fun k => Mor.seg k a b) ((s.iso v t).natural l)

lemma pool_tide {e f} (hef : e ≤ f) (t : y.Tide v a b e f)
    (c : Chart K) (W : o.Width) :
    t.F.map (y.pool v hab c W) ≫ₐ t.ch (y.carrier W) =
      t.ch (y.slot c) ≫ₐ y.pool v hef c W := by
  obtain ⟨U,h⟩ := higher o (max c.w W.w)
  obtain ⟨hc,hw⟩ := max_le_iff.mp h
  apply (t.F.map_isIso (y.shuttle_win_iso (c.lower hc) rfl v rfl hab)).epic.cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq,y.pool_high v hab c hc hw,t.nat,
    ← Mor.seq_assoc _ _ (y.pool v hef c W), t.nat,Mor.seq_assoc,y.pool_high v hef c hc hw]

lemma pool_ch {e f} (hef : e ≤ f) (ha : a ≤ e) (hb : b ≤ f)
    (c : Chart K) (W : o.Width) :
    y.pool v hab c W ≫ₐ (y.L.win v (y.carrier W)).ch _ _ e f =
      (y.L.win v (y.slot c)).ch a b _ _ ≫ₐ y.pool v hef c W :=
  y.pool_tide v hab hef (y.cutTide v ha hb) c W

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
