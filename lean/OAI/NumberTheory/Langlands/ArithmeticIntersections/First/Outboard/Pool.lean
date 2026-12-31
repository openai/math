module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.High

/-! # Coordinate image -/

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

/-- Generic coordinates. -/
def sea (c : Chart K) (W : o.Width) :
    Mor (y.L.gen (y.slot c)) (y.L.gen (y.carrier W)) :=
  y.coord .gen c W

lemma sea_step {i : Ix} (m : Move c d i) (g : Rise U.w W.w i) :
    y.sea c U ≫ₐ y.L.gen.map (y.rod U W i) =
      y.L.gen.map (y.shuttle c d i) ≫ₐ y.sea d W :=
  y.coord_step .gen m g

lemma sea_range (c : Chart K) (W : o.Width) :
    (y.sea c W).range = y.cut c.p W := by
  obtain ⟨U,h⟩ := higher o (max c.w W.w)
  obtain ⟨hc,hw⟩ := max_le_iff.mp h
  have g : y.L.gen.map (y.shuttle (c.high hc) c 0) ≫ₐ y.sea c W =
      y.L.gen.map (y.ev (c.high hc) U ≫ₐ y.rod U W 0) := y.high .gen c hc hw
  rw [← (y.shuttle_iso (c.lower hc) rfl).epic.range_seq,g,
    AF.map_seq,Mor.range_seq,y.generic (c:=c.high hc) rfl]
  exact y.rise (.zero hw) c.p

lemma sea_monic (h : c.p.f.mass ≤ W.w) : (y.sea c W).Monic := by
  apply (len_faithful _).monic_iff.mpr
  change rk (y.sea c W).range = y.L.spanLen _
  rw [y.sea_range,y.slot_size]
  exact y.rank h

/-- Window coordinates. -/
def pool (hab : a ≤ b) (c : Chart K) (W : o.Width) :
    Mor (y.L.winAt v a b (y.slot c)) (y.L.winAt v a b (y.carrier W)) :=
  y.coord (.seg v _ _ hab) c W

lemma pool_step {i : Ix} (m : Move c d i) (g : Rise U.w W.w i) :
    y.pool v hab c U ≫ₐ (y.L.winAt v a b).map (y.rod U W i) =
      (y.L.winAt v a b).map (y.shuttle c d i) ≫ₐ y.pool v hab d W :=
  y.coord_step (.seg v _ _ hab) m g

lemma pool_zoom (c : Chart K) (g : W.w ≤ U.w) :
    y.pool v hab c U ≫ₐ (y.L.winAt v a b).map (y.rod U W 0) = y.pool v hab c W :=
  y.coord_zoom (.seg v _ _ hab) c g

lemma pool_ev (h : W.w = c.w) :
    y.pool v hab c W = (y.L.winAt v a b).map (y.ev c W) :=
  y.coord_ev (.seg v _ _ hab) h

lemma pool_high (c : Chart K) (h : c.w ≤ U.w) (hw : W.w ≤ U.w) :
    (y.L.winAt v a b).map (y.shuttle (c.high h) c 0) ≫ₐ y.pool v hab c W =
      (y.L.winAt v a b).map (y.ev (c.high h) U ≫ₐ y.rod U W 0) :=
  y.high (.seg v _ _ hab) c h hw

lemma pool_range (c : Chart K) (W : o.Width) :
    (y.pool v hab c W).range = y.image c.p W v a b := by
  obtain ⟨U,h⟩ := higher o (max (max c.w W.w) c.p.f.mass)
  rw [max_le_iff,max_le_iff] at h
  obtain ⟨⟨hc,hw⟩,hf⟩ := h
  have ht : U.w = (c.high hc).w := rfl
  rw [← (y.shuttle_win_iso (c.lower hc) rfl v rfl hab).epic.range_seq,
    y.pool_high v hab c hc hw, AF.map_seq,Mor.range_seq,y.local_image ht v hab]
  have k := y.reach v (.zero hw) hf rfl hab
  rw [y.strip v hf hab] at k
  exact k

lemma pool_monic (h : c.p.f.mass ≤ W.w) : (y.pool v hab c W).Monic := by
  apply (len_faithful _).monic_iff.mpr
  change rk (y.pool v hab c W).range = _
  rw [y.pool_range, ← y.image_range v h hab]
  exact ((len _).rk_monic ((y.wick _ _).snug.win ..)).trans
    (y.L.span_eq_win ((y.tail_size h).trans (y.slot_size c).symm) ..)

lemma pool_strip (h : c.p.f.mass ≤ W.w) :
    (y.pool v hab c W).range = y.M.sp n v (y.cut c.p W) a b :=
  (y.pool_range v hab ..).trans (y.strip v h hab).symm

lemma coord_monic (r : Seat K) (h : c.p.f.mass ≤ W.w) : (y.coord r c W).Monic := by
  cases r with
  | gen => exact y.sea_monic h
  | seg v a b h' => exact y.pool_monic v h' h

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
