module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Many

/-! # Taylor and CRT triangles on cones -/

@[expose] public section

noncomputable section

/-! ## Taylor-reading triangle on panels -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk)

/-- Low-frequency shape (depth from upper endpoint). -/
abbrev low (x : Q) := Shape.unary D.B (D.top x)

theorem low_regular (x) : (D.low x).Regular :=
  Shape.unary_regular D.closed (D.top_nonneg x)

variable {D} {I : Band} {a c f : D.U} {w s t : ℝ} {p : Needle} {x : Q}

/-- Taylor splitting up to waste. -/
theorem read_split (hi : I.Pos) (hp : D.Plate p.x a)
    (hw : D.wid p.x c = w) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=w) :
    D.B.ribbon I a c ≤
      D.B.ribbon I a (c + w • D.waste p - s • D.top p.x) ⊔
      panel (D.div p) I a (c + w • D.waste p) t := by
  rw [panel_div hi hp.lo ht]
  apply (taylor (p := p) hi hp hw ht (by linarith)).trans
  rw [show t-w = -s by linarith, neg_smul s (D.top p.x), ← sub_eq_add_neg]
  refine sup_le_sup le_rfl (le_inf ?_ (divImage_le hp (by simp)))
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_divImage.mp hv
  simpa using (D.mon_ok p ht).ribbon hu

theorem read_triangle (hi : I.Pos) (hp : D.Plate p.x a)
    (hw : D.wid p.x c = w) (h0 : 0 ≤ w) (hf : D.waste p ≤ f) :
    D.B.ribbon I a c ≤
      panel ((D.low p.x).triangle (D.div p)) I a (c + w • f) w := by
  have h : c + w • D.waste p ≤ c + w • f :=
    add_le_add le_rfl (smul_le_smul_of_nonneg_left hf h0)
  intro v hv
  refine panel_triangle (D.low_regular _) (D.div_regular _) (D.rmono
    ((le_add_of_nonneg_right (smul_nonneg h0 (D.waste_nonneg p))).trans h) hv) ?_
  intro s t hs ht hst
  rw [low,panel_unary (D.top_nonneg _) hs]
  exact sup_le_sup (D.rmono (sub_le_sub h le_rfl))
    (panel_mono (D.div_regular p) h le_rfl)
    (read_split hi hp hw hs ht hst hv)

/-- Cutting is free. -/
theorem cut_triangle (hi : I.Pos) (hp : D.Plate x a) (hw : D.wid x c = w) :
    D.B.ribbon I a c ≤ panel ((D.low x).triangle (D.jet x 0)) I a c w := by
  intro v hv
  refine panel_triangle (D.low_regular x) (D.jet_regular x 0) hv ?_
  intro s t hs ht hst
  rw [low,panel_unary (D.top_nonneg _) hs, panel_origin hi hp.lo ht]
  exact hp.cuts hi c t s (by rw [hw,← hst,add_comm]) ht hs hv

/-- The "put" cost at 1. -/
def putFee (D : Desk) (x : Q) := (25:ℝ) • D.H x.1

theorem putFee_nonneg (D : Desk) (x) : 0 ≤ D.putFee x :=
  smul_nonneg (by norm_num) (D.H_nonneg _)

private theorem putFee_le (D : Desk) (x) :
    D.waste (stamp x 1) + D.fare x.1 (pairFare 1 0) ≤ D.putFee x := by
  apply (add_le_add (D.waste_stamp x 1) le_rfl).trans
  rw [readFee_one,pairFare_one_zero,map_smul,fare_H,
    ← add_smul (5:ℝ) 20 (D.H x.1), putFee]
  norm_num

/-- Put split after trimming u above and l below. -/
private theorem put_split (diag : D.HasPairs) (hi : I.Pos) (hp : D.Plate x a)
    {l u : ℝ} (hw : D.wid x c = w) (hl : 0 ≤ l) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hst : u+(t+l)=w) :
    D.B.ribbon I a c ≤
      D.B.ribbon I a (c + w • D.putFee x - u • D.top x - l • D.bot x) ⊔
      panel (D.jet x 1) I a (c + w • D.putFee x) t := by
  let p := stamp x 1
  let d := c + w • D.waste p
  let d' := d - u • D.top x
  let z := D.fare x.1 (pairFare 1 0)
  have hz : 0 ≤ z := D.fare_nonneg _ (pairFare_nonneg _ _)
  have htl := add_nonneg ht hl
  have hle : t+l ≤ w := hst ▸ le_add_of_nonneg_left hu
  have h : d + (t+l) • z ≤ c + w • D.putFee x := by
    apply (add_le_add le_rfl (smul_le_smul_of_nonneg_right hle hz)).trans
    rw [show d + w • z = c + w • (D.waste p + z) by rw [smul_add, ← add_assoc]]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (D.putFee_le x) (htl.trans hle))
  have h' : d' + (t+l) • z ≤ c + w • D.putFee x - u • D.top x := by
    unfold d'
    rw [sub_add_eq_add_sub]
    exact sub_le_sub h le_rfl
  have hd' : D.wid x d' = t+l := by
    have hw' : D.wid x (D.waste p) = 0 := D.wid_waste p
    simp [d',d,hw',hw,← hst]
  apply (read_split hi (p := p) hp hw hu htl hst).trans
  refine sup_le ?_ ((panel_mono (D.jet_regular x 1)
    ((le_add_of_nonneg_right (smul_nonneg htl hz)).trans h) (le_add_of_nonneg_right hl)).trans
      le_sup_right)
  apply (pair_split diag one_ne_zero hi hp hd' ht hl rfl).trans
  rw [panel_origin hi hp.lo hl, sup_comm]
  exact sup_le_sup (D.rmono (sub_le_sub h' le_rfl)) (panel_mono (D.jet_regular x 1)
    (h'.trans (sub_le_self _ (smul_nonneg hu (D.top_nonneg x)))) le_rfl)

/-- Direction trimming from both ends. -/
def trim (D : Desk) (x : Q) (ρ : ℝ) :=
  (1-ρ) • D.top x + ρ • D.bot x

theorem trim_nonneg (D : Desk) (x) {ρ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ D.trim x ρ :=
  add_nonneg (smul_nonneg (sub_nonneg.mpr hu) (D.top_nonneg _))
    (smul_nonneg hl (D.bot_nonneg _))

theorem put_triangle (diag : D.HasPairs) (hi : I.Pos) (hp : D.Plate x a)
    {ρ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (hw : D.wid x c = w) (h0 : 0 ≤ w) :
    D.B.ribbon I a c ≤ panel ((Shape.unary D.B (D.trim x ρ)).triangle (D.jet x 1))
      I a (c + w • D.putFee x) w := by
  intro v hv
  have hn := D.trim_nonneg x hl hu
  refine panel_triangle (Shape.unary_regular D.closed hn) (D.jet_regular x 1)
    (D.rmono (le_add_of_nonneg_right (smul_nonneg h0 (D.putFee_nonneg x))) hv) ?_
  intro s t hs ht hst
  rw [panel_unary hn hs,trim,smul_add,smul_smul,smul_smul,← sub_sub]
  exact put_split diag hi hp hw (mul_nonneg hs hl)
    (mul_nonneg hs (sub_nonneg.mpr hu)) ht (by rw [← hst]; ring) hv

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Taylor and CRT triangles on cones -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {x : Q} {p : Needle} {w : ℝ} {c : D.U}

theorem read_beam {f : D.U}
    (r : Scene ((D.low p.x).triangle (D.div p))) (hw : D.span p.x c = w)
    (h0 : 0 ≤ w) (hf : D.waste p ≤ f) :
    D.Beam c ((D.low p.x).triangle (D.div p)) (c + w • f) w := by
  obtain ⟨a,hp⟩ := D.exists_plate p.x
  apply beam r h0 a
  intro J hj
  rw [shot_fee]
  exact read_triangle hj hp (hp.shot_wid hw J) (mul_nonneg J.lo_nonneg h0) hf

theorem cut_beam (r : Scene ((D.low x).triangle (D.jet x 0)))
    (hw : D.span x c = w) (h0 : 0 ≤ w) :
    D.Beam c ((D.low x).triangle (D.jet x 0)) c w := by
  obtain ⟨a,hp⟩ := D.exists_plate x
  exact beam r h0 a fun J hj => cut_triangle hj hp (hp.shot_wid hw J)

variable (diag : D.HasPairs)
include diag

theorem pair_beam {b e : Intpt}
    (r : Scene ((D.jet x b).triangle (D.jet x e))) (hne : b ≠ e)
    (hw : D.span x c = w) (h0 : 0 ≤ w) :
    D.Beam c ((D.jet x b).triangle (D.jet x e)) (c + w • D.fare x.1 (pairFare b e)) w := by
  obtain ⟨a,hp⟩ := D.exists_plate x
  apply beam r h0 a
  intro J hj
  rw [shot_fee]
  exact pair_tri diag hne hj hp (hp.shot_wid hw J) (mul_nonneg J.lo_nonneg h0)

theorem many_beam {b : Intpt} {S : Finset Intpt}
    (r : Scene ((D.jet x b).triangle (D.mask x S))) (hb : b ∉ S)
    (hw : D.span x c = w) (h0 : 0 ≤ w) :
    D.Beam c ((D.jet x b).triangle (D.mask x S)) (c + w • D.fare x.1 (manyFare b S)) w := by
  obtain ⟨a,hp⟩ := D.exists_plate x
  apply beam r h0 a
  intro J hj
  rw [shot_fee]
  exact many diag hj hp S hb (hp.shot_wid hw J) (mul_nonneg J.lo_nonneg h0)

theorem put_beam {ρ : ℝ}
    (r : Scene ((Shape.unary D.B (D.trim x ρ)).triangle (D.jet x 1)))
    (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (hw : D.span x c = w) (h0 : 0 ≤ w) :
    D.Beam c ((Shape.unary D.B (D.trim x ρ)).triangle (D.jet x 1))
      (c + w • D.putFee x) w := by
  obtain ⟨a,hp⟩ := D.exists_plate x
  apply beam r h0 a
  intro J hj
  rw [shot_fee]
  exact put_triangle diag hj hp hl hu (hp.shot_wid hw J) (mul_nonneg J.lo_nonneg h0)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
