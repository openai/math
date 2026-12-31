module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Steps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Swing

/-! # Flag panels (ribbons with constant depth) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {S : Type} [AddCommGroup S] [Lattice S]

/-- Shape panel: constant-depth section on a ribbon. -/
def panel (F : Shape D.B S) (I : Band) (a c : D.U) (s : S) :=
  F.family I (fun r => r • a + c) (fun _ => s)

variable [Module ℝ S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {F : Shape D.B S} (hf : F.Regular)
variable {I : Band} {a c d : D.U} {s t : S} {v u : D.R}

include hf

theorem panel_zero (I : Band) (a c : D.U) : panel F I a c 0 = D.B.ribbon I a c :=
  hf.family_nonpos (fun _ _ => le_rfl) _

theorem panel_mono (hc : c ≤ d) (ht : t ≤ s) :
    panel F I a c s ≤ panel F I a d t :=
  hf.family_mono le_rfl (fun _ _ => add_le_add le_rfl hc) (fun _ _ => ht)

theorem panel_closed (hd : 0 ≤ d) (ht : 0 ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → v ∈ panel F I a (c+ε • d) (s-ε • t)) :
    v ∈ panel F I a c s := by
  refine hf.family_closed hd ht fun ε hε => ?_
  simpa only [panel,add_assoc] using h ε hε

theorem Move.panel_mul (h : Move F u c s) (hu : D.B.Static u) (hi : I.Pos)
    (hv : v ∈ panel F I a d t) :
    u*v ∈ panel F I a (c+d) (s+t) := by
  refine ⟨hu.mul_mem_part hv.1, fun J hj e r he hr => ?_⟩
  have hx := hv.2 J hj (e-c) t (fun x hx => by
      rw [le_sub_iff_add_le,add_assoc,add_comm d]
      exact he x hx) (fun _ _ => le_posPart t)
  rw [hu.slice_mul]
  exact hf.mono' le_rfl (add_sub_cancel c e).le (hr J.lo J.lo_mem)
    (h (hi.trans_le hj.1) hx)

theorem Tariff.panel_mul {i : ℕ} {f : Film} (h : Tariff F i f c s)
    (hi : I.Pos) {r : ℝ} (hr : 0 ≤ r) (hv : v ∈ panel F I a d t) :
    D.T i f r * v ∈ panel F I a (r • c + d) (r • s+t) :=
  (h.move hr).panel_mul hf (D.T_ok i h.int hr).static hi hv

theorem Tariff.panel_id {i : ℕ} (h : Tariff F i 1 c s)
    (hi : I.Pos) {r : ℝ} (hr : 0 ≤ r) (hv : v ∈ panel F I a d t) :
    v ∈ panel F I a (r • c + d) (r • s+t) := by
  simpa using (h.id_move hf hr).panel_mul hf D.B.static_one hi hv

/-- Exhaust width with x and 1. If those two polynomials have tariff c and
gain s, then every ribbon element passes the shaped test at the cost of the
collapsed left endpoint plus width times c, at depth width times s.
Uses subdivision of width and closedness. -/
theorem exhaust (hi : I.Pos) {x : Q} (hx : D.Cuts x I a)
    (h : Tariff F x.1 1 c s) (k : Tariff F x.1 (X x.2) c s)
    {w : ℝ} (hw : 0 ≤ w) (hd : D.wid x d = w) :
    D.B.ribbon I a d ≤ panel F I a ((d - w • D.top x) + w • c) (w • s) := by
  intro v hv
  apply panel_closed hf (D.top_nonneg x) (le_refl (0:S))
  intro ε hε
  rw [smul_zero,sub_zero]
  let z := d - w • D.top x
  refine hx.steps hd hw hε ?_ hv
  intro l t hl ht hlt he u hu
  obtain ⟨y,e,hy⟩ := (D.T_X x.1 x.2 hl).2
  have hv : y*u ∈ panel F I a (z+t • D.top x) 0 := by
    rw [panel_zero hf]
    have := hy.ribbon hu
    rwa [seg,neg_add_eq_sub,add_sub_cancel_right] at this
  have hlw : l ≤ w := (le_add_of_nonneg_right ht).trans hlt
  have hm := h.panel_id hf hi (sub_nonneg.mpr hlw) (k.panel_mul hf hi hl hv)
  rw [← mul_assoc,e,one_mul,add_zero,← add_assoc] at hm
  rw [← add_smul (w-l) l c,← add_smul (w-l) l s,sub_add_cancel,
    ← add_assoc,add_comm _ z] at hm
  exact panel_mono hf (add_le_add le_rfl (smul_le_smul_of_nonneg_right he (D.top_nonneg x)))
    le_rfl hm

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
