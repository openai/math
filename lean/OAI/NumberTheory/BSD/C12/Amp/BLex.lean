module
public import OAI.NumberTheory.BSD.C12.Amp.QuadPSD
public import OAI.NumberTheory.BSD.C12.Amp.Residual
public import OAI.NumberTheory.BSD.C12.Amp.Affine
public import OAI.NumberTheory.BSD.C12.BLex.Defs
import OAI.NumberTheory.BSD.C12.Amp.Lex
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.C03.Slope.Sum

/-!
# Degree and slope residual of exact BLex families

Delta is affine everywhere by the call-put amplification method.
Residual oscillation is budgeted by this line degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex

open AG Amp AC

variable {S : LexChart} {A : AC}
variable (F : BLex S A)

/-- Degree increment from base, not divided by rank. -/
def delta (L : Line S.X) : ℝ := (F.sec L).mass - F.base.mass

private def prodE (V W : VB S.X) : F.on (V.prod W) ≅ᵦ (F.on V ×ᵦ F.on W) :=
  Bundle.ofIso _ _ (F.over.prodIso V W)

theorem injGrowth_call (s : ℝ) :
    VB.InjGrowth (fun V => (F.on V).call s) where
  prod V W := by rw [(F.prodE V W).call_eq, Bundle.call_prod]
  mono {V W f} hf := (F.hom f).call_le (F.gen.hom_inj hf) s

namespace Exact

variable {F} (h : F.Exact)
include h

theorem surjGrowth_put (s : ℝ) :
    VB.SurjGrowth (fun V => (F.on V).put s) where
  prod V W := by rw [(F.prodE V W).put_eq, Bundle.put_prod]
  mono {V W f} hf := (F.hom f).put_le
    ((F.hom f).surjective_fiber (h.over.hom_surj hf)) s

theorem vb_degree :
    VB.IsDegree (fun V => (F.on V).mass) where
  ses hs := (A.degree_short (h.over.hom_ses hs)).symm
  mono hc := by
    have ca := (F.injGrowth_call 0).covers hc
    have pu := (h.surjGrowth_put 0).covers hc
    rw [Bundle.put_eq, Bundle.put_eq] at pu
    linarith only [ca, pu]

variable (hX : S.X.HasLines)
include hX

theorem isDegree : Line.IsDegree F.delta :=
  h.vb_degree.line hX

theorem rank_obj (U : S.Obj) : (F.obj U).rank = U.vb.rank * F.base.rank := by
  rw [← Bundle.vol_obj, ← Bundle.vol_obj]
  exact h.over.vol_obj hX U

theorem rank_on (V : VB S.X) : (F.on V).rank = V.rank * F.base.rank :=
  h.rank_obj hX (.ofVB V)

theorem rank_sec (L : Line S.X) : (F.sec L).rank = F.base.rank := by
  simpa using h.rank_on hX L.vb

theorem residual_budget (L : Line S.X) (hL : L.Generated) :
    Budget (fun M => (F.sec M).residual) L (F.delta L) := by
  intro M
  have hc := hL.covers M.vb
  rw [VB.line_twist] at hc
  have hd : F.delta L = (F.sec (M+L)).mass - (F.sec M).mass := by
    have := (h.isDegree hX).add M L
    unfold delta at *
    linarith only [this]
  rw [hd]
  exact Bundle.residual_sub_le _ _
    (by rw [h.rank_sec hX M, h.rank_sec hX (M+L)])
    (fun s => (F.injGrowth_call s).covers hc)
    (fun s => (h.surjGrowth_put s).covers hc)

end Exact

end OAI.NumberTheory.BSD.BLex
