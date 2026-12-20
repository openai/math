module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SHBasic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.SoftHard
open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y Z : W.G.Cut}
variable {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

variable [TensorPressureTheory]
open MeasureTheory

/-- Tensor upper bound from the pressure formula. -/
lemma pp_tensor_le (hB : W.Bundle B) (hA : W.Bundle A)
    (hp : p.Nonneg) (ht : ∀ i, p.tgt i ≤ topCut B) (hy : Y ≤ topCut B) (t u : ℝ) :
    pp (B * A) (Y * topCut A) (fees A p) t ≤
      W.r A * pp B Y p u + (W.D A).H (u-t) * len Y := by
  refine ((hB.P_mul_full hA hp ht).hard hy t).trans_le ?_
  rw [← hA.slope_mass, ← hA.slope_call, SLaw.call, SLaw.mass, ← smul_eq_mul, ← integral_const,
    ← integral_mul_const, ← integral_add (integrable_const _)
      (((W.slope A).call_int _).mul_const _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => (goodBook hB Y).P_nonneg p _)
    ((integrable_const _).add (((W.slope A).call_int _).mul_const _)) ?_
  refine ae_of_all _ fun z => ?_
  change pp B Y p (t+z) ≤ _ + max (z - (u-t)) 0 * _
  rw [show z - (u-t) = t+z-u by ring]
  exact pp_le hB p _ _

lemma strip (hB : W.Bundle B) {s : W.C.Slice} (hs : W.Sat s)
    (hp : p.Nonneg) (ht : ∀ i, p.tgt i ≤ topCut B) (hy : Y ≤ topCut B)
    (t u : ℝ) (hz : W.Reg (B * s.host) Z)
    (hl : Z ≤ Y * (W.η.slice s).hi ⊔ topCut B * (W.η.slice s).lo) :
    (W.D (B * s.host)).pObj (fees s.host p) t Z -
      (W.D (B * s.host)).pObj (fees s.host p) t (Z ⊓ (topCut B * (W.η.slice s).lo)) ≤
        W.r s.obj * pp B Y p u + (W.D s.obj).H (u-t) * len Y := by
  refine le_trans ?_ (pp_tensor_le hB hs.obj hp ht hy t u)
  have hmul := hB.whole.mul hs
  have he := hmul.sliced.P_le hmul.host.good.feasible (Y * (W.η.slice s).obj.full) (fees s.host p) t
  rw [hB.whole.eta_mul hs, Coh.eta_whole,
    (Ob.valid_whole _).pull_mul hs.eta hy le_rfl,
    Ob.pull_whole, inf_eq_left.mpr hy, hs.eta.pull_full, hs.eta.lo_whole_mul] at he
  have ep :
      (fees s.host p).map ((W.η.ob B).whole * W.η.slice s).push = fees s.obj p := by
    refine Pens.ext rfl (funext fun i => ?_)
    change Slice.push _ (p.tgt i * (W.η.slice s).host.full) = p.tgt i * (W.η.slice s).obj.full
    rw [(Ob.valid_whole _).push_mul_any hs.eta (ht i) le_rfl, Ob.push_whole,
      inf_eq_left.mpr (ht i), hs.eta.push_full]
  rw [ep] at he

  refine le_trans ?_ he.symm.le
  have hlu : W.Reg (B * s.host) (topCut B * (W.η.slice s).lo) := hB.reg_full.mul hs.reg_lo
  calc
    _ ≤ (W.D (B * s.host)).pObj (fees s.host p) t (Z ⊔ topCut B * (W.η.slice s).lo)
        - (W.D (B * s.host)).pObj (fees s.host p) t (topCut B * (W.η.slice s).lo) := by
      linarith only [hz.bundle.law.supermod_pObj (p := fees s.host p) hp t hz hlu]
    _ ≤ _ := sub_le_sub (hz.bundle.good.feasible.pObj_le_P_restrict _ _ (hz.sup hlu)
      ⟨le_sup_right, sup_le hl le_sup_right⟩) le_rfl

variable {R K q l h t τ : ℝ}

namespace Step
variable {C J : W.G.Cut}
variable (s : Step q R K h B p l C A J)
include s

lemma pre_bound (hy : Y ≤ topCut B) (t : ℝ) (hz : W.Reg (B * A) Z)
    (hl : Z ≤ Y * J) :
    (W.D (B * A)).pObj (fees A p) (q*t) Z ≤ pp B Y p (q*t - q*l) := by
  have hpre : (W.D (W.pre A J)).H (q*t - q*l - q*t) = 0 := by
    rw [show q*t - q*l - q*t = -(q*l) by ring, s.cell.reg.H_pre]
    exact s.cell.cap
  have h := strip s.bundle s.cell.reg.preSlice s.nonneg s.targets hy (q*t) (q*t - q*l) hz
  rw [Coh.obj_preSlice, Coh.host_preSlice, s.cell.reg.eta_lo_preSlice,
    s.cell.reg.eta_hi_preSlice, Cut.mul_bot_cut, inf_bot_eq, sup_bot_eq,
    s.bundle_mul.law.pObj_bot, hpre, s.cell.reg.r_pre, zero_mul, add_zero, sub_zero] at h
  exact (h hl).trans (mul_le_of_le_one_left ((goodBook s.bundle Y).P_nonneg ..) s.len_J)

omit [TensorPressureTheory] [Fintype ι] in
lemma Hpost : (W.D (W.post A J)).H 0 ≤ q * (l + l^2) := by
  have h := s.cell.bead.bundle
  have e := h.good.feasible.P_restrict_le (r := (J ≤ ·)) ⟨J, s.cell.reg, le_rfl⟩ .empty 0
  rw [Deg.P_empty, Deg.P_empty, neg_zero, ← h.slope_call, s.cell.neutral.upper.call] at e
  rw [s.cell.reg.H_post, Deg.score, Coh.D_deg, zero_mul, sub_zero]
  exact (sub_le_sub e le_rfl).trans (by rw [zero_sub]; exact s.cell.deg)

lemma post_bound (hy : Y ≤ topCut B) (ht : t ≤ τ) (hz : W.Reg (B * A) Z)
    (hl : Z ≤ Y * topCut A ⊔ topCut B * J) :
    (W.D (B * A)).pObj (fees A p) (q*t) Z -
       (W.D (B * A)).pObj (fees A p) (q*t) (Z ⊓ topCut B * J) ≤
     q*l * len Y + q * (rate R K τ * h * l) := by
  have e := strip s.bundle s.cell.reg.postSlice s.nonneg s.targets hy (q*t) (q*t) hz
  rw [Coh.obj_postSlice, Coh.host_postSlice, s.cell.reg.eta_lo_postSlice,
    s.cell.reg.eta_hi_postSlice, s.cell.reg.r_post, s.cell.rank, sub_self] at e
  refine (e hl).trans ?_
  calc
    _ ≤ l^2 * (q * (K + max τ 0 * R)) + q * (l + l^2) * len Y :=
      add_le_add (mul_le_mul s.cell.loss (s.pp_bound s.nonneg hy ht)
        ((goodBook s.bundle Y).P_nonneg ..) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right s.Hpost Y.len_nonneg)
    _ ≤ q*l * len Y + q * (rate R K τ * l^2) := by
      unfold rate
      linarith only [mul_le_mul_of_nonneg_left (s.len_le hy) (mul_nonneg s.q_pos.le (sq_nonneg l))]
    _ ≤ _ := by
      rw [mul_assoc (rate R K τ)]
      gcongr
      · exact s.q_pos.le
      · exact s.rate_nonneg τ
      · exact s.sq_le

lemma bound (hy : Y ≤ topCut B) (ht : t ≤ τ) (hx : (book B Y).POpt p (q*t) X) :
    pp (B * A) (gate B C A J Y) (fees A p) (q*t) ≤
      pp B Y p (q*t - q*l) + (q*l * len (X ⊓ C) + q * (rate R K τ * h * l)) := by
  refine (goodBook s.bundle_mul _).P_le_iff.mpr ?_
  rintro Z ⟨hz, hzle⟩
  change W.Reg (B * A) Z at hz
  have hxr : W.Reg B X := hx.1.1
  have hxy : X ≤ Y := hx.1.2
  have hxcyl := hxr.mul s.cell.bead.reg
  -- Meet with the old optimizer's cylinder.
  have imp :
      (W.D (B*A)).pObj (fees A p) (q*t) Z ≤
        (W.D (B*A)).pObj (fees A p) (q*t) (Z ⊓ X * topCut A) := by
    have hi := s.bundle_mul.law.supermod_pObj (p := fees A p) s.nonneg (q*t) hz hxcyl
    have hb := le_pp (hz.sup hxcyl) (sup_le (hzle.trans inf_le_left)
      (mul_le_mul' hxy le_rfl)) (fees A p) (q*t)
    rw [s.cell.bead.pressure s.bundle s.nonneg s.targets hy] at hb
    have ex : (W.D B).pObj p (q*t) X = pp B Y p (q*t) := hx.2
    rw [s.cell.bead.objective s.targets hxr, ex] at hi
    linarith only [hb, hi]
  refine imp.trans ?_
  -- Split into lower and upper strips.
  let Z' := Z ⊓ X * topCut A
  have low : Z' ⊓ topCut B * J ≤ Y * J := by
    calc
      _ ≤ Y * topCut A ⊓ topCut B * J :=
        inf_le_inf (inf_le_left.trans (hzle.trans inf_le_left)) le_rfl
      _ = _ := by
        rw [Cut.mul_inf_mul_cut hy le_rfl le_rfl s.cell.reg.le,
          inf_eq_left.mpr hy, inf_eq_right.mpr s.cell.reg.le]
  have high : Z' ≤ (X ⊓ C) * topCut A ⊔ topCut B * J := by
    calc
      _ ≤ gate B C A J X :=
        le_inf inf_le_right (inf_le_left.trans (hzle.trans inf_le_right))
      _ ≤ _ := by
        rw [gate_eq hxr.le s.reg.le s.cell.reg.le]
        exact sup_le_sup le_rfl (mul_le_mul' hxr.le le_rfl)
  refine (sub_le_iff_le_add'.mp (s.post_bound (inf_le_left.trans hxr.le) ht
    (hz.inf hxcyl) high)).trans ?_
  exact add_le_add (s.pre_bound hy t ((hz.inf hxcyl).inf
    (s.bundle.reg_full.mul s.cell.reg)) low) le_rfl

lemma pointwise (hy : Y ≤ topCut B) (ht : t ≤ τ) :
    pp (B * A) (gate B C A J Y) (fees A p) (q*t) -
      pp B Y (p.push (q*l) C) (q*t) ≤
    q * (rate R K τ * h * l) +
      q*l * (len ((book B Y).PHi p (q*t)) - len ((book B Y).PHi p (q*(t-h)))) := by
  let M := (book B Y).PHi p
  have good := goodBook s.bundle Y
  have best (u) := good.closedLaw.PHi_opt s.nonneg u
  have soft : pp B Y p (q*t) - q*l * (len (M (q*t)) - len (M (q*t) ⊓ C)) ≤
      pp B Y (p.push (q*l) C) (q*t) := by
    have e := good.pObj_le_P (p.push (q*l) C) (q*t) (best (q*t)).reg
    rwa [Deg.pObj_push, (best (q*t)).eq] at e
  have sec : pp B Y p (q*t - q*l) + q*l * len (M (q*(t-h))) ≤ pp B Y p (q*t) := by
    have e := good.feasible.tangent_popt (best (q*t - q*l)) (q*t)
    rw [sub_sub_cancel] at e
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (len_mono (good.closedLaw.monotone_PHi s.nonneg ?_))
      (mul_nonneg s.q_pos.le s.weight))) e
    rw [mul_sub]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left s.mesh s.q_pos.le)
  linarith only [s.bound hy ht (best (q*t)), sec, soft]

open Finset

/-- Upper bound on pressure increment summed over a grid of nearby widths. -/
public theorem summed (hy : Y ≤ topCut B) (m : ℕ) (t : ℝ) :
    ∑ i ∈ range m, (pp (B * A) (gate B C A J Y) (fees A p) (q*(t-i*h)) -
      pp B Y (p.push (q*l) C) (q*(t-i*h))) ≤
      q * ((m * rate R K t * h + R) * l) := by
  let r (i : ℕ) := len ((book B Y).PHi p (q*(t-i*h)))
  calc
    _ ≤ ∑ i ∈ range m, (q * (rate R K t * h * l) + q*l * (r i - r (i+1))) := by
      refine sum_le_sum fun i _ => ?_
      have hi : t-(i : ℝ)*h ≤ t :=
        sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (s.weight.trans s.mesh))
      simpa only [r, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub] using s.pointwise hy hi
    _ = m * (q * (rate R K t * h * l)) + q*l * (r 0 - r m) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub' r]
    _ ≤ m * (q * (rate R K t * h * l)) + q*l * R := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (mul_nonneg s.q_pos.le s.weight))
      refine (sub_le_self _ (Cut.len_nonneg _)).trans ?_
      exact s.len_le (((goodBook s.bundle Y).closedLaw.PHi_opt s.nonneg _).reg.2.trans hy)
    _ = _ := by ring

end Step
end OAI.NumberTheory.BSD.RADCOM.C09.SoftHard
