module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Soft-hard pressure: preliminaries
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.SoftHard
open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

-- Internal lemmas: keep uniform core category hypotheses.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y Z : W.G.Cut}
variable {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

abbrev topCut (A : W.C.Ob) : W.G.Cut := (W.η.ob A).full
abbrev fees (A : W.C.Ob) (p : Pens ι W.G.Cut) := p.map (· * topCut A)
abbrev book (B : W.C.Ob) (Y : W.G.Cut) := (W.D B).restrict (· ≤ Y)
abbrev pp (B : W.C.Ob) (Y : W.G.Cut) (p : Pens ι W.G.Cut) := (book B Y).P p

lemma topCut_mul : topCut (B * A) = topCut B * topCut A := by
  rw [topCut, W.η.ob_mulT, Ob.full_mul]

lemma topCut_one : topCut (1 : W.C.Ob) = 1 := by
  rw [topCut, W.η.ob_one, Ob.full_one]

lemma mul_topCut (hx : X ≤ topCut B) (hy : Y ≤ topCut A) :
    X * Y ≤ topCut (B * A) :=
  (mul_le_mul' hx hy).trans_eq topCut_mul.symm

lemma goodBook (hB : W.Bundle B) (Y) : (book B Y).Good :=
  hB.good.restrict_le _

lemma le_pp (hx : W.Reg B X) (hxy : X ≤ Y) (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).pObj p t X ≤ pp B Y p t :=
  (goodBook hx.bundle Y).pObj_le_P p t ⟨hx, hxy⟩

/-- Upper bound for extra pressure when width increases from `u` to `t`
(in either order). -/
lemma pp_le (hB : W.Bundle B) (p : Pens ι W.G.Cut) (t u : ℝ) :
    pp B Y p t ≤ pp B Y p u + max (t - u) 0 * len Y := by
  refine (goodBook hB Y).P_le_iff.mpr ?_
  rintro x ⟨hx, xy⟩
  calc
    _ = (W.D B).pObj p u x + (t - u) * len x := by
      change (W.D B).pObj .. = _
      unfold Deg.pObj; ring
    _ ≤ _ := add_le_add (le_pp hx xy p u) (mul_le_mul (le_max_left ..)
      (len_mono xy) (Cut.len_nonneg _) (le_max_right ..))

/-- Neutral auxiliary with unit rank (not necessarily available as a cell). -/
structure Bead (A : W.C.Ob) : Prop where
  neutral : W.Neutral A
  rank : W.r A = 1

namespace Bead
lemma mul (h : Bead B) (k : Bead A) : Bead (B * A) :=
  ⟨h.neutral.mul k.neutral, by rw [W.r_mul, h.rank, k.rank, mul_one]⟩

lemma one : Bead (1 : W.C.Ob) := ⟨W.neutral_one, W.r_one⟩

variable (h : Bead A)
include h

lemma bundle : W.Bundle A := h.neutral.bundle

lemma reg : W.Reg A (topCut A) := h.bundle.reg_full

lemma len_top : len (topCut A) = 1 := h.rank

lemma len_mul (hx : X ≤ topCut B) : len (X * topCut A) = len X := by
  rw [Cut.len_mul hx le_rfl, h.len_top, mul_one]

lemma deg_mul (hx : W.Reg B X) :
    W.deg (B * A) (X * topCut A) = W.deg B X := by
  rw [hx.deg_mul h.reg, h.len_top, W.deg_full, h.neutral.eq, mul_zero, mul_one, zero_add]

lemma loss (hp : ∀ i, p.tgt i ≤ topCut B) (hx : X ≤ topCut B) :
    (fees A p).loss (X * topCut A) = p.loss X := by
  unfold Pens.loss
  refine Finset.sum_congr rfl fun i _ => ?_
  change p.w i * (len _ - len (_ ⊓ (p.tgt i * topCut A))) = _
  rw [h.len_mul hx, ← Cut.inf_mul_cut hx (hp i) le_rfl,
    h.len_mul (inf_le_left.trans hx)]

lemma objective (hp : ∀ i, p.tgt i ≤ topCut B) (hx : W.Reg B X) (t : ℝ) :
    (W.D (B * A)).pObj (fees A p) t (X * topCut A) = (W.D B).pObj p t X := by
  rw [Deg.pObj, Coh.D_deg, h.deg_mul hx, h.len_mul hx.le, h.loss hp hx.le]
  rfl

variable [TensorPressureTheory]

lemma pressure (hB : W.Bundle B) (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ topCut B)
    (hy : Y ≤ topCut B) (t : ℝ) :
    pp (B * A) (Y * topCut A) (fees A p) t = pp B Y p t := by
  refine ((hB.P_mul_full h.bundle hp hle).hard_neutral h.neutral hy t).trans ?_
  rw [h.rank, one_mul]

lemma cap (hB : W.Bundle B) : (W.D (B * A)).H 0 = (W.D B).H 0 := by
  have e : W.cap (B * A) (topCut B * topCut A) 0 = W.r A * W.cap B (topCut B) 0 :=
    (hB.facts_mul_full h.bundle le_rfl).cap_neutral h.neutral _
  rwa [← topCut_mul, (hB.mul h.bundle).cap_full, h.rank, hB.cap_full, one_mul,
    neg_zero] at e

end Bead

variable {R K q l h : ℝ}

lemma Cell.bead (c : Cell q l A Z) : Bead A := ⟨c.neutral, c.rank⟩

/-- The running bounds on the ambient. -/
structure Frame (q R K : ℝ) (B : W.C.Ob) : Prop where
  q_pos : 0 < q
  bundle : W.Bundle B
  rank : W.r B ≤ R
  cap : (W.D B).H 0 ≤ q*K

/-- In a single step: background p, penalty on C with weight q*l, aux A, J.
Normalized weight l at most h. -/
structure Step (q R K h : ℝ) (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (l : ℝ) (C : W.G.Cut) (A : W.C.Ob) (J : W.G.Cut) : Prop extends Frame q R K B where
  nonneg : p.Nonneg
  targets (i) : p.tgt i ≤ topCut B
  reg : W.Reg B C
  deg : (W.D B).H 0 - W.deg B C ≤ q*K
  weight : 0 ≤ l
  mesh : l ≤ h
  cell : Cell q l A J

/-- Coefficient in the step error. -/
def rate (R K τ : ℝ) := K + (1 + max τ 0)*R

/-- Hard constraint over an upper domain. -/
def gate (B : W.C.Ob) (C : W.G.Cut) (A : W.C.Ob) (J Y : W.G.Cut) :=
  Y * topCut A ⊓ W.cyl B A C J

lemma gate_mono {C J} (hle : X ≤ Y) : gate B C A J X ≤ gate B C A J Y :=
  inf_le_inf_right _ (mul_le_mul' hle le_rfl)

lemma gate_le {C J} (hy : Y ≤ topCut B) : gate B C A J Y ≤ topCut (B * A) :=
  inf_le_left.trans (mul_topCut hy le_rfl)

lemma gate_eq {C J} (hy : Y ≤ topCut B) (hc : C ≤ topCut B) (hj : J ≤ topCut A) :
    gate B C A J Y = (Y ⊓ C) * topCut A ⊔ Y * J := by
  rw [gate, Coh.cyl, Cut.mul_inf_cross hy hc le_rfl hj, inf_eq_right.mpr hj]

namespace Frame
variable (f : Frame q R K B)
include f

lemma mul [TensorPressureTheory] (h : Bead A) : Frame q R K (B * A) :=
  ⟨f.q_pos, f.bundle.mul h.bundle,
   by rw [W.r_mul, h.rank, mul_one]; exact f.rank,
   by rw [h.cap f.bundle]; exact f.cap⟩

lemma K_nonneg : 0 ≤ K :=
  nonneg_of_mul_nonneg_right ((f.bundle.good.H_nonneg _).trans f.cap) f.q_pos

lemma R_nonneg : 0 ≤ R := (Cut.len_nonneg _).trans f.rank

lemma len_le (hy : Y ≤ topCut B) : len Y ≤ R := (len_mono hy).trans f.rank

lemma rate_nonneg (τ) : 0 ≤ rate R K τ :=
  add_nonneg f.K_nonneg (mul_nonneg (add_nonneg zero_le_one (le_max_right ..)) f.R_nonneg)

lemma pp_bound (hp : p.Nonneg) (hy : Y ≤ topCut B) {t τ : ℝ} (ht : t ≤ τ) :
    pp B Y p (q*t) ≤ q * (K + max τ 0 * R) := by
  have at_zero : pp B Y p 0 ≤ q*K := by
    refine le_trans ((goodBook f.bundle Y).feasible.P_le_H hp 0) ?_
    have e : W.cap B Y 0 ≤ (W.D B).H (-0) := f.bundle.good.cap_le_H Y 0
    exact e.trans (by rw [neg_zero]; exact f.cap)

  rw [mul_add, ← mul_assoc]
  refine (pp_le f.bundle p (q*t) 0).trans (add_le_add at_zero ?_)
  have hmax : 0 ≤ q * max τ 0 := mul_nonneg f.q_pos.le (le_max_right ..)
  refine mul_le_mul ?_ (f.len_le hy) Y.len_nonneg hmax
  rw [sub_zero]
  exact max_le (mul_le_mul_of_nonneg_left (ht.trans (le_max_left ..)) f.q_pos.le) hmax

end Frame

lemma deg_super (hx : W.Reg B X) (hy : W.Reg B Y) :
    W.deg B X + W.deg B Y ≤ W.deg B (X ⊓ Y) + W.deg B (X ⊔ Y) :=
  hx.bundle.law.supermod hx hy

/-! ### Shadow (single lower bound) -/

namespace Step
variable {C J : W.G.Cut}
variable (s : Step q R K h B p l C A J)
include s

lemma bundle_mul : W.Bundle (B * A) := s.bundle.mul s.cell.bead.bundle

lemma sq_le : l^2 ≤ h * l := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right s.mesh s.weight

lemma len_J : len J ≤ 1 := (len_mono s.cell.reg.le).trans_eq s.cell.rank

lemma regular (hx : W.Reg B X) : W.Reg (B * A) (gate B C A J X) := by
  rw [gate_eq hx.le s.reg.le s.cell.reg.le]
  exact ((hx.inf s.reg).mul s.cell.bead.reg).sup (hx.mul s.cell.reg)

private lemma meet (hx : W.Reg B X) :
    (X ⊓ C) * topCut A ⊓ X * J = (X ⊓ C) * J := by
  rw [Cut.mul_inf_mul_cut (hx.inf s.reg).le hx.le le_rfl s.cell.reg.le,
    inf_eq_right.mpr s.cell.reg.le, inf_eq_left.mpr (inf_le_left : X ⊓ C ≤ X)]

lemma gap_R (hx : W.Reg B X) : gap X C ≤ R :=
  (sub_le_self _ (Cut.len_nonneg _)).trans (s.len_le hx.le)

lemma loss_eq (hx : W.Reg B X) :
    len X - len (gate B C A J X) = gap X C * (1 - len J) := by
  have h := len_val ((X ⊓ C) * topCut A) (X * J)
  rw [s.meet hx, ← gate_eq hx.le s.reg.le s.cell.reg.le, Cut.len_mul (hx.inf s.reg).le s.cell.reg.le,
    s.cell.bead.len_mul (hx.inf s.reg).le, Cut.len_mul hx.le s.cell.reg.le] at h
  unfold gap
  linarith only [h]

lemma loss (hx : W.Reg B X) :
    len X - len (gate B C A J X) ≤ R * h * l := by
  rw [s.loss_eq hx, mul_assoc]
  exact mul_le_mul (s.gap_R hx) (s.cell.loss.trans s.sq_le)
    (sub_nonneg.mpr s.len_J) s.R_nonneg

lemma deg_inf (hx : W.Reg B X) : W.deg B X - W.deg B (X ⊓ C) ≤ q*K := by
  have a := s.bundle.good.score_le_H 0 (hx.sup s.reg)
  rw [Deg.score, zero_mul, sub_zero, Coh.D_deg] at a
  linarith only [a, deg_super hx s.reg, s.deg]

lemma deg_loss (hx : W.Reg B X) :
    W.deg B X - W.deg (B * A) (gate B C A J X) ≤
      q*l * gap X C + q * (K+R) * l^2 := by
  have h := deg_super ((hx.inf s.reg).mul s.cell.bead.reg) (hx.mul s.cell.reg)
  rw [s.meet hx, ← gate_eq hx.le s.reg.le s.cell.reg.le,
    s.cell.bead.deg_mul (hx.inf s.reg), hx.deg_mul s.cell.reg,
    (hx.inf s.reg).deg_mul s.cell.reg] at h
  calc
    _ ≤ (-W.deg A J) * gap X C + (W.deg B X - W.deg B (X ⊓ C)) * (1 - len J) := by
      unfold gap
      linarith only [h]
    _ ≤ (q*l * gap X C + q * l^2 * R) + q*K * l^2 := by
      refine add_le_add ?_ (mul_le_mul (s.deg_inf hx) s.cell.loss
        (sub_nonneg.mpr s.len_J) (mul_nonneg s.q_pos.le s.K_nonneg))
      refine (mul_le_mul_of_nonneg_right s.cell.deg (gap_nonneg X C)).trans ?_
      rw [mul_add, add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (s.gap_R hx)
        (mul_nonneg s.q_pos.le (sq_nonneg _)))
    _ = _ := by ring

/-- Shadow bound for one cell, on any regular cut. -/
lemma objective (hx : W.Reg B X) (t : ℝ) :
    (W.D B).pObj (p.push (q*l) C) (q*t) X ≤
      (W.D (B * A)).pObj (fees A p) (q*t) (gate B C A J X) + q * (rate R K t * h * l) := by
  have rank : q*t * (len X - len (gate B C A J X)) ≤ q * max t 0 * (R * h * l) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left ..) s.q_pos.le) (s.loss hx) ?_
      (mul_nonneg s.q_pos.le (le_max_right ..))
    rw [s.loss_eq hx]
    exact mul_nonneg (gap_nonneg ..) (sub_nonneg.mpr s.len_J)
  have pen : (fees A p).loss (gate B C A J X) ≤ p.loss X := by
    rw [← s.cell.bead.loss s.targets hx.le]
    exact (s.nonneg.map _).loss_mono inf_le_left
  rw [Deg.pObj_push, Deg.pObj, Deg.pObj, Coh.D_deg, Coh.D_deg, rate]
  linarith only [rank, pen, s.deg_loss hx, mul_le_mul_of_nonneg_left s.sq_le
    (mul_nonneg s.q_pos.le (add_nonneg s.K_nonneg s.R_nonneg))]

end Step
end OAI.NumberTheory.BSD.RADCOM.C09.SoftHard
