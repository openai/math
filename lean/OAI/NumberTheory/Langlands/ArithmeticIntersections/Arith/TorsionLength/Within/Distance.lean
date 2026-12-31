module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.TariffBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Lattice distance bounds
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
open scoped Ac
variable {R : Arith} {X Y Z V : R.G} {ℓ : TorsionLength R}

/-- Bound for component distance, normalized. Also asserts rationality. -/
public structure Within (ℓ : TorsionLength R) (L : Form X) (M : Form Y)
    (i : IsoA X Y) (c : ℝ) : Prop where
  finite : L.pole M i.hom < ⊤
  cost : (ℓ.pole L M i.hom + ℓ.pole M L i.inv).toReal / R.rank X ≤ c

namespace Within
variable {L : Form X} {M : Form Y} {N : Form Z} {P : Form V} {i : IsoA X Y}
variable {c d : ℝ}

public lemma mono (h : ℓ.Within L M i c) (hle : c ≤ d) : ℓ.Within L M i d where
  finite := h.finite
  cost := h.cost.trans hle


public lemma nonneg (h : ℓ.Within L M i c) : 0 ≤ c :=
  le_trans (div_nonneg ENNReal.toReal_nonneg (R.rank_nonneg _)) h.cost

public lemma symm (h : ℓ.Within L M i c) : ℓ.Within M L i.symm c where
  finite := Form.pole_inv_finite h.finite
  cost := by rw [add_comm, ← R.rank_iso i]; exact h.cost

variable (t : ℓ.Tariff)
include t

public lemma sum_lt (h : ℓ.Within L M i c) :
    ℓ.pole L M i.hom + ℓ.pole M L i.inv < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨(t.le ..).trans_lt h.finite,(t.le ..).trans_lt h.symm.finite⟩

public lemma of_reframe (e : L.reframe i = M) : ℓ.Within L M i 0 := by
  obtain ⟨a,b⟩ := (Form.reframe_eq_iff ..).mp e
  constructor
  · rw [Form.pole_eq_zero.mpr a]
    exact ENNReal.zero_lt_top
  · rw [t.zero a, t.zero b, add_zero, ENNReal.toReal_zero, zero_div]

public lemma refl : ℓ.Within L L (.refl _) 0 := of_reframe t L.reframe_refl

public lemma trans {j} (h : ℓ.Within L M i c) (k : ℓ.Within M N j d) :
    ℓ.Within L N (i.trans j) (c+d) where
  finite := (L.pole_seq M N ..).trans_lt (ENNReal.add_lt_top.mpr ⟨h.finite,k.finite⟩)
  cost := by
    refine le_trans ?_ (add_le_add h.cost k.cost)
    rw [← R.rank_iso i, ← add_div, ← ENNReal.toReal_add (h.sum_lt t).ne (k.sum_lt t).ne]
    apply div_le_div_of_nonneg_right _ (R.rank_nonneg _)
    apply ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h.sum_lt t,k.sum_lt t⟩).ne
    exact (add_le_add (t.seq L M N ..) (t.seq N M L ..)).trans_eq (by ac_rfl)

public lemma wr (h : ℓ.Within L M i c) (N : Form Z) :
    ℓ.Within (L.tensor N) (M.tensor N) (i.tensor (.refl _)) c where
  finite := by
    rw [Form.pole_hom_finite, ← Form.tensor_reframe, Form.reframe_refl]
    obtain ⟨K,hK⟩ := Form.exists_glb_of_edist_lt ((Form.pole_hom_finite ..).mp h.finite)
    refine (edist_triangle _ (K.tensor N) _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_,?_⟩)
    · rw [edist_comm]
      exact Form.edist_lt_of_le (Form.tensor_mono (hK.1 (by simp)) le_rfl)
    · exact Form.edist_lt_of_le (Form.tensor_mono (hK.1 (by simp)) le_rfl)
  cost := by
    change (ℓ.pole _ _ (i.hom ▷ₐ Z) + ℓ.pole _ _ (i.inv ▷ₐ Z)).toReal / _ ≤ _
    rw [t.whisker h.finite, t.whisker (Form.pole_inv_finite h.finite), ← add_mul, R.rank_tensor]
    rcases (R.rank_nonneg Z).eq_or_lt with hz | hz
    · rw [← hz,mul_zero,div_zero]; exact h.nonneg
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hz.le, mul_div_mul_right _ _ hz.ne']
      exact h.cost

public lemma wl (h : ℓ.Within L M i c) (N : Form Z) :
    ℓ.Within (N.tensor L) (N.tensor M) ((IsoA.refl _).tensor i) c := by
  have g := ((of_reframe t (L.reframe_tBraid N)).symm.trans t (h.wr t N)).trans t
    (of_reframe t (M.reframe_tBraid N))
  rw [zero_add,add_zero] at g
  convert g using 1
  apply IsoA.ext
  simp [IsoA.tensor,tBraid_nat]

public lemma tensor (h : ℓ.Within L M i c) {j} (k : ℓ.Within N P j d) :
    ℓ.Within (L.tensor N) (M.tensor P) (i.tensor j) (c+d) := by
  convert (h.wr t N).trans t (k.wl t M) using 1
  apply IsoA.ext; exact (wr_seq_wl ..).symm

public lemma of_integral (h : L.Integral M i.hom) :
    ℓ.Within L M i ((M.deg - L.deg) / R.rank X) := by
  have hf : L.pole M i.hom < ⊤ := by
    rw [Form.pole_eq_zero.mpr h]
    exact ENNReal.zero_lt_top
  refine ⟨hf, div_le_div_of_nonneg_right ?_ (R.rank_nonneg _)⟩
  rw [t.zero h,zero_add]
  refine (ENNReal.toReal_mono (Form.pole_inv_finite hf).ne (t.le ..)).trans_eq ?_
  have e := Form.pole_hom_sub hf
  rw [Form.pole_eq_zero.mpr h, ENNReal.toReal_zero] at e
  linarith

public lemma of_edist (hf : edist (L.reframe i) M < ⊤) :
    ℓ.Within L M i ((edist (L.reframe i) M).toReal / R.rank X) := by
  refine ⟨(Form.pole_hom_finite ..).mpr hf, div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hf.ne ?_) (R.rank_nonneg _)⟩
  refine (add_le_add (t.le ..) (t.le ..)).trans_eq ?_
  rw [Form.edist_eq, Form.pole_hom_as_aid L, Form.pole_inv_as_aid]

end Within
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
