module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalEdge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.GoodOfStrips

/-!
# Reversal of specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

theorem cut_tensor {P Q : R.G} (X : Sb P) (Y : Sb Q) :
    r.cut (X.tensor Y) =
      (r.mul P Q).hom.push ((r.cut X).tensor ⊤ ⊔ (⊤ : Sb (r.g P)).tensor (r.cut Y)) := by
  rw [Sb.tensor_eq_inf, ← Sb.pair_left, ← Sb.pair_right, cut_inf,
    cut_left, cut_right, Mor.push_sup, Sb.tensor_top, Sb.top_tensor,
    Sb.pair_left, Sb.pair_right]

open Place

variable {r} {v : R.Place} {w : S.Place}

private theorem low (s : Specialization v) [s.Good]
    {a b c d : ℝ} (hab : a ≤ b) (e : d + a = b + c)
    (A B : R.Bundle) (X : A.Cut) (Y : B.Cut) :
    s.strip (a + c) (b + c) (A.tensor B) (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) ≤
      (s.strip a b A X).tensor (s.strip c d B Y) := by
  rw [s.strip_cross]
  apply sup_le
  · rw [← s.strip_tensor_scalar]
    refine Lat.tensor_mono le_rfl ?_
    simpa only [min_eq_left (show c ≤ d by linarith)] using s.strip_lower c d B Y
  · rw [← e, add_comm a c, ← s.scalar_tensor_strip]
    refine Lat.tensor_mono ?_ le_rfl
    simpa only [min_eq_left hab] using s.strip_lower a b A X

namespace Reflects

variable (h : r.Reflects v w) (s : Specialization w)

/-- Pull back a specialization. -/
def specBack : Specialization v where
  sp a b A X :=
    (h.windowCutEquiv (add_neg_cancel a) (add_neg_cancel b) A).symm
      (s.sp (-b) (-a) (r.bundle A) (r.cut X))

variable {a b c d : ℝ}

theorem windowCut_specBack (had : a + d = 0) (hbc : b + c = 0)
    (A : R.Bundle) (X : A.Cut) :
    h.windowCut had hbc A ((h.specBack s).sp a b A X) =
      s.sp c d (r.bundle A) (r.cut X) := by
  obtain rfl : d = -a := by linarith
  obtain rfl : c = -b := by linarith
  exact (h.windowCutEquiv had hbc A).apply_symm_apply _

theorem lat_strip_specBack (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b)
    (A : R.Bundle) (X : A.Cut) :
    h.lat ((h.specBack s).strip a b A X) =
      s.strip c d (r.bundle A) (r.cut X) := by
  rw [Specialization.strip, h.lat_grow had hbc hab, h.windowCut_specBack]
  rfl

private theorem lat_strip_neg (hab : a ≤ b) (A : R.Bundle) (X : A.Cut) :
    h.lat ((h.specBack s).strip a b A X) =
      s.strip (-b) (-a) (r.bundle A) (r.cut X) :=
  h.lat_strip_specBack s (add_neg_cancel _) (add_neg_cancel _) hab A X

variable [hs : s.Good]

private theorem specBack_tensor (b d h' : ℝ) (hh : 0 ≤ h')
    (A B : R.Bundle) (X : A.Cut) (Y : B.Cut) :
    ((h.specBack s).strip (b - h') b A X).tensor ((h.specBack s).strip (d - h') d B Y) ≤
      (h.specBack s).strip (b + d - h') (b + d) (A.tensor B) (X.tensor Y) := by
  apply h.lat_le_lat.mp
  rw [lat_strip_neg _ _ (by linarith), r.cut_tensor, ← Lat.form_le_form,
    h.form_lat_tensor, lat_strip_neg _ _ (by linarith), lat_strip_neg _ _ (by linarith),
    ← s.reframe_strip _ _ ((r.bundle A).tensor (r.bundle B)) (r.bundle (A.tensor B))
      (r.mul _ _) (r.fits_mul A B).form_eq]
  refine Form.reframe_mono ?_ _
  rw [neg_add, show -(b + d - h') = -(b - h') + -d by abel]
  exact low s (b := -(b - h')) (d := -(d - h')) (by linarith) (by abel)
    (r.bundle A) (r.bundle B) (r.cut X) (r.cut Y)

instance specBack_good : (h.specBack s).Good := by
  refine Specialization.good_of_strips _ ?_ ?_ ?_ ?_ (h.specBack_tensor s)
  · intro a b A X
    have e := h.len_windowCut (add_neg_cancel a) (add_neg_cancel b) A
      ((h.specBack s).sp a b A X)
    have wid : width (-b) (-a) = width a b := by rw [width, width, neg_sub_neg]
    rw [windowCut_specBack, hs.len_sp', rank_cut, wid,
      show R.rank A.gen = A.rank from rfl] at e
    linarith only [e]
  · intro a b A B X Y f hf
    apply (h.windowCut_le_windowCut (add_neg_cancel a) (add_neg_cancel b) B ..).mp
    rw [windowCut_push, windowCut_specBack, windowCut_specBack, ← Mor.push_le_iff]
    apply hs.push_sp_le'
    rw [map_map, Mor.push_le_iff, ← cut_push, cut_le_cut]
    exact hf
  · intro a b c hab hbc A X
    apply h.lat_injective
    rw [lat_inf, lat_strip_neg _ _ (hab.trans hbc), lat_strip_neg _ _ hab,
      h.lat_scalar (add_neg_cancel b)]
    exact s.strip_sup_scalar (neg_le_neg hbc) (neg_le_neg hab) _ _
  · intro a b c hab hbc A X
    apply h.lat_injective
    rw [lat_sup, lat_strip_neg _ _ (hab.trans hbc), lat_strip_neg _ _ hbc,
      h.lat_scalar (add_neg_cancel b)]
    exact s.strip_inf_scalar (neg_le_neg hbc) (neg_le_neg hab) _ _

end Reflects

theorem bounce_sp (r : Reversal R S) (s : Specialization v) [s.Good]
    (a b : ℝ) (A : R.Bundle) (X : A.Cut) :
    ((v.reduce a b).map (r.bounceBundle A).hom).push (s.sp a b A X) =
      s.sp a b (r.symm.bundle (r.bundle A)) ((r.bounce A.gen).hom.push X) := by
  apply le_antisymm
  · apply s.push_sp_le
    rw [map_bounceBundle_hom]
  · have t : ((v.reduce a b).map (r.bounceBundle A).inv).push
        (s.sp a b (r.symm.bundle (r.bundle A)) ((r.bounce A.gen).hom.push X)) ≤
        s.sp a b A X :=
      s.push_sp_le a b _ _ _ (by rw [map_bounceBundle_inv, ← Mor.seq_push]; simp)
    have k := ((v.reduce a b).map (r.bounceBundle A).hom).push_mono t
    rwa [← Mor.seq_push, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_push] at k

namespace Reflects

variable (h : r.Reflects v w) (s : Specialization v)

def spec : Specialization w := h.symm.specBack s

variable [s.Good]

instance spec_good : (h.spec s).Good := h.symm.specBack_good s

variable {a b c d : ℝ}

theorem windowCut_sp (had : a + d = 0) (hbc : b + c = 0) (A : R.Bundle) (X : A.Cut) :
    h.windowCut had hbc A (s.sp a b A X) =
      (h.spec s).sp c d (r.bundle A) (r.cut X) := by
  apply h.symm.windowCut_injective ((add_comm _ _).trans hbc)
    ((add_comm _ _).trans had) (r.bundle A)
  rw [symm_windowCut_windowCut, spec, windowCut_specBack, bounce_sp, symm_cut_cut]

theorem lat_strip (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b)
    (A : R.Bundle) (X : A.Cut) :
    h.lat (s.strip a b A X) = (h.spec s).strip c d (r.bundle A) (r.cut X) := by
  rw [Specialization.strip, h.lat_grow had hbc hab, windowCut_sp]
  rfl

private theorem ext {s t : Specialization v} (k : s.sp = t.sp) : s = t := by
  cases s; cases t
  cases k; rfl

@[simp] theorem symm_spec_spec : h.symm.spec (h.spec s) = s := by
  apply ext
  funext a b A X
  change (h.specBack (h.spec s)).sp a b A X = s.sp a b A X
  apply h.windowCut_injective (add_neg_cancel a) (add_neg_cancel b) A
  rw [windowCut_specBack, windowCut_sp]

end Reflects

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
