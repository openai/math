module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boost
public import OAI.NumberTheory.Langlands.RankedInterval

/-! # Looking above a cut

Generic and local data of a saturated quotient, directly in interval
coordinates. At each prefix we quotient by the specialization of the
cut. Reductions of quotient cuts are the reductions of saturated
preimages modulo this same specialization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Ledger

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

abbrev Aft (u : L) := RankIcc (show u ≤ ⊤ from le_top)

def aft (u : L) : RankProjection L (Aft u) where
  map x := ⟨x ⊔ u,le_sup_right,le_top⟩
  comap z := z.val
  gc _ z := sup_le_iff.trans (and_iff_left z.lower)
  mc z := RankIcc.ext (sup_eq_left.mpr z.lower)
  cm _ := rfl
  rc z := (sub_add_cancel (rk z.val) (rk u)).symm

variable {scale : ℝ → ℝ} (R : Vista L scale) (u : L) {t H : ℝ}

omit [CutOK L]

lemma sp_top (ht : 0 ≤ t) : R.sp t ⊤ = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [R.mass ht, R.rk_sp ht])

lemma rk_inc (ht : 0 ≤ t) (h : t ≤ H) (z) :
    rk (R.inc t H z) = rk z := by
  simpa only [sp_top R ht, sp_top R (ht.trans h), inf_top_eq] using R.rk_inc_inf ht h z ⊤

lemma inc_sp (ht : 0 ≤ t) (h : t ≤ H) :
    R.inc t H (R.sp t u) ≤ R.sp H u := by
  apply inf_eq_left.mp
  exact eq_of_le_of_rk_ge inf_le_left (by rw [R.rk_inc_inf ht h, rk_inc R ht h,inf_idem])

def sp (t : ℝ) (z : Aft u) : Aft (R.sp t u) :=
  (aft _).map (R.sp t z.val)

lemma sp_val (ht : 0 ≤ t) (z : Aft u) : (sp R u t z).val = R.sp t z.val :=
  sup_eq_left.mpr (R.sp_mono ht z.lower)

def inc (t H : ℝ) (z : Aft (R.sp t u)) : Aft (R.sp H u) :=
  if 0 ≤ t ∧ t ≤ H then (aft _).map (R.inc t H z.val) else ⊥

def back (t H : ℝ) (z : Aft (R.sp H u)) : Aft (R.sp t u) :=
  if h : 0 ≤ t ∧ t ≤ H then
    ⟨R.back t H z.val, (R.gc ..).mp ((inc_sp R u h.1 h.2).trans z.lower), le_top⟩
  else ⊤

lemma inc_map (ht : 0 ≤ t) (h : t ≤ H) (z : R.W t) :
    (aft _).map (R.inc t H z) = inc R u t H ((aft _).map z) := by
  rw [inc, ite_eq_left ⟨ht,h⟩]
  apply RankIcc.ext
  change R.inc t H z ⊔ R.sp H u = R.inc t H (z ⊔ R.sp t u) ⊔ R.sp H u
  rw [(R.gc t H).l_sup,sup_assoc,sup_eq_right.mpr (inc_sp R u ht h)]

def over : Vista (Aft u) scale where
  W t := Aft (R.sp t u)
  sp := sp R u
  inc := inc R u
  back := back R u
  gc t H x y := by
    unfold inc back
    split
    · exact ((aft _).gc _ _).trans (R.gc ..)
    · exact iff_of_true bot_le le_top
  sp_mono ht _ _ h := by
    rw [RankIcc.le_def,sp_val _ _ ht,sp_val _ _ ht]
    exact R.sp_mono ht h
  rk_sp ht z := by
    rw [RankIcc.rk_eq,RankIcc.rk_eq,sp_val _ _ ht,R.rk_sp ht,R.rk_sp ht,mul_sub]
  mass ht := by
    rw [RankIcc.rk_eq,RankIcc.rk_eq,RankIcc.val_top,RankIcc.val_top,
      R.mass ht,R.rk_sp ht,mul_sub]
  inc_inc {t} _ _ ht h k z := by
    rw [← (aft _).mc z, ← inc_map R u ht h, ← inc_map R u (ht.trans h) k,
      R.inc_inc ht h k, inc_map R u ht (h.trans k)]
  rk_inc_inf ht h z v := by
    rw [← (aft _).mc z, ← inc_map R u ht h, ← RankProjection.rk_offset, ← RankProjection.rk_offset]
    change rk (_ ⊓ (sp _ _ _ _).val) - rk (_ ⊓ R.sp _ u) =
      rk (_ ⊓ (sp _ _ _ _).val) - rk (_ ⊓ R.sp _ u)
    rw [sp_val _ _ ht, sp_val _ _ (ht.trans h),R.rk_inc_inf ht h,R.rk_inc_inf ht h]

def aftProjection : Vista.Projection R (over R u) (aft u) where
  win _ := aft _
  win_inc ht h z := inc_map R u ht h z
  win_sp_le ht _ _ h := (aft _).gc.monotone_l (R.sp_mono ht (((aft u).gc ..).mp h))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Ledger
