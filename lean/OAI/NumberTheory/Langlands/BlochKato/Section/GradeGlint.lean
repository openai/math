module

public import OAI.NumberTheory.Langlands.BlochKato.Section.FramePaint
public import OAI.NumberTheory.Langlands.BlochKato.Section.BinGrade
import OAI.NumberTheory.Langlands.GradeCosts
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI

/-!
# Looking at an ordinary axis from the free model

# Binary grades through the glint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Scope

variable {D : DivSys} {F : Fam D}

namespace Fam

/-- Axis chart at a nondegenerate unit. -/
structure Glint (F : Fam D) where
  d : D
  i : Bool
  nonneg : 0 ≤ d
  pos : 0 < D.deg d i

namespace Glint

variable (g : F.Glint)

abbrev R := F.axisScope g.d F.free g.i

def w := D.deg g.d g.i
lemma w_pos : 0 < g.w := g.pos

variable [F.Sound] [OrdinaryAPI]

lemma valid : g.R.Valid := F.valid_axisScope g.nonneg _ g.pos

variable [RoomAPI] [AxisAPI] {m n : F.Model}

lemma rk_pt (hm : Near g.d F.free m) :
    rk (g.R.pt m) = m.charges g.i / g.w := by
  rw [g.valid.fm.rk_pt hm]
  change (m.charges g.i - F.free.charges g.i) / _ = _
  rw [F.ax.charges_free, Pi.zero_apply, sub_zero]
  rfl

lemma gap_pt (hm : Near g.d F.free m) (hn : Near g.d F.free n) :
    gap (g.R.pt m) (g.R.pt n) = (F.beta g.i m.val n.val).toReal / g.w := by
  unfold gap
  rw [← g.valid.fm.pt_inf hm hn, g.rk_pt hm,
    g.rk_pt (show g.R.Sees _ from g.valid.sees_inf hm hn)]
  rw [← sub_div, F.ax.charges_sub inf_le_left, Model.val_inf, Gap.inf]

variable [BasicAPI]

omit [OrdinaryAPI] [RoomAPI] [AxisAPI] in
lemma base (a) : g.R.base a = F.line (a • g.d) := by
  change twist _ (F.line 0) = _
  rw [F.basic.twist_line, add_zero]

omit [F.Sound] [OrdinaryAPI] [RoomAPI] [AxisAPI] [BasicAPI] in
lemma bounds (hm : Near g.d F.free m) :
    ∃ a b : ℝ, a ≤ b ∧ g.R.base a ≤ m ∧ m ≤ g.R.base b := by
  obtain ⟨b,h,p,q⟩ := hm.bound g.nonneg
  refine ⟨-b,b,(neg_nonpos.mpr h).trans h,?_,q⟩
  change twist _ _ ≤ _
  rwa [neg_smul, twist_le_iff, neg_neg]


omit [BasicAPI] in
lemma J_cut [SunAPI] (hm : Near g.d F.free m)
    {x} (hx : F.Actual x) {a b} (ab : a ≤ b) (am : g.R.base a ≤ m) (mb : m ≤ g.R.base b) :
    g.R.J (Score2.ind x) (g.R.pt m) =
      (F.beta g.i (m.val ⊓ F.rep x) (g.R.base a).val).toReal / g.w + a * rk x := by
  have pa : shift 0 a ≤ g.R.pt m :=
    g.valid.fm.pt_base a ▸ (g.valid.pt_mono (g.valid.sees_base a) hm am)
  have pb : g.R.pt m ≤ shift 0 b :=
    g.valid.fm.pt_base b ▸ (g.valid.pt_mono hm (g.valid.sees_base b) mb)
  have sg : g.R.Good x := hx
  have si := g.valid.sees_strip ab sg
  have sp : m ⊓ g.R.strip a b x = (g.R.base a).spec m x := by
    change m ⊓ ((g.R.base a).spec (g.R.base b) x) = _
    rw [inf_comm, Model.spec_right am, inf_eq_right.mpr mb]
  have sm : g.R.Sees ((g.R.base a).spec m x) := sp ▸ (g.valid.sees_inf hm si)
  rw [g.valid.sf.J_ind sg pa pb, ← g.valid.fm.pt_inf hm si, sp, g.rk_pt sm]
  have eq : (g.R.base a).charges g.i / g.w = a :=
    (g.rk_pt (g.valid.sees_base a)).symm.trans
      ((g.valid.fm.rk_pt (g.valid.sees_base a)).trans (g.valid.height_base a))
  have e := F.ax.charges_sub ((g.R.base a).le_spec m x) g.i
  rw [Model.val_spec,
    Gap.congr_left _ (F.beta_bd _ _) (Gap.zero _ (F.le_bd _)), sup_comm, Gap.sup] at e
  rw [← e, sub_div, eq]

end Glint
end Fam
end Section
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Fam Scope MeasureTheory

namespace Framer

variable {D : DivSys} {F : Fam D} {ι : Type} [Finite ι]
variable (A : Framer F ι) (g : F.Glint) (s t : Set ι)

/-- J-coefficient for a framed bin. -/
def j (y) := g.R.J (Score2.ind (A.generic t)) y

/-- Busemann defect at a binary cut. -/
def defect (y) := rk y - A.j g s y - A.j g sᶜ y

variable [BasicAPI] [F.Sound] {m n : F.Model}

lemma near_grade (hm : Near g.d F.free m) : Near g.d F.free (A.grade s m) := by
  simpa [A.grade_fixed s A.splits_free] using A.grade_near s F.hasTwists hm

lemma grade_base (a) : A.grade s (g.R.base a) = g.R.base a := by
  rw [g.base, A.grade_fixed s (A.splits_line _)]

variable [AxisAPI] [OrdinaryAPI] [RoomAPI]

lemma grade_gap_pt (hm : Near g.d F.free m) (hn : Near g.d F.free n) :
    gap (g.R.pt (A.grade s m)) (g.R.pt (A.grade s n)) ≤ gap (g.R.pt m) (g.R.pt n) := by
  rw [g.gap_pt hm hn, g.gap_pt (A.near_grade g s hm) (A.near_grade g s hn)]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (F.basic.beta_finite _ m.small n.large).ne (A.beta_grade ..)) g.w_pos.le

lemma grade_dist_pt (hm : Near g.d F.free m) (hn : Near g.d F.free n) :
    dist (g.R.pt (A.grade s m)) (g.R.pt (A.grade s n)) ≤ dist (g.R.pt m) (g.R.pt n) := by
  let price (x y : F.Model) := ∫ t in Set.Ici 0, gap (g.R.pt y) (shift (g.R.pt x) t)
  have e {x y : F.Model} (hx : g.R.Sees x) (hy : g.R.Sees y) :
      price (A.grade s x) (A.grade s y) ≤ price x y := by
    apply setIntegral_mono_on (BT.integrable_gap ..) (BT.integrable_gap ..) measurableSet_Ici
    intro a ha
    have : g.R.slide (A.grade s x) a = A.grade s (g.R.slide x a) :=
      (A.grade_twist s F.hasTwists _ _).symm
    rw [← g.valid.fm.pt_slide hx ha, ← g.valid.fm.pt_slide (A.near_grade g s hx) ha, this]
    exact A.grade_gap_pt g s hy (g.valid.sees_slide hx ha)
  rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (add_le_add (e hm hn) (e hn hm)) (by norm_num))

variable [SunAPI]

omit [Finite ι] in
private lemma j_formula (hm : Near g.d F.free m) {a b} (ab : a ≤ b)
    (am : g.R.base a ≤ m) (mb : m ≤ g.R.base b) :
    A.j g t (g.R.pt m) =
      (F.beta g.i (m.val ⊓ A t) (F.line (a • g.d)).val).toReal / g.w +
      a * rk (A.generic t) := by
  rw [j, g.J_cut hm (A.generic_actual t) ab am mb, A.rep_generic, g.base]

lemma j_growth (hm : Near g.d F.free m) :
    A.j g t (g.R.pt m) ≤ A.j g t (g.R.pt (A.grade s m)) ∧
      (s ⊆ t ∨ t ⊆ s → A.j g t (g.R.pt (A.grade s m)) = A.j g t (g.R.pt m)) := by
  obtain ⟨a,b,ab,am,mb⟩ := g.bounds hm
  have lo := (A.grade_base g s a).symm.trans_le (A.grade_mono s am)
  have hi := (A.grade_mono s mb).trans_eq (A.grade_base g s b)
  rw [A.j_formula g t hm ab am mb, A.j_formula g t (A.near_grade g s hm) ab lo hi]
  rw [g.base] at am
  constructor
  · refine add_le_add (div_le_div_of_nonneg_right
      (ENNReal.toReal_mono ?_ (A.beta_increase s t _ am)) g.w_pos.le) le_rfl
    exact (F.basic.beta_finite _ ((A.grade s m).small.mono inf_le_left)
      ((F.line _).large)).ne
  · intro st
    rw [A.beta_nest s t _ am st]

lemma defect_eq (hm : Near g.d F.free m) :
    A.defect g s (g.R.pt m) = gap (g.R.pt m) (g.R.pt (A.grade s m)) := by
  obtain ⟨a,b,ab,am,mb⟩ := g.bounds hm
  rw [defect, g.gap_pt hm (A.near_grade g s hm), A.j_formula g _ hm ab am mb,
    A.j_formula g _ hm ab am mb]
  have ge := g.gap_pt hm (g.valid.sees_base a)
  rw [gap, inf_eq_right.mpr (g.valid.pt_mono (g.valid.sees_base a) hm am),
    g.valid.fm.rk_pt (g.valid.sees_base a), g.valid.height_base, g.base] at ge
  rw [g.base] at am
  have ht (u) := (F.basic.beta_finite g.i (m.small.mono (inf_le_left (a := m.val) (b := A u)))
      (F.line (a • g.d)).large).ne
  have hs := (F.basic.beta_finite g.i m.small (A.grade s m).large).ne
  rw [A.beta_loss s _ am, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hs,ht s⟩) (ht sᶜ),
    ENNReal.toReal_add hs (ht s), add_div, add_div] at ge
  have e : a * rk (A.generic s) + a * rk (A.generic sᶜ) = a := by
    rw [← mul_add, ← rk_sup_add_rk_inf, ← map_sup, ← map_inf, sup_compl_eq_top,
      inf_compl_eq_bot, map_top, map_bot, F.basic.rk_top, rk_bot, add_zero, mul_one]
  linarith only [ge,e]

lemma defect_zero (hm : Near g.d F.free m) :
    A.defect g s (g.R.pt (A.grade s m)) = 0 := by
  have hn := A.near_grade g s hm
  rw [A.defect_eq g s hn, g.gap_pt hn (A.near_grade g s hn), A.beta_again]
  simp


omit [SunAPI]

/-- Extended binary grade. -/
def filterCut : g.R.Room → g.R.Room :=
  letI : Nonempty g.R.Room := ⟨0⟩
  Classical.epsilon fun f => LipschitzWith 1 f ∧
    ∀ m, Near g.d F.free m → f (g.R.pt m) = g.R.pt (A.grade s m)

omit [BasicAPI] [AxisAPI] [OrdinaryAPI] [RoomAPI] in
private lemma liftFromDense {L X : Type*} [MetricSpace X] [CompleteSpace X]
    {p q : L → X} {S : Set L} (h : Dense (p '' S))
    (hq : ∀ a ∈ S, ∀ b ∈ S, dist (q a) (q b) ≤ dist (p a) (p b)) :
    ∃ f, LipschitzWith 1 f ∧ ∀ a ∈ S, f (p a) = q a := by
  choose a ha e using fun x : p '' S => x.property
  have hl : LipschitzWith 1 (q ∘ a) := by
    refine .of_dist_le_mul fun x y => (hq _ (ha x) _ (ha y)).trans ?_
    rw [e,e,NNReal.coe_one,one_mul]
    exact le_rfl
  refine ⟨_, h.lipschitzWith_extend hl, fun b hb => ?_⟩
  let x : p '' S := ⟨_, b,hb,rfl⟩
  refine (h.extend_eq hl.continuous x).trans (dist_eq_zero.mp (le_antisymm ?_ dist_nonneg))
  exact (hq _ (ha x) b hb).trans (by rw [e]; exact (dist_self _).le)

lemma filterCut_spec : LipschitzWith 1 (A.filterCut g s) ∧
    ∀ m, Near g.d F.free m → A.filterCut g s (g.R.pt m) = g.R.pt (A.grade s m) :=
  Classical.epsilon_spec (liftFromDense (q := g.R.pt ∘ A.grade s) g.valid.fm.dense_pt
    fun _ hm _ hn => A.grade_dist_pt g s hm hn)

end Framer
end Section
end OAI.NumberTheory.Langlands.BlochKato
