module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HB

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open Real (exp)

variable {I : ℕ → Type}

def TimeFit (f : RowSeq I ℝ) : Prop := RowQP (fun n i => exp |f n i|)

namespace TimeFit
variable {f g : RowSeq I ℝ}

lemma const (t : ℝ) : TimeFit (I := I) (fun _ _ => t) := RowQP.const _

lemma congr (h : TimeFit f) (e : ∀ᶠ n in uf.f, ∀ i, f n i = g n i) : TimeFit g :=
  RowQP.congr h (by filter_upwards [e] with n hn i; rw [hn])

lemma add (h : TimeFit f) (k : TimeFit g) : TimeFit (fun n i => f n i + g n i) := by
  apply (RowQP.mul h k).of_abs_le
  filter_upwards with n i
  rw [← Real.exp_add, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (abs_add_le ..)

lemma neg (h : TimeFit f) : TimeFit (fun n i => -f n i) := by simpa [TimeFit]

lemma half (h : TimeFit f) : TimeFit (fun n i => f n i / 2) := by
  apply RowQP.of_abs_le h
  filter_upwards with n i
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact half_le_self (abs_nonneg _)

lemma qp (h : TimeFit f) : RowQP f :=
  RowQP.of_abs_le h (Eventually.of_forall fun _ _ => (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma exponential (h : TimeFit f) : RowQP (fun n i => exp (f n i)) := by
  apply RowQP.of_abs_le h
  filter_upwards with n i
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact le_abs_self _

end TimeFit

def timeGroup (I) : AddSubgroup (Rows I ℝ) where
  carrier := {x | ∃ f, uf.cls f = x ∧ TimeFit f}
  zero_mem' := ⟨_,rfl,.const 0⟩
  add_mem' := by rintro _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,rfl,h.add k⟩
  neg_mem' := by rintro _ ⟨_,rfl,h⟩; exact ⟨_,rfl,h.neg⟩

def HT (I : ℕ → Type) := ↥(timeGroup I)
  deriving AddCommGroup, PartialOrder

instance : Reel (HT I) I ℝ where
  rows x := x.1
  rows_injective := Subtype.val_injective

instance : ReelAdd (HT I) I ℝ := ⟨fun _ _ => rfl⟩
instance : ReelOrd (HT I) I ℝ := ⟨Iff.rfl⟩

open scoped Slices

instance : IsOrderedAddMonoid (HT I) where
  add_le_add_left _ _ h _ := by ultra [h] with n h i; exact add_le_add_left (h i) _

lemma Draw.timeFit {t : HT I} {f} (h : Draw t f) : TimeFit f := by
  obtain ⟨g,e,k⟩ := t.2
  exact k.congr ((show Draw t g from e.symm).iff.mp h)

namespace HT

def mk (f : RowSeq I ℝ) (h : TimeFit f) : HT I :=
  ⟨uf.cls f,f,rfl,h⟩

lemma draw_mk (f : RowSeq I ℝ) (h : TimeFit f) : Draw (mk f h) f := rfl

def const (I) : ℝ →+ HT I where
  toFun t := mk _ (.const t)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma draw_const (t : ℝ) : Draw (const I t) (fun _ _ => t) := rfl

lemma fit (t : HT I) : TimeFit (reps t) := (draw t).timeFit

def up (t : HT I) : HB I :=
  HB.mk _ t.fit.half.exponential

def down (t : HT I) : HB I :=
  HB.mk _ t.fit.half.neg.exponential

end HT

variable {t : HT I} {f : RowSeq I ℝ}

lemma Draw.up (h : Draw t f) : Draw t.up (fun n i => exp (f n i / 2)) :=
  (HB.draw_mk _ _).iff.mpr (h.eventually.mono fun n hn i => by rw [hn])

lemma Draw.down (h : Draw t f) : Draw t.down (fun n i => exp (-(f n i / 2))) :=
  (HB.draw_mk _ _).iff.mpr (h.eventually.mono fun n hn i => by rw [hn])

namespace Slices
@[scoped ultra_rule] lemma reel_t (h : TimeFit f) :
    HT.mk f h = reel (HT.draw_mk f h) := rfl

@[scoped ultra_rule] lemma reel_tconst (a : ℝ) :
    HT.const I a = reel (HT.draw_const a) := rfl

@[scoped ultra_rule] lemma reel_up (h : Draw t f) :
    (reel h).up = reel h.up := rfl

@[scoped ultra_rule] lemma reel_down (h : Draw t f) :
    (reel h).down = reel h.down := rfl

end Slices

lemma HT.up_nonneg (t : HT I) : 0 ≤ t.up := by ultra with n i; positivity

lemma HT.down_nonneg (t : HT I) : 0 ≤ t.down := by ultra with n i; positivity

lemma HT.up_down (t : HT I) : t.up * t.down = 1 := by
  ultra with n i
  rw [← Real.exp_add]; simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
