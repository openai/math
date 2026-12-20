module
public import OAI.NumberTheory.BSD.C02.Compare.Arrow
public import OAI.NumberTheory.BSD.C02.LA.Conversion
public import OAI.NumberTheory.BSD.C02.LA.Energy
public import OAI.NumberTheory.BSD.C02.LA.Repeat

set_option autoImplicit false

@[expose] public noncomputable section
open scoped Classical OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.C02

/-- At parameter `l`, rescale the base-plane price in units
of `fuel/l`. -/
abbrev Bench.Calibrated (B : Bench) (v : B.V) (l : Gear) (i : Time)
    (P : Bell.Rate v.val.1 i.t)
    (Q : HeckeWeil.T.Price Arena2 (B.tariff v l i)) :=
  Conversion P.P Q (B.fuel i.n / l)
    (fun z => loc ((B.fuel i.n / (l:ℝ)) • z))

theorem Bench.exists_calibrated [Convert] (B : Bench) (v : B.V) (l : Gear) (i : Time)
    (P : Bell.Rate v.val.1 i.t) :
    ∃ Q, B.Calibrated v l i P Q := by
  have hu := B.fuel_pos i.n
  have hl : (0:ℝ) < l := l.2
  apply Convert.exists_conversion _ _ (by intro h; exact h) (div_pos hu hl)
  · intro x
    change ExtendedRiemannHypothesis.logBot (P.v x) =
      ExtendedRiemannHypothesis.scaleBot _ (ExtendedRiemannHypothesis.scaleBot ((l:ℝ) / (i.t * B.fuel i.n)) (ExtendedRiemannHypothesis.logBot ‖x‖))
    by_cases h : x = 0
    · subst x
      simp
    have hn := norm_pos_iff.mpr h
    rw [P.val, ExtendedRiemannHypothesis.logBot, ExtendedRiemannHypothesis.logBot,
        ite_eq_right (Real.rpow_pos_of_pos hn _).ne', ite_eq_right hn.ne',
        Real.log_rpow hn, ExtendedRiemannHypothesis.scaleBot_coe, ExtendedRiemannHypothesis.scaleBot_coe]
    congr 1
    field_simp
  · intro x y
    rw [P.metric, rho_loc, dist_smul₀, Real.norm_eq_abs,
      abs_of_pos (div_pos hu hl)]

def Run.Honest {B : Bench} (R : Run B) : Prop :=
  ∀ (v : B.V) l j, ∃ P : Rot.Hot v.val.1 (R.time v j).t, B.Calibrated v l (R.time v j) P.rate (R.price v l j)

@[implicit_reducible] def Duo.ofNotes (B : Bench) {A : Row ℕ+}
    (x : ∀ v : B.V, Note v.val.1 A) : Duo B (B.grid.reprint A) where
  left v _ := (x v).stream B.grid B.size 1
  right v _ := (x v).stream B.grid B.size 1

namespace Duo
variable (B : Bench) {A : Row ℕ+}
    (x : ∀ v : B.V, Note v.val.1 A)

lemma getLeft_ofNotes (v : B.V) (l : Gear) (i : Time) (L : ℝ) :
    (ofNotes B x).getLeft v l i L =
      ((x v).dilate (L / l)).stream B.grid B.size l i := by
  unfold getLeft ofNotes Note.stream
  rw [← Silk.spit_dilate, Note.play_dilate, Note.dilate_play, Note.dilate_play,
    mul_one, div_mul_cancel₀ _ (ne_of_gt l.2)]

lemma getRight_ofNotes (v : B.V) (l : Gear) (i : Time) (L : ℝ) :
    (ofNotes B x).getRight v l i L =
      ((x v).dilate (L / l)).stream B.grid B.size l i :=
  getLeft_ofNotes ..

end Duo
end OAI.NumberTheory.BSD.C02
