module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

/-!
# Window trials on a tape

`run` computes on the lifted predicates of a grade. `trial` does the
same with assigned inputs of the form

* predicate X (use gCut)
* marker indexed by a date (use den).

Marker dates should lie between the grade endpoints, so **ages** in
the corresponding window trial are *relative* to the starting date
of the grade.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}
variable (j : Arc S T Ω) (w : NNReal) (a b : Ω → ℝ) {X Y : C}


universe u v
variable {V : C → Type u} {I : Type v}

/-- Evaluate a PP term in lifted predicates. -/
@[simp] def run (x : ∀ {Y}, V Y → S.pred (Y ⊗ₒ T w)) {X} :
    PPTerm V X → S.pred (X ⊗ₒ T w)
  | .var k => x k
  | .top => j.den w a X
  | .bot => j.den w b X
  | .sup u v => run x u ⊔ run x v
  | .inf u v => run x u ⊓ run x v
  | .map f u => S.map (f ▷ₐ T w) (run x u) ⊔ j.den w b X
  | .pre f u => S.pre (f ▷ₐ T w) (run x u) ⊓ j.den w a X

/-- Run a PP trial. -/
def trial (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (c : I → Ω → ℝ) :
    S.pred (X ⊗ₒ T w) :=
  j.run w a b (fun {_} => Sum.elim (fun k => j.gCut w a b (x k))
    (fun k => j.den w (c k) _)) t

theorem run_full (ha : ∀ Y, j.den w a Y = ⊤) (hb : ∀ Y, j.den w b Y = ⊥)
    (x : ∀ {Y}, V Y → S.pred (Y ⊗ₒ T w)) (t : PPTerm V X) :
    j.run w a b x t = t.eval (S := S.toRawPP.pull (tRight (T w))) x := by
  induction t <;>
    simp only [run, PPTerm.eval, sup_bot_eq, inf_top_eq, *] <;> rfl

variable [MeasurableSpace Ω]

/-- Marker in a grade. -/
abbrev Flag := {c // a ≤ c ∧ Earlier c b}

variable {j w a b} {μ : Measure Ω} {p : Ω → WinRead S}

namespace Walk

variable (W : j.Walk μ w a b p)

theorem run {x : ∀ {Y}, V Y → S.pred (Y ⊗ₒ T w)}
    {y : ∀ z, ∀ {Y}, V Y → (p z).pred Y}
    (h : ∀ ⦃Y⦄ (k : V Y), W.rel (x k) (fun z => y z k)) (t : PPTerm V X) :
    W.rel (j.run w a b x t) (fun z => t.eval (y z)) := by
  induction t with
  | var k => exact h k
  | top => exact W.top _
  | bot => exact W.bot _
  | sup _ _ r s => exact W.sup r s
  | inf _ _ r s => exact W.inf r s
  | map f _ r => exact W.map f r
  | pre f _ r => exact W.pre f r

theorem trial (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y)
    (c : I → Ω → ℝ) (hc : ∀ k, a ≤ c k ∧ Earlier (c k) b) :
    W.rel (j.trial w a b t x c)
      (fun z => (p z).trial t x (fun k => c k z - a z)) := by
  unfold Arc.trial WinRead.trial PPTerm.read
  apply W.run
  rintro Y (k|k)
  · exact W.cut (x k)
  · exact W.mark Y (hc k).1 (hc k).2

end Walk

namespace Ready

variable (h : j.Ready μ w b) (ha : Earlier a b)
include h ha

theorem run_bounds (t : PPTerm V X) {x : ∀ {Y}, V Y → S.pred (Y ⊗ₒ T w)}
    (hx : ∀ ⦃Y⦄ (k : V Y), j.den w b Y ≤ x k ∧ x k ≤ j.den w a Y) :
    j.den w b X ≤ j.run w a b x t ∧ j.run w a b x t ≤ j.den w a X := by
  induction t with
  | var k => exact hx k
  | top => exact ⟨h.den_le ha _, le_rfl⟩
  | bot => exact ⟨le_rfl, h.den_le ha _⟩
  | sup _ _ r s => exact ⟨le_sup_of_le_left r.1, sup_le r.2 s.2⟩
  | inf _ _ r s => exact ⟨le_inf r.1 s.1, inf_le_of_left_le r.2⟩
  | map f _ r =>
    exact ⟨le_sup_right, sup_le
      ((S.map_mono _ r.2).trans (j.map_den w a f)) (h.den_le ha _)⟩
  | pre f _ r =>
    exact ⟨le_inf (S.map_le_iff.mp ((j.map_den w b f).trans r.1))
      (h.den_le ha _), inf_le_right⟩

theorem trial_bounds (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y)
    (c : I → Ω → ℝ) (hc : ∀ k, a ≤ c k ∧ Earlier (c k) b) :
    j.den w b X ≤ j.trial w a b t x c ∧ j.trial w a b t x c ≤ j.den w a X := by
  apply h.run_bounds ha
  rintro Y (k|k)
  · exact ⟨h.den_le_gCut ha (x k), inf_le_right⟩
  · exact ⟨h.den_le (hc k).2 Y,
      (h.earlier (hc k).2).den_le { ha with le := (hc k).1 } Y⟩

/-- To make a simulation it suffices to check the numerical formula on trials. -/
theorem walk_of_trial
    (ht : ∀ ⦃X⦄ (t : PPTrial S.pred (Flag a b) X),
      let score := fun z => (p z).val t (fun x => x) (fun c => c.val z - a z)
      Integrable score μ ∧
      rk (j.trial w a b t (fun x => x) Subtype.val) =
        j.mult * (∫ z, score z ∂μ) + rk (j.den w b X)) :
    Nonempty (j.Walk μ w a b p) := by
  refine ⟨{
    rel := fun {X} x y => ∃ t : PPTrial S.pred (Flag a b) X,
      x = j.trial w a b t (fun x => x) Subtype.val ∧
      y = (fun z => (p z).trial t (fun x => x) (fun c => c.val z - a z))
    lower := by
      rintro X _ _ ⟨t, rfl, _⟩
      exact (h.trial_bounds ha t _ _ (fun c => c.property)).1
    upper := by
      rintro X _ _ ⟨t, rfl, _⟩
      exact (h.trial_bounds ha t _ _ (fun c => c.property)).2
    integrable := by rintro X _ _ ⟨t,rfl,rfl⟩; exact (ht t).1
    rank := by rintro X _ _ ⟨t,rfl,rfl⟩; exact (ht t).2
    cut := fun x => ⟨.cut x,rfl,rfl⟩
    mark := fun _ _ hac hc => ⟨.mark ⟨_,hac,hc⟩,rfl,rfl⟩
    bot := fun _ => ⟨.bot,rfl,rfl⟩
    top := fun _ => ⟨.top,rfl,rfl⟩
    sup := by
      rintro _ _ _ _ _ ⟨s,rfl,rfl⟩ ⟨t,rfl,rfl⟩
      exact ⟨.sup s t,rfl,rfl⟩
    inf := by
      rintro _ _ _ _ _ ⟨s,rfl,rfl⟩ ⟨t,rfl,rfl⟩
      exact ⟨.inf s t,rfl,rfl⟩
    map := by rintro _ _ f _ _ ⟨t,rfl,rfl⟩; exact ⟨.map f t,rfl,rfl⟩
    pre := by rintro _ _ f _ _ ⟨t,rfl,rfl⟩; exact ⟨.pre f t,rfl,rfl⟩ }⟩

omit ha in
theorem trial_full (hw : ∫ z, b z ∂μ = w) (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y) (c : I → Ω → ℝ) :
    j.trial w 0 b t x c =
      t.read (S := S.toRawPP.pull (tRight (T w)))
        (fun k => j.wCut w b (x k)) (fun k => j.den w (c k) _) := by
  simp only [trial, h.gCut_zero, j.run_full w 0 b h.den_zero (h.den_bot hw)]
  rfl

end Ready

namespace Shows

variable {p : Ω → ℝ → WinRead S} (h : j.Shows μ w b p)
include h

/-- The trial formula. -/
theorem trial (ha : Earlier a b) (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y)
    (c : I → Ω → ℝ) (hc : ∀ k, a ≤ c k ∧ Earlier (c k) b) :
    let score := fun z => (p z (b z - a z)).val t x (fun k => c k z - a z)
    Integrable score μ ∧ rk (j.trial w a b t x c) =
      j.mult * (∫ z, score z ∂μ) + rk (j.den w b X) := by
  obtain ⟨W⟩ := h.walk ha h.self
  have r := W.trial t x c hc
  exact ⟨W.integrable r, W.rank r⟩

theorem trial_full (hw : ∫ z, b z ∂μ = w) (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y)
    (c : I → Ω → ℝ) (hc : ∀ k, Earlier (c k) b) :
    let score := fun z => (p z (b z)).val t x (fun k => c k z)
    Integrable score μ ∧
    @rk (S.pred (X ⊗ₒ T w)) _ _ (t.read (S := S.toRawPP.pull (tRight (T w)))
        (fun k => j.wCut w b (x k)) (fun k => j.den w (c k) _)) =
      j.mult * (∫ z, score z ∂μ) := by
  simpa only [Pi.zero_apply, sub_zero, h.toReady.trial_full hw, h.den_bot hw, S.rk_bot,
    add_zero] using h.trial h.zero t x c (fun k => ⟨(hc k).nonneg, hc k⟩)

end Shows

end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
