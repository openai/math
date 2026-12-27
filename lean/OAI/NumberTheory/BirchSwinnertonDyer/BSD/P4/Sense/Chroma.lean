module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Accounting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Affinity in the tints

Apply the Teichmüller isomorphism to a window. Thus second differences
vanish. So a mean of tints can be taken before evaluating.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory _root_.MeasureTheory MeasureTheory Common.Hodge Filter
open scoped SharedCat.Cut

variable {p : Nat.Primes}

lemma Tint.split (t : Tint p) :
    ∃ a b : SimpleFunc (Phase p) (TiltInt p), (∀ q, a q ≠ 0) ∧ (∀ q, b q ≠ 0) ∧
      Tint.dur t = (Duration.valuationCut a).val - (Duration.valuationCut b).val := by
  have pos (x : Tilt p) : ∃ a b : TiltInt p, b ≠ 0 ∧ x * b.val = a.val := by
    by_cases h : ‖x‖ ≤ 1
    · exact ⟨⟨x,h⟩, 1, one_ne_zero, mul_one _⟩
    · have hp := lt_of_not_ge h
      have hx : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hp)
      have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hp.le
      exact ⟨1, ⟨x⁻¹,hi⟩, fun e => inv_ne_zero hx (congrArg Subtype.val e), mul_inv_cancel₀ hx⟩
  choose A B hb hm using pos

  let a := t.toMul.val.map A
  let b := t.toMul.val.map B
  have nb (q) : (b q).val ≠ 0 := fun e => hb _ (Subtype.ext e)
  have e : t.toMul.val * b.map Subtype.val = a.map Subtype.val := SimpleFunc.ext (fun _ => hm _)
  refine ⟨a, b, fun q => ?_, fun q => hb _, ?_⟩
  · have h : (a q).val ≠ 0 := (hm _).symm ▸ mul_ne_zero (t.nz q) (nb q)
    exact fun e => h (congrArg Subtype.val e)
  · rw [Duration.valuationCut_val, Duration.valuationCut_val, ← e, Duration.valuation_mul
      (Eventually.of_forall t.nz) (Eventually.of_forall nb), add_sub_cancel_right]
    rfl

variable {I : Type}

open LegTwist

def viaDur (i : I) : Duration p →+ STw p I :=
  ((unary i).comp RefinedPole.ofDuration).toAddMonoidHom


namespace Credit

variable [Fintype I] [LinearOrder I] {R : Realization} [R.World]
variable {S : Sense R p I} {L : LocalLen (Obj S.P)} [L.ok.IsClosedUnderExtensions]
variable {E : Lens S.P} {x : Wrd I} {f : STw p I → ℝ}

lemma window (h : Credit L (E.view (S.X x)) f) (i : I) (d : Cut (Duration p)) (t : Tint p) :
    Function.Periodic (fun D => f D - f (D - viaDur i d.val)) (viaDur i (Tint.dur t)) := by
  have reg : QSlot.Reg (S.X x) (STw.dur i d) := by
    obtain ⟨n,r⟩ := S.dur_bounded i d
    exact (((S.sky x).reg i).nsmul n).of_le r
  have hr := right (reg.ses.map (Sh.push E.pre)) (h.back _) h
  have hp : S.Moored [STw.dur i d] i := (S.killed List.mem_cons_self).moored_dur
  have pos (a : SimpleFunc (Phase p) (TiltInt p)) (ha : ∀ q, a q ≠ 0) :
      Function.Periodic (fun D => f D - f (D - viaDur i d.val))
        (viaDur i (Duration.valuationCut a).val) := by
    rw [← neg_neg (viaDur i (Duration.valuationCut a).val)]
    apply Function.Periodic.neg
    intro D
    obtain ⟨g,ig,-⟩ := S.teich_duration_slot x i a ha (hp.live x)
    exact ((hr.translate (-viaDur i (Duration.valuationCut a).val)).eqn D).symm.trans
      ((hr.iso ((Sh.push E.pre).mapIso (asIso g.asNat))).eqn D)
  obtain ⟨a,b,ha,hb,e⟩ := t.split
  rw [e, map_sub]
  exact (pos a ha).sub_period (pos b hb)


/-- After subtracting at zero we have additivity. -/
def slope (h : Credit L (E.view (S.X x)) f) (i : I) (D : STw p I) : Tint p →+ ℝ where
  toFun s := f (D + viaDur i (Tint.dur s)) - f D
  map_zero' := by simp
  map_add' s t := by
    obtain ⟨a,b,-,-,e⟩ := s.split
    have ha := h.window i (Duration.valuationCut a) t (D + viaDur i (Tint.dur s))
    have hb := h.window i (Duration.valuationCut b) t D
    dsimp only at ha hb
    have eq : D + viaDur i (Tint.dur s) - viaDur i (Duration.valuationCut a).val =
        D - viaDur i (Duration.valuationCut b).val := by
      rw [e, map_sub]
      abel
    rw [add_sub_right_comm, eq, sub_add_eq_add_sub] at ha
    rw [map_add, map_add, ← add_assoc]
    linarith

lemma average (h : Credit L (E.view (S.X x)) f) (K : Palette p)
    (a : Letter) (i : I) (c : ℝ) (D : STw p I) :
    ∑ t, f (D + unary i (Tint.pole (K.tint a c t))) =
      Fintype.card a.ι * f (D + unary i (Tint.pole (K.mean a c))) := by
  have eq := congrArg (h.slope i D) (K.mean_spec a c)
  have fe (s) : h.slope i D s = f (D + unary i (Tint.pole s)) - f D := rfl
  rw [map_sum,map_nsmul] at eq
  simp only [fe, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_sub] at eq
  linarith

end Credit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
