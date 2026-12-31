module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Hilbert
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine

/-!
# Unary denominators as pure-axis denominators; admissibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Analysis.Langlands

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

private lemma cut_eq {D : DivSys} (F : Fam D) {p q : D.pr} (h : p ≤ q)
    (e : D.deg p = D.deg q) : F.cut p = F.cut q := by
  have sm {x} (hx : F.Small x) : F.cut p x = F.cut q x := by
    refine le_antisymm (F.reflect fun w => ?_) (F.cut_anti h _)
    apply (ENNReal.add_left_inj ((hx.cut q).finite w ⊥).ne).mp
    rw [(F.ell w).add (F.cut_anti h _) bot_le, zero_add]
    nth_rw 1 [← (F.cut p).map_bot]
    nth_rw 2 [← (F.cut q).map_bot]
    rw [F.ell_cut, F.ell_cut, e]
  ext x
  rw [← F.exhaust_inf x, OrderIso.map_iSup, OrderIso.map_iSup]
  exact iSup_congr fun _ => sm ((F.small_scalar _).mono inf_le_right)

open _root_.MeasureTheory Surface
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma age_zero {f : Age G} (h : 0 ≤ f) (i : Bool) :
    moment f i = 0 ↔ (f : _ → ℝ) =ᵐ[TimeGroup.kappa G] 0 := by
  cases i
  · exact integral_eq_zero_iff_of_nonneg (fun x => h x) f.integrable
  · rw [moment_v, Age.V_def,
      integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (Age.u_pos x).le (show 0 ≤ f x from h x)) f.integrable_u]
    apply eventually_congr
    exact Eventually.of_forall fun x => (mul_eq_zero_iff_left (Age.u_pos x).ne')

variable {B : Surface G} (F : Fam B.D) {i : Bool}

lemma Pole.side {p : B.D.pr} (h : Pole i p) :
    ∃ a, 0 ≤ a ∧ B.D.deg p = B.D.deg (B.axis i a) ∧ F.cut p = F.cut (B.ax i a) := by
  let a := B.side i p.val
  let q := B.ax i a
  have n := B.nonneg_iff.mp h.nonneg
  have e : B.D.deg p = B.D.deg (B.axis i a) := by
    have m : 0 ≤ moment (B.age p) :=
      by simpa using (moment_mono n.1)
    have v := h.off
    rw [B.deg_eq] at v
    have z := ((add_eq_zero_iff_of_nonneg (m (!i))
      (B.mass_nonneg (n.2 (!i)))).mp v).1
    rw [B.deg_axis]
    funext j
    by_cases k : j = i
    · rw [k,wp_self,B.deg_eq,(age_zero n.1 i).mpr ((age_zero n.1 (!i)).mp z),zero_add]
    · have t : j = !i := by cases j <;> cases i <;> first | rfl | exact (k rfl).elim
      rw [t,h.off,wp_not]
  refine ⟨a, n.2 _, e, (cut_eq F (p := q) ?_ e.symm).symm⟩
  refine B.le_iff.mpr ?_
  change B.age (B.axis i a) ≤ _ ∧ _
  rw [B.age_axis]
  refine ⟨n.1,fun j => ?_⟩
  change B.side j (B.axis i a) ≤ _
  rw [B.side_axis]
  split
  · subst j; exact le_rfl
  · exact n.2 _

lemma axis_pole (i) {a : B.Axis} (n : 0 ≤ a) : Pole i (B.ax i a) :=
  ⟨B.ax_nonneg i |>.mpr n, by simp⟩

lemma line_neg_eq_of_cut {p q : B.D.pr} (e : F.cut p = F.cut q) :
    F.line (-p : B.D) = F.line (-q : B.D) := by
  ext
  simp only [val_line, neg_neg]
  simpa only [cut_scalar,add_zero] using
    (congrArg (fun r : F ≃o F => r (F.scalar 0)) e)

lemma Model.OneDim.bounds_axis {F : Fam B.D} {M : F.Model} (h : M.OneDim i) :
    ∃ a, 0 ≤ a ∧ F.line (-B.axis i a) ≤ M ∧ M ≤ F.line (B.axis i a) := by
  obtain ⟨p,g,l,u⟩ := h.bounds
  obtain ⟨a,n,-,e⟩ := g.side F
  rw [line_neg_eq_of_cut F e] at l
  have f := congrArg OrderIso.symm e
  rw [cut_symm,cut_symm] at f
  have e := line_neg_eq_of_cut F f
  simp only [Submodule.coe_neg,neg_neg] at e
  exact ⟨a,n,l,u.trans_eq e⟩

lemma Model.OneDim.admissible {F : Fam B.D} [F.Sound] [BasicAPI] [AxisAPI]
    (k : F.AdmFacts) {M : F.Model} (h : M.OneDim i) : M.Admissible := by
  obtain ⟨a,n,l,u⟩ := h.bounds_axis
  refine k.axis k.free ?_ (i := i) n ?_
  · unfold Model.FiniteChi
    rw [h.chi]
    exact EReal.zero_ne_bot
  · apply Near.of_bound zero_le_one
    · rwa [one_smul,le_twist_iff, free,F.basic.twist_line,add_zero]
    · rwa [one_smul,free,F.basic.twist_line,add_zero]

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
