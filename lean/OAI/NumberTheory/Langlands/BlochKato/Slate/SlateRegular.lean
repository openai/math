module

public import OAI.NumberTheory.Langlands.BlochKato.Slate.SlateProjection

/-!
# Regularity under mixtures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped ENNReal NNReal

namespace Slate

private def spike {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (x : L) :=
  (FlagChain.two x).point (fun i => -(i.val : ℝ))

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [Degree.GridAPI.{0}]

private theorem spike_iff (D : Degree L) (h : D.hn.L2) (x) :
    D.potential.Regular (spike x) ↔ D.Regular x := by
  let C := FlagChain.two x
  have a : StrictAnti (fun i : Fin 2 => -(i.val : ℝ)) := by
    intro i j l
    rw [neg_lt_neg_iff]
    exact_mod_cast (show i.val < j.val from l)
  have e : D.Regular x ↔ D.gridEnergy C < ⊤ := by
    rw [D.regular_iff,Degree.gridEnergy,Fin.sum_univ_two,ENNReal.add_lt_top]
    rfl
  rw [e]
  constructor
  · rintro ⟨b,hb⟩
    exact (((D.sf h).point_iff C a hb.nonneg).mp hb).trans_lt ENNReal.ofReal_lt_top
  · intro f
    refine ⟨√(D.gridEnergy C).toReal, ((D.sf h).point_iff C a (by positivity)).mpr ?_⟩
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal f.ne]

private theorem mix_iff (D E : Degree L) (d : D.hn.L2) (e : E.hn.L2)
    {c} (h : (D.pairWith E).HasReserve c) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (x) :
    (a • D + b • E).Regular x ↔ D.Regular x ∧ E.Regular x := by
  have f := (Degree.pf _ ((D.pf d).smul_l2 a)).add_l2 ((E.pf e).smul_l2 b)
  rw [← spike_iff _ f, ← spike_iff _ d, ← spike_iff _ e]
  have s := (D.pf d).pair_mix e ha hb
  exact (Iff.intro s.symm.regular s.regular).trans (h.error.regular_iff ha hb)

end

open Section Section.Fam

private theorem reg_lip {X : Type} [MetricSpace X] (f g : Concave X) (d : f.dom = g.dom)
    (c : ℝ) (l : ∀ x ∈ g.dom, ∀ y ∈ g.dom,
      (f x - g x) - (f y - g y) ≤ c * dist x y)
    {x} (h : g.Regular x) : f.Regular x := by
  obtain ⟨b,h⟩ := h
  refine ⟨b + |c|, d.symm ▸ h.mem,add_nonneg h.nonneg (abs_nonneg _), fun y hy => ?_⟩
  rw [d] at hy
  have p := l _ hy _ h.mem
  rw [dist_comm] at p
  linarith [h.le hy,mul_le_mul_of_nonneg_right (le_abs_self c) (dist_nonneg (x := x) (y := y))]

variable {D : DivSys} {F : Fam D} [F.Sound] {L} (S : Slate F L)
variable [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

theorem regular_axis_iff (p : S.Projection) (i) (x) :
    (S.axis i).Regular x ↔ (F.free.axis i).Regular x := by
  rw [← spike_iff _ (S.axis_mean_ft i), ← spike_iff _ (F.free.axis_l2 i)]
  obtain ⟨c,l⟩ := p.lip i
  refine ⟨reg_lip _ _ (p.pot_dom i).symm c ?_,reg_lip _ _ (p.pot_dom i) c l⟩
  intro x hx y hy
  rw [p.pot_dom i] at hx hy
  rw [dist_comm]
  linarith [l _ hy _ hx]

theorem regular_mix_iff [AxisAPI] [ReserveAPI] (p : S.Projection)
    {c} (h : S.pair.HasReserve c)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (x) :
    (a • S.axis false + b • S.axis true).Regular x ↔ F.Regular x := by
  rw [mix_iff _ _ (S.axis_mean_ft _) (S.axis_mean_ft _) h ha hb,
    S.regular_axis_iff p,S.regular_axis_iff p]
  have r := Model.hasReserve_chi
    (show F.free.FiniteChi by unfold Model.FiniteChi; rw [F.ax.chi_free]; simp)
  exact (mix_iff _ _ (F.free.axis_l2 false) (F.free.axis_l2 true) r ha hb x).symm.trans
    (F.rr.mix_regular _ ha hb x)

end Slate

end OAI.NumberTheory.Langlands.BlochKato
