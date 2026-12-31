module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HS
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamLip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Eligible
public import OAI.NumberTheory.Langlands.BlochKato.TP.LocallyConstant
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Allowance
public import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Pixel: seam printed as a Gentle profile

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}


/-- Convenient profile representative. -/
structure Print (p : Seam K) (F : Profile K) : Prop where
  eqn (z) : F z = p z
  gentle : Gentle F

namespace Print
variable {p : Seam K} {F : Profile K}

lemma nonneg (h : Print p F) : 0 ≤ p := fun z => by
  change 0 ≤ p z; rw [← h.eqn]; exact F.nonneg z

lemma dual (h : Print p F) : Print p.flip F.dual :=
  ⟨fun z => by
    rw [Profile.dual_apply,h.eqn, Seam.flip_apply, exp_neg,div_eq_inv_mul]; rfl, h.gentle.dual⟩

lemma ticket (h : Print p F) {i j} : Ticket i j (seam i j p) (F, 0) :=
  .seam h.nonneg h.eqn h.gentle

end Print

lemma seam_bound {p : Seam K} (hp : 0 ≤ p) {U : OpenNormalSubgroup K}
    (u : p.Level U) {a T : ℝ} (o : 1 ≤ a) (b : p.InBox T)
    (t : exp T ≤ a) (w : 2 * p.weight 1 ≤ a)
    {l : LieQuotient K} (h : l.kernel ≤ U.toSubgroup) :
    Bound l a a 1 (p.profile hp ⟨_,b⟩) := by
  refine ⟨EdgeShape.of_open (U := U.toOpenSubgroup) h u le_rfl ?_ ?_,o,
    fun z hz => (exp_le_exp.mpr (b z hz.ne')).trans t⟩
  · intro z
    have j := ((p.jets z.2 1).relax (v := 0)
      (fun _ => mul_nonneg (by norm_num) (abs_nonneg _))).atom z.1.toAdd
    simpa using (show p z ≤ a from (le_abs_self _).trans
      ((show |p z| ≤ 2 * p.weight 1 by simpa using j).trans w))
  · intro x y g
    exact (p.lip g x y).trans (mul_le_mul_of_nonneg_right
      (w.trans (le_mul_of_one_le_right (zero_le_one.trans o) (one_le_exp (by simp))))
      (abs_nonneg _))

lemma print_profile (p : Seam K) (hp : 0 ≤ p) (hc : ∃ T, p.InBox T) :
    Print p (p.profile hp hc) := by
  obtain ⟨U,u⟩ := p.exists_level
  obtain ⟨l,h⟩ := LieQuotient.exists_kernel_subset
    (U.toOpenSubgroup.isOpen.mem_nhds U.one_mem)
  obtain ⟨T,b⟩ := hc
  exact ⟨fun _ => rfl,(seam_bound hp u (le_max_left _ _) b
    (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..)) (l := l) h).gentle⟩

lemma allow_print {E : HS I K} (h : 0 ≤ E) (s : E.Short) :
    ∀ᶠ l : LieQuotient K in atTop, ∀ᶠ A : Allowance in atTop, ∀ᶠ n in uf.f, ∀ i,
      ∃ F, Print (reps E n i) F ∧ Bound l (A n) (A n) 1 F := by
  obtain ⟨T,q,b⟩ := s
  obtain ⟨U,u⟩ := E.fit.level
  obtain ⟨l₀,h₀⟩ := LieQuotient.exists_kernel_subset
    (U.toOpenSubgroup.isOpen.mem_nhds U.one_mem)
  filter_upwards [eventually_ge_atTop l₀] with l hl
  filter_upwards [allow_uniform q, allow ((RowQP.const 2).mul (E.fit.weight 1))] with A t w
  have e : ∀ᶠ n in uf.f, ∀ i, 0 ≤ reps E n i := by
    ultra [h] with n p i
    exact p i
  filter_upwards [u,b,t,w,e] with n u b t w e i
  exact ⟨_,print_profile _ (e i) ⟨_,b i⟩,seam_bound _ (u i) (A.one_le n) (b i)
    t (w i) (fun _ z => h₀ (hl z))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

