module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MorphP
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.RectangularProfile

import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-! Rectangle axiom from the slot rank laws. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Pave
variable {F : GField}

/-- Single-color profile. -/
def Pave.Block.profile (b : Block) (c : F.G) : Profile F.G :=
  Profile.colored b.x (b.x + b.ℓ) {c} b.h

namespace Pave.Block

open MeasureTheory.Langlands

variable {b d : Block} (c : F.G)

lemma profile_mono (h : b ≤ d) : b.profile c ≤ d.profile c := by
  intro z
  simp only [profile, Profile.colored, Profile.coe_bar, Set.indicator, TimeGroup.mem_rect]
  split
  · rename_i hz
    rw [ite_eq_left ⟨h.1 hz.1,hz.2⟩]
    exact max_le_max h.2 le_rfl
  split <;> simp

lemma profile_disjoint (h : Disjoint b.band d.band) :
    Disjoint (b.profile c) (d.profile c) := by
  rw [disjoint_iff]
  ext z
  change min ((b.profile c) z) ((d.profile c) z) = 0
  simp only [profile, Profile.colored, Profile.coe_bar, Set.indicator, TimeGroup.mem_rect]
  split_ifs with hb hd
  · exact False.elim (Set.disjoint_left.mp h hb.1 hd.1)
  all_goals simp

lemma profile_step : (b.profile c).Step :=
  Profile.step_bar _ _ (measurableSet_singleton _) _

lemma profile_mass (hl : 0 ≤ b.ℓ) (hh : 0 ≤ b.h) :
    (b.profile c).mass = b.ℓ * b.h / F.d := by
  rw [profile, Profile.colored, Profile.mass_bar, add_sub_cancel_left,
    max_eq_left hl, max_eq_left hh,
    haarProb_real_singleton, F.card_G]
  ring

lemma Weak.mass {w} (hb : b.Weak (w * F.d)) :
    (b.profile c).mass ≤ w := by
  rw [profile_mass _ hb.ℓ_nonneg hb.h_nonneg]
  exact (div_le_iff₀ (by rw [← F.card_G]; exact_mod_cast Nat.card_pos)).mpr hb.fits

end Pave.Block

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {P : Profile F.G → L} {w : ℝ}

lemma MorphP.rect (hp : MorphP P w) (c : F.G) :
    RectOK (w * F.d) (fun b => P (b.profile c)) := by
  have hF : (0 : ℝ) < F.d := by rw [← F.card_G]; exact_mod_cast Nat.card_pos
  refine ⟨mul_pos hp.w_pos hF, ?_, fun _ _ h => hp.mono (Block.profile_step c)
    (Block.profile_step c) (Block.profile_mono c h), ?_⟩
  · intro b hb
    rw [hp.rk_fit (Block.profile_step c) (hb.mass c), Block.profile_mass _ hb.ℓ_nonneg hb.h_nonneg,
      ← div_div]
    ring
  intro α _ b hb hd ha
  let f i := (b i).profile c
  have key (s : Finset α) :
      (s.sup f).Step ∧ P (s.sup f) = s.sup (fun i => P (f i)) ∧
      (s.sup f).mass = ∑ i ∈ s, (f i).mass := by
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sup_empty, Finset.sum_empty]
      exact ⟨Profile.Step.zero,hp.zero,Profile.mass_zero⟩
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi,
        hp.sup (Block.profile_step c) ih.1, ih.2.1]
      have hi' : (f i).Step := Block.profile_step c
      refine ⟨hi'.sup ih.1,rfl,?_⟩
      have e : f i ⊓ s.sup f = 0 := disjoint_iff.mp (Finset.disjoint_sup_right.mpr
        fun j hj => Block.profile_disjoint c (hd (ne_of_mem_of_not_mem hj hi).symm))
      rw [← ih.2.2, ← Profile.mass_sup_add_mass_inf, e, Profile.mass_zero, add_zero]
  obtain ⟨hs,hs',hs''⟩ := key Finset.univ
  have hsum : (Finset.univ.sup f).mass ≤ w := by
    rw [hs'']
    unfold f
    simp_rw [Block.profile_mass _ (hb _).ℓ_nonneg (hb _).h_nonneg]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hF).mpr ha
  rw [← Finset.sup_univ_eq_iSup, ← hs', hp.rk_fit hs hsum, hs'', Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (hp.rk_fit (Block.profile_step c) ((hb i).mass c)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
