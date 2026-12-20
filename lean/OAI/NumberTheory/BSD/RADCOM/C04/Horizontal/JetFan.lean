module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank

/-!
# Unary jets are fans

Packaged using lengths and adapted rows in JetLaw.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Set

/-- The finite case does not require completeness. -/
lemma Sheet.meets_eq_fmeet {C : Sheet} {ι : Type*} [Fintype ι] (x : C.Cut) (f : ι → C.Cut) :
    meets x f = fmeet x Finset.univ f := by
  have h : IsGLB (insert x (range f)) (fmeet x Finset.univ f) := by
    constructor
    · obtain ⟨h₁, h₂⟩ := le_fmeet_iff.mp (le_refl (fmeet x Finset.univ f))
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact h₁
      · exact h₂ i (Finset.mem_univ _)
    · intro _ hlo
      exact le_fmeet_iff.mpr ⟨hlo (mem_insert ..), fun i _ => hlo (.inr ⟨i, rfl⟩)⟩
  have hs : IsGLB (insert x (range f)) (meets x f) := Classical.epsilon_spec ⟨_, h⟩
  exact hs.unique h

private lemma template {L : Type*} {Λ : Type} [Lattice L] [OrderBot L]
    {hi : L} {p : Λ → ℝ → L} {r : L → ℝ} {w : ℝ}
    (hr : IsStrictOn ⊥ hi r) (hz : r ⊥ = 0) (hw : 0 < w) (c : ℝ)
    (hmem : ∀ i t, p i t ≤ hi)
    (anti : ∀ i, Antitone (p i))
    (hm : ∀ {ι : Type} [Fintype ι] (f : ι → Λ), Function.Injective f → ∀ d : ι → ℝ,
      r (fmeet hi Finset.univ (fun i => p (f i) (d i))) = c * max (w - ∑ i, max (d i) 0) 0) :
    IsFan ⊥ hi w p := by
  apply hr.fan hw (fun i t => ⟨bot_le, hmem i t⟩) anti
  · intro i t ht
    have rh : r hi = c * w := by
      simpa [hw.le] using hm Empty.elim (fun i => i.elim) (fun _ => 0)
    have rt : r (p i t) = c * (w - t) := by
      have ef : fmeet hi Finset.univ (fun _ : Unit => p i t) = p i t := by
        rw [Finset.univ_unique, fmeet_singleton, inf_eq_left.mpr (hmem ..)]
      simpa only [ef, Fintype.sum_unique,
        max_eq_left ht.1, max_eq_left (sub_nonneg.mpr ht.2)] using
          hm (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim ..) (fun _ => t)
    rw [rh, hz, rt]
    apply le_of_eq
    field_simp
    ring
  · intro s d hd hs
    have he : packetMeet hi p s d = fmeet hi Finset.univ (fun i : s => p i (d i)) := by
      apply eq_of_forall_le_iff
      intro x
      simp [packetMeet, le_fmeet_iff]
    apply ge_of_eq
    refine hr.eq_of_le hr.left ⟨bot_le, packetMeet_le_hi ..⟩ bot_le ?_
    have ds : ∑ i : s, max (d i) 0 = w := by
      simpa only [← hs, Finset.attach_eq_univ] using
        ((Finset.sum_congr rfl (fun (i : s) (_ : i ∈ s.attach) =>
          max_eq_left (hd i i.property))).trans (Finset.sum_attach s d))
    rw [hz, he, hm Subtype.val Subtype.val_injective (fun i : s => d i), ds, sub_self,
      max_self, mul_zero]

namespace Coh

variable [JetLaw] (W : Coh) [W.Coords] (E : Curve) (t : ℝ) {w : ℝ}

lemma fan_jet (hw : 0 < w) : IsFan ⊥ (W.η.ob (W.unary t w)).full w (W.jet E t w) := by
  refine template (.ofLen bot_le) Sheet.Cut.len_bot hw 1
    (fun i b => (W.reg_jet E t w i b).le) (W.jet_antitone E t w) ?_
  intro ι _ f hf d
  rw [one_mul, ← Sheet.meets_eq_fmeet]
  exact W.len_meets_jet E t w hf d

lemma fan_jet_dyadic (hw : 0 < w) :
    IsFan ⊥ (W.η.ob (W.unary t w)).full w (fun i : E.dyadic => W.jet E t w i) :=
  (W.fan_jet E t hw).comp Subtype.val Subtype.val_injective

lemma fan_spec_jet {p : Nat.Primes} {h : ℝ} (hp : E.Good p) (hh : 0 ≤ h) (hw : 0 < w) :
    IsFan ⊥ ((W.place p).red h (W.unary t w)).full w
      (fun (i : E.dyadic) b => (W.place p).spec h (W.unary t w) (W.jet E t w i b)) := by
  have dom (i : E.dyadic) (b) := (W.reg_jet E t w i b).dom (W.place p)
  refine template (L := W.C.Cut)
    (p := fun (i : E.dyadic) b => (W.place p).spec h (W.unary t w) (W.jet E t w i b))
    (((W.place p).tor_red hh _).strict.isStrictOn bot_le) W.charge.zero hw h
    (fun i b => (dom i b).spec_le hh)
    (fun i _ _ hle => (dom i _).mono hh (dom i _) (W.jet_antitone E t w i hle)) ?_
  intro ι _ f hf d
  rw [← Sheet.meets_eq_fmeet]
  exact W.charge_meets_spec_jet E t w hp hh (Subtype.val_injective.comp hf)
    (fun i => (f i).property) d

end Coh
end OAI.NumberTheory.BSD.RADCOM
