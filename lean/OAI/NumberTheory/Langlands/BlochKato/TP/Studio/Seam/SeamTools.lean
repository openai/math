module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools

/-!
# Seam support and scalar cutters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Seam

open Langlands

/-- Time support bound. -/
def InBox (p : Seam G) (T : ℝ) : Prop := ∀ z, p z ≠ 0 → |z.1.toAdd| ≤ T

theorem support_bal (p : Seam G) : Function.support p.bal = Function.support p := by
  ext z
  simp [bal_apply, (Real.exp_pos _).ne']

theorem compact_bal (p : Seam G) : HasCompactSupport p.bal ↔ HasCompactSupport p := by
  simp only [HasCompactSupport, tsupport, p.support_bal]

variable {p q : Seam G} {T : ℝ}

theorem InBox.flip (h : p.InBox T) : p.flip.InBox T := by
  intro z hz
  rw [flip_apply, mul_ne_zero_iff] at hz
  simpa using h z⁻¹ hz.2

theorem InBox.mono (h : p.InBox T) {U : ℝ} (hTU : T ≤ U) : p.InBox U :=
  fun z hz => (h z hz).trans hTU

theorem InBox.compact [CompactSpace G] (h : p.InBox T) : HasCompactSupport p := by
  let s : Set (Multiplicative ℝ) := {t | t.toAdd ∈ Set.Icc (-T) T}
  have hs : IsCompact s := show IsCompact (Set.Icc (-T) T) from isCompact_Icc
  have hsc : IsClosed s := show IsClosed (Set.Icc (-T) T) from isClosed_Icc
  refine (hs.prod (isCompact_univ (X := G))).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hsc.prod isClosed_univ))
  exact fun z hz => ⟨abs_le.mp (h z hz), trivial⟩

theorem exists_box (hc : HasCompactSupport p) : ∃ T, p.InBox T := by
  obtain ⟨T, hT⟩ := (show IsCompact (tsupport p) from hc).bddAbove_image
    continuous_fst.toAdd.abs.continuousOn
  exact ⟨T, fun z hz => hT ⟨z, subset_closure hz, rfl⟩⟩

theorem compact_flip [CompactSpace G] (hc : HasCompactSupport p) : HasCompactSupport p.flip :=
  (exists_box hc).choose_spec.flip.compact

variable {K : OpenNormalSubgroup G} {f : ℝ → ℝ}

def chop (p : Seam G) (hf : Rapid 0 f) : Seam G :=
  ofBal (fun z => f z.1.toAdd * p.bal z)
    (by
      obtain ⟨K, hK⟩ := p.exists_level
      exact ⟨K, fun s g k hk => congrArg (f s.toAdd * ·) (hK.bal s g k hk)⟩)
    (fun j => ⟨_, fun g => (hf.bound j).cut (p.bound j g)⟩)

theorem bal_chop (p : Seam G) (hf : Rapid 0 f) :
    (p.chop hf).bal = fun z => f z.1.toAdd * p.bal z := bal_ofBal ..

theorem chop_apply (p : Seam G) (hf : Rapid 0 f) (z : TimeGroup G) :
    p.chop hf z = f z.1.toAdd * p z := by
  rw [(p.chop hf).via_bal, p.via_bal, bal_chop]
  exact mul_left_comm ..

theorem Level.chop (h : p.Level K) (hf : Rapid 0 f) : (p.chop hf).Level K := by
  intro s g k hk
  rw [chop_apply, chop_apply, h s g k hk]

theorem weight_chop (p : Seam G) {j : ℕ} {C : ℝ} (hf : Rapid 0 f) (h : JetBound 0 j f C) :
    (p.chop hf).weight j ≤ 2^j * (C * p.weight j) := by
  apply weight_le
  rw [bal_chop]
  exact fun g => h.cut (p.bound j g)

/-- Improved weak seminorm for tail-supported seams. -/
theorem size_tail {a : ℝ} (ha : a ≤ 4) (hs : ∀ z, p z ≠ 0 → T ≤ |z.1.toAdd|) (j : ℕ) :
    p.size a j ≤ exp ((a-4)*T) * p.weight j := by
  apply size_le
  intro g
  refine (p.bound j g).on_support _ (cone_cont _) (cone_cont _) (fun x hx => ?_)
  change p.bal (ofAdd x, g) ≠ 0 at hx
  rw [bal_apply, mul_ne_zero_iff] at hx
  have h : T ≤ |x| := hs _ hx.2
  unfold cone
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
