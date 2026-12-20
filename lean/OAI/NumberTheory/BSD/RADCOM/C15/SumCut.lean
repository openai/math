module
public import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

/-!
# Lower bound against a cone-sum cut

Dual to the upper bound in ShaFiniteness.Flags.CutAdd.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma iInf_le_cut_cadd (x y : X) (t : ℝ) :
    ⨅ a, (cut x a ⊔ cut y (t-a)) ≤ cut (cadd x y) t := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  let U a := cut x a ⊔ cut y (t - a)
  let V := ⨅ a, U a
  have hu a : ind (U a) ∈ S := hs.patch.sup_mem (hs.cut_mem hx a) (hs.cut_mem hy _)
  have hv : ind V ∈ S := hs.lattice.iInf_mem (f := U) hu
  have hr : ∀ᵐ ω ∂μ, ∀ a : ℚ, ω ∈ seen V → (a : ℝ) ≤ ω x ∨ t - a ≤ ω y := by
    rw [ae_all_iff]
    intro a
    have repr := (h.seen_sup (hs.cut_mem hx (a : ℝ)) (hs.cut_mem hy (t - a))).trans
      ((h.seen_cut hx _).union (h.seen_cut hy _))
    exact (h.seen_mono hv (hu _) (iInf_le U _)).trans repr.le
  apply (h.seen_le_iff hs hv (hs.cut_mem hz t)).mp
  refine EventuallyLE.trans ?_ (h.seen_cut hz t).ge
  filter_upwards [hr, h.ae_cadd hx hy] with ω hr e
  intro hv
  by_contra! hlt
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show ω x < t - ω y by linarith)
  rcases hr a hv with h|h <;> linarith

lemma cut_cadd_le_sup (x y : X) (t a : ℝ) :
    cut (cadd x y) t ≤ cut x a ⊔ cut y (t - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  have hu := hs.cut_mem hx a
  have hv := hs.cut_mem hy (t - a)
  apply (h.seen_le_iff hs (hs.cut_mem hz t) (hs.patch.sup_mem hu hv)).mp
  refine (h.seen_cut hz t).le.trans ?_
  refine EventuallyLE.trans ?_ ((h.seen_sup hu hv).trans
    ((h.seen_cut hx a).union (h.seen_cut hy (t - a)))).ge
  filter_upwards [h.ae_cadd hx hy] with ω e
  intro (ht : t ≤ ω (cadd x y))
  change a ≤ ω x ∨ t - a ≤ ω y
  exact or_iff_not_imp_left.mpr fun h => by linarith

lemma le_cut_cadd_iff {x y : X} {t : ℝ} {z : Obj X} :
    z ≤ cut (cadd x y) t ↔ ∀ a, z ≤ cut x a ⊔ cut y (t-a) :=
  ⟨fun h _ => h.trans (cut_cadd_le_sup ..),
   fun h => (le_iInf h).trans (iInf_le_cut_cadd ..)⟩

end OAI.NumberTheory.BSD.RADCOM
