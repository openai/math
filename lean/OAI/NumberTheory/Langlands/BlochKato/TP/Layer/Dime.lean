module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.TidyMeet

/-!
# Dime from above

On measured closed layers, profile length on a positive band is
the infimum of its values after giving a little slack. We work with
Lipschitz profiles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {A : Spectrum R}
variable {U : Type} [AddCommGroup U] [PartialOrder U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {L : Layer A U}
variable {I : Band} {p : ℝ → U} {e : U}

namespace Layer

theorem Closed.iInf (hc : L.Closed) (he : 0 ≤ e) (I : Band) (p : ℝ → U) :
    L.family I p = ⨅ ε : {t : ℝ // 0 < t}, L.family I (fun r => p r + ε.val • e) := by
  refine le_antisymm (le_iInf fun ε => L.family_mono le_rfl fun _ _ =>
    le_add_of_nonneg_right (smul_nonneg ε.property.le he)) ?_
  intro x hx
  exact hc.family he fun ε hε => (AddSubgroup.mem_iInf.mp hx) ⟨ε, hε⟩

variable {E : Point} [Module E.R R] [A.Resonates E]

theorem Measured.le_dime_family (m : L.Measured E) (hc : L.Closed) (hi : I.Pos)
    (hp : I.Lip p) (he : 0 ≤ e) {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → t ≤ E.dime (L.family I (fun r => p r + ε • e))) :
    t ≤ E.dime (L.family I p) := by
  rw [hc.iInf he]
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
  refine Point.le_dime_iInf (fun _ => m.tidy_family hi (hp.add (I.lip_const _)))
    ?_ (fun ε => h _ ε.property)
  intro ε η
  refine ⟨⟨min ε.val η.val, lt_min ε.property η.property⟩,
    L.family_mono le_rfl (fun _ _ => add_le_add le_rfl
      (smul_le_smul_of_nonneg_right (min_le_left ..) he)),
    L.family_mono le_rfl (fun _ _ => add_le_add le_rfl
      (smul_le_smul_of_nonneg_right (min_le_right ..) he))⟩

theorem Measured.exists_slack (m : L.Measured E) (hc : L.Closed) (hi : I.Pos)
    (hp : I.Lip p) (he : 0 ≤ e) {t : ℝ} (h : E.dime (L.family I p) < t) :
    ∃ ε : ℝ, 0 < ε ∧ E.dime (L.family I (fun r => p r + ε • e)) < t := by
  by_contra! g
  exact h.not_ge (m.le_dime_family hc hi hp he g)

end Layer
end OAI.NumberTheory.Langlands.BlochKato.TP
