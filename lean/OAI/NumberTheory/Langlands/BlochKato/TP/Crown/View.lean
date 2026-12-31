module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Scroll
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Joint observations

For a pair of observers, we can measure their joint mass. At equality,
the completions have identical invisibility kernels.
-/

public section
noncomputable section

open Filter Function
open scoped NNReal ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

namespace Gaze

/-- The first sees at least what the second sees (even depthwise). -/
@[expose] def Covers (g h : Gaze E X) : Prop :=
  ∀ d, g.ker d ≤ h.ker d

variable {g h : Gaze E X} {L : Type} [AddCommGroup L] [Module E.R L] {w : ℕ}

namespace Covers

variable (le : g.Covers h)
include le

theorem mass_le : h.mass ≤ g.mass :=
  iSup_mono fun d ↦ E.h_mono Set.Subset.rfl (le d)

theorem pull (f : L →ₗ[E.R] X) : (g.pull f).Covers (h.pull f) :=
  fun d ↦ Submodule.comap_mono (le d)

theorem claim (a : h.Claim L w) : g.Claim L w := by
  obtain ⟨f,hf⟩ := a.connects
  exact ⟨⟨f,hf.trans (le.pull f).mass_le⟩, a.weighs⟩

end Covers

@[expose] def duo (g h : Gaze E X) : Gaze E X where
  ker d := g.ker d ⊓ h.ker d
  anti _ _ le := inf_le_inf (g.anti le) (h.anti le)

theorem duo_mem {x : X} {d} :
    x ∈ (g.duo h).ker d ↔ x ∈ g.ker d ∧ x ∈ h.ker d := Iff.rfl

theorem duo_left (g h : Gaze E X) : (g.duo h).Covers g := fun _ ↦ inf_le_left

theorem duo_right (g h : Gaze E X) : (g.duo h).Covers h := fun _ ↦ inf_le_right

@[expose] def Same (g h : Gaze E X) : Prop :=
  g.mass = (g.duo h).mass ∧ h.mass = (g.duo h).mass

theorem same_of_claim (a : g.Claim L w) (b : h.Claim L w)
    (bound : (g.duo h).mass ≤ w) :
    (g.duo h).Seal L w ∧ g.Same h := by
  refine ⟨((duo_left g h).claim a).seal bound, ?_, ?_⟩
  · exact (duo_left g h).mass_le.antisymm (bound.trans a.mass_bound)
  · exact (duo_right g h).mass_le.antisymm (bound.trans b.mass_bound)

theorem mass_pull {f : L →ₗ[E.R] X} (hf : Surjective f) :
    (g.pull f).mass = g.mass := by
  apply iSup_congr
  intro d
  simpa only [Set.image_univ, hf.range_eq] using!
    (E.equivar_linearMap f).h_preimage Set.univ (g.ker d)

theorem Same.pull (s : g.Same h) {f : L →ₗ[E.R] X} (hf : Surjective f) :
    (g.pull f).Same (h.pull f) := by
  unfold Same
  rw [show (g.pull f).duo (h.pull f) = (g.duo h).pull f by rfl,
    mass_pull hf, mass_pull hf, mass_pull hf]
  exact s

variable {I : Type} {u : Ultrafilter I} {κ}
  (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ)

theorem Covers.blur_eq (le : g.Covers h)
    (room : ∀ᶠ i in u, Cardinal.mk X ≤ κ i)
    (eq : g.mass = h.mass) (fin : h.mass ≠ ⊤) :
    g.blur T = h.blur T := by
  have l : g.blur T ≤ h.blur T :=
    iInf_mono fun d ↦ T.submodule_mono (.of_forall fun _ ↦ le d)
  let f := (g.blur T).mapQ (h.blur T) LinearMap.id l
  have surj : Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := (h.blur T).mkQ_surjective x
    exact ⟨(g.blur T).mkQ a, rfl⟩
  have ker : ⊥ = f.ker := by
    apply (g.stone T room).eq_of_length_le T.target.compact_zero (by simp) bot_le
    rw [T.target.length_bot]
    have k : T.target.length (h.Sight T) + T.target.length f.ker =
        T.target.length (g.Sight T) := T.target.length_surjective f surj
    rw [g.length T room, h.length T room, eq] at k
    rw [← ENNReal.add_le_add_iff_left fin, k, add_zero]
  refine l.antisymm fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mp ?_
  exact LinearMap.ker_eq_bot.mp ker.symm
    (((Submodule.Quotient.mk_eq_zero _).mpr hx).trans (map_zero f).symm)

theorem Same.blur_eq (s : g.Same h)
    (room : ∀ᶠ i in u, Cardinal.mk X ≤ κ i)
    (fin : g.mass ≠ ⊤) :
    g.blur T = h.blur T :=
  ((duo_left g h).blur_eq T room s.1.symm fin).symm.trans
    ((duo_right g h).blur_eq T room s.2.symm (by rwa [s.2, ← s.1]))

theorem cofinal_le
    (same : ∀ᶠ d in atTop, g.ker d ≤ h.ker d) :
    g.blur T ≤ h.blur T := by
  apply le_iInf
  intro d
  obtain ⟨e, le, hh⟩ := ((eventually_ge_atTop d).and same).exists
  exact iInf_le_of_le e (T.submodule_mono (.of_forall fun _ ↦ hh.trans (h.anti le)))

theorem cofinal_blur
    (same : ∀ᶠ d in atTop, g.ker d = h.ker d) :
    g.blur T = h.blur T :=
  (cofinal_le T (same.mono fun _ e ↦ e.le)).antisymm
    (cofinal_le T (same.mono fun _ e ↦ e.ge))

end Gaze

variable {g h : Gaze E X} {Δ I : Type} {s : I → Scroll E}
  {l : Filter I} {f : Ray X Δ s}

/-- Projection that leads for each observer separately leads for the
joint observation. -/
theorem Leads.duo (a : Leads g l s f) (b : Leads h l s f) :
    Leads (g.duo h) l s f := by
  intro d ε he
  filter_upwards [a d _ (half_pos he), b d _ (half_pos he)] with i a b
  have joint :
      ((g.duo h).batch Δ).ker d = (g.batch Δ).ker d ⊓ (h.batch Δ).ker d := by
    ext x
    simp_rw [Submodule.mem_inf, Gaze.batch_mem, Gaze.duo_mem, forall_and]
  rw [joint, Submodule.coe_inf]
  refine ((E.stable_submodule _).h_inter _ _).trans ?_
  refine (add_le_add a ((E.h_mono Set.inter_subset_left Set.Subset.rfl).trans b)).trans ?_
  rw [← ENNReal.coe_add, add_halves]

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
