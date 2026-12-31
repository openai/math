module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PlaneAt

/-! # Local barrier combinators -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {p v : Pt} {T T' : (Pt → ℝ) → Prop} {P Q' : Pt → Prop} {D : Set Pt}

public lemma Protected.imp (h : Protected D p T)
    (h' : ∀ φ, DifferentiableAt ℝ φ p → T φ → T' φ) : Protected D p T' := by
  obtain ⟨b, v, loc, ok⟩ := h
  refine ⟨b, v, loc, fun φ hφ => ?_⟩
  obtain ⟨d, l, o⟩ := ok φ hφ
  exact ⟨d, l, fun e => ⟨(o e).1, h' _ d (o e).2⟩⟩

/-- Can guarantee P locally by barriers with inward direction v and test T. -/
@[expose] public def Shield (p v : Pt) (T : (Pt → ℝ) → Prop) (P : Pt → Prop) : Prop :=
  ∃ barriers : List (Pt → ℝ),
    (∀ᶠ q in 𝓝 p, (∀ φ ∈ barriers, φ q ≤ 0) → P q) ∧
    ∀ φ ∈ barriers, DifferentiableAt ℝ φ p ∧ φ p ≤ 0 ∧
      (φ p = 0 → fderiv ℝ φ p v < 0 ∧ T φ)

public lemma Protected.of_shield (v : Pt) (h : Shield p v T (fun q => q ∈ D)) :
    Protected D p T :=
  h.elim fun b hb => ⟨b, v, hb⟩

namespace Shield
public section

lemma mono_local (h : Shield p v T P) (sub : ∀ᶠ q in 𝓝 p, P q → Q' q) :
    Shield p v T Q' := by
  obtain ⟨b, hb, t⟩ := h
  exact ⟨b, hb.mp (sub.mono fun _ s r e => s (r e)), t⟩

lemma mono (h : Shield p v T P) (sub : ∀ q, P q → Q' q) : Shield p v T Q' :=
  h.mono_local (.of_forall sub)

lemma of_eventually (h : ∀ᶠ q in 𝓝 p, P q) : Shield p v T P :=
  ⟨[], h.mono fun _ e _ => e, by simp⟩

lemma spin_ne (hu : p.u ≠ 0) : Shield p v T (fun q => q.u ≠ 0) :=
  of_eventually (continuousAt_snd.eventually_ne hu)

lemma and (h : Shield p v T P) (k : Shield p v T Q') : Shield p v T (fun q => P q ∧ Q' q) := by
  obtain ⟨b, hb, t⟩ := h
  obtain ⟨c, hc, s⟩ := k
  refine ⟨b ++ c, ?_, fun φ hφ => (List.mem_append.mp hφ).elim (t φ) (s φ)⟩
  filter_upwards [hb, hc] with q h k e
  exact ⟨h fun φ hφ => e _ (List.mem_append.mpr (.inl hφ)),
    k fun φ hφ => e _ (List.mem_append.mpr (.inr hφ))⟩

lemma barrier {φ : Pt → ℝ}
    (hd : DifferentiableAt ℝ φ p) (hle : φ p ≤ 0)
    (test : φ p = 0 → fderiv ℝ φ p v < 0 ∧ T φ) :
    Shield p v T (fun q => φ q ≤ 0) := by
  exact ⟨[φ], .of_forall (fun _ h => h _ (by simp)), by
    simpa only [List.mem_singleton, forall_eq] using And.intro hd ⟨hle, test⟩⟩

/-- Planar barrier, with test given its plane coefficients. -/
lemma plane_le {f g : Pt → ℝ} {a b : ℝ}
    (h : PlaneAt (fun q => f q - g q) p a b)
    (hle : f p ≤ g p)
    (dir : f p = g p → a * v.v + b * v.w < 0)
    (test : f p = g p → ∀ φ, PlaneAt φ p a b → T φ) :
    Shield p v T (fun q => f q ≤ g q) := by
  refine (barrier h.diff (sub_nonpos.mpr hle) ?_).mono (fun _ => sub_nonpos.mp)
  intro e
  rw [h.fd]
  exact ⟨dir (sub_eq_zero.mp e), test (sub_eq_zero.mp e) _ h⟩

end
end Shield

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
