module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition

/-!
# Gap in the Hom inequality

For nonisomorphic semisimple reps, the self-pairing of their difference
is strictly positive; in equal dimensions it's at least two. This would
follow by counting multiplicities of each irreducible; here we give a
direct cancellation proof.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Representation Representation
open scoped RepNotation
variable {G : Type} [Group G]

/-- Shared nonzero summand from an element of Hom. -/
private lemma joint {V W : Rho G} (h : V.Semisimple) (h' : W.Semisimple)
    (hn : 0 < V.homDim W) :
    ∃ A B C : Rho G, A.Semisimple ∧ B.Semisimple ∧
      V.Iso (A.prod C) ∧ W.Iso (B.prod C) ∧ A.dim < V.dim := by
  have : Nontrivial (V.ρ →ᵣ W.ρ) := Module.nontrivial_of_finrank_pos hn
  obtain ⟨f, hf⟩ := exists_ne (0 : V.ρ →ᵣ W.ρ)
  obtain ⟨P, hp⟩ := h.complement f.ker
  obtain ⟨Q, hq⟩ := h'.complement f.range
  let e₁ := f.ker.split P hp
  let e₂ := Q.split f.range hq.symm
  have e : (V.sub P).Iso (W.sub f.range) := f.nonempty_range_equiv P hp
  refine ⟨_, _, _, h.sub f.ker, h'.sub Q, Iso.trans ⟨e₁.symm⟩ ((Iso.refl _).prod e), ⟨e₂.symm⟩, ?_⟩
  apply Submodule.finrank_lt
  intro he
  exact hf (DFunLike.ext _ _ fun x => show x ∈ f.ker.toSubmodule by rw [he]; trivial)

private lemma iso_zero {V W : Rho G} (h : V.dim = 0) (h' : W.dim = 0) : V.Iso W := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  have : Subsingleton W := Module.finrank_zero_iff.mp h'
  exact ⟨(0 : V.ρ →ᵣ W.ρ).ofBijective
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

private lemma gap_aux {V W : Rho G} (h : V.Semisimple) (h' : W.Semisimple) (hne : ¬ V.Iso W) :
    V.homDim W + W.homDim V + (if V.dim = W.dim then 2 else 1) ≤
      V.homDim V + W.homDim W := by
  induction hd : V.dim using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    subst n
    rcases Nat.eq_zero_or_pos (V.homDim W) with he|he
    · rw [h'.homDim_comm h, he]
      have pos (U : Rho G) : 0 < U.homDim U ↔ 0 < U.dim :=
        U.homDim_self_pos.trans Module.finrank_pos_iff.symm
      have hn : ¬ (V.dim = 0 ∧ W.dim = 0) := fun e => hne (iso_zero e.1 e.2)
      have := pos V
      have := pos W
      split <;> omega
    · obtain ⟨A,B,C,ha,hb,e,d,lt⟩ := joint h h' he
      have hn : ¬ A.Iso B := fun i => hne (e.trans ((i.prod (.refl _)).trans d.symm))
      rw [e.homDim_eq d, d.homDim_eq e, e.homDim_eq e, d.homDim_eq d, e.dim_eq, d.dim_eq]
      simp only [homDim_prod_left, homDim_prod_right, dim_prod, add_left_inj]
      have := ih _ lt ha hb hn rfl
      omega

variable (V W : Rho G)

theorem gap (hd : V.dim = W.dim) (hne : ¬ V.Iso W) (hV : V.Semisimple) (hW : W.Semisimple) :
    V.homDim W + W.homDim V + 2 ≤ V.homDim V + W.homDim W := by
  simpa [hd] using gap_aux hV hW hne

theorem two_mul_homDim_lt (hne : ¬ V.Iso W) (hV : V.Semisimple) (hW : W.Semisimple) :
    2 * V.homDim W < V.homDim V + W.homDim W := by
  have := gap_aux hV hW hne
  rw [hW.homDim_comm hV] at this
  split at this <;> omega

theorem iso_iff_homDim (hV : V.Semisimple) (hW : W.Semisimple) :
    V.Iso W ↔ 2 * V.homDim W = V.homDim V + W.homDim W := by
  refine ⟨fun e => ?_, fun he => by_contra fun hne => (two_mul_homDim_lt V W hne hV hW).ne he⟩
  rw [e.homDim_eq e, e.homDim_eq (.refl W), two_mul]

theorem two_mul_homDim_le (hV : V.Semisimple) (hW : W.Semisimple) :
    2 * V.homDim W ≤ V.homDim V + W.homDim W := by
  by_cases e : V.Iso W
  · exact ((iso_iff_homDim V W hV hW).mp e).le
  · exact (two_mul_homDim_lt V W e hV hW).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
