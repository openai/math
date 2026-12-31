module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Linear

/-! # Tame preservation -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)


variable {A B} {f : X →ₗ[E.R] Y}

lemma Lip.tame (h : A.Lip B f) {x} (hx : x ∈ (A.cloud T).tame) :
    A.map B T f x ∈ (B.cloud T).tame := by
  intro c hc
  obtain ⟨d,hd,hc⟩ := exists_between (ENNReal.half_pos hc.ne')
  obtain ⟨r,hr⟩ := hx d hd
  obtain ⟨K,hK,b⟩ := h d.toReal (ENNReal.toReal_pos hd.ne' (ne_top_of_lt hc))
  have g := b.cloud T (by positivity) h le_rfl r r.coe_nonneg
  rw [ENNReal.ofReal_toReal (ne_top_of_lt hc),Real.toNNReal_coe] at g
  refine ⟨((B.C:ℝ)^2*K*(A.C:ℝ)^4*r).toNNReal, ?_⟩
  have p := (T.target.stable_orbit x).h_triangle
  unfold ACloud.fee at hr
  rw [← T.target.h_orbit] at hr
  have v := (p _ _).trans ((add_le_add (hr.trans hc.le) (g.trans hc.le)).trans (ENNReal.add_halves _).le)
  rw [T.target.h_orbit] at v
  refine le_trans (T.target.valid.anti ?_) v
  intro m hm
  simpa only [mem_ofPred,mem_preimage,show A.map B T f (m • x) = m • _ from
    T.target.equivar_linearMap _ m x] using hm

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
