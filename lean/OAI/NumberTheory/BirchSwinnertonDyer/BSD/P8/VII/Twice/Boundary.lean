module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR.Grain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice

open BSDSpec.P8.VII (InTower)

structure Layer (F : Type) [Field F] [NumberField F] where
  inTower : InTower F
  dim : Module.finrank ℚ F = 2
  t : F
  sq : t ^ 2 = 41
  τ : Gal(F/ℚ)
  conj : τ t = -t

namespace Layer

variable {F : Type} [Field F] [NumberField F] (w : Layer F)

theorem t_ne : w.t ≠ 0 := by
  intro h
  have := w.sq
  rw [h] at this
  norm_num at this

private theorem τ_ne {τ : Gal(F/ℚ)} (h : τ w.t = -w.t) : τ ≠ 1 := by
  intro e
  apply w.t_ne
  rw [e] at h
  change w.t = -w.t at h
  linear_combination h / 2

variable [IsGalois ℚ F]

private theorem unique {τ : Gal(F/ℚ)} (e : τ ≠ 1) : τ = w.τ := by
  have u := (Nat.card_eq_two_iff' (1 : Gal(F/ℚ))).mp
    ((IsGalois.card_aut_eq_finrank ℚ F).trans w.dim)
  exact u.unique e (w.τ_ne w.conj)

theorem rational {a : F} (h : w.τ a = a) : a ∈ (algebraMap ℚ F).range := by
  apply (IsGalois.mem_bot_iff_fixed (F := ℚ) _).mpr
  intro σ
  by_cases e : σ = 1
  · subst σ; rfl
  · rwa [w.unique e]

theorem exists_model {x : J.pts F} (h : w.τ • x = x ∨ w.τ • x = -x) :
    ∃ k, Model x k ∧ Prim k := by
  refine Model.exists_prim x fun i => w.rational ?_
  have e : κ (w.τ • x) = κ x := h.elim (congrArg _) (fun a => by rw [a, κ_neg])
  exact congrFun ((κ_map w.τ.toAlgHom.toRingHom w.τ.toAlgHom.comp_algebraMap x).symm.trans e) i

include w

omit [IsGalois ℚ F] in
theorem stable (x : J.pts F) (k) (m : Model x k) (p : Prim k) : Prim (δ k) :=
  DVR.stable_inTower w.inTower x k m p

theorem boundary {x : J.pts F} {k} (m : Model x k) (p : Prim k) (h : w.τ • x = -x) :
    ∀ i, i ≠ 3 → 41 ∣ k i :=
  DVR.boundary41 w.t w.sq x k m p fun _ e => by rwa [w.unique (w.τ_ne e)]

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice
