module

import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Split
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Descends

/-!
# Reflection of monomorphisms

A localized map between thin towers, with epi source, is injective
if its thermal descent is injective.
Proof: multiply to clear denominators and represent by a tower
homomorphism. Injectivity after scan forces kernel tower to scan to
zero, thus its tower limit is zero by rank computation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Tower Function
open scoped ENNReal

variable {P : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  (T : Point.Transfer (fun _ => P) U α μ) (k : Ω → ℕ)
  {p : ℕ} {X Y : Tower P.R}

namespace Optic

variable {T k} [Fact p.Prime] (d : Optic p T k)

include d

private lemma nothing (hx : X.Thin p) (h : Subsingleton (scan T k X)) (x : X.lim) : x = 0 := by
  have z := d.length hx
  have z' : X.slope p = 0 := by
    rw [T.target.length_subsingleton] at z
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp z.symm) (Rank.rank_nonneg ..)
  rw [Tower.slope, Rank.rank, div_eq_zero_iff, ENNReal.toReal_eq_zero_iff] at z'
  have q := (z'.resolve_right (Rank.log_pos p).ne').resolve_right hx.lat.fin
  have := (Rank.quotient_stone p hx.lat.stone).subsingleton_of_length_eq_zero q
  have i : Inverts p X.lim :=
    ⟨hx.budget.lim_mul_injective,
     fun y => (Rank.eq_zero_iff P _ _ y).mp (Subsingleton.elim _ _)⟩
  refine ext _ fun n => ?_
  rw [map_zero, hx.budget.π_eq_zero_iff]
  exact (i.pow n).surjective _

private lemma lim_zero_of_injective (hx : X.Thin p) (epi : X.Epi) (hy : Y.Thin p)
    (f : X ⟶t Y) (h : Injective (scanned T k f))
    (x : X.lim) (e : f.lim x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (f.lim_ker_exact x).mp e
  have z : Subsingleton (scan T k f.ker.obj) := by
    rw [← LinearMap.ker_eq_bot, scan_ker, LinearMap.range_eq_bot] at h
    exact ⟨fun a b => scan_incl T k f.ker (by rw [h]; rfl)⟩
  rw [d.nothing (hx.ker hy.stone f (f.ker_budget ⟨hx.budget, epi⟩ hy.budget)) z x, map_zero]

omit d [Fact p.Prime] in
private lemma physical (hx : X.Flat p) (hy : Y.Budget p)
    (F : X.lim →ₗ[P.R] Y.lim) : ∃ f : X ⟶t Y, f.lim = F := by
  have h n : ∃ j : X.X n →ₗ[P.R] Y.X n, ∀ x, j (X.π n x) = Y.π n (F x) := by
    have le : (X.π n).ker ≤ (Y.π n ∘ₗ F).ker := by
      intro x h
      obtain ⟨x, rfl⟩ := (hx.π_eq_zero_iff n x).mp h
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_nsmul, hy.π_eq_zero_iff]
      exact ⟨_, rfl⟩
    let e := (X.π n).quotKerEquivOfSurjective (hx.π_surjective n)
    refine ⟨(X.π n).ker.liftQ _ le ∘ₗ e.symm.toLinearMap, fun x => ?_⟩
    have eq : e ((X.π n).ker.mkQ x) = X.π n x := by
      simp [e, LinearMap.quotKerEquivOfSurjective]
    rw [← eq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  choose j eq using h
  have cj {m n} (le : m ≤ n) (x) : Y.down le (j n x) = j m (X.down le x) := by
    obtain ⟨x, rfl⟩ := hx.π_surjective n x
    rw [eq, down_π, down_π, eq]
  exact ⟨⟨j, @cj⟩, LinearMap.ext fun x => Tower.ext _ fun n => eq n x⟩

theorem injective (hx : X.Thin p) (epi : X.Epi) (hy : Y.Thin p)
    {f : X.L p →ₗ[P.R] Y.L p} {g : scan T k X →ₗ[T.target.R] scan T k Y}
    (hg : Descends T k f g) (inj : Injective g) :
    Injective f := by
  obtain ⟨a, F, l, r⟩ := hg
  obtain ⟨i, rfl⟩ := physical ⟨hx.budget, epi⟩ hy.budget F
  have eq z : scanned T k i z = p^a • g z := by
    obtain ⟨z, rfl⟩ := d.surjective hx z
    unfold scanned
    rw [← LinearMap.comp_apply, ← lin_comp]
    exact r z
  have inj' : Injective (scanned T k i) :=
    fun _ _ h => inj ((d.free hy a).1 ((eq _).symm.trans (h.trans (eq _))))
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x h
  obtain ⟨b, y, e⟩ := (X.lim.localizes p).surj x
  have z : y = 0 :=
    d.lim_zero_of_injective hx epi hy i inj' y (hy.budget.inc_injective (by
      rw [l, ← e, map_nsmul, h, smul_zero, smul_zero, map_zero]))
  apply ((X.lim.inverts_loc p).pow b).injective
  change p^b • x = p^b • (0 : X.L p)
  rw [e, z, map_zero, smul_zero]

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
