module

import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Split
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Optic

/-!
# Penumbra

Given a thin tower X and submodule N of X.L (not necessarily p-local!),
we assign to N a compact submodule of the scan. Roughly, see in the
penumbra whatever arrives along a thin tower landing rationally in N.
This construction is particularly simple for inverse images.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Tower Function
open scoped ENNReal

variable {P : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  (T : Point.Transfer (fun _ => P) U α μ) (k : Ω → ℕ)
  {p : ℕ} {X Y : Tower P.R}

namespace Penumbra

def raw (hx : X.Thin p) (M : Submodule P.R (X.L p)) :
    Submodule T.target.R (scan T k X) where
  carrier := {x | ∃ (Y : Tower P.R) (f : Y ⟶t X), Y.Thin p ∧
             (∀ a, f.L p a ∈ M) ∧ x ∈ (scanned T k f).range}
  zero_mem' :=
    ⟨X, 0, hx, by simp, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro r x ⟨_, f, h, hf, hx⟩
    exact ⟨_, f, h, hf, (scanned T k f).range.smul_mem r hx⟩
  add_mem' := by
    rintro _ _ ⟨Y, f, h, hf, y, rfl⟩ ⟨Z, g, k', hg, z, rfl⟩
    obtain ⟨w, rfl, rfl⟩ := scan_pair T k y z
    refine ⟨Y.prod Z, f.comp (fst Y Z) + g.comp (snd Y Z), h.prod k', fun a => ?_, w, ?_⟩
    · rw [Hom.add_L, Hom.comp_L, Hom.comp_L]
      exact M.add_mem (hf _) (hg _)
    · rw [scan_add, scan_comp, scan_comp]
      rfl

variable (hx : X.Thin p) (hy : Y.Thin p)

private lemma raw_top : raw T k hx ⊤ = ⊤ := by
  refine top_unique (fun x _ => ⟨_, Hom.id X, hx, fun _ => trivial, x, ?_⟩)
  rw [scan_id]
  rfl

private lemma raw_mono : Monotone (raw T k hx) := by
  rintro _ _ h _ ⟨_, f, hx, hf, r⟩
  exact ⟨_, f, hx, fun _ => h (hf _), r⟩

variable {T k} [Fact p.Prime] (d : Optic p T k)
include d

private lemma raw_inf (M N) :
    raw T k hx (M ⊓ N) = raw T k hx M ⊓ raw T k hx N := by
  refine le_antisymm ((raw_mono T k hx).map_inf_le _ _) ?_
  rintro _ ⟨⟨_, f, h, hf, x, rfl⟩, ⟨_, g, k', hg, y, e⟩⟩
  obtain ⟨W, i, j, w, hw, rfl, _, he⟩ := d.clasp h k' hx f g x y e.symm
  refine ⟨_, f.comp i, hw, fun a => ?_, w, ?_⟩
  · rw [Hom.comp_L, LinearMap.comp_apply]
    exact ⟨hf _, he a ▸ hg _⟩
  · rw [scan_comp]
    rfl

private lemma raw_comap (f : X ⟶t Y) (N : Submodule P.R (Y.L p)) :
    raw T k hx (N.comap (f.L p)) = (raw T k hy N).comap (scanned T k f) := by
  apply le_antisymm
  · rintro _ ⟨_, g, h, hg, y, rfl⟩
    exact ⟨_, f.comp g, h, fun a => by rw [Hom.comp_L]; exact hg a, y, by rw [scan_comp]; rfl⟩
  · rintro x ⟨_, g, h, hg, y, e⟩
    obtain ⟨_, i, j, w, hw, rfl, _, he⟩ := d.clasp hx h hy f g x y e.symm
    refine ⟨_, i, hw, fun a => ?_, w, rfl⟩
    rw [Submodule.mem_comap, he]
    exact hg _

private lemma raw_bot : raw T k hx ⊥ = ⊥ := by
  apply bot_unique
  rintro _ ⟨Z, f, h, hf, y, rfl⟩
  have eq (n) : f.f n ∘ₗ Z.π n = 0 := by
    refine LinearMap.ext fun a => ?_
    change X.π n (f.lim a) = 0
    have z : f.lim a = 0 := hx.budget.inc_injective (by
      rw [← Hom.L_inc, map_zero]
      exact hf _)
    rw [z, map_zero]
  obtain ⟨z, rfl⟩ := d.surjective h y
  unfold scanned
  rw [← LinearMap.comp_apply, ← lin_comp, funext (fun i => eq (k i)), lin_zero]
  rfl

end Penumbra

namespace Optic

open Penumbra

variable (hx : X.Thin p) (hy : Y.Thin p)

def penumbra (M : Submodule P.R (X.L p)) : Submodule T.target.R (scan T k X) :=
  T.target.close (raw T k hx M)

lemma penumbra_mono : Monotone (penumbra T k hx) :=
  fun _ _ h => T.target.close_mono (raw_mono T k hx h)

lemma penumbra_top : penumbra T k hx ⊤ = ⊤ := by
  rw [penumbra, raw_top]
  exact top_unique (T.target.le_close _)

variable {T k} [Fact p.Prime] (d : Optic p T k)
include d

lemma penumbra_comap (f : X ⟶t Y) (N : Submodule P.R (Y.L p)) :
    penumbra T k hx (N.comap (f.L p)) = (penumbra T k hy N).comap (scanned T k f) := by
  rw [penumbra, penumbra, raw_comap hx hy d, T.target.close_comap]

lemma penumbra_inf (M N) :
    penumbra T k hx (M ⊓ N) = penumbra T k hx M ⊓ penumbra T k hx N := by
  rw [penumbra, penumbra, penumbra, raw_inf hx d, T.target.close_inf]

lemma penumbra_bot : penumbra T k hx ⊥ = ⊥ := by
  rw [penumbra, raw_bot hx d]
  exact (d.stone hx).close_eq T.target.compact_zero

lemma penumbra_iInf {I : Type} [Finite I] (M : I → Submodule P.R (X.L p)) :
    penumbra T k hx (⨅ i, M i) = ⨅ i, penumbra T k hx (M i) := by
  classical
  cases nonempty_fintype I
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, penumbra_top]
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, d.penumbra_inf, ih]

include hy in
lemma penumbra_ker (f : X ⟶t Y) :
    penumbra T k hx (f.L p).ker = (scanned T k f).ker := by
  rw [LinearMap.ker, LinearMap.ker, d.penumbra_comap hx hy, d.penumbra_bot]

lemma penumbra_stone (M) : T.target.Stone (penumbra T k hx M) :=
  (d.stone hx).submodule ((d.stone hx).compact_close
    (ne_top_of_le_ne_top (d.finite hx) (T.target.length_submodule_le _)))

omit [Fact p.Prime] in
lemma penumbra_le (M) (N : Submodule T.target.R (scan T k X))
    (hc : T.target.Compact (N : Set (scan T k X)))
    (h : ∀ {Y : Tower P.R}, Y.Thin p → ∀ f : Y ⟶t X,
        (∀ a, f.L p a ∈ M) → (scanned T k f).range ≤ N) :
    penumbra T k hx M ≤ N := by
  apply (d.stone hx).close_min hc
  rintro x ⟨_, _, hy, f, hx⟩
  exact h hy _ f hx

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
