module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Flat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux

-- internal

/-!
# Flatness and microsupport lemmas

Since expansions gain order at each step, the exact symbolic operations preserve
microsupport, in a very strong pointwise sense. At a point where one input jet is rapidly
decreasing, all expansion terms are also rapidly decreasing; then the same holds for
the output, by comparing with increasingly deep expansions.

No hypotheses at neighboring points besides global symbol bounds. "Point" means
a test sequence in phase space; "rapid" refers to the scale `L` and allows gauge losses.
Here we use symbols with unit amplitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan

set_option autoImplicit false

public section
noncomputable section

open Torus
open RuleAux Gauge -- internal

open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

variable {P : Plan d} {m n : ℝ} {z : ℋ (X d × X d)}
open Filter Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℋ (Symb d E)}

lemma Flat.val (ha : P.Flat a z) (m : ℝ) :
    P.g.Dom (a z) (P.L z.2 ^ m) := /-impl-/
  (ha m).val

lemma Flat.zero : P.Flat (0 : ℋ (Symb d E)) z := /-impl-/
  fun _ => Sym.zero

lemma Flat.congr (ha : P.Flat a z) (h : Ev (a =ᶠ[𝓝 z] b)) : P.Flat b z := /-impl-/
  fun m => (ha m).congr (h.mono fun h => h.symm)

lemma Flat.of_zero (h : Ev (a =ᶠ[𝓝 z] 0)) : P.Flat a z := /-impl-/
  Flat.zero.congr (h.mono fun h => h.symm)

lemma Flat.add (ha : P.Flat a z) (hb : P.Flat b z) : P.Flat (a + b) z := /-impl-/
  fun m => (ha m).add (hb m)

lemma Flat.sub (ha : P.Flat a z) (hb : P.Flat b z) : P.Flat (a - b) z := /-impl-/
  fun m => (ha m).sub (hb m)

lemma Flat.pds (ha : P.Flat a z) (w : List (Letter d)) : P.Flat (pds w a) z := /-impl-/ by
  intro p
  refine ((ha (p - P.deg w)).pds w le_top).mono (Dom.refl.congr_right ?_)
  evt [P.L_pos z.2] with h
  rw [P.prod_cap h, ← Real.rpow_add h, sub_add_cancel]

lemma Flat.pd (ha : P.Flat a z) (i : Letter d) : P.Flat (pd i a) z := /-impl-/
  ha.pds [i]

/-- Rapid decay of all derivatives at the point (with regularity). -/
lemma flat_iff : P.Flat a z ↔ UCAt ⊤ a z ∧
    ∀ (w : List (Letter d)) (m : ℝ), P.g.Dom (pds w a z) (P.L z.2 ^ m) := /-impl-/ by
  refine ⟨fun h => ⟨(h 0).uc, fun w => (h.pds w).val⟩,
    fun h m => ⟨h.1, fun w _ _ => ?_⟩⟩
  refine (h.2 w (m + P.deg w)).congr_right ?_
  evt [P.L_pos z.2] with h
  rw [P.prod_cap h, Real.rpow_add h]

lemma Flat.map (ha : P.Flat a z) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) :
    P.Flat (fun z => L (a z)) z := /-impl-/
  fun m => (ha m).clm L

-- begin internal

private lemma sum_flat {ι : Type} (u : Finset ι) {f : ℋ (ι → Symb d E)}
    (h : ∀ i, P.Flat (f i) z) :
    P.Flat (∑ i ∈ u, f i) z := by
  intro m
  refine (Sym.sum u (fun i _ => h i m)).congr ?_
  exact Ev.all (funext fun _ => Finset.sum_apply ..).eventuallyEq

private lemma jet_one (ha : P.S m 1 a) :
    P.g.Sym ⊤ a z (P.cap z.2) (P.L z.2 ^ m) := by
  simpa only [one_mul] using ha.jet z

/-- If all terms are flat, use a sufficiently deep expansion to prove flatness. -/
private lemma via_expansion (f : ℋ (ℕ → Symb d E))
    (h : ∀ N : ℕ, P.S (m - N * P.gain) 1 (a - ∑ j ∈ Finset.range N, f j))
    (hf : ∀ j, P.Flat (f j) z) : P.Flat a z := by
  intro p
  obtain ⟨N, hN⟩ := exists_nat_gt ((m - p) / P.gain)
  rw [div_lt_iff₀ P.gain_pos] at hN
  have low : m - N * P.gain ≤ p := by linarith only [hN]
  simpa only [Pi.sub_apply, sub_add_cancel] using
    (jet_one ((h N).order low)).add (sum_flat (Finset.range N) hf p)

-- end internal

lemma flat_all_iff (h : Ev (∀ ξ, Per fun x => a (x, ξ))) :
    (∀ z : ℋ (X d × X d), P.Flat a z) ↔ ∀ m : ℝ, P.S m 1 a := /-impl-/ by
  exact ⟨fun ha m => ⟨h, fun z => by simpa using ha z m⟩,
    fun ha z m => by simpa using (ha m).jet z⟩

end

section
variable {a b : ℋ (Symb d)}

-- begin internal

private lemma mul_flat (h : P.Flat a z) (hb : P.S n 1 b) : P.Flat (a * b) z := by
  intro p
  refine ((h (p - n)).mul (jet_one hb)).mono (Dom.refl.congr_right ?_)
  evt [P.L_pos z.2] with h
  rw [← Real.rpow_add h, sub_add_cancel]

private lemma smul_flat (c : ℂ) (h : P.Flat a z) : P.Flat (c • a) z :=
  h.map (.lsmul ℝ ℂ c)

private lemma comp_flat (ha : P.S m 1 a) (hb : P.S n 1 b) (τ : ℝ)
    (h : P.Flat a z ∨ P.Flat b z) : P.Flat (comp τ a b) z := by
  refine via_expansion (fun j => compTerm τ j a b) (m := m + n)
    (fun N => by simpa only [one_mul] using! ha.compRem hb τ N) (fun j => ?_)
  induction j generalizing a b m n with
  | zero =>
    change P.Flat (a * b) z
    rcases h with h | h
    · exact mul_flat h hb
    · simpa only [mul_comm] using mul_flat h ha
  | succ j ih =>
    simp only [compTerm]
    refine smul_flat _ (Flat.sub (smul_flat _ (sum_flat _ fun i => ?_))
      (smul_flat _ (sum_flat _ fun i => ?_)))
    · exact ih (ha.dv i) (hb.dx i) (h.imp (·.pd (.inr i)) (·.pd (.inl i)))
    · exact ih (ha.dx i) (hb.dv i) (h.imp (·.pd (.inl i)) (·.pd (.inr i)))

-- end internal

lemma S.comp_flat_left (ha : P.S m 1 a) (hb : P.S n 1 b) (τ : ℝ)
    (h : P.Flat a z) : P.Flat (PDO.comp τ a b) z := /-impl-/
  comp_flat ha hb τ (.inl h)

lemma S.comp_flat_right (ha : P.S m 1 a) (hb : P.S n 1 b) (τ : ℝ)
    (h : P.Flat b z) : P.Flat (PDO.comp τ a b) z := /-impl-/
  comp_flat ha hb τ (.inr h)

lemma S.rebase_flat (ha : P.S m 1 a) (τ : ℝ)
    (h : P.Flat a z) : P.Flat (PDO.rebase τ a) z := /-impl-/ by
  refine via_expansion (fun j => PDO.rebaseTerm τ j a) (fun N => ha.rebaseRem τ N) (fun j => ?_)
  clear ha
  induction j generalizing a with
  | zero => exact h
  | succ j ih =>
    simp only [PDO.rebaseTerm]
    exact smul_flat _ (sum_flat _ fun i => ih ((h.pd (.inl i)).pd (.inr i)))

/-- Microsupport independent of quantization convention. -/
lemma S.rebase_flat_iff (ha : P.S m 1 a) (τ : ℝ) :
    P.Flat (PDO.rebase τ a) z ↔ P.Flat a z := /-impl-/ by
  refine ⟨fun h => ((ha.rebase τ).rebase_flat (-τ) h).congr ?_, ha.rebase_flat τ⟩
  evt [ha.rebase_rebase (-τ) τ, ha.rebase_zero] with h g
  rw [neg_add_cancel, g] at h
  exact h.eventuallyEq

end

section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
variable {a : ℋ (Symb d (Matrix ι κ ℂ))} {b : ℋ (Symb d (Matrix κ ν ℂ))}

lemma Flat.entry (ha : P.Flat a z) (i : ι) (j : κ) :
    P.Flat (entry a i j) z := /-impl-/
  ha.map (getM i j)

lemma Flat.of_entry (h : ∀ i j, P.Flat (PDO.entry a i j) z) : P.Flat a z := /-impl-/ by
  refine (sum_flat Finset.univ fun i => sum_flat Finset.univ fun j =>
    (h i j).map (putM i j)).congr ?_
  exact Ev.all (funext fun z => by simpa only [Finset.sum_apply] using! sum_putM (a z)).eventuallyEq

-- begin internal

private lemma compM_flat (ha : P.S m 1 a) (hb : P.S n 1 b) (τ : ℝ)
    (h : P.Flat a z ∨ P.Flat b z) : P.Flat (compM τ a b) z := by
  refine Flat.of_entry fun i k => ?_
  refine (sum_flat Finset.univ fun j =>
    comp_flat (ha.entry i j) (hb.entry j k) τ (h.imp (·.entry i j) (·.entry j k))).congr ?_
  exact Ev.all (funext fun _ => Finset.sum_apply ..).eventuallyEq

-- end internal

lemma S.compM_flat_left (ha : P.S m 1 a) (hb : P.S n 1 b) (τ : ℝ)
    (h : P.Flat a z) : P.Flat (PDO.compM τ a b) z := /-impl-/
  compM_flat ha hb τ (.inl h)

lemma S.compM_flat_right (ha : P.S m 1 a) (hb : P.S n 1 b) (τ : ℝ)
    (h : P.Flat b z) : P.Flat (PDO.compM τ a b) z := /-impl-/
  compM_flat ha hb τ (.inr h)

lemma S.rebaseM_flat (ha : P.S m 1 a) (τ : ℝ)
    (h : P.Flat a z) : P.Flat (PDO.rebaseM τ a) z := /-impl-/
  Flat.of_entry fun i j => (ha.entry i j).rebase_flat τ (h.entry i j)

lemma S.rebaseM_flat_iff (ha : P.S m 1 a) (τ : ℝ) :
    P.Flat (PDO.rebaseM τ a) z ↔ P.Flat a z := /-impl-/ by
  exact ⟨fun h => Flat.of_entry fun i j => ((ha.entry i j).rebase_flat_iff τ).mp (h.entry i j),
    ha.rebaseM_flat τ⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
