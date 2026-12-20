module
public import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic

/-!
# Increasing fans on sheets

Dualization. Label-grid direct decompositions.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OrderDual Finset

variable {Λ Λ' ι : Type*} {a b : ℝ} {w : ι → ℝ} {C : Sheet}

section
variable [BackAPI] {X : C.Ob} {P : Λ → ℝ → C.Cut} {Q : Λ' → ℝ → C.Cut}

/-- Duality as a lattice map on the full interval. -/
theorem Sheet.Ob.latMapOn_perp (X : C.Ob) :
    LatMapOn ⊥ X.full (toDual X.back.full) ⊤ X.perp :=
  ⟨X.perp_bot, X.perp_full, fun _ _ => X.perp_inf .., fun _ _ => X.perp_sup ..⟩

theorem IsFan.perp (h : IsFan ⊥ X.full a P) :
    IsDFan X.back.full a (fun g t => X.perp (P g t)) :=
  h.map X.latMapOn_perp (fun _ _ => rfl)

theorem CompatibleFans.perp (h : CompatibleFans ⊥ X.full a b P Q) :
    CompatibleDFans X.back.full a b (fun g t => X.perp (P g t)) (fun g t => X.perp (Q g t)) :=
  h.map X.latMapOn_perp (fun _ _ => rfl) (fun _ _ => rfl)

theorem IsFanFam.perp {S : Set ι} {F : ι → Λ → ℝ → C.Cut}
    (h : IsFanFam ⊥ X.full S w F) :
    IsDFanFam X.back.full S w (fun i g t => X.perp (F i g t)) :=
  h.map X.latMapOn_perp (fun _ _ _ _ => rfl)
end

variable {L : Type*} [Lattice L] [OrderBot L] {hi : L}

theorem IsDFan.indep {P : Λ → ℝ → L} (h : IsDFan hi a P) {s : Finset Λ} {d : Λ → ℝ}
    (hd : ∀ i ∈ s, 0 ≤ d i) (ht : s.sum d ≤ a) :
    s.SupIndep (fun i => P i (d i)) := by
  classical
  rw [supIndep_iff_disjoint_erase]
  intro i hi
  exact h.disjoint (notMem_erase _ _) (hd i hi)
    (fun j hj => hd j (mem_of_mem_erase hj)) ((s.add_sum_erase d hi).trans_le ht)

namespace IsDFanFam
variable [IsModularLattice L]

theorem compl {S : Set ι} {F : ι → Λ → ℝ → L} (h : IsDFanFam hi S w F)
    {s : Finset ι} (hs : ↑s ⊆ S) {X Y : ι → L}
    (hp : ∀ i ∈ s, DFanPair (w i) (F i) (X i) (Y i)) :
    IsComplOn ⊥ hi (fmeet hi s X) (s.sup Y) := by
  rw [← fjoin_bot]
  exact (h.dual.compl (X := toDual ∘ X) (Y := toDual ∘ Y) hs hp).dual

variable [Fintype Λ] {d : ι → Λ → ℝ}

section
variable {F : ι → Λ → ℝ → L} (h : IsDFanFam hi Set.univ w F)
  (hd : ∀ i g, 0 ≤ d i g) (ht : ∀ i, ∑ g, d i g = w i)
include h hd ht

theorem cover_grid [Nonempty Λ] (s : Finset ι) {x : L}
    (he : ∀ g : ι → Λ, fmeet hi s (fun i => F i (g i) (d i (g i))) ≤ x) :
    hi ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact he (fun _ => Classical.ofNonempty)
  | @insert i s hi' ih =>
    apply ih
    intro g
    have hmem := Set.mem_univ i
    have hb := h.fan hmem
    rw [← hb.lower_cover (h.rect_stable hmem hb.stable_hi (Set.subset_univ _) hi'
      g (fun j => d j (g j))) (fun j _ => hd i j) (ht i).ge]
    refine Finset.sup_le fun k _ => ?_
    have hx := he (Function.update g i k)
    have htail : ∀ j ∈ s, Function.update g i k j = g j :=
      fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi') k g
    rw [fmeet_insert, Function.update_self] at hx
    rw [inf_comm]
    exact le_trans (inf_le_inf_left _ (fmeet_congr (fun j hj => by rw [htail j hj])).le) hx

theorem indep_grid [Fintype ι] [Fintype (ι → Λ)] :
    univ.SupIndep (fun g : ι → Λ => fmeet hi univ (fun i => F i (g i) (d i (g i)))) := by
  classical
  rw [supIndep_iff_disjoint_erase]
  intro g _
  let Y (i) := (univ.erase (g i)).sup (fun j => F i j (d i j))
  have hp (i) : DFanPair (w i) (F i) (F i (g i) (d i (g i))) (Y i) :=
    (h.fan (Set.mem_univ i)).pair_one (notMem_erase _ _) (hd i _) (fun j _ => hd i j)
      ((univ.add_sum_erase (d i) (mem_univ _)).trans (ht i))
  refine (disjoint_iff.mpr (h.compl (Set.subset_univ _) (fun i _ => hp i)).inf).mono_right ?_
  refine Finset.sup_le fun k hk => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (ne_of_mem_erase hk)
  refine (fmeet_le _ _ (mem_univ i)).trans (le_trans ?_ (le_sup (mem_univ i)))
  exact le_sup (f := fun j => F i j (d i j)) (mem_erase.mpr ⟨hi,mem_univ _⟩)
end

variable [Nonempty Λ] [Fintype ι] [Fintype (ι → Λ)] {X : C.Ob}

theorem direct_grid {F : ι → Λ → ℝ → C.Cut}
    (h : IsDFanFam X.full Set.univ w F)
    (hd : ∀ i g, 0 ≤ d i g) (ht : ∀ i, ∑ g, d i g = w i) :
    Direct X (fun g : ι → Λ => fmeet X.full univ (fun i => F i (g i) (d i (g i)))) :=
  ⟨h.indep_grid hd ht, le_antisymm
    (Finset.sup_le fun _ _ => fmeet_le_self ..)
    (h.cover_grid hd ht univ (fun g => le_sup
      (f := fun g => fmeet X.full univ (fun i => F i (g i) (d i (g i)))) (mem_univ g)))⟩

/-- Uniform grid using a nonempty finite label type injected into the label set. -/
theorem direct_uniform {F : ι → Λ' → ℝ → C.Cut}
    (h : IsDFanFam X.full Set.univ w F)
    (f : Λ → Λ') (hf : Function.Injective f) :
    Direct X (fun g : ι → Λ =>
      fmeet X.full univ (fun i => F i (f (g i)) (w i / Fintype.card Λ))) := by
  have hc : 0 < (Fintype.card Λ : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (h.comp (fun _ => f) (fun _ _ => hf)).direct_grid
    (d := fun i _ => w i / Fintype.card Λ)
    (fun i _ => div_nonneg (h.fan (Set.mem_univ i)).pos.le hc.le)
    (fun i => by simp [mul_div_cancel₀ _ hc.ne'])

end IsDFanFam
end OAI.NumberTheory.BSD.RADCOM
