module

public import OAI.NumberTheory.BSD.C14.Tape.Walk
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Mean and values of a flag system

Good flag systems are uniformly simple and have common bounds and
normalized mean on all slots. We use `OAI.NumberTheory.ShaFiniteness.Levels` for explicit finite
lists of their scores.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}

variable {f : X.Flags} {u : X.Cuts} {σ s t : ℝ}

namespace OK

variable (ok : X.OK)
include ok

theorem core_pos (B : Box) : 0 < X.rho * B.m := mul_pos ok.pos B.m_pos

theorem rate_core (B : Box) : HeckeWeil.AR.rate (F (X.Core B)) = X.rho * B.m :=
  (rate_F _).trans (ok.total_core B)

theorem mean_mul (f : X.Flags) :
    X.rho * (default : Box).m * X.mean f = len (f default) :=
  mul_div_cancel₀ _ (ok.core_pos _).ne'

theorem mean_raise (f : X.Flags) (s : ℝ) :
    X.mean (X.raise f s) = X.mean f + s := by
  rw [mean, raise_eq, len_shift, ok.rate_core, add_div, mean,
    mul_div_cancel_left₀ _ (ok.core_pos _).ne']

theorem mean_mono : Monotone X.mean :=
  fun _ _ h => div_le_div_of_nonneg_right (len_mono (h _)) (ok.core_pos _).le

theorem le_mean (h : X.Above f s) : s ≤ X.mean f := by
  rw [mean, le_div_iff₀ (ok.core_pos _), mul_comm, ← ok.rate_core, ← len_anchor]
  exact len_mono (h _)

theorem mean_le (h : X.Below f s) : X.mean f ≤ s := by
  rw [mean, div_le_iff₀ (ok.core_pos _), mul_comm, ← ok.rate_core, ← len_anchor]
  exact len_mono (h _)

theorem mean_nonneg (h : 0 ≤ f) : 0 ≤ X.mean f :=
  ok.le_mean ((X.above_zero _).mpr h)

end OK

namespace Good

variable (ok : X.OK) (hu : X.Good u σ)
include ok hu

theorem nonneg : 0 ≤ σ := by
  apply nonneg_of_mul_nonneg_right _ (ok.core_pos default)
  rw [← hu.len_eq]
  exact DCut.len_nonneg _

theorem le_one : σ ≤ 1 := by
  apply le_of_mul_le_mul_left _ (ok.core_pos default)
  rw [← hu.len_eq, mul_one, ← ok.len_top_slot default 0]
  exact len_mono le_top

theorem eq_top (B : Box) : u B = ⊤ ↔ σ = 1 := by
  rw [← mul_right_inj' (ok.core_pos B).ne', ← hu.len_eq, mul_one, ← ok.len_top_slot B 0]
  exact ⟨fun e => congrArg len e, eq_of_len_eq le_top⟩

theorem eq_bot (B : Box) : u B = ⊥ ↔ σ = 0 := by
  rw [← mul_right_inj' (ok.core_pos B).ne', ← hu.len_eq, mul_zero]
  exact ⟨fun e => (congrArg len e).trans DCut.len_bot,
    fun e => (eq_of_len_eq bot_le (DCut.len_bot.trans e.symm)).symm⟩

omit ok in
theorem eq_of_le {v : X.Cuts} (hv : X.Good v σ) (hl : u ≤ v) : u = v :=
  funext fun B => eq_of_len_eq (hl B) ((hu.len_eq B).trans (hv.len_eq B).symm)

end Good

theorem level_anti (X : Loom V p r) (f : X.Flags) : Antitone (X.level f) :=
  fun _ _ h B => antitone_cut (f B) h

namespace GoodFlag

variable (ok : X.OK) (hf : X.GoodFlag f)
include ok hf

theorem level_good (s : ℝ) : X.Good (X.level f s) (X.frac f s) := by
  obtain ⟨σ, hσ⟩ := hf.good s
  rw [frac, hσ.len_eq, mul_div_cancel_left₀ _ (ok.core_pos _).ne']
  exact hσ

theorem len_level (s : ℝ) (B : Box) :
    len (X.level f s B) = X.rho * B.m * X.frac f s :=
  (hf.level_good ok s).len_eq _

theorem cut_eq_iff (B : Box) :
    cut (f B) s = cut (f B) t ↔ X.frac f s = X.frac f t := by
  rw [← mul_right_inj' (ok.core_pos B).ne', ← hf.len_level ok, ← hf.len_level ok,
    level_eq, level_eq]
  refine ⟨congrArg len, fun e => ?_⟩
  rcases le_total t s with h|h
  · exact eq_of_len_eq (antitone_cut _ h) e
  · exact (eq_of_len_eq (antitone_cut _ h) e.symm).symm

theorem above_iff : X.Above f s ↔ X.frac f s = 1 := by
  have eq (B : Box) : anchor s ≤ f B ↔ X.frac f s = 1 :=
    anchor_le_iff.trans ((hf.level_good ok s).eq_top ok B)
  exact ⟨fun h => (eq _).mp (h default), fun h B => (eq B).mpr h⟩

theorem below_iff : X.Below f s ↔ ∀ t > s, X.frac f t = 0 :=
  ⟨fun h t ht =>
    ((hf.level_good ok t).eq_bot ok _).mp (le_anchor_iff.mp (h default) t ht),
   fun h B => le_anchor_iff.mpr fun t ht =>
     ((hf.level_good ok t).eq_bot ok B).mpr (h t ht)⟩

theorem supports_all {g : Levels} (hg : g.Supports (f B)) (C : Box) : g.Supports (f C) := by
  intro s t e
  rw [hf.cut_eq_iff ok, ← hf.cut_eq_iff ok B]
  exact hg e

theorem levels : ∃ g : Levels, ∀ B, g.Supports (f B) := by
  obtain ⟨g, hg⟩ := (hf.simple default).levels
  exact ⟨g, hf.supports_all ok hg⟩

theorem exists_above : ∃ s, X.Above f s := by
  obtain ⟨g, hg⟩ := hf.levels ok
  exact ⟨g.lo, fun B => (hg B).cap.1⟩

theorem exists_below : ∃ s, X.Below f s := by
  obtain ⟨g, hg⟩ := hf.levels ok
  exact ⟨g.hi, fun B => (hg B).cap.2⟩

private theorem len_levels {g : Levels} (hg : ∀ B, g.Supports (f B)) (B : Box) :
    len (f B) = X.rho * B.m *
      (g.lo + ∑ i, g.jump i * X.frac f (g i.succ)) := by
  rw [(hg B).len_eq, ok.rate_core, mul_add, mul_comm g.lo, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← level_eq, hf.len_level ok, mul_left_comm]

theorem mean_eq {g : Levels} (hg : ∀ B, g.Supports (f B)) :
    X.mean f = g.lo + ∑ i, g.jump i * X.frac f (g i.succ) := by
  rw [mean, hf.len_levels ok hg, mul_div_cancel_left₀ _ (ok.core_pos _).ne']

theorem len_eq (B : Box) :
    len (f B) = X.rho * B.m * X.mean f := by
  obtain ⟨g, hg⟩ := hf.levels ok
  rw [hf.len_levels ok hg, hf.mean_eq ok hg]

theorem levels_zero (h0 : 0 ≤ f) :
    ∃ g : Levels, g.lo = 0 ∧ ∀ B, g.Supports (f B) := by
  obtain ⟨g, hg⟩ := hf.levels ok
  let S := insert (0 : ℝ) ((Set.range g.val) ∩ Set.Ici 0)
  have hS : S.Finite := ((Set.finite_range _).inter_of_left _).insert _
  obtain ⟨g', e⟩ := Levels.exists_range hS (Set.insert_nonempty ..)
  have zero : 0 ∈ Set.range g'.val := e.symm ▸ Set.mem_insert _ _
  refine ⟨g', ?_, ?_⟩
  · obtain ⟨i, hi⟩ := zero
    apply le_antisymm ((g'.lo_le i).trans hi.le)
    have low : g'.lo ∈ S := e ▸ Set.mem_range_self 0
    exact low.elim (fun h => h.ge) (fun h => h.2)
  intro B s t h
  have iff (v : ℝ) (hv : v ∈ S) : s ≤ v ↔ t ≤ v := by
    obtain ⟨i, rfl⟩ := (show v ∈ Set.range g'.val from e.symm ▸ hv)
    exact h i
  have z := iff 0 (Set.mem_insert _ _)
  by_cases hs : s ≤ 0
  · have a := (X.above_zero f).mpr h0
    rw [anchor_le_iff.mp (a.mono hs B), anchor_le_iff.mp (a.mono (z.mp hs) B)]
  apply hg B
  intro i
  rcases le_total 0 (g i) with l|l
  · exact iff _ (.inr ⟨Set.mem_range_self _, l⟩)
  · exact iff_of_false (fun k => hs (k.trans l)) (fun k => hs (z.mpr (k.trans l)))

end GoodFlag

/-! ## Single-score flags -/

/-- Score `s` (if positive) on cut, zero elsewhere. -/
def single (X : Loom V p r) (u : X.Cuts) (s : ℝ) : X.Flags :=
  fun B => dil s (ind (u B))

theorem level_single (X : Loom V p r) (u : X.Cuts) (hs : 0 ≤ s) (t : ℝ) :
    X.level (X.single u s) t = if t ≤ 0 then ⊤ else if t ≤ s then u else ⊥ := by
  funext B
  change cut (dil s (ind (u B)) : F (X.Core B)) t = _
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [dil_nonpos le_rfl, cut_zero]
    split <;> rfl
  simp only [cut_dil h, cut_ind, div_le_iff₀ h, zero_mul, one_mul]
  split_ifs <;> rfl

theorem level_single_pos (X : Loom V p r) (u : X.Cuts) (ht : 0 < t) (le : t ≤ s) :
    X.level (X.single u s) t = u := by
  rw [level_single X u (ht.le.trans le), ite_eq_right ht.not_ge, ite_eq_left le]

theorem single_nonneg (X : Loom V p r) (u : X.Cuts) (hs : 0 ≤ s) :
    0 ≤ X.single u s := by
  rw [← above_zero]
  intro B
  rw [anchor_le_iff, ← level_eq, X.level_single u hs, ite_eq_left le_rfl]
  rfl

theorem single_below (X : Loom V p r) (u : X.Cuts) (hs : 0 ≤ s) :
    X.Below (X.single u s) s := by
  intro B
  refine le_anchor_iff.mpr fun t ht => ?_
  rw [← level_eq, X.level_single u hs, ite_eq_right (hs.trans_lt ht).not_ge, ite_eq_right ht.not_ge]
  rfl

theorem single_le (h0 : 0 ≤ f) (hs : 0 ≤ s) (hu : u ≤ X.level f s) :
    X.single u s ≤ f := by
  intro B
  refine le_iff_cut.mpr fun t => ?_
  rw [← level_eq, X.level_single u hs]
  split
  · next h =>
      rw [anchor_le_iff.mp (((X.above_zero _).mpr h0).mono h B)]
      exact le_top
  · split
    · next h => exact (hu B).trans (X.level_anti f h B)
    · exact bot_le

theorem single_mono {v : X.Cuts} (hs : 0 ≤ s) (le : s ≤ t) (huv : u ≤ v) :
    X.single u s ≤ X.single v t := by
  apply single_le (X.single_nonneg v (hs.trans le)) hs
  rw [X.level_single v (hs.trans le), ite_eq_left le]
  split
  · exact le_top
  · exact huv

theorem Good.mean_single (ok : X.OK) (hu : X.Good u σ) (hs : 0 ≤ s) :
    X.mean (X.single u s) = s * σ := by
  apply mul_left_cancel₀ (ok.core_pos default).ne'
  rw [ok.mean_mul]
  change len (dil s (ind (u default)) : F (X.Core default)) = _
  rw [len_dil hs, len_ind, hu.len_eq, mul_left_comm]

theorem Good.single_of (hu : X.Good u σ) (ht : X.Good ⊤ 1) (hb : X.Good ⊥ 0) (hs : 0 ≤ s) :
    X.GoodFlag (X.single u s) where
  simple _ := (simple_ind _).dil _
  good t := by
    rw [X.level_single u hs t]
    split
    · exact ⟨_, ht⟩
    · split
      · exact ⟨_, hu⟩
      · exact ⟨_, hb⟩

/-! ## Sectors -/

namespace Sector

variable {ι κ : Type*}

section Basic

variable (S : X.Sector ι κ)

theorem cell_le_block (i : ι) (B : Box) : S.cell B i ≤ S.block (S.key i) B :=
  le_iSup₂_of_le i rfl le_rfl

theorem cell_le_slice (i : ι) (hs : s ≤ S.score i) (B : Box) :
    S.cell B i ≤ S.slice (S.key i) s B :=
  le_iSup₂_of_le i rfl (le_iSup_of_le hs le_rfl)

theorem slice_le (k : κ) (s : ℝ) (B : Box) : S.slice k s B ≤ S.block k B :=
  iSup₂_le fun i hi => iSup_le fun _ => hi ▸ S.cell_le_block i B

theorem slice_anti (k : κ) : Antitone (S.slice k) :=
  fun _ _ h B => iSup₂_le fun i hi => iSup_le fun hs =>
    hi ▸ S.cell_le_slice i (h.trans hs) B

theorem slice_eq_block (k : κ) (hs : ∀ i, s ≤ S.score i) :
    S.slice k s = S.block k := by
  funext B
  exact le_antisymm (S.slice_le k s B) (iSup₂_le fun i hi => hi ▸ S.cell_le_slice i (hs i) B)

end Basic

namespace OK

variable [Fintype ι] [Fintype κ] {S : X.Sector ι κ}

theorem block_good (hs : S.OK) (k : κ) : ∃ σ, X.Good (S.block k) σ := by
  obtain ⟨s, h⟩ := (Set.finite_range S.score).bddBelow
  rw [← S.slice_eq_block k (s := s) (fun i => h (Set.mem_range_self i))]
  exact hs.good k s

variable (ok : X.OK) (hs : S.OK)
include ok hs

theorem nonempty : Nonempty ι := by
  by_contra he
  let : IsEmpty ι := not_nonempty_iff.mp he
  have h := ok.len_top_slot default 0
  rw [← hs.span, iSup_of_empty, DCut.len_bot] at h
  exact (ok.core_pos _).ne h

theorem card_ne : (Fintype.card ι : ℝ) ≠ 0 := by
  have := hs.nonempty ok
  exact_mod_cast Fintype.card_ne_zero

/-- Cells form a direct decomposition on each slot. -/
def cells (B : Box) : Blocks (X.Core B) ι where
  block := S.cell B
  cover := hs.span B
  mass := by
    simp_rw [hs.len_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (hs.card_ne ok),
      ok.total_core]

/-- Direct decomposition into sectors. -/
def blocks (B : Box) : Blocks (X.Core B) κ :=
  (hs.cells ok B).coarsen S.key

theorem cells_block (B : Box) (i : ι) : (hs.cells ok B).block i = S.cell B i := rfl

theorem blocks_block (B : Box) (k : κ) : (hs.blocks ok B).block k = S.block k B := rfl

theorem slice_eq (k : κ) (s : ℝ) (B : Box) :
    S.slice k s B = (hs.cells ok B).mask {i | S.key i = k ∧ s ≤ S.score i} := by
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun i hi => iSup_le fun h => (hs.cells ok B).block_le_mask ⟨hi,h⟩
  · refine iSup₂_le fun i h => le_iSup₂_of_le i h.1 (le_iSup_of_le h.2 le_rfl)

theorem len_slice [DecidableEq κ] (k : κ) (s : ℝ) (B : Box) :
    len (S.slice k s B) =
      ∑ i, if S.key i = k ∧ s ≤ S.score i then len (S.cell B i) else 0 := by
  rw [hs.slice_eq ok, Blocks.len_mask]
  rfl

end OK
end Sector

end OAI.NumberTheory.BSD.C14.Loom
