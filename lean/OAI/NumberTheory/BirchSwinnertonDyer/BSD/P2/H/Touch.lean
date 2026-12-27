module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completeness for torsion subobjects

An application of chain completeness.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology

namespace BSD.P2.H
open SharedCat

variable {A : Arith}

section
variable {X : A.C}

private lemma mass_full {S : Subobject X} (h : liftCut S = ⊤) : mass (S : A.C) = mass X := by
  rw [← size_liftCut, h, ← liftCut_top, size_liftCut, mass_top]

private lemma full_of_mass {S : Subobject X} (h : mass (S : A.C) = mass X) : liftCut S = ⊤ :=
  eq_of_le_of_size_eq le_top (by rw [← liftCut_top, size_liftCut, size_liftCut, mass_top, h])

private lemma iso_of_full {S T : Subobject X} (hs : liftCut S = ⊤) (ht : liftCut T = ⊤)
    (h : S ≤ T) : IsIso (A.η.map (S.ofLE T h)) :=
  isIso_of_mono_of_len_le _ ((mass_full ht).trans (mass_full hs).symm).le

private lemma endpoint [Bundle X] [ChainComplete A] (S : ℕ → Subobject X)
    (hs : ∀ n, liftCut (S n) = ⊤) (h : Monotone S ∨ Antitone S)
    {d} (hd : Tendsto (fun n => subdeg (S n)) atTop (𝓝 d)) :
    ∃ U : Subobject X, liftCut U = ⊤ ∧ subdeg U = d ∧ ∀ n, U ≤ S n ∨ S n ≤ U := by
  rcases h with h|h
  · obtain ⟨c⟩ := exists_canopy (fun n => (S n : A.C))
      (fun n => (S n).ofLE _ (h (Nat.le_succ n)))
      (Eventually.of_forall (fun n => iso_of_full (hs n) (hs _) _)) hd
    obtain ⟨t,ht⟩ := c.exists_desc (fun n => (S n).arrow) (fun _ => Subobject.ofLE_arrow _)
    obtain ⟨n,hn⟩ := c.large.exists
    have : Mono (A.η.map t) := by
      rw [← IsIso.inv_hom_id_assoc (A.η.map (c.ι n)) (A.η.map t), ← Functor.map_comp, ht]
      infer_instance
    have : Mono t := Bundle.mono_of_map inferInstance inferInstance
    refine ⟨Subobject.mk t, full_of_mass ?_, ?_, fun n => Or.inr ?_⟩
    · exact (mass_mk t).trans ((len_iso (asIso (A.η.map (c.ι n)))).symm.trans (mass_full (hs n)))
    · exact (subdeg_mk t).trans (tendsto_nhds_unique c.tight hd)
    · exact Subobject.le_mk_of_comm _ (ht n)
  · obtain ⟨Y,hY,e,g,hg,hf⟩ := ChainComplete.decreasing (fun n => (S n : A.C))
      (fun n => (S (n+1)).ofLE _ (h (Nat.le_succ n)))
      (fun n => iso_of_full (hs _) (hs _) _) hd
    have := hf 0
    have : Mono (g 0) := Bundle.mono_of_map inferInstance inferInstance
    refine ⟨Subobject.mk (g 0 ≫ (S 0).arrow),
      full_of_mass ?_, ?_, fun n => Or.inl (Subobject.mk_le_of_comm (g n) ?_)⟩
    · rw [mass_mk]
      exact (len_iso (asIso (A.η.map (g 0)))).trans (mass_full (hs _))
    · rw [subdeg_mk, e]
    · induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih]
        conv_rhs => rw [← hg, Category.assoc, Subobject.ofLE_arrow]
end

private lemma converges [ChainComplete A] {Y : A.C} [Torsion Y] {S : ℕ → Subobject Y}
    (h : Monotone S ∨ Antitone S) :
    ∃ U, Tendsto S atTop (𝓝 U) := by
  obtain ⟨d,hd⟩ : ∃ d, Tendsto (fun n => size (S n)) atTop (𝓝 d) := by
    rcases h with h|h
    · exact ⟨_, tendsto_atTop_ciSup (size_mono.comp h) ⟨_, Set.forall_mem_range.mpr
        (fun _ => size_mono le_top)⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (fun _ _ hh => size_mono (h hh))
        ⟨_, Set.forall_mem_range.mpr (fun _ => size_nonneg _)⟩⟩
  obtain ⟨X,hX,f,hf⟩ := exists_bundle_epi Y
  let R n := (S n).pull f
  have hr (n) : liftCut (R n) = ⊤ := by
    have : liftCut (S n) = ⊤ := by
      apply eq_of_le_of_size_le le_top
      rw [← liftCut_top, size_liftCut, mass_top, Torsion.mass_zero]
      exact size_nonneg _
      infer_instance
    rw [liftCut_pull, this, pullCut_top]
  have h' : Tendsto (fun n => subdeg (R n)) atTop (𝓝 (d + subdeg ((⊥ : Subobject Y).pull f))) := by
    refine (hd.add_const _).congr (fun n => ?_)
    symm
    rw [← sub_eq_iff_eq_add, ← dgap_of_le (Subobject.pull_mono _ bot_le), dgap_pull_epi,
      dgap_bot_right, size_eq_subdeg]
  obtain ⟨U,u,e,b⟩ := endpoint R hr
    (h.imp (fun g _ _ hij => Subobject.pull_mono _ (g hij))
      (fun g _ _ hij => Subobject.pull_mono _ (g hij))) h'
  rw [← e] at h'
  have a := (h'.sub_const (subdeg U)).abs
  rw [sub_self, abs_zero] at a
  refine ⟨U.push f, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ a)⟩
  intro n
  have p : (R n).push f = S n := by
    rw [Subobject.push_pull, Subobject.image_eq_top_iff.mpr hf, top_inf_eq]
  rw [← p, dist_eq_dirDist_add, ← dgap_eq_dirDist, ← dgap_eq_dirDist]
  refine (add_le_add (dgap_push_le f (by rw [u]; exact le_top))
    (dgap_push_le f (by rw [hr]; exact le_top))).trans ?_
  rcases b n with k|k
  · rw [dgap_of_le k, dgap_zero k, add_zero]
    exact le_abs_self _
  · rw [dgap_of_le k, dgap_zero k, zero_add, abs_sub_comm]
    exact le_abs_self _

private lemma complete {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
    (h : ∀ s : ℕ → X, Monotone s ∨ Antitone s → ∃ U, Tendsto s atTop (𝓝 U)) :
    CompleteSpace X := by
  refine Metric.complete_of_convergent_controlled_sequences (fun i => (1/2)^i)
    (by intro; positivity) ?_
  intro s hs
  let v (i n : ℕ) : X := Nat.rec (motive := fun _ => ℕ → X) s
    (fun _ f i => f (i+1) ⊔ s i) n i
  have vm (i) : Monotone (v i) := monotone_nat_of_le_succ fun n => by
    induction n generalizing i with
    | zero => exact le_sup_right
    | succ _ ih => exact sup_le_sup (ih (i+1)) le_rfl
  have close (i n) : dist (v i n) (s i) ≤ 2 * (1/2)^i := by
    induction n generalizing i with
    | zero =>
      change dist (s i) (s i) ≤ _
      rw [dist_self]
      positivity
    | succ n ih =>
      have b := dist_sup_right_le (v (i+1) n) (s i) (s i)
      rw [sup_idem] at b
      refine b.trans ((dist_triangle _ (s (i+1)) _).trans
        ((add_le_add (ih _) (hs i _ _ i.le_succ le_rfl).le).trans_eq ?_))
      rw [pow_succ]
      ring
  choose u hu using fun i => h (v i) (.inl (vm i))
  have a : Antitone u := antitone_nat_of_succ_le fun i =>
    le_of_tendsto_of_tendsto' (hu _) ((tendsto_add_atTop_iff_nat 1).mpr (hu i)) fun _ => le_sup_left
  obtain ⟨x,hx⟩ := h u (.inr a)
  have t : Tendsto (fun i : ℕ => 2 * (1/2 : ℝ)^i) atTop (𝓝 0) := by
    rw [← mul_zero (2:ℝ)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  exact ⟨_, hx.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i =>
    le_of_tendsto' ((hu i).dist tendsto_const_nhds) (close i)) t)⟩

/-- Metric completeness of the subobject lattice on torsion,
under the chain completeness hypothesis. -/
theorem torsion_complete [ChainComplete A] (X : A.C) [Torsion X] :
    CompleteSpace (Subobject X) :=
  complete fun _ => converges

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
