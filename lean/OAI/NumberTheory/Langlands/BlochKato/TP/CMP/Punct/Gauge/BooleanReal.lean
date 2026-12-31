module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Boolean-valued finite real tuples

An increasing family of cuts in a complete Boolean algebra describes
an observable. This file gives simultaneous support values (for arbitrary
sets); multiplicative always, complete on closed sets.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Order

/-- Family of real-valued observables. -/
structure Gauge (ι B : Type) [CompleteBooleanAlgebra B] where
  /-- Value of `{x | x i < t}`. -/
  cut : ι → ℝ → B
  mono (i : ι) : Monotone (cut i)
  continuous (i : ι) (t : ℝ) : (⨆ s < t, cut i s) = cut i t
  bounded (b : B) (hb : b ≠ ⊥) :
    ∃ c ≤ b, c ≠ ⊥ ∧ ∀ i, (∃ s, c ≤ cut i s) ∧ ∃ s, c ≤ (cut i s)ᶜ

namespace Gauge

variable {ι B : Type} [CompleteBooleanAlgebra B] (g : Gauge ι B)

/-- A branch deciding the observables at finite values. -/
structure Branch where
  ideal : Ideal B
  prime : ideal.IsPrime
  bounded (i : ι) : (∃ s, g.cut i s ∉ ideal) ∧ ∃ s, g.cut i s ∈ ideal

private theorem skip {I : Ideal B} (pr : I.IsPrime) {x : B} :
    xᶜ ∉ I ↔ x ∈ I :=
  ⟨fun h => pr.mem_or_compl_mem.resolve_right h, fun hx hy =>
    pr.toIsProper.top_notMem (by simpa using Ideal.sup_mem hx hy)⟩

theorem branch {b : B} (hb : b ≠ ⊥) : ∃ f : g.Branch, b ∉ f.ideal := by
  obtain ⟨c, hc, hn, bun⟩ := g.bounded b hb
  have : (Ideal.principal cᶜ).IsProper := Ideal.isProper_principal_iff.mpr (by simpa)
  obtain ⟨I, hI, h⟩ := this.exists_le_maximal
  have pr : I.IsPrime := inferInstance
  have cin : c ∉ I := by
    simpa using (skip pr).mpr (hI Ideal.mem_principal_self)
  have br {x} (hx : c ≤ x) : x ∉ I := fun h => cin (I.lower hx h)
  refine ⟨⟨I, pr, fun i => ?_⟩, br hc⟩
  obtain ⟨⟨s, hs⟩, t, ht⟩ := bun i
  exact ⟨⟨s, br hs⟩, t, (skip pr).mp (br ht)⟩

namespace Branch

variable {g} (f : g.Branch)

/-- Joint value along this branch. -/
def point (i : ι) : ℝ := sInf {t | g.cut i t ∉ f.ideal}

theorem lower {i : ι} {t : ℝ} (ht : g.cut i t ∈ f.ideal) : t ≤ f.point i :=
  le_csInf (f.bounded i).1 fun _ hx => le_of_not_gt fun h => hx (f.ideal.lower (g.mono i h.le) ht)

theorem upper {i : ι} {t : ℝ} (ht : g.cut i t ∉ f.ideal) : f.point i ≤ t := by
  refine csInf_le ?_ ht
  obtain ⟨s, hs⟩ := (f.bounded i).2
  exact ⟨s, fun _ hx => le_of_not_gt fun h => hx (f.ideal.lower (g.mono i h.le) hs)⟩

open Filter Topology

/-- Neighborhoods along the branch. -/
def near : Filter g.Branch where
  sets := {S | ∃ b : B, b ∉ f.ideal ∧ ∀ f' : g.Branch, b ∉ f'.ideal → f' ∈ S}
  univ_sets := ⟨⊤, f.prime.toIsProper.top_notMem, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨b, h, h'⟩ sub => ⟨b, h, fun z hz => sub (h' z hz)⟩
  inter_sets := fun ⟨a, h, h'⟩ ⟨b, g, g'⟩ =>
    ⟨a ⊓ b, fun hu => (f.prime.mem_or_mem hu).elim h g, fun z hz =>
      ⟨h' z (fun u => hz (z.ideal.lower inf_le_left u)),
       g' z (fun u => hz (z.ideal.lower inf_le_right u))⟩⟩

theorem tendsto : Tendsto point f.near (𝓝 f.point) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, ts, hs⟩ := exists_between ht
    refine ⟨(g.cut i s)ᶜ, (skip f.prime).mpr ?_, fun z hz => ts.trans_le (z.lower ((skip z.prime).mp hz))⟩
    by_contra h
    exact hs.not_ge (f.upper h)
  · obtain ⟨s, hs, st⟩ := exists_between ht
    exact ⟨g.cut i s, fun h => hs.not_ge (f.lower h), fun z hz => (z.upper hz).trans_lt st⟩

end Branch

/-- Strong forcing: every bounded branch through `b` hits `S`. -/
def Forces (b : B) (S : Set (ι → ℝ)) : Prop :=
  ∀ f : g.Branch, b ∉ f.ideal → f.point ∈ S

/-- Boolean value on arbitrary sets. -/
def value (S : Set (ι → ℝ)) : B :=
  ⨆ b, ⨆ (_ : g.Forces b S), b

variable {g} {b : B} {S T : Set (ι → ℝ)}

theorem Forces.le_value (h : g.Forces b S) : b ≤ g.value S :=
  le_iSup₂_of_le b h le_rfl

variable (g)

theorem value_mono : Monotone g.value :=
  fun _ _ h => iSup₂_le fun _ hb => Forces.le_value fun f hf => h (hb f hf)

@[simp] theorem value_univ : g.value Set.univ = ⊤ :=
  top_unique (Forces.le_value fun _ _ => trivial)

@[simp] theorem value_empty : g.value ∅ = ⊥ := by
  apply bot_unique
  refine iSup₂_le fun b h => ?_
  by_contra hn
  obtain ⟨f, hf⟩ := g.branch (b := b) (fun e => hn e.le)
  exact h f hf

theorem value_inter (S T : Set (ι → ℝ)) : g.value (S ∩ T) = g.value S ⊓ g.value T := by
  refine le_antisymm
    (le_inf (g.value_mono Set.inter_subset_left) (g.value_mono Set.inter_subset_right)) ?_
  rw [value, value, iSup₂_inf_eq]
  refine iSup₂_le fun a ha => ?_
  rw [inf_iSup₂_eq]
  refine iSup₂_le fun b hb => Forces.le_value fun f hf => ?_
  exact ⟨ha f (fun h => hf (f.ideal.lower inf_le_left h)), hb f (fun h => hf (f.ideal.lower inf_le_right h))⟩

theorem value_disjoint (S : Set (ι → ℝ)) : Disjoint (g.value S) (g.value Sᶜ) := by
  rw [disjoint_iff, ← value_inter, Set.inter_compl_self, value_empty]

theorem forces_compl (hs : IsOpen S) : g.Forces (g.value S)ᶜ Sᶜ := by
  intro f hf him
  obtain ⟨b, hb, hb'⟩ := f.tendsto (hs.mem_nhds him)
  have hle : b ≤ g.value S := Forces.le_value hb'
  exact hb (f.ideal.lower hle ((skip f.prime).mp hf))

theorem value_compl_open (hs : IsOpen S) : g.value Sᶜ = (g.value S)ᶜ :=
  le_antisymm (le_compl_iff_disjoint_right.mpr (g.value_disjoint S).symm)
    (g.forces_compl hs).le_value

theorem forces_closed (hs : IsClosed S) : g.Forces (g.value S) S := by
  have h := g.forces_compl hs.isOpen_compl
  rw [← g.value_compl_open hs.isOpen_compl, compl_compl] at h
  exact h

theorem value_iInter {J : Sort*} (A : J → Set (ι → ℝ)) (h : ∀ j, IsClosed (A j)) :
    g.value (⋂ j, A j) = ⨅ j, g.value (A j) := by
  refine le_antisymm (le_iInf fun j => g.value_mono (Set.iInter_subset A j))
    (Forces.le_value fun f hf => Set.mem_iInter.mpr fun j => g.forces_closed (h j) f ?_)
  exact fun hj => hf (f.ideal.lower (iInf_le _ j) hj)

theorem value_cut (i : ι) (t : ℝ) :
    g.value {x | x i < t} = g.cut i t := by
  refine le_antisymm (compl_le_compl_iff_le.mp ?_) ?_
  · apply le_trans _ (le_compl_iff_disjoint_right.mpr (g.value_disjoint _).symm)
    exact Forces.le_value fun f hf => not_lt.mpr (f.lower ((skip f.prime).mp hf))
  · rw [← g.continuous i t]
    exact iSup₂_le fun s hs => Forces.le_value fun f hf => (f.upper hf).trans_lt hs

end Gauge
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
