module

public import OAI.NumberTheory.BSD.C03.Lit.Defs
public import OAI.NumberTheory.BSD.C02.Base

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
open scoped BigOperators Classical

namespace OAI.NumberTheory.BSD

namespace Spot

variable {F K : Amb} {p : Nat.Primes} [NumberField K] (v : Spot F (some p)) (h : F ≤ K)

/-- All embeddings of K inducing v on F. -/
def vembs : Finset (FinPlace K) :=
  ({e : FinEmb K p | (finite e).restrict h = v} : Finset _).map
    ⟨Sigma.mk p, fun _ _ he => eq_of_heq (Sigma.mk.inj he).2⟩

set_option backward.isDefEq.respectTransparency false in
lemma pair_mem_vembs (e : FinEmb K p) :
    ⟨p, e⟩ ∈ v.vembs h ↔ (finite e).restrict h = v := by
  simp [vembs]

lemma prime_of_mem_vembs (w : FinPlace K) (hw : w ∈ v.vembs h) : w.1 = p := by
  obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hw
  rfl

lemma mem_vembs (w : FinPlace K) :
    w ∈ v.vembs h ↔ ∀ x : F, ‖w.2 (IntermediateField.inclusion h x)‖ = v.abs x := by
  rcases w with ⟨q, e⟩
  constructor
  · intro hw
    have : q = p := v.prime_of_mem_vembs h _ hw
    subst q
    rw [← (v.pair_mem_vembs h e).mp hw]
    intro
    rfl
  · intro hw
    have he : ((finite e).restrict h).abs = v.abs := DFunLike.ext _ _ hw
    have : q = p := Option.some.inj (base_eq_of_abs_eq he)
    subst q
    exact (v.pair_mem_vembs h e).mpr (ext hw)

lemma card_vembs_div [NumberField F] :
    ((v.vembs h).card : ℝ) / Module.finrank ℚ K = v.weight := by
  have H := ShaFiniteness.expect_embeddings_restrict (IntermediateField.inclusion h).toRingHom
    (fun e : FinEmb F p => if finite e = v then 1 else 0)
  simp only [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ] at H
  rw [vembs, Finset.card_map, ← NumberField.Embeddings.card K (Cp p)]
  change _ = Nat.card {e : FinEmb F p // finite e = v} / (Nat.card (FinEmb F p) : ℝ)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact H

lemma vembs_nonempty [NumberField F] : (v.vembs h).Nonempty := by
  rw [← Finset.card_pos]
  by_contra! hc
  have : v.weight = 0 := by rw [← v.card_vembs_div h, Nat.eq_zero_of_le_zero hc]; simp
  exact v.weight_pos.ne' this

end Spot

namespace C04

open C02

structure Sector where
  F : Amb
  [nf : NumberField F]
  [gal : IsGalois ℚ F]
  p : Nat.Primes
  v : Spot F (some p)

attribute [instance] Sector.nf Sector.gal

namespace Sector

variable (s : Sector)

def weight : ℝ := s.v.weight

lemma weight_pos : 0 < s.weight := s.v.weight_pos

def group (K : NF) : Finset K.Pl :=
  if h : s.F ≤ K then s.v.vembs h else ∅

variable {K : NF} (h : s.F ≤ K)

lemma group_eq : s.group K = s.v.vembs h := dite_eq_left h

include h

lemma group_nonempty : (s.group K).Nonempty :=
  s.group_eq h ▸ s.v.vembs_nonempty h

lemma sum_wt_group : ∑ w ∈ s.group K, K.wt w = s.weight := by
  rw [s.group_eq h]
  unfold NF.wt
  rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  exact s.v.card_vembs_div h

lemma pair_mem_group (e : FinEmb K s.p) :
    ⟨s.p, e⟩ ∈ s.group K ↔ (Spot.finite e).restrict h = s.v := by
  rw [s.group_eq h, Spot.pair_mem_vembs]

lemma mem_group (w : K.Pl) :
    w ∈ s.group K ↔ ∀ x : s.F, ‖w.2 (IntermediateField.inclusion h x)‖ = s.v.abs x := by
  rw [s.group_eq h, Spot.mem_vembs]

omit h in
lemma prime_of_mem_group (w : K.Pl) (hw : w ∈ s.group K) : w.1 = s.p := by
  unfold group at hw
  split at hw
  · exact s.v.prime_of_mem_vembs _ w hw
  · contradiction

end Sector

end C04

end OAI.NumberTheory.BSD
