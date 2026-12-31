module

public import OAI.NumberTheory.Langlands.BZ.SegmentMap
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.BZ.Lower

/-!
# Irreducibility of binary induction for separated twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Filter
variable {K : Type} [NontriviallyNormedField K]

lemma PairwiseUnlinked.add_of_separated {m n : Multiset (Seg K)}
    (hm : PairwiseUnlinked m) (hn : PairwiseUnlinked n)
    (h : ∀ x ∈ expand m, ∀ y ∈ expand n, x ≠ y ∧ x.shift 1 ≠ y ∧ y.shift 1 ≠ x) :
    PairwiseUnlinked (m + n) :=
  hm.add hn fun _ hs _ ht => .inr (.inr fun _ hx _ hy =>
    h _ (mem_expand.mpr ⟨_, hs, hx⟩) _ (mem_expand.mpr ⟨_, ht, hy⟩))

variable [LocalFld K] [IsUltrametricDist K]

lemma PairwiseUnlinked.eventually_twist {m n : Multiset (Seg K)}
    (hm : PairwiseUnlinked m) (hn : PairwiseUnlinked n) :
    ∀ᶠ d in cofinite, ∀ χ η : LocalChar K, χ.exponent - η.exponent = d →
      PairwiseUnlinked (m.map (fun s => s.twist χ) + n.map (fun t => t.twist η)) := by
  have h : ∀ᶠ d in cofinite, ∀ x ∈ expand m, ∀ y ∈ expand n,
      d ≠ y.exp - x.exp ∧ d ≠ y.exp - x.exp - 1 ∧ d ≠ y.exp - x.exp + 1 := by
    refine (eventually_all_finite (expand m).finite_toSet).mpr ?_
    intro x _
    refine (eventually_all_finite (expand n).finite_toSet).mpr ?_
    intro y _
    exact (eventually_cofinite_ne _).and ((eventually_cofinite_ne _).and (eventually_cofinite_ne _))
  filter_upwards [h] with d hd χ η he
  apply ((pairwiseUnlinked_twist_iff m χ).mpr hm).add_of_separated
    ((pairwiseUnlinked_twist_iff n η).mpr hn)
  rw [expand_twist, expand_twist]
  intro _ hx _ hy
  obtain ⟨x, hx', rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨y, hy', rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨h₁, h₂, h₃⟩ := hd x hx' y hy'
  refine ⟨fun e => h₁ ?_, fun e => h₂ ?_, fun e => h₃ ?_⟩
  all_goals
    have := congrArg Letter.exp e
    simp only [Letter.exp_shift, Letter.exp_twist] at this
    linarith

variable [Classification K]

lemma Irr.Generic.eventually_unlinked_twist {x y : Irr K}
    (hx : x.Generic) (hy : y.Generic) :
    ∀ᶠ d in cofinite, ∀ χ η : LocalChar K, χ.exponent - η.exponent = d →
      PairwiseUnlinked ((x.twist χ).blocks + (y.twist η).blocks) := by
  simp only [Irr.blocks_twist]
  exact hx.unlinked.eventually_twist hy.unlinked

variable {a b n : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}

/-- The representation is irreducible and generic. -/
def IrredGeneric (π : SmRep (MGL a K)) : Prop :=
  π.Irred ∧ (Irr.ofRep π).Generic

lemma PairwiseUnlinked.prodAt_generic
    (hu : PairwiseUnlinked ((Irr.ofRep π).blocks + (Irr.ofRep τ).blocks))
    (h : a + b = n) (hπ : π.Irred) (hτ : τ.Irred) :
    IrredGeneric (prodAt h π τ) := by
  obtain ⟨hi, e⟩ := hu.prodAt_unlinked h hπ hτ
  exact ⟨hi, by rwa [Irr.generic_iff_unlinked, e]⟩

lemma PairwiseUnlinked.lowerProdAt_generic
    (hu : PairwiseUnlinked ((Irr.ofRep π).blocks + (Irr.ofRep τ).blocks))
    (h : a + b = n) (hπ : π.Irred) (hτ : τ.Irred) :
    IrredGeneric (lowerProdAt h π τ) := by
  rw [add_comm] at hu
  exact hu.prodAt_generic ((add_comm b a).trans h) hτ hπ

namespace IrredGeneric

variable (h : a + b = n) (hπ : IrredGeneric π) (hτ : IrredGeneric τ)
include hπ hτ

lemma eventually_lower_twist :
    ∀ᶠ d in cofinite, ∀ χ η : LocalChar K, χ.exponent - η.exponent = d →
      IrredGeneric (lowerProdAt h (π.detTwist χ) (τ.detTwist η)) := by
  filter_upwards [hπ.2.eventually_unlinked_twist hτ.2] with d hd χ η he
  specialize hd χ η he
  rw [Irr.twist_ofRep hπ.1, Irr.twist_ofRep hτ.1] at hd
  exact hd.lowerProdAt_generic h (hπ.1.detTwist χ) (hτ.1.detTwist η)

lemma eventually_lower_normPow :
    ∀ᶠ d in cofinite, ∀ s t : ℂ, s.re - t.re = d →
      IrredGeneric
        (lowerProdAt h (π.detTwist (.normPow K s)) (τ.detTwist (.normPow K t))) := by
  filter_upwards [eventually_lower_twist h hπ hτ] with d hd s t he
  exact hd _ _ (by simpa)

lemma eventually_lower_left :
    ∀ᶠ d in cofinite, ∀ s : ℂ, s.re = d →
      IrredGeneric (lowerProdAt h (π.detTwist (.normPow K s)) τ) := by
  filter_upwards [eventually_lower_normPow h hπ hτ] with d hd s he
  simpa using hd s 0 (by simp [he])

lemma eventually_lower_right :
    ∀ᶠ d in cofinite, ∀ t : ℂ, t.re = d →
      IrredGeneric (lowerProdAt h π (τ.detTwist (.normPow K t))) := by
  have ht : Tendsto (fun d : ℝ => -d) cofinite cofinite := neg_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_lower_normPow h hπ hτ)] with d hd t he
  simpa using hd 0 t (by simp [he])

lemma eventually_lower_eisen (s t : ℂ) :
    ∀ᶠ z : ℝ in cofinite,
      IrredGeneric (lowerProdAt h
        (π.detTwist (.normPow K (-z+s))) (τ.detTwist (.normPow K t))) := by
  have hi : Function.Injective (fun z : ℝ => (-z+s).re - t.re) := by
    intro x y h
    simpa using h
  filter_upwards [hi.tendsto_cofinite.eventually (eventually_lower_normPow h hπ hτ)] with z hz
  exact hz _ _ rfl

lemma high_lower_left :
    ∃ c : ℝ, ∀ s : ℂ, c ≤ s.re →
      IrredGeneric (lowerProdAt h (π.detTwist (.normPow K s)) τ) := by
  obtain ⟨c, hc⟩ := eventually_atTop.1
    ((eventually_lower_left h hπ hτ).filter_mono atTop_le_cofinite)
  exact ⟨c, fun s hs => hc _ hs _ rfl⟩

lemma high_lower_right :
    ∃ c : ℝ, ∀ t : ℂ, c ≤ t.re →
      IrredGeneric (lowerProdAt h π (τ.detTwist (.normPow K t))) := by
  obtain ⟨c, hc⟩ := eventually_atTop.1
    ((eventually_lower_right h hπ hτ).filter_mono atTop_le_cofinite)
  exact ⟨c, fun t ht => hc _ ht _ rfl⟩

end IrredGeneric

omit [LocalFld K] [IsUltrametricDist K] [Classification K] in
@[simp] lemma irredGeneric_rep_iff (x : Irr K) : IrredGeneric x.rep ↔ x.Generic := by
  simp [IrredGeneric, x.irred]

omit [LocalFld K] [IsUltrametricDist K] [Classification K] in
@[simp] lemma irredGeneric_repAt_iff (x : Irr K) (h : x.rank = n) :
    IrredGeneric (x.repAt h) ↔ x.Generic := by
  subst n; exact irredGeneric_rep_iff x

end OAI.NumberTheory.Langlands.BZ
