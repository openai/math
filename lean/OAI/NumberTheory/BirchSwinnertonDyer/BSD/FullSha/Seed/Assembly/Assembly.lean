module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.GeoAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.FieldAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.At
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Harvest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.OrdinaryAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Apply

/-!
# Assemble raw seed data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Assembly
open Switch Filter

lemma batch_control {X : Surface} (P : Projection X) :
    ∃ C, BatchControl P C := by
  exact batch_bounds _ P

lemma gear (X : Surface) : Nonempty (Gear X) := by
  obtain ⟨E⟩ := equations X
  obtain ⟨L⟩ := laws X
  obtain ⟨I⟩ := independent X
  obtain ⟨F⟩ := cutFacts X
  obtain ⟨P,hP⟩ := projection X
  obtain ⟨_,he⟩ := eqCost E
  obtain ⟨_,_,hl⟩ := lawCost L
  obtain ⟨_,hi⟩ := index_lemma E L F
  obtain ⟨_,hb,hb'⟩ := basis_bound
  obtain ⟨_,hs,hs'⟩ := scale_bound X
  obtain ⟨C,hC⟩ := batch_control P
  obtain ⟨_,hw⟩ := steps X (C+1)
  obtain ⟨_,hh⟩ := harvest X P (C+1)
  exact ⟨⟨E,_,he,L,_,hl,I,_,hi,_,hb,hb',_,hs,hs',P,hP,C,hC,C+1,Nat.lt_succ_self _,
    _,hw,_,hh⟩⟩

lemma outside {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ S : Finset Nat.Primes in atTop, ∀ p ∉ S, P p := by
  rw [eventually_cofinite] at h
  filter_upwards [eventually_ge_atTop h.toFinset] with S hS p hp
  by_contra hn
  exact hp (hS (h.mem_toFinset.mpr hn))

lemma avoids (X : Surface) : ∀ᶠ S in atTop, Avoids X S := by
  have ho : ∀ᶠ p : Nat.Primes in cofinite, 2 < p.val := by
    filter_upwards [eventually_cofinite_ne (⟨2,Nat.prime_two⟩ : Nat.Primes)] with p hp
    exact lt_of_le_of_ne p.property.two_le (fun he => hp (Subtype.ext he.symm))
  filter_upwards [outside ho, outside (good X), outside (Above.eventually_inertia X.K)]
    with S ho hg hi
  exact ⟨fun {_} => ho _,fun {_} => hg _,fun {_} => hi _⟩

theorem exists_raw (X : Surface) (S₀ : Finset Nat.Primes) :
    ∃ S, S₀ ⊆ S ∧ Avoids X S ∧ ∀ ℓ ∉ S, ∃ C E : ℕ,
      ∀ k : Knob, ∀ᶠ s in k.life, ∀ p, Params X S s p ℓ →
        (∃ x : X.A.Sha, addOrderOf x = ℓ.val ^ s.pow 102) →
        Nonempty (Raw X S C E s p ℓ) := by
  obtain ⟨G⟩ := gear X
  obtain ⟨N,hN,ho⟩ := ordinary X
  obtain ⟨S,hS,ha,ht,hord,hfield⟩ :=
    ((eventually_ge_atTop S₀).and ((avoids X).and ((outside (tubes X)).and
      (ho.and (fields X G.w N hN))))).exists
  refine ⟨S,hS,ha,fun ℓ hℓ => ?_⟩
  obtain ⟨B,hB⟩ := hord ℓ hℓ
  obtain ⟨E,hE⟩ := hfield ℓ hℓ G.m.factorial B
  refine ⟨G.m.factorial,E,fun k => ?_⟩
  filter_upwards [hB G.w k, G.toggle S ht ℓ N k, hE k] with s ho ht hd
  intro p hp hsha
  obtain ⟨d,R,hr⟩ := hd p hp hsha
  exact hr (ho p hp d R) (ht p hp d R)

end Seed.Assembly
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
