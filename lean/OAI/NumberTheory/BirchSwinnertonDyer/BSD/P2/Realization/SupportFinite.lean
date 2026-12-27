module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Relations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Preserved
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

/-!
## Finite support operator palette
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory
open P3.Support

variable (R : Realization) (m : ℕ) [NeZero m]

theorem relations_inter (S T : Set ℝ) :
    R.relations m (S ∩ T) = R.relations m S ⊓ R.relations m T := by
    rw [Contract.eq_relations]
    exact R.program.system_inter m S T

theorem relations_mono : Monotone (R.relations m) := fun S T h => by
  simpa only [Set.inter_eq_self_of_subset_left h] using
    (R.relations_inter m S T).le.trans inf_le_right

/-- Mod-m operators supported on S. -/
noncomputable def finiteSupport (S : Set ℝ) : Subring (End (R.Wmod m)) :=
  (R.relations m S).maps

theorem finiteSupport_mono : Monotone (R.finiteSupport m) :=
  fun _ _ h => PPSystem.maps_mono (R.relations_mono m h)

theorem finiteSupport_inter (S T : Set ℝ) :
    R.finiteSupport m (S ∩ T) = R.finiteSupport m S ⊓ R.finiteSupport m T := by
  unfold finiteSupport
  rw [relations_inter, PPSystem.inf_maps]

variable {S T : Set ℝ}

/-- Operators supported on S preserve relations supported disjointly. -/
theorem relations_preserved (h : Disjoint S T)
    {f : End (R.Wmod m)} (hf : f ∈ R.finiteSupport m S)
    {I : Type} [Finite I] {A : Subobject (Power (R.Wmod m) I)}
    (hA : (R.relations m T).Good A) : Preserves f.asHom A := by
    rw [finiteSupport, Contract.eq_relations] at hf
    rw [Contract.eq_relations] at hA
    exact R.program.system_preserved h hf hA

theorem finiteSupport_comm (h : Disjoint S T)
    {f g : End (R.Wmod m)} (hf : f ∈ R.finiteSupport m S)
    (hg : g ∈ R.finiteSupport m T) : Commute f g :=
  (preserves_graphRel _ _).mp
    (R.relations_preserved m h.symm hg (A := graphRel f.asHom) hf)

noncomputable def paletteMod : Log.Support ℝ (End (R.Wmod m)) where
  atSet := R.finiteSupport m
  mono := R.finiteSupport_mono m
  commute h _ hf _ hg := R.finiteSupport_comm m h hf hg

theorem relations_countable
    {I : Type} [Finite I] {A : Subobject (Power (R.Wmod m) I)}
    (hA : (R.relations m S).Good A) :
    ∃ U ⊆ S, U.Countable ∧ (R.relations m U).Good A := by
    simp only [Contract.eq_relations] at hA ⊢
    obtain ⟨U,c,u,k⟩ := R.program.system_small hA
    exact ⟨U,u,c,k⟩

theorem finiteSupport_countable {f : End (R.Wmod m)} (hf : f ∈ R.finiteSupport m S) :
    ∃ U ⊆ S, U.Countable ∧ f ∈ R.finiteSupport m U :=
  R.relations_countable m (A := graphRel f.asHom) hf

theorem red_finiteSupport {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    {f : End (R.Wmod n)} (hf : f ∈ R.finiteSupport n S) :
    R.red h f ∈ R.finiteSupport m S := by
    rw [finiteSupport, Contract.eq_relations] at hf ⊢
    exact R.program.system_red h hf

/-- Saturation in a compatible tower. -/
theorem finiteSupport_of_smul (p : Nat.Primes)
    (x : ∀ k : ℕ, End (R.Wmod (p.val ^ k)))
    (hx : ∀ ⦃i j⦄ (h : i ≤ j), R.red (pow_dvd_pow _ h) (x j) = x i)
    (a : ℕ)
    (ha : ∀ k, (p.val ^ a) • x k ∈ R.finiteSupport _ S) (k) :
    x k ∈ R.finiteSupport _ S := by
    simp only [finiteSupport, Contract.eq_relations] at ha ⊢
    let κ : Digits.Coil R p := ⟨x,fun h => hx h⟩
    exact R.program.finite_of_tracks (S := S) (κ := κ) (Digits.Tracks.of_smul _ κ a ha) k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
