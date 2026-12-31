module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Match
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split

/-!
# Choosing a tape supported in the test region
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply PIT Filter


open scoped Topology

variable {I : Type} {M : Machine I} {U : UFrame I} {a b : Batch M.N}

lemma make_match {d : I → Grade} {r : Region M}
    (ha : ∀ i, grades a i = {d i}) (hb : ∀ i, grades b i = {d i})
    (bank : ∀ᶠ i in U.f, (M.bench i).S.Bank (r i))
    (rate : ∃ q : I → ℝ, Tendsto q U.f (𝓝 1) ∧
      ∀ᶠ i in U.f, weight M b i = q i * weight M a i) :
    ∃ f : Tape M a b, Match U f ∧ f.Uses U r := by
  have v : ∀ᶠ i in U.f,
      ∃ f : Mat (M.R i) (M.bench i).A (a i) (b i),
        HalfIso M i f ∧ Hands M i (r i) f := by
    filter_upwards [bank] with i hi
    exact Straight.compare (d := d i) hi
      (fun j => Set.mem_singleton_iff.mp (ha i ▸ (show _ ∈ grades a i from ⟨j,rfl⟩)))
      (fun j => Set.mem_singleton_iff.mp (hb i ▸ (show _ ∈ grades b i from ⟨j,rfl⟩)))
  let (i : I) : Nonempty (Mat (M.R i) (M.bench i).A (a i) (b i)) := ⟨0⟩
  let f : Tape M a b := fun i =>
    Classical.epsilon (fun t => HalfIso M i t ∧ Hands M i (r i) t)
  have P : ∀ᶠ i in U.f, HalfIso M i (f.val i) ∧ Hands M i (r i) (f.val i) :=
    v.mono (fun _ => Classical.epsilon_spec)
  exact ⟨f, ⟨funext (fun i => (hb i).trans (ha i).symm),rate, P.mono (fun _ => And.left)⟩,
    P.mono (fun _ => And.right)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
