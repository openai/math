module

public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Pi

open Filter

/-- Any countable family of ultrafilters on ℕ can be read
on a common free ultrafilter. -/
public theorem OAI.NumberTheory.BSD.RADCOM.exists_joint_ultrafilter {ι : Type*} [Countable ι]
    (u : ι → Ultrafilter ℕ) :
    ∃ v : Ultrafilter ℕ, (v : Filter ℕ) ≤ atTop ∧
      ∀ i, ∃ r : ℕ → ℕ, v.map r = u i := by
  classical
  -- In a window of the product filter we can pack the coordinates into ℕ.
  -- Let windows exhaust the family.
  let L : Filter (ℕ × Finset ι × (ι → ℕ)) :=
    atTop ×ˢ (atTop ×ˢ pi (fun i ↦ (u i : Filter ℕ)))
  let Window := Σ s : Finset ι, s → ℕ
  have : Nonempty Window := ⟨⟨∅, fun _ ↦ 0⟩⟩
  obtain ⟨enc, he⟩ := Countable.exists_injective_nat Window
  let read (i : ι) (x : Window) := if h : i ∈ x.1 then x.2 ⟨i,h⟩ else 0
  let pack (x : ℕ × Finset ι × (ι → ℕ)) :=
    x.1.pair (enc ⟨x.2.1, fun i ↦ x.2.2 i⟩)
  refine ⟨(Ultrafilter.of L).map pack, ?_, fun i ↦ ?_⟩
  · exact (tendsto_atTop_mono (fun _ ↦ Nat.left_le_pair ..) tendsto_fst).mono_left
      (Ultrafilter.of_le L)
  · let get (n : ℕ) := read i (Function.invFun enc n.unpair.2)
    refine ⟨get, Ultrafilter.coe_le_coe.mp ?_⟩
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, map_map]
    change Tendsto (get ∘ pack) _ _
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le L)
    have h₁ : Tendsto (fun x ↦ x.2.1) L atTop := tendsto_fst.comp tendsto_snd
    have h₂ : Tendsto (fun x ↦ x.2.2 i) L (u i) :=
      (tendsto_eval_pi (fun j ↦ (u j : Filter ℕ)) i).comp
        (tendsto_snd.comp tendsto_snd)
    apply h₂.congr'
    filter_upwards [h₁.eventually (eventually_ge_atTop {i})] with x hx
    have hi : i ∈ x.2.1 := Finset.singleton_subset_iff.mp hx
    dsimp [get, pack]
    rw [Nat.unpair_pair, Function.leftInverse_invFun he]
    simp [read, hi]
