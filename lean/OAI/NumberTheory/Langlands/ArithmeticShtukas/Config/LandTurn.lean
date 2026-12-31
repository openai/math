module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Hue
import OAI.NumberTheory.Langlands.Sounds

/-!
# Compactness in the turns
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Config

private def Bound (m : ℤ) (k : Option ℤ) := ∀ n ∈ k, m ≤ n

open Coil in
private lemma hue_limit (p : Nat.Primes) {m : ℤ} {k : I → Option ℤ}
    (h : ∀ᶠ i in U.f, Bound m (k i)) :
    ∃ n, Bound m n ∧ ∀ d, ∀ᶠ i in U.f,
      (hue p (k i)).α - (hue p n).α ∈ Tags.integralDepth p _ d := by
  by_cases w : ∃ n : ℤ, ∀ᶠ i in U.f, k i = some n
  · obtain ⟨n,hn⟩ := w
    obtain ⟨i,hi,he⟩ := (h.and hn).exists
    rw [he] at hi
    exact ⟨some n, hi, fun d => hn.mono fun _ e => by
      rw [e, sub_self]
      exact zero_mem _⟩
  · refine ⟨none, by simp [Bound], fun d => ?_⟩
    obtain ⟨B,hB⟩ := eventually_atTop.mp (hue_tail p d)
    have z : ∀ᶠ i in U.f, ∀ b : Set.Ico m B, k i ≠ some b.1 :=
      eventually_all.mpr fun b => Ultrafilter.eventually_not.mpr fun h => w ⟨_,h⟩
    filter_upwards [h,z] with i hi hz
    cases e : k i with
    | none => rw [sub_self]; exact zero_mem _
    | some n =>
      exact hB n (le_of_not_gt fun l => hz ⟨n,hi n e,l⟩ e)

variable (l : g.setup.Scope p) {f : Face}

lemma pond_tones (m : ℤ) :
    Pond l (g.tones p '' {k | ∀ j, ∀ n ∈ k j, m ≤ n}) where
  standard := by
    rintro _ ⟨k,_,rfl⟩
    exact g.tones_standard l _ k
  limit {I U Z} h := by
    obtain ⟨k,hk⟩ := U.eventually_exists.mp
      (show ∀ᶠ i in U.f, ∃ k, (∀ j, Bound m (k j)) ∧ g.tones p k = Z i from h)
    choose n b t using fun j => hue_limit p (k := fun i => k i j) (hk.mono fun _ h => h.1 j)
    refine ⟨g.tones p n, ⟨n,b,rfl⟩, fun d => ?_⟩
    filter_upwards [hk, eventually_all.mpr fun j => t j d] with i hk ht
    rw [← hk.2]
    intro j
    rcases j with j|j
    · exact ht j
    · exact Fin.elim0 j

lemma plainLag_fitting {k : I → g.d.High → ℤ}
    {X : I → Col → g.clock.Color}
    (pos : ∀ᶠ i in U.f, ∀ j, 0 ≤ k i j)
    (colors : ∀ a ∈ f, ∃ t, g.d.Range g.clock (Real.log p) t ∧
      Tendsto (fun i => X i a) U.f (𝓝 t)) :
    Terrain.Fitting U f (fun i => g.plainLag l (k i) (X i)) :=
  plain_fitting (pond_tones l 0)
    (pos.mono fun i hi => by
      refine ⟨some ∘ _, ?_, rfl⟩
      rintro (j|j) _ ⟨⟩
      · exact le_refl _
      · exact hi j) colors

variable (g p) in
lemma tags_lids {k : I → g.d.High → ℤ}
    (turn : ∀ j, Tendsto (fun i => k i j) U.f atTop)
    (d : ℝ) : ∀ᶠ i in U.f,
      TagSynch d (g.tags p (g.d.highFold (k i)).turn) (g.lids p) := by
  filter_upwards [eventually_all.mpr fun j => (turn j).eventually (Coil.hue_tail p d)]
    with i hi
  rintro ((j|j)|j)
  · change (Coil.hue p (some 0)).α - (Coil.hue p (some 0)).α ∈ _
    rw [sub_self]
    exact zero_mem _
  · exact hi j
  · exact Fin.elim0 j

lemma plainLag_climate {k : I → g.d.High → ℤ}
    {x : Col → g.clock.Color} {X : I → Col → g.clock.Color}
    (turn : ∀ j, Tendsto (fun i => k i j) U.f atTop)
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (x a))
    (colors : ∀ a ∈ f, Tendsto (fun i => X i a) U.f (𝓝 (x a))) :
    Terrain.Climate U f (fun i => g.plainLag l (k i) (X i)) (g.plain l (g.lids p) x) :=
  plain_climate (g.lids_standard l _) hx (g.tags_lids p turn) colors

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
