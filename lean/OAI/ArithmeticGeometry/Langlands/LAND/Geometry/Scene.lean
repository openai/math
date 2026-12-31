module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Room
public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Filler
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cofinal room families and profile runs
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open Equiv (Perm)
open Filter Topology

def fleck (n : ℕ) : ℝ := 1 / (n+1)
theorem fleck_pos (n : ℕ) : 0 < fleck n := by unfold fleck; positivity
theorem fleck_zero : Tendsto fleck atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem eventually_choose {κ : Type} {u : Filter κ} {X : κ → Type} [∀ i, Nonempty (X i)]
    {p : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∃ x, p i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in u, p i (x i) := by
  choose! x hx using (fun i (hi : ∃ x, p i x) => hi)
  exact ⟨x, h.mono hx⟩

private theorem diagonal {κ : Type} {u : Filter κ} (ci : ∃ g : κ → ℕ, Tendsto g u atTop)
    (p : κ → ℝ → Prop) (h : ∀ r, 0 < r → ∀ᶠ i in u, p i r) :
    ∃ δ : κ → ℝ, Tendsto δ u (𝓝 0) ∧ ∀ᶠ i in u, p i (δ i) := by
  classical
  obtain ⟨g,hg⟩ := ci
  let k i := Nat.findGreatest (fun n => p i (fleck n)) (g i)
  have hk : Tendsto k u atTop :=
    tendsto_atTop.2 fun n => by
      filter_upwards [hg.eventually (eventually_ge_atTop n), h _ (fleck_pos n)] with i hi hp
      exact Nat.le_findGreatest hi hp
  refine ⟨fleck ∘ k, fleck_zero.comp hk, ?_⟩
  filter_upwards [h _ (fleck_pos 0)] with i hi
  exact Nat.findGreatest_spec (P := fun n => p i (fleck n)) (Nat.zero_le _) hi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Scene (b : Bar E) where
  κ : Type
  u : Ultrafilter κ
  r : κ → Room b
  ci : ∃ g : κ → ℕ, Tendsto g u atTop
  pal : Tendsto (fun i => (r i).pal) u atTop
  err : Tendsto (fun i => (r i).e) u (𝓝 0)

namespace Scene

variable {b : Bar E} (S : Scene b)

abbrev Track := ∀ i, Perm (S.r i).I

def Runs (m : Profile E) (σ τ : S.Track) : Prop :=
  ∃ δ : S.κ → ℝ, Tendsto δ S.u (𝓝 0) ∧ ∀ᶠ i in S.u, (S.r i).Shows m (σ i) (τ i) (δ i)

variable {ι : Type} [Finite ι]

private theorem realizes (m : Multiset (ι → E)) (e : ℝ) (he : 0 < e) :
    ∀ᶠ k in S.u, ∃ σ : ι → Perm (S.r k).I, ∀ i j,
      (S.r k).Shows (readPair m i j) (σ i) (σ j) e := by
  filter_upwards [S.pal.eventually (filler m he)] with k hk
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨fun _ => 1, fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨t,hrow,hpair⟩ := hk
    let R := S.r k
    have hc : (m+t).card = Fintype.card R.I := by
      simpa only [readRow, Room.pal, Multiset.card_map, card_hist]
        using congrArg Multiset.card (hrow (Classical.ofNonempty : ι))
    obtain ⟨x,hx⟩ := histogram_size _ hc
    rw [← hx] at hrow
    simp only [readRow, map_hist, Room.pal] at hrow
    choose σ hσ using (fun i => align (hrow i))
    refine ⟨σ, fun i j => ⟨_, hpair i j, ?_⟩⟩
    rw [← readPair_add, ← hx, readPair, map_hist]
    simp only [profileOf,hσ]
    rfl

theorem onCloud (m : Multiset (ι → E)) :
    ∃ σ : ι → S.Track, ∀ i j, S.Runs (readPair m i j) (σ i) (σ j) := by
  let p k e := ∃ σ : ι → Perm (S.r k).I, ∀ i j,
    (S.r k).Shows (readPair m i j) (σ i) (σ j) e
  obtain ⟨δ,hδ,h⟩ := diagonal S.ci p (S.realizes m)
  unfold p at h
  obtain ⟨σ,hσ⟩ := eventually_choose h
  exact ⟨fun i k => σ k i, fun i j => ⟨δ,hδ,hσ.mono fun _ hk => hk i j⟩⟩

theorem canRun (m : Profile E) : ∃ σ τ, S.Runs m σ τ := by
  let f (p : E × E) (i : Bool) := if i then p.2 else p.1
  obtain ⟨σ,hσ⟩ := S.onCloud (m.map f)
  exact ⟨σ false, σ true, by simpa [readPair, Function.comp_def,f] using hσ false true⟩

end Scene
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
