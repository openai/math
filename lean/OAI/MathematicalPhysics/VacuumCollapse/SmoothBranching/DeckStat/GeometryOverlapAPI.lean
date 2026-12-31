module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.RawLite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# The short overlap lemma

* Helpers for raw-ray convergence
* Interface: vacuum uniqueness in combination with ray comparisons
  determines an overlap map which even converges through first
  derivatives. See `Overlap`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

set_option autoImplicit false

open Bichar Ultra Set Filter Topology

section
open SmoothBranching.Extensions Ultra.Extensions

variable {s₀ t₀ : ℝ} {s t u : Hy ℝ} {e₀ : Phase} {e : Hy Phase}

public lemma near_tx {y : Hy (V 3)} {y₀ : V 3}
    (hs : Near (𝓝 s₀) s) (hy : Near (𝓝 y₀) y) :
    Near (𝓝 (tx s₀ y₀)) (tx s y) :=
  (hs.prodMk hy).map_nhds (continuous_fst.tx continuous_snd).continuousAt

public lemma near_sp {x : Hy (V 4)} {x₀ : V 4} (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (sp x₀)) (sp x) :=
  hx.map_nhds continuous_sp.continuousAt

public lemma near_uIcc (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hu : Ev (u ∈ uIcc s t)) : ∃ u₀ ∈ uIcc s₀ t₀, Near (𝓝 u₀) u := by
  have mi : Near (𝓝 (s₀ ⊓ t₀)) (s ⊓ t) := hs.tendsto.min ht.tendsto
  have ma : Near (𝓝 (s₀ ⊔ t₀)) (s ⊔ t) := hs.tendsto.max ht.tendsto
  obtain ⟨a, ha⟩ := exists_lt (s₀ ⊓ t₀)
  obtain ⟨b, hb⟩ := exists_gt (s₀ ⊔ t₀)
  have h : Ev (u ∈ Icc a b) := by
    filter_upwards [(Near.const _).ev_lt mi ha, ma.ev_lt (.const _) hb, hu] with i hi hj hu
    exact Icc_subset_Icc hi.le hj.le hu
  obtain ⟨u₀, _, hc⟩ := isCompact_Icc.exists_near h
  exact ⟨u₀, ⟨mi.le hc hu.left, hc.le ma hu.right⟩, hc⟩

public lemma RawLite.through {U : Set (V 4)} {g : Hy Met} {g₀ : Met}
    {Z : Hy (Set (V 4))} (h : RawLite U g g₀) (hp : Through g₀ U s₀ e₀ t₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
    (hs0 : Ev (0 ≤ s)) (ht0 : Ev (0 ≤ t))
    (hz : ∀ u₀ ∈ uIcc s₀ t₀, ∀ {x : Hy (V 4)}, Near (𝓝 (tx u₀ (ray g₀ s₀ e₀ u₀).1)) x →
      Ev (0 ≤ x 0) → Ev (x ∈ Z)) :
    Ev (Through g Z s e t) := by
  have mem : Ev (∀ u ∈ uIcc s t, tx u (ray g s e u).1 ∈ Z) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨u₀, hu₀, cu⟩ := near_uIcc hs ht hu
    have hu0 : Ev (0 ≤ u) := by
      filter_upwards [hs0, ht0, hu] with i hs ht hu
      exact (le_min hs ht).trans hu.1
    exact hz u₀ hu₀ (near_tx cu (h.flow (hp.sub hu₀) hs he cu hs0 hu0).2.fst) (by simpa)
  filter_upwards [(h.flow hp hs he ht hs0 ht0).1, mem] with i hi hm
  exact ⟨hi, hm⟩

end

namespace Overlap

open scoped Matrix.Norms.Elementwise

/-!
## Setup: actual vacuum pair and convergence through nonnegative times

`p` vacuum, with conformal counterpart `g`; `h` vacuum. They agree
on initial data near `a`. Both `g` and `h` converge with raw rays to `g₀`.
-/

public structure Vac (p : Met) (x : V 4) : Prop where
  sliced : Sliced (p x)
  cd : ContDiffAt ℝ 40 p x
  ricci : Coord.ricci p x = 0

public structure Seam (g p h : Met) (w : V 4 → ℝ) (x : V 4) : Prop where
  left : Vac p x
  right : Vac h x
  pos : 0 < w x
  cd : ContDiffAt ℝ 40 w x
  conf : g x = w x ^ 2 • p x

public structure Setting (a : V 4) (U : Set (V 4)) (g₀ : Met) (g p h : Hy Met)
    (w : Hy (V 4 → ℝ)) : Prop where
  time : a 0 = 0
  nbd : ∀ᶠ x in 𝓝 a, 0 ≤ x 0 → x ∈ U
  left : RawLite U g g₀
  right : RawLite U h g₀
  vac {x : Hy (V 4)} : Near (𝓝 a) x → Ev (0 ≤ x 0) → Ev (∀ᶠ y in 𝓝 x, Seam g p h w y)
  data {y : Hy (V 3)} : Near (𝓝 a) (tx 0 y) →
    Ev (Coord.sliceData p 0 y = Coord.sliceData h 0 y)

public class API : Prop where
  /-- Gauge change in a neighborhood of the initial cut. -/
  gauge {a : V 4} {U : Set (V 4)} {g₀ : Met} {g p h : Hy Met} {w : Hy (V 4 → ℝ)}
    (s : Setting a U g₀ g p h w) :
    ∃ f : Hy (V 4 → V 4), ∀ᶠ x₀ in 𝓝 a, ∀ x : Hy (V 4), Near (𝓝 x₀) x → Ev (0 ≤ x 0) →
      Ev ((Change.mk f w 1).At g h x ∧ (x 0 = 0 → f ∘ tx 0 =ᶠ[𝓝 (sp x)] tx 0)) ∧
        NearJet 1 f id x x₀

end Overlap

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
