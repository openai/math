module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Impl.Pad

/-!
# Dyadic torsion: wide rapid-approximation regime
-/

public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol Paired

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

theorem WidePair.trimPair {X : Pair (Ban 𝕜 P) (ZMod 2)}
    (h : WidePair (fun _ : Unit => X)) : TrimPair X :=
  fun t i => (h t i).with_tight (Tight.const _)

theorem tight_of_conv {A B : Ban 𝕜 P} {f : ℕ → (A ⟶ B)} {g : A ⟶ B}
    (hf : Tendsto f atTop (𝓝 g)) : Tight f := by
  suffices h : Tight (fun n => f n - g) by
    simpa using h.add (Tight.const g)
  rw [tight_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_iff_ocost.mp hf 0).eventually (ge_mem_nhds hε))
  have : ∀ᶠ t in atTop, ∀ n : Fin N, ocost (f n - g) t ≤ ε :=
    eventually_all.mpr fun _ => (ocost_tendsto _).eventually (ge_mem_nhds hε)
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop 0).and this).exists
  refine ⟨t,fun n => ?_⟩
  rcases lt_or_ge n N with h|h
  · exact ht' ⟨n,h⟩
  · exact (ocost_mono _ ht).trans (hN n h)

theorem WidePair.tame_of_conv
    (X : Pair (Ban 𝕜 P) (ZMod 2))
    (x : ℕ → Blocks X.R) (hx : ∀ n, IsDiff (x n))
    (rx : WidePair (fun n => Pair.mk _ _ (hx n)))
    (h : ∀ t i, Tendsto (fun n => (x n).get t i) atTop (𝓝 (X.blocks.get t i))) :
    TamedPair (fun n => Pair.mk _ _ (hx n)) := by
  intro t i
  refine (rx t i).with_tight ?_
  have w := (tight_of_conv (h t i)).sub (Tight.const ((Blocks.basic X.R).get t i))
  cases t <;> exact w

theorem τ_tendsto_wide (X : Pair (Ban 𝕜 P) (ZMod 2))
    (x : ℕ → Blocks X.R) (hx : ∀ n, IsDiff (x n))
    (rx : WidePair (fun n => Pair.mk _ _ (hx n)))
    (fx : TightFill (fun n => Pair.mk _ _ (hx n)))
    (rX : WidePair (fun _ : Unit => X)) (hX : Acyclic X)
    (h : ∀ t i, Tendsto (fun n => (x n).get t i) atTop (𝓝 (X.blocks.get t i))) :
    Tendsto (fun n => τ (Pair.mk _ _ (hx n))) atTop (𝓝 (τ X)) := by
  exact τ_tendsto_tamed X x hx (rx.tame_of_conv X x hx h) fx rX.trimPair hX h

theorem L_eq_D_trim {X : Ban 𝕜 P} {f : X ⟶ X} [IsIso f] (hf : Trim (f - 𝟙 _))
    (hp : Det.Pivot f) : (L f : EReal) = Det.D f :=
  Det.Impl.L_eq_D_trim hf hp

theorem τ_pivot_D_trim (X : Pair (Ban 𝕜 P) (ZMod 2))
    (h : TrimPair X)
    (pn : ∀ i, Det.Pivot (X.blocks.p i)) (hp : ∀ i, IsIso (X.blocks.p i)) :
    τ X = (Det.D (X.blocks.p 1)).toReal - (Det.D (X.blocks.p 0)).toReal := by
  rw [τ_pivot_trim X h hp, ← L_eq_D_trim (h.p _) (pn _), ← L_eq_D_trim (h.p _) (pn _),
    EReal.toReal_coe, EReal.toReal_coe]

theorem τ_pivot_D_wide (X : Pair (Ban 𝕜 P) (ZMod 2))
    (h : WidePair (fun _ : Unit => X))
    (pn : ∀ i, Det.Pivot (X.blocks.p i)) (hp : ∀ i, IsIso (X.blocks.p i)) :
    τ X = (Det.D (X.blocks.p 1)).toReal - (Det.D (X.blocks.p 0)).toReal := by
  exact τ_pivot_D_trim X h.trimPair pn hp

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
