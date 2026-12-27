module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology

/-!
# Sequential continuity
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]


open Paired

theorem τ_sub_tendsto
    {R : ℕ → ZMod 2 → Ban 𝕜 P}
    (x y : ∀ n, Blocks (R n))
    (hx : ∀ n, IsDiff (x n)) (hy : ∀ n, IsDiff (y n))
    (rx : RapidPair (fun n => Pair.mk _ _ (hx n)))
    (ry : RapidPair (fun n => Pair.mk _ _ (hy n)))
    (fx : TightFill (fun n => Pair.mk _ _ (hx n)))
    (fy : TightFill (fun n => Pair.mk _ _ (hy n)))
    (h : ∀ t i a, Tendsto (fun n => ocost ((x n).get t i - (y n).get t i) a) atTop (𝓝 0)) :
    Tendsto (fun n => τ (Pair.mk _ _ (hx n)) - τ (Pair.mk _ _ (hy n))) atTop (𝓝 0) := by
  exact Internal.τ_sub_tendsto x y hx hy rx.tame ry.tame fx fy h

theorem L_sub_tendsto
    {X : ℕ → Ban 𝕜 P}
    (f g : ∀ n, X n ⟶ X n) [∀ n, IsIso (f n)] [∀ n, IsIso (g n)]
    (rf : Rapid (fun n => f n - 𝟙 _)) (rg : Rapid (fun n => g n - 𝟙 _))
    (tf : Tight (fun n => inv (f n))) (tg : Tight (fun n => inv (g n)))
    (h : ∀ a, Tendsto (fun n => ocost (f n - g n) a) atTop (𝓝 0)) :
    Tendsto (fun n => L (f n) - L (g n)) atTop (𝓝 0) := by
  exact Internal.L_sub_tendsto f g rf.tame rg.tame tf tg h


theorem τ_tendsto (X : Pair (Ban 𝕜 P) (ZMod 2))
    (x : ℕ → Blocks X.R) (hx : ∀ n, IsDiff (x n))
    (rx : RapidPair (fun n => Pair.mk _ _ (hx n)))
    (fx : TightFill (fun n => Pair.mk _ _ (hx n)))
    (rX : FastPair X) (hX : Acyclic X)
    (h : ∀ t i, Tendsto (fun n => (x n).get t i) atTop (𝓝 (X.blocks.get t i))) :
    Tendsto (fun n => τ (Pair.mk _ _ (hx n))) atTop (𝓝 (τ X)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact τ_sub_tendsto x (fun _ => X.blocks) hx (fun _ => X.isDiff)
    rx rX.rapidPair fx hX.tightFill (fun t i => tendsto_iff_ocost.mp (h t i))

theorem L_tendsto {X : Ban 𝕜 P}
    (f : ℕ → (X ⟶ X)) (g : X ⟶ X) [∀ n, IsIso (f n)] [IsIso g]
    (rf : Rapid (fun n => f n - 𝟙 _)) (tf : Tight (fun n => inv (f n)))
    (rg : Fast (g - 𝟙 _))
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => L (f n)) atTop (𝓝 (L g)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact L_sub_tendsto f (fun _ => g) rf rg.rapid tf (Tight.const _) (tendsto_iff_ocost.mp h)

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
