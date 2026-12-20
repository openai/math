module
public import OAI.NumberTheory.EllipticRank.Oracle.Blend
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-!
## Reward and Global preserved by slim moderate sums

Stated here as rules: easiest used by goal type, e.g.
`refine Reward.sum ?_`, then goal is the joint Reward property
on pairs (further arguments may be needed for elaboration).
-/

open Oracle HMeasure

variable {G : Scale} {I J : Obj} {f : I → J → G.R}

theorem Global.reval {μ : I → HMeasure J}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hμ : IsInternal μ := by is_internal) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨μ,rfl⟩ := hμ
  obtain ⟨r,hr⟩ := hf
  refine of_approx (fun i => heval (μ i) (fun j => r (ipair i j))) (fun i => ?_)
  exact reval_approx _ (by legal) (fun j => by simpa using hr (ipair i j))

theorem Reward.reval {μ : I → HMeasure J}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hμ : IsInternal μ := by is_internal) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨μ,rfl⟩ := hμ
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨n,en⟩ : ∃ n : I ⟶ᵢ J ⟶ᵢ Menu, ∀ i j, n i j = m (ipair i j) := by
    standardize
    exact ⟨_,fun _ _ => rfl⟩
  refine of_menus S (fun i => Oracle.mix (μ i) (n i)) (fun i => offers_mix _ (fun j _ => ?_))
  rw [en]
  simpa using o (ipair i j)

theorem Global.rexpect {P : I → HDist J}
    [∀ i, SlimSupport (HDist.measure (P i))]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hP : IsInternal P := by is_internal) :
    Global (fun i => rexpect (P i) (f i)) := by
  obtain ⟨P,rfl⟩ := hP
  exact .reval hf

theorem Global.sumOn {s : I → HFinset J} [∀ i, G.Light (s i)]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hs : IsInternal s := by is_internal) :
    Global (fun i => G.sumOn (s i) (f i)) := by
  obtain ⟨s,rfl⟩ := hs
  exact .reval hf

theorem Global.sum [G.Small J]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z))) :
    Global (fun i => G.sum (f i)) :=
  have := G.small_hFinite J
  .sumOn hf

theorem Reward.rexpect {P : I → HDist J}
    [∀ i, SlimSupport (HDist.measure (P i))]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hP : IsInternal P := by is_internal) :
    Reward (fun i => rexpect (P i) (f i)) := by
  obtain ⟨P,rfl⟩ := hP
  exact .reval hf

theorem Reward.sumOn {s : I → HFinset J} [∀ i, G.Light (s i)]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hs : IsInternal s := by is_internal) :
    Reward (fun i => G.sumOn (s i) (f i)) := by
  obtain ⟨s,rfl⟩ := hs
  exact .reval hf

theorem Reward.sum [G.Small J]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z))) :
    Reward (fun i => G.sum (f i)) :=
  have := G.small_hFinite J
  .sumOn hf

end OAI.NumberTheory.RankCircuits.NSA
