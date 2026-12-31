module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Damping transfer API

* Stability for fixed periods. In particular, `Freq` (hence `Ma`) stability
  only needs Lite comparison (cf. SB Ma2).
* Stability in strong comparison, also without fixed period. The `Modeled`
  hypothesis will also give uniform constants for physical ray estimates.
* Transfer in spatial charts (including passing disk to annulus).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

open Cyl Ultra Bichar Set Filter
open scoped Topology

/-- At every dyadic window we converge to a model. -/
def Modeled (P : Fabric → Prop) (g : Hy Fabric) : Prop :=
  ∀ j : Hy ℤ, ∃ h : Fabric, P h ∧
    TendsCOn 2 uf (fun _ => recenter j g) h X

theorem Modeled.mono {P Q : Fabric → Prop} {g : Hy Fabric}
    (h : Modeled P g) (hp : ∀ u, P u → Q u) : Modeled Q g := by
  intro j
  obtain ⟨u, hu, ht⟩ := h j
  exact ⟨u, hp _ hu, ht⟩

def StableRecenter (P : Fabric → Prop) : Prop :=
  ∀ ⦃g⦄, P g → ∀ j : ℤ, P (recenter j g)

def spatialLift (φ : V 3 → V 3) (z : V 4) : V 4 :=
  tx (z 0) (φ (sp z))

class TransferAPI : Prop where
  /-- Lite stability with fixed period. No comparison needed outside U. -/
  ev_lite {P ν : ℝ} {K : Set (V 3)} {g : Hy Met} {h : Met} {U : Set (V 4)}
    (hh : Freq ν h K) (hK : IsCompact K)
    (hP : 0 < P) (hp : Ev (Bichar.shift P g = g))
    (hl : Lite uf (@g) h U) (hu : {z | sp z ∈ K} ⊆ U) :
    Ev (Freq ν g K)

  ma_lite {p : ℕ} {ν : ℝ} {g : Hy Fabric} {h : Fabric}
    (hh : Ma ν h)
    (hp : 0 < p) (he : Echo p h) (he' : Ev (Echo p g))
    (hl : Lite uf (fun _ => met g) (met h) X) :
    Ev (Ma ν g)

  ev_i {p : ℕ} {ν : ℝ} {g : Hy Fabric} {h : Fabric}
    (hh : Calm ν (gi h) coreI) (hb : Base h)
    (hp : 0 < p) (he : Echo p h) (he' : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Ev (Calm ν (gi g) coreI)

  ev_d {p : ℕ} {ν : ℝ} {g : Hy Fabric} {h : Fabric}
    (hh : Calm ν (gd h) coreD) (hb : Base h)
    (hp : 0 < p) (he : Echo p h) (he' : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Ev (Calm ν (gd g) coreD)

  freq_congr {ν : ℝ} {K : Set (V 3)} {g h : Met}
    (hh : Freq ν h K) (he : ∀ z : V 4, sp z ∈ K → g =ᶠ[𝓝 z] h) :
    Freq ν g K

  congr {ν : ℝ} {K : Set (V 3)} {g h : Met}
    (hh : Calm ν h K) (he : ∀ z : V 4, sp z ∈ K → g =ᶠ[𝓝 z] h) :
    Calm ν g K

  spatial {ν : ℝ} {K L : Set (V 3)} {g h : Met}
    (hh : Calm ν h L) (φ ψ : V 3 → V 3)
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (hl : Function.LeftInverse ψ φ)
    (hm : MapsTo φ K L) (hK : IsCompact K)
    (he : ∀ z : V 4, sp z ∈ K →
      Regular g z ∧ Regular h (spatialLift φ z) ∧
      g =ᶠ[𝓝 z] fun y => pull (h (spatialLift φ y)) (jacmat (spatialLift φ) y)) :
    Calm ν g K

  freq_e {ν : ℝ} {g : Fabric}
    (hd : Freq ν (gd g) coreD) (hb : Base g)
    (hc : ∀ x ∈ X, ContDiffAt ℝ 2 g x) (r : ℝ) :
    Freq ν (ge g) {x | rad x ∈ Icc 0.115 r}

  stableBase : StableRecenter Base
  stableMa {ν : ℝ} : StableRecenter (Ma ν)
  stableGentle {k : ℕ} : StableRecenter (Gentle k)

  of_step {P : Fabric → Prop} {g : Hy Fabric}
    (hP : StableRecenter P) {q : ℕ} (hq : 0 < q)
    (h : ∀ j : Hy ℤ, ∃ h : Fabric, P h ∧
      TendsCOn 2 uf (fun _ => recenter (j * q) g) h X) :
    Modeled P g

  of_echo {P : Fabric → Prop} {p : ℕ} {g : Hy Fabric} {h : Fabric}
    (hP : StableRecenter P) (hh : P h)
    (hp : 0 < p) (he : Echo p h) (he' : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Modeled P g

  of_cdGauge {P : Fabric → Prop} {p : ℕ} {g : Hy Fabric} {h : Fabric}
    (hP : StableRecenter P) (hh : P h)
    (hp : 0 < p) (he : Echo p h) (hc : IsCd 2 h)
    (ht : (cdGauge 2).Tendsto (@g) uf h) :
    Modeled P g

  ev_base {g : Hy Fabric} : Modeled Base g →
    Ev (Base g ∧ ∀ x ∈ X, ContDiffAt ℝ 2 g x)
  ev_ma {ν : ℝ} {g : Hy Fabric} : Modeled (Ma ν) g → Ev (Ma ν g)
  ev_gentle {k : ℕ} {g : Hy Fabric} : Modeled (Gentle k) g → Ev (Gentle k g)

  ma_ends {g : Fabric} {ν : ℝ} (hb : Base g)
    (hc : ∀ x ∈ X, ContDiffAt ℝ 2 g x)
    (ht : ∀ j : Hy ℤ, (∀ n : ℤ, Ev (n ≤ |j|)) →
      ∃ h : Fabric, Ma ν h ∧ TendsCOn 2 uf (fun _ => recenter j g) h X) :
    Ma ν g
  gentle_ends {g : Fabric} {k : ℕ} (hb : Base g)
    (hc : ∀ x ∈ X, ContDiffAt ℝ 2 g x)
    (ht : ∀ j : Hy ℤ, (∀ n : ℤ, Ev (n ≤ |j|)) →
      ∃ h : Fabric, Gentle k h ∧ TendsCOn 2 uf (fun _ => recenter j g) h X) :
    Gentle k g

export TransferAPI (stableBase stableMa stableGentle)

namespace Modeled
export TransferAPI (of_step of_echo of_cdGauge ev_base ev_ma ev_gentle)
end Modeled

namespace Calm
export TransferAPI (ev_i ev_d congr spatial)
end Calm

namespace Freq
export TransferAPI (ev_lite freq_e)
alias congr := TransferAPI.freq_congr
end Freq

variable [TransferAPI] {k p : ℕ} {ν : ℝ} {g : Hy Fabric} {h : Fabric}

theorem stableDamped : StableRecenter (Damped k) := stableMa

theorem Modeled.ev_damped : Modeled (Damped k) g → Ev (Damped k g) :=
  TransferAPI.ev_ma

alias Ma.ev_lite := TransferAPI.ma_lite

theorem Ma.ev (hh : Ma ν h)
    (hp : 0 < p) (he : Echo p h) (he' : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Ev (Ma ν g) :=
  (Modeled.of_echo stableMa hh hp he he' ht).ev_ma

theorem Damped.ev (hh : Damped k h)
    (hp : 0 < p) (he : Echo p h) (he' : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Ev (Damped k g) :=
  hh.ma.ev hp he he' ht

theorem Gentle.ev (hh : Gentle k h)
    (hp : 0 < p) (he : Echo p h) (he' : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Ev (Gentle k g) :=
  (Modeled.of_echo stableGentle hh hp he he' ht).ev_gentle

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping
