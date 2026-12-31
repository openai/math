module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapForce

/-!
# Averaged traps

ADS, membrane. Commutator and angular averaging estimates.

* `sob_qMeanError`: even-order oscillator bound for remainder on replacing
  a narrower source by the point kernel. Commute in the angular integral,
  so even a singular kernel doesn't cost derivatives. Stated on any
  representative of the remainder for convenience.
* `sob_qMeanTrap_zero`: fixed width. Trap averaged with any mean-zero
  angular weight stays bounded at the same Sobolev order, despite the log
  growth. Useful for modulation.
* `price_spill`, `price_spill_sub`: modulation, W²¹-cost source of
  any width. The scenario to have in mind is turning on a narrow satellite,
  interacting with an already present broader species: good bounds through
  five orders, Lipschitz through three, even as target width varies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
variable [Zoom]

/-- Trap averaged against a complex angular density.
May also take derivatives (see `logTrapβ`). -/
def qMeanTrap (d : List TrapD) (m : K → KC) (σ s t : K)
    (w v u : Y → KC) : Y → KC :=
  fun y => ∫ᶻ x, m x * logTrapβ d s t (σ * x / 2) w v u y ∂circleZ

/-- A class of smooth angular densities. -/
structure QMeanWeight (m : K → KC) : Prop where
  lifts : Lifts m
  periodic : PeriodicAngle m
  hol (x) : Hol m (disc 0 x)
  small (n x) : (iterZ n m x (fun _ => 1)).abs ≲ₖ 1

/-- Modulated forcing term. `s` is target width and `t` variable source
width. As for `trap` but `d` derivatives allowed in the integrand. -/
def spill (σ : K) (d : List TrapD) (s : K) (t : K → K)
    (w v : Pattern KC) (ψ : K) (u : Y → KC) : Y → KC :=
  fun y => ∫ᶻ x, (1 - K.cos x) •
    logTrapβ d s (t (ψ - x)) (σ * x / 2) (w (ψ - x)) (v (ψ - x)) u y ∂circleZ

theorem trap_eq_spill (a b : Bowl) (w v : Pattern KC) (ψ : K) (u : Y → KC) :
    trap a b w v ψ u =
    spill a.sign [] (a.width ψ) b.width w v ψ u := rfl

def spillLinear (σ : K) (d : List TrapD) (s : K) (t : K → K)
    (w v : Pattern KC) (ψ : K) : (Y → KC) →ₗ[K] (Y → KC) where
  toFun := spill σ d s t w v ψ
  map_add' a b := by
    funext y
    simp only [spill, logTrapβ_add_u, Pi.add_apply, smul_add, integralZ_add]
  map_smul' c a := by
    funext y
    simp only [spill, logTrapβ_smulK_u, Pi.smul_apply, smul_comm _ c, integralZ_smul,
      RingHom.id_apply]

@[simp] theorem spillLinear_apply (σ : K) (d : List TrapD) (s : K) (t : K → K)
    (w v : Pattern KC) (ψ : K) (u : Y → KC) :
    spillLinear σ d s t w v ψ u = spill σ d s t w v ψ u := rfl

/-- W²¹ condition on modulated source. -/
structure SpillSource (w : Pattern KC) : Prop where
  web : ∃ p, Web p 0 0 w
  price : Price 0 w
  first (x) : Price 0 (knorm2 (difZ w x 1))
  second : Price 0 (∫ᶻ x, knorm2 (difZ (fun z => difZ w z 1) x 1) ∂circleZ)

/-- Similarly on source widths (relative). -/
structure SpillWidth (t : K → K) : Prop where
  ribbon : ∃ p, Ribbon p t
  nz (x) : t x ≠ 0
  first (x) : Price 0 (difZ t x 1 / t x)
  second : Price 0 (∫ᶻ x, |difZ (fun z => difZ t z 1) x 1 / t x| ∂circleZ)

end

local macro "∀soft3 " w:ident v:ident u:ident s:ident t:ident ", " b:term : term =>
  `(∀ [Zoom] {$w $v $u : Y → KC} {$s $t : K},
    SoftZ $w → SoftZ $v → SoftZ $u → $s ≠ 0 → $t ≠ 0 → $b)

class TrapTheory : Prop where
  /- Size in angles -/
  integralZ_qSize_four : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    (∫ᶻ x, qSize x u ^ 4 ∂circleZ) ≲ₖ knorm2 u ^ 4

  integralZ_qSize_four_half : ∀ [Zoom] {u : Y → KC} {σ : K}, SoftZ u → σ ^ 2 = 1 →
    (∫ᶻ x, qSize (σ * x / 2) u ^ 4 ∂circleZ) ≲ₖ knorm2 u ^ 4

  /- Averaging with uniform widths -/
  band_qMeanTrap : ∀ [Zoom] {w v u : Y → KC} {p q : ℝ} {s t : K} {m : K → KC},
    Band p w → Band p v → Band q u → 0 ≤ p → 0 ≤ q →
    s ≠ 0 → t ≠ 0 → Price (p - q) (s / t) → Lifts m →
    ∀ d σ, Band q (qMeanTrap d m σ s t w v u)

  soft_qMeanTrap : ∀soft3 w v u s t, ∀ {m : K → KC}, Lifts m →
    ∀ d σ, SoftZ (qMeanTrap d m σ s t w v u)

  kip2_qMeanTrap : ∀soft3 w v u s t, ∀ {z : Y → KC}, SoftZ z →
    ∀ {m : K → KC}, Lifts m → ∀ d σ,
    kip2 z (qMeanTrap d m σ s t w v u) =
      ∫ᶻ x, m x * kip2 z (logTrapβ d s t (σ * x / 2) w v u) ∂circleZ

  sob_qMeanError : ∀soft3 w v u s t, ∀ {m : K → KC} {σ : K} {r : Y → KC},
    QMeanWeight m → σ ^ 2 = 1 → SoftZ r →
    (∀ z, SoftZ z → kip2 z r = ∫ᶻ x, m x * qError [] s t (σ * x / 2) w v u z ∂circleZ) →
    ∀ j a b : ℕ, Even j → j ≤ a → j ≤ b → j < a + b →
    sob j r ≲ₖ qFee (t / s) * sob a w * sob b v * sob j u

  sob_qMeanTrap_zero : ∀ [Zoom] {w v u : Y → KC} {m : K → KC} {σ : K},
    SoftZ w → SoftZ v → SoftZ u → Lifts m → PeriodicAngle m → σ ^ 2 = 1 →
    (∫ᶻ x, m x ∂circleZ) = 0 → ∀ j,
    sob j (qMeanTrap [] m σ 1 1 w v u) ≲ₖ
      K.sqrt (∫ᶻ x, (m x).abs ^ 2 ∂circleZ) * sob (max j 4) w * sob (max j 4) v * sob j u

  qMeanWeight_phase : ∀ [Zoom] (k : ℤ), QMeanWeight (fun x => KC.phase (k * x))

  qMeanWeight_cos : ∀ [Zoom] (k : ℤ),
    QMeanWeight (fun x => (1 - K.cos x) • KC.phase (k * x))

  /- Modulated forcing -/
  band_spill : ∀ [Zoom] {w v : Pattern KC} {u : Y → KC} {s : K} {t : K → K} {p : ℝ},
    SpillSource w → SpillSource v → Band 0 u → s ≠ 0 → SpillWidth t →
    0 ≤ p → (∀ x, Price (-p) (s / t x)) →
    ∀ σ d ψ, Band p (spill σ d s t w v ψ u)

  price_spill : ∀ [Zoom] {w v : Pattern KC} {u : Y → KC} {s σ : K} {t : K → K}
    {d : List TrapD},
    SpillSource w → SpillSource v → Band 0 u → s ≠ 0 → SpillWidth t →
    Price 0 (knorm2 u) → σ ^ 2 = 1 → .angle ∉ d →
    ∀ ψ, Price 0 (sob 5 (spill σ d s t w v ψ u))

  price_spill_sub : ∀ [Zoom] {w v : Pattern KC} {u : Y → KC} {s s' σ : K} {t : K → K}
    {d : List TrapD},
    SpillSource w → SpillSource v → Band 0 u → s ≠ 0 → SpillWidth t →
    Price 0 (knorm2 u) → σ ^ 2 = 1 → .angle ∉ d → |s' / s - 1| ≤ 1 / 2 →
    ∀ ψ ψ',
      Price 0 (sob 3 (spill σ d s' t w v ψ' u - spill σ d s t w v ψ u) /
        (|s' / s - 1| + |ψ' - ψ|))

export TrapTheory (
  integralZ_qSize_four integralZ_qSize_four_half band_qMeanTrap soft_qMeanTrap kip2_qMeanTrap
  sob_qMeanError sob_qMeanTrap_zero qMeanWeight_phase qMeanWeight_cos band_spill price_spill
  price_spill_sub)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
