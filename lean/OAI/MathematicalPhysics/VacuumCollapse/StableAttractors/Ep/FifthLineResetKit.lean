module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineReset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentLine

/-!
# Reset estimates

`ResetKit` gives the properties used on the P and Q lines and in the
closing argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth Packet ER
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- Variation domain for resets. -/
abbrev PrintReady (h : ℋ TenF) : Prop :=
  (workV 20).Band 2 0.05 0 h

/-- A linear epoch response. -/
structure ResetMap (G : ℋ (TenF → ℤ → FVec)) : Prop where
  bd {h : ℋ TenF} : PrintReady h → (i : ℋ ℤ) → K.Bd 10 (G h i)
  add {h h' : ℋ TenF} : PrintReady h → PrintReady h' → (i : ℋ ℤ) →
    K.Negl (G (h + h') i - (G h i + G h' i))
  smul {h : ℋ TenF} : PrintReady h → ∀ {c : ℋ ℝ}, K.Bd 0 c → (i : ℋ ℤ) →
    K.Negl (G (c • h) i - c • G h i)
  sync {τ : RefTime} {h h' : ℋ TenF} : PrintReady h → PrintReady h' →
    τ.Agrees (workV 20) h h' → τ.Sync (G h) (G h')
  plot {h : ℋ (ℝ → TenF)} : (∀ t : ℋ ℝ, K.Bd 0 t → PrintReady (h t)) →
    (workV 20).Plot .arc h → (i : ℋ ℤ) →
      K.Plot .arc (fun t => G (h t) i)

/-- Symbol estimates and linearity at a printing patch. -/
structure ResetEst (r : ℝ) (P : Patch ⟨K, r⟩) : Prop where
  sym (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {h : ℋ ℝ}
      (hh : (Scope.mk K r).Small h) :
    P.Sym 2 (reset r i l h)
  lead (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) :
    P.TwoTerm 2 (reset r i l)
      (Packet.root (Fin 2) ((printGlass false 0 0).phase (printChange i l)))
      (fun y => cx ((printGlass false 0 0).subLeft (printChange i l) y +
                     (4 * printBias i l) • 1))
  hplot (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {h : ℋ (ℝ → ℝ)}
      (hh : (Scope.mk K r).ArcSmall h) :
    K.Plot .arc (fun t => reset r i l (h t) P.z)
  dil (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {h t : ℋ ℝ}
      (hh : (Scope.mk K r).Small h) (hp : Ev (0 < t)) (ht : K.Mag 0 t) :
    K.Negl (reset r i l (t*h) (P.z.1, t • P.z.2) - t • reset r i l h P.z)
  add (i : ℋ ℤ) {l l' : ℋ LF} (hl : PrintDir l) (hl' : PrintDir l') {h : ℋ ℝ}
      (hh : (Scope.mk K r).Small h) :
    K.Negl (reset r i (l + l') h P.z - (reset r i l h P.z + reset r i l' h P.z))
  smul (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {c : ℋ ℝ} (hc : K.Bd 0 c)
      {h : ℋ ℝ} (hh : (Scope.mk K r).Small h) :
    K.Negl (reset r i (c • l) h P.z - c • reset r i l h P.z)
  sync {τ : RefTime} {l l' : ℋ LF} (hl : PrintDir l) (hl' : PrintDir l')
      (he : τ.Agrees lfView l l') {i : ℋ ℤ} (hi : τ.has (mark i))
      {h : ℋ ℝ} (hh : (Scope.mk K r).Small h) :
    K.Negl (reset r i l h P.z - reset r (i + τ.epochs) l' h P.z)

class ResetKit : Prop where
  est {r : ℝ} {P : Patch ⟨K, r⟩} :
    (r = p ∨ r = q) → Canon.World P.z.1 → z ≤ P.d → P.Fits (printGlass false 0 0) →
      ResetEst r P
  rFrame_ok : ResetMap rFrame
  frameGap_ok : ResetMap frameGap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
