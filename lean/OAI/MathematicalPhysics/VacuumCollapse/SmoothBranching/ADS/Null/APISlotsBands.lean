module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Analysis of state filters

After `Slots.Cuts` for exact identities. Here we take advantage also
of the *smoothness* of these particular masks, to place the operators
in the appropriate calculi for slot and kernel estimates (ADS Xflat,
Xray). In particular:

* Reflection averaging doesn't change the principal symbol.
* Filtering even through the Hessian gives kernel estimates at the
  scale, including the leading term.
* We specify a class of selectors to use in slot estimates. This
  way we can e.g. include a scaled connection extraction and still use
  the very same estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra RM Years Action
open scoped Matrix

section

variable {I J : Type}

def cutMask (p : ℝ) (ξ : V 4) : ℝ :=
  bumpBand (rad ξ / p)

def cutTMask (p : ℝ) (ξ : V 4) : ℝ :=
  cutMask p ξ * (1 - bumpLow (64 * (- ξ 0) / p))

def ventMask (p : ℝ) (ξ : V 4) : ℝ :=
  ventProfile (rad ξ / p)

def cutSym (p : ℝ) : FSym Ix.State Ix.State :=
  fun _ ξ => cutMask p ξ • 1

def cutTSym (p : ℝ) : FSym Ix.State Ix.State :=
  fun _ ξ => cutTMask p ξ • 1

def ventSym (p : ℝ) : FSym Ix.State Ix.State :=
  fun _ ξ => ventMask p ξ • 1

def stageSym [StagePt] (a : ASym I J) : FSym I J :=
  fun y => a y.2 (bothSolder pump y)

variable [Request] [Design] [Scene]

/-- Suitable for estimates at and above a given band, including the
overflow case. -/
structure Topper (p : Hy ℝ) (O : Hy (COp Ix.State I)) : Prop where
  one_le : Ev (1 ≤ p)
  column : Ev (∀ j i, O.get j i ≠ 0 → p / 16 ≤ lam i.1)
  time : Ev (∀ j i, O.get j i ≠ 0 → j.1.1 = i.1.1)
  regular (s : ℝ) (hs : 0 ≤ s) : Smooth .base (p ^ (-s)) s O
  smooth : Smooth .base 1 0 O
  rough : Rough .base 1 0 .T .T O

/-- An annular filter, with enough data to calculate principal terms.

Support in full frequency is required on the **input** side.
The symbol uses unscaled frequencies. -/
structure Selector [Fintype I] (p : Hy ℝ) (O : Hy (COp Ix.State I))
    (a : Hy (FSym Ix.State I)) : Prop extends Topper p O where
  upper : Ev (∀ j i, O.get j i ≠ 0 → lam i.1 ≤ 16 * p)
  focus : Focus .base 1 p O a
  snap (n k : ℕ) : Snap .cyl .base 1 p 1 n k O (expand p a)
  support : Ev (∀ y ξ, a y ξ ≠ 0 → rad ξ ∈ Set.Icc (p / 2) (2 * p))

class BandsAPI : Prop where
  cut {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Selector p (Null.cut p) (cutSym p)
  cutT {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Selector p (Null.cutT p) (cutTSym p)
  top {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Topper p (cutTop p)
  vent {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Focus .base 1 p (Null.vent p) (ventSym p)
  snap_vent {p : Hy ℝ} (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Snap .cyl .base 1 p 1 n k (Null.vent p) (expand p (ventSym p))

  deep_cut {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Deep (Null.cut p)
  deep_cutT {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Deep (Null.cutT p)
  deep_top {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Deep (cutTop p)
  deep_vent {p : Hy ℝ} (hp : Ev (1 ≤ p)) : Deep (Null.vent p)

class ExtractionBandsAPI [KitSym] [RawKit] : Prop where
  phase {p : Hy ℝ} {O : Hy (COp Ix.State Ix.State)} {a : Hy (FSym Ix.State Ix.State)}
    (h : Selector p O a) :
    Selector p (projectPhase ⊚ O) (fun y ξ => emptySym symPhase0 y ξ * a y ξ)
  conn {p : Hy ℝ} {O : Hy (COp Ix.State Ix.State)} {a : Hy (FSym Ix.State Ix.State)}
    (h : Selector p O a) :
    Selector p (p • (projectConn ⊚ O)) (fun y ξ => p • (emptySym symConn y ξ * a y ξ))
  frame {I : Type} [Fintype I] {p : Hy ℝ} {O : Hy (COp Ix.State I)} {a : Hy (FSym Ix.State I)}
    (h : Selector p O a) (j : Fin 4) :
    Selector p (p⁻¹ • (frameOp j ⊚ O)) (fun y ξ => (Complex.I * ξ j / p) • a y ξ)

  top_phase {p : Hy ℝ} {O : Hy (COp Ix.State Ix.State)}
    (h : Topper p O) : Topper p (projectPhase ⊚ O)
  top_conn {p : Hy ℝ} {O : Hy (COp Ix.State Ix.State)}
    (h : Topper p O) : Topper p (p • (projectConn ⊚ O))
  top_frame_conn {p : Hy ℝ} {O : Hy (COp Ix.State Ix.State)}
    (h : Topper p O) (j : Fin 4) : Topper p (frameOp j ⊚ projectConn ⊚ O)

namespace Selector

export ExtractionBandsAPI (phase conn frame)

end Selector

namespace Topper

-- Keep separate names to avoid ambiguity with `Selector`.

export ExtractionBandsAPI (top_phase top_conn top_frame_conn)

end Topper

/-- Combined support bounds of a `ThinCut`. -/
def bandShell (p : ℝ) : Set ℝ := {l | p / 16 ≤ l ∧ p / 2 - 6 ≤ l ∧ l ≤ 2 * p + 6}

/-- Conclusions of single-scale calculus for an order zero Hessian
operator with symbol `d`, of cost `A`. -/
structure HessianBands (A : Hy ℝ) (X : Hy (COp Ix.State Ix.State))
    (d : Hy (FSym Ix.State Ix.State)) : Prop where
  omb_one : OMB .base (full 1) (full 1) X A
  omb_neg_one : OMB .base (full (-1)) (full (-1)) X A
  snap {I J : Type} [Fintype I] [Fintype J] {p : Hy ℝ}
    {L : Hy (COp Ix.State J)} {R : Hy (COp I Ix.State)}
    {a : Hy (FSym Ix.State J)} {c : Hy (FSym I Ix.State)}
    (hp : Ev (1 ≤ p)) (hl : Focus .base 1 p L a) (hr : Focus .base 1 p R c) (n : ℕ) :
    Snap .cyl .base A p 1 n 1 (L ⊚ X ⊚ R)
      (expand p fun y ξ => a y ξ * d y ξ * c y ξ)
  snap₂ {I J : Type} [Fintype I] [Fintype J] {p q : Hy ℝ}
    {L : Hy (COp Ix.State J)} {R : Hy (COp I Ix.State)}
    {a : Hy (FSym Ix.State J)} {c : Hy (FSym I Ix.State)}
    (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q)) (hpq : p ≲ q) (hqp : q ≲ p)
    (hl : Focus .base 1 p L a) (hr : Focus .base 1 q R c) (n : ℕ) :
    Snap .cyl .base A p 1 n 1 (L ⊚ X ⊚ R)
      (expand p fun y ξ => a y ξ * d y ξ * c y ξ)
  gap {S T : Hy (Set ℝ)} (h : Ev (lamGap S T)) :
    OMB .base (full (-1)) (full 1) (lamSlice S ⊚ X ⊚ lamSlice T) A
  band_gap {p q : Hy ℝ} (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q))
    (h : Ev (256 * p ≤ q ∨ 256 * q ≤ p)) :
    OMB .base 1 1 (lamSlice (bandShell p) ⊚ X ⊚ lamSlice (bandShell q)) (A / (p * q))
  high_gap {p q : Hy ℝ} (hp : Ev (1 ≤ p)) (h : Ev (256 * p ≤ q)) :
    OMB .base 1 1 (lamSlice (bandShell p) ⊚ X ⊚ lamSlice (Set.Ici (q / 16))) (A / (p * q))
  vent_gap {p : Hy ℝ} (hp : Ev (1 ≤ p)) :
    OMB .base (full (-1)) (full 1) (lamSlice (bandShell p) ⊚ X ⊚ (1 - vent p)) A
  vent_gap_l2 {p : Hy ℝ} (hp : Ev (1 ≤ p)) :
    OMB .base (full (-1)) 1 (lamSlice (bandShell p) ⊚ X ⊚ (1 - vent p)) (A / p)

class ThroughAPI [Stage] [KitSym] [RawKit] [Kit] : Prop where
  actual : HessianBands 1 opK (stageSym symK)
  empty : HessianBands 1 opEmpty (emptySym symK)
  sub : HessianBands kitSize (opK - opEmpty) (stageSym symK - emptySym symK)

  u_snap {I J : Type} [Fintype I] [Fintype J] {p : Hy ℝ}
    {L : Hy (COp Ix.State J)} {R : Hy (COp I WaveIx)}
    {a : Hy (FSym Ix.State J)} {c : Hy (FSym I WaveIx)}
    (hp : Ev (1 ≤ p)) (hl : Focus .base 1 p L a) (hr : Focus .base 1 p R c) (n : ℕ) :
    Snap .cyl .base (p ^ (0.5 : ℝ)) p 1 n 1 (L ⊚ injectU ⊚ R)
      (expand p fun y ξ => a y ξ * stageSym symU y ξ * c y ξ)
  u_gap {S T : Hy (Set ℝ)} (h : Ev (lamGap S T)) :
    OMB .base (full (-1.5)) 1 (lamSlice S ⊚ injectU ⊚ lamSlice T) 1

end

section
variable [Period] {p : ℝ} {X : COp Ix.State Ix.State}

theorem ThinCut.shell (h : ThinCut p X) {j i} (hne : X.get j i ≠ 0) :
    lam i.1 ∈ bandShell p :=
  ⟨h.lower hne, h.lower' hne, h.upper' hne⟩

theorem ThinCut.shell_ap (h : ThinCut p X) {x j} (hne : X x j ≠ 0) :
    lam j.1 ∈ bandShell p := by
  obtain ⟨_,hi,-⟩ := exists_of_ap_ne hne
  exact h.shell (h.symm hi)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
