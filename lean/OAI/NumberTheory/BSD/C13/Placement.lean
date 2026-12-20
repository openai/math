module

public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C04.Slot.Nodes
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C13.Amplify.Gain
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic

@[expose] public noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C13

/-- A vertical placement of dimension `d`. -/
structure Placement (A : AC) (pr : Set Nat.Primes) (d : ℕ) where
  R : RDiag A pr
  pkt : PacketData (Fin d) R

namespace Placement

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {d : ℕ}

/-- Vertical placement clauses. In particular `C` is a permissible degree
constant for the slot budgets. -/
structure Valid (P : Placement A pr d) (V : PlaceEnv A pr) (rel : Relabel V)
    (a : ℚ) (C : ℝ) : Prop where
  d_pos : 0 < d
  a_pos : 0 < a
  full : P.R.Full V
  degree : P.R.DegreeBound C
  rho_pos : 0 < P.R.rho
  packet : PacketLaw V rel (Fin d) P.R (fun _ => a) P.pkt
  cheap (B : Box) (i : Fin d) (g : Dyad) (r : ℝ) :
    Tendsto (fun t =>
      (P.R.slot (B.shift t) (B.shift t).m).fee
        (P.pkt (B.shift t) (B.shift t).m i g r)) atBot (𝓝 0)

variable {P : Placement A pr d} {V : PlaceEnv A pr} {rel : Relabel V}
  {a : ℚ} {C : ℝ}

theorem Valid.mono {C' : ℝ} (hp : P.Valid V rel a C) (h : C ≤ C') :
    P.Valid V rel a C' :=
  { hp with degree := hp.degree.mono h }

theorem Valid.slot_pos (hp : P.Valid V rel a C) (B : Box) (w : ℝ) :
    0 < (P.R.slot B w).rank := by
  rw [hp.full.slot_rank]
  exact mul_pos hp.rho_pos B.m_pos

end Placement
end OAI.NumberTheory.BSD.C13

namespace OAI.NumberTheory.BSD.C13
open C07

/-- Pair a vertical placement with a horizontal bundle and packets. -/
structure Arena (A : AC) (pr : Set Nat.Primes) (d : ℕ) where
  P : Placement A pr d
  H : A.Bundle
  tab : Fin d → Dyad → ℝ → H.DCut

namespace Arena

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {d : ℕ}

section
variable (G : Arena A pr d) (B : Box) (w : ℝ)

/-- Ambient bundle of the paired placement on box `B` at scalar width `w`. -/
abbrev obj := G.P.R.slot B w ⊗ᵦ G.H

def slot (b : Box) : (G.obj B w).DCut :=
  G.P.R.slotCut B w b ⊗ᵈ ⊤

def v (i : Fin d) (g : Dyad) (r : ℝ) : (G.obj B w).DCut :=
  G.P.pkt B w i g r ⊗ᵈ ⊤

def h (i : Fin d) (g : Dyad) (s : ℝ) : (G.obj B w).DCut :=
  ⊤ ⊗ᵈ G.tab i g s

variable (σ : Fin d → Dyad)

def rect (i : Fin d) (g : Dyad) (r s : ℝ) : (G.obj B w).DCut :=
  G.v B w i g r ⊓ G.h B w i (g + σ i) s

/-- Positive-match cone with dyadic offsets, generic fiber. -/
def cone (l e : ℝ) : (G.obj B w).DCut :=
  coneCut B (G.slot B w) (G.rect B w σ) l e

end

section
variable (G : Arena A pr d) (p : A.Point) (B : Box) (w : ℝ)

def slotAt (b : Box) : (p.obj (G.obj B w)).DCut :=
  p.dspec (G.obj B w) (G.slot B w b)

def vAt (i : Fin d) (g : Dyad) (r : ℝ) : (p.obj (G.obj B w)).DCut :=
  p.dspec (G.obj B w) (G.v B w i g r)

def hAt (i : Fin d) (g : Dyad) (s : ℝ) : (p.obj (G.obj B w)).DCut :=
  p.dspec (G.obj B w) (G.h B w i g s)

variable (σ : Fin d → Dyad)

def rectAt (i : Fin d) (g : Dyad) (r s : ℝ) : (p.obj (G.obj B w)).DCut :=
  G.vAt p B w i g r ⊓ G.hAt p B w i (g + σ i) s

/-- Positive-match cone with dyadic offsets, at point `p`. -/
def coneAt (l e : ℝ) : (p.obj (G.obj B w)).DCut :=
  coneCut B (G.slotAt p B w) (G.rectAt p B w σ) l e

theorem coneAt_gen (l e : ℝ) : G.coneAt A.genPoint B w σ l e = G.cone B w σ l e := rfl

end

open scoped HeckeWeil.AR.DualLen

/-- Rules for one cone, at one point. -/
structure RulesAt (G : Arena A pr d) (p : A.Point) (a c : ℚ)
    (B : Box) (w : ℝ) (σ : Fin d → Dyad) (l e : ℝ) : Prop where
  spec : p.dspec (G.obj B w) (G.cone B w σ l e) = G.coneAt p B w σ l e
  many : ConeRules B (G.slotAt p B w) (G.vAt p B w)
    (fun i g => G.hAt p B w i (g + σ i)) (fun _ => a) (fun _ => c)
    l e (G.coneAt p B w σ l e)
  single (hd : d = 1) (i : Fin d) : DiagRules B (G.slotAt p B w)
    (G.vAt p B w i) (fun g => G.hAt p B w i (g + σ i)) a c
    l e (G.coneAt p B w σ l e)

/-- Fixed-width rules for an arena. -/
def Rules (G : Arena A pr d) (V : PlaceEnv A pr) (a c : ℚ) : Prop :=
  ∀ (B : Box) (w : ℝ) (σ : Fin d → Dyad) {l e : ℝ},
    B.band.upper ≤ l → 0 < e → e < harm (B.band.lower * a) c / 4 →
    ∀ {p : A.Point}, p.Good V.place → G.RulesAt p a c B w σ l e

namespace Rules

variable {G : Arena A pr d} {V : PlaceEnv A pr} {a c : ℚ} (hr : G.Rules V a c)
  (B : Box) (w : ℝ) (σ : Fin d → Dyad) {l e : ℝ}
  (hl : B.band.upper ≤ l) (he : 0 < e) (hs : e < harm (B.band.lower * a) c / 4)
include hr hl he hs

theorem many :
    ConeRules B (G.slot B w) (G.v B w) (fun i g => G.h B w i (g + σ i))
      (fun _ => a) (fun _ => c) l e (G.cone B w σ l e) :=
  (hr B w σ hl he hs (A.genPoint_good _)).many

theorem single (hd : d = 1) (i : Fin d) :
    DiagRules B (G.slot B w) (G.v B w i) (fun g => G.h B w i (g + σ i))
      a c l e (G.cone B w σ l e) :=
  (hr B w σ hl he hs (A.genPoint_good _)).single hd i

end Rules
end Arena
end OAI.NumberTheory.BSD.C13

namespace OAI.NumberTheory.BSD.C13
open C07

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {d : ℕ}

namespace Arena

/-- Cheap singleton cone clause (used when `d = 1`). -/
def Single (G : Arena A pr d) (a c : ℚ) (ε C : ℝ) : Prop :=
  ∀ (B : Box) (σ : Fin d → Dyad) {l D x : ℝ},
    B.band.upper ≤ l → 0 < D → D ≤ x → x ≤ min (B.band.lower * a) c / 8 →
      ∃ e ∈ Set.Ioo (x - D) x,
        (G.obj B B.m).DGood (G.cone B B.m σ l e) ∧
        (G.obj B B.m).fee (G.cone B B.m σ l e) ≤
          (G.obj B B.m).rank * (ε * B.band.upper + C * singleFee B a c D)

/-- Join of cones with tests. -/
def tested (G : Arena A pr d) (B : Box) (w : ℝ)
    {τ : Type} (σ : τ → Fin d → Dyad) (K : A.Bundle) (k : τ → K.DCut)
    (l e : ℝ) : (G.obj B w ⊗ᵦ K).DCut :=
  testedJoin (fun j => G.cone B w (σ j) l e) k

/-- Amplified cone cost clause, given horizontal tester family. -/
def Cheap (G : Arena A pr d) (a c : ℚ) (ε C : ℝ) (Z : ℚ → A.Bundle)
    (z : ∀ c', Fin d → Dyad → ℝ → (Z c').DCut) : Prop :=
  ∀ (B : Box) {τ : Type} [Finite τ]
    (σ : τ → Fin d → Dyad) (K : A.Bundle) (k : τ → K.DCut)
    {l D x : ℝ} {a' c' : ℚ} {F : ℝ},
    K.Neutral → 0 < K.rank → (∀ j, K.DGood (k j)) →
    B.band.upper ≤ l → 0 < D → D ≤ x → x ≤ min (B.band.lower * a) c / 8 →
    Gain d B.band.lower a c a' c' → 0 ≤ F →
    (∀ v ∈ Set.Ioc (0 : ℝ) x,
      (Z c' ⊗ᵦ K).cost (statistic (z c') σ k v) ≤ ↑((Z c' ⊗ᵦ K).rank * F)) →
    ∃ e ∈ Set.Ioo (x - D) x,
      (∀ j, (G.obj B B.m).DGood (G.cone B B.m (σ j) l e)) ∧
      (G.obj B B.m ⊗ᵦ K).DGood (G.tested B B.m σ K k l e) ∧
      (G.obj B B.m ⊗ᵦ K).fee (G.tested B B.m σ K k l e) ≤
        (G.obj B B.m ⊗ᵦ K).rank * (ε * B.band.upper + C * powerFee B d a' c' D F)

end Arena

/-- Witness falls in the rules range. -/
theorem witness_bounds {D x e ν : ℝ} {a c : ℚ}
    (hν : 0 < ν) (ha : 0 < a) (hc : 0 < c)
    (hDx : D ≤ x) (hx : x ≤ min (ν * a) c / 8)
    (he : e ∈ Set.Ioo (x - D) x) :
    0 < e ∧ e < harm (ν * a) c / 4 := by
  refine ⟨(sub_nonneg.mpr hDx).trans_lt he.1, he.2.trans_le ?_⟩
  apply hx.trans
  rw [show (8:ℝ) = 2*4 by norm_num, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (min_half_le_harm (by positivity) (by positivity))
    (by norm_num)

end OAI.NumberTheory.BSD.C13
