module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Estimates

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

/-!
# Single-grid specification

Interface for the screen part of the Blackboard. Parameters are variables;
see structure `Budget` for the needed inequalities.
-/

open Geo Common P2

/-- Total cost allowance per visit at height cap `H`; width control from
`C` (chart-estimate constant), stride exponent `s`, mesh `δ`. -/
def cost (C : ℝ) (s : ℕ) (δ H : ℝ) :=
  C * (1 + s + (-Real.log δ) + (stride s : ℝ)^2 * H + 4 * H)

variable {k : Knob}

/-- Rate and cost hypotheses. `J` and `M` are respectively jets and multiplier
degree per unit probe scale. `lo`, `hi` cap heights for comparison pairs,
respectively for the static data (and may be equal). -/
structure Budget (p : Stage k) (d : Grain) (g s : ℕ) (C δ lo hi J M : ℝ) : Prop where
  c_pos : 0 < C
  mesh_pos : 0 < δ
  mesh_le : δ ≤ 1
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  jet_pos : 0 < J
  mul_pos : 0 < M
  fee : 2 * J * cost C s δ hi ≤ d.fee p
  slope : 2 * cost C s δ lo ≤ p.P ^ k.a
  width : 4 * J * cost C s δ lo ≤ strength p * p.P ^ (-3 * d.c k)
  gain : 3 * p.L * strength p ≤ M
  rank₁ : (4*M) / ((stride s : ℝ)^2 * J) ≤ 1
  rank₂ : 2^g * ((4*M) / ((stride s : ℝ)^2 * J)) ≤ p.P ^ (-10 * d.c k)

variable {p : Stage k} {d : Grain}
variable {O : Type} [CommRing O] {g n s : ℕ} {X : Sketch O n} {P : X.Pins g}
variable {K : Level} {i : O →+* K} {I menu : Type} {H : Grid X i s I menu}
variable {Y : Type} [AddCommGroup Y] {b : BinGame p K Y}

/-- Cells input required to compare data centred at `u` with data centred at `u'`. -/
def Tiled (H : Grid X i s I menu) (δ : ℝ) (d : Grain) (b : BinGame p K Y)
    (label : I → Y) (u u' : menu) (e : Y) : Prop :=
  ∀ v, ∃ c : Cells b d label v e, ∀ i j, ¬c.near i j →
    Separators v δ (fun t => X.ps (H.site t + H.z u)) (fun t => X.ps (H.site t + H.z u'))
      (fun t => c.source t = i) (fun t => c.target t = j)

/-- Packet properties, including the conditions under which we promise endpoints,
walks (matched probe matrices) and skips (a simpler comparison with a row loss). -/
structure Delivers (h : H.Sound P b.test) (δ lo J : ℝ) (ht : X.G.pt i → ℝ)
    (label : I → Y) (base : menu) (q : Packet d b menu) : Prop where
  at_base : q.base = base
  endpt (u : menu) (e : Y) :
    ht (H.z u) ≤ lo → Tiled H δ d b label base u e → q.Endpt u e
  walk (r : Request b) (π : ringAt r.v) (hπ : inc r.v π = r.π) (u u' : menu) :
    X.Congr (h.fits r.test) π (H.z u) (H.z u') →
    ht (H.z u) ≤ lo → ht (H.z u') ≤ lo → ht (H.z u' - H.z u) ≤ 4 * lo →
    Tiled H δ d b label u u 0 → Tiled H δ d b label u' u' 0 → q.Walk r u u'
  skips (v : FPlace K) (hv : v ∈ b.test) (π : ringAt v) (u u' : menu) :
    1 ≤ J → (g : ℝ)/J ≤ p.P ^ (-100 * d.x k) →
    v.abs (inc v π) ≤ Real.exp (-p.P) →
    X.Congr (h.fits hv) π (H.z u) (H.z u') → q.Skips v u u'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen
