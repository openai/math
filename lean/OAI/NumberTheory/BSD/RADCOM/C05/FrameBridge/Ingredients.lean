module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainAPI
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade

/-!
# Energy ingredients for the frame bridge
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR Energy OAI.NumberTheory.ShaFiniteness Gauss MeasureTheory

universe u

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

class Sharp : Prop where
  bound {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
      {d : Deg L (Form v)} {e : Euler v} (hd : d.EIGood e)
      (i : B) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [Std E] [Centered (gauss E)]
      (g : E →ₗ[ℝ] (v i → ℝ)) :
    let X := fun z ↦ Form.sq v i (g z)
    let T := avg (gauss E) X
    let P := fun z ↦ (d.test (X z)).opt
    B.κ i / 2 * avg (gauss E) (fun z ↦ size (P z) ^ 2) + e T T ≤
      (1 + B.κ i / 2) * avg (gauss E) (fun z ↦ pair (d.test T).opt (P z))

/-- Attainment (even for singular probes with admissible charges). -/
class Attainment : Prop where
  side {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
      {d : Deg L (Form v)} {e : Euler v} (hd : d.EIGood e)
      {ι : Type} [Fintype ι] {a : Side v ι} (ha : 0 ≤ a)
      {f} (hf : ∀ i, d.Adm (f i)) :
    let P := (d.side f a).opt
    d.Adm P ∧ (d.side f a).IsOpt P

section
variable {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]

/-- Allowed grading. -/
structure Usable (d : Deg L (Form v)) (e : Euler v) (c : FChain L) : Prop where
  strict : c.Strict
  reg : d.ChainReg c
  good : (d.grade c).EIGood e

variable (d : Deg L (Form v)) (e : Euler v)

structure TransportRules : Prop where
  grade {c} (hc : Usable d e c) {x} (hx : d.Adm x) :
    (d.grade c).Adm (c.gradeF x) ∧ d.fd x ≤ (d.grade c).fd (c.gradeF x)
  tr {c c'} (hc : Usable d e c) (hc' : Usable d e c') (r : c.Refine c')
      {x} (hx : (d.grade c).Adm x) :
    (d.grade c').Adm (r.trF x) ∧ (d.grade c).fd x ≤ (d.grade c').fd (r.trF x)
  translate {c} (hc : Usable d e c) (s : c.ι → ℝ) {x} (hx : (d.grade c).Adm x) :
    (d.grade c).Adm (WProd.translate s x) ∧
      (d.grade c).fd (WProd.translate s x) =
        (d.grade c).fd x + ∑ i, (c.mass i * s i) • d.means c i


/-- Conclusions of a successful refinement: preserves optimizer and
pairing, near-center. -/
def Near {ι : Type} [Fintype ι] {M : Type u} [RankLat M] {c : FChain M}
    (d : Deg L (Form v)) (f : ι → F L) (a : Side v ι)
    (d' : Deg c.Gr (Form v)) (tr : F L → F c.Gr) (ε : ℝ) : Prop :=
  let P := (d.side f a).opt
  dist (d'.side (fun i ↦ tr (f i)) a).opt (tr P) ≤ ε ∧
    (∃ s, dist (tr P) (c.center s) ≤ ε) ∧
    (∀ y, pair (tr P) (tr y) ≤ pair P y + ε * size y)

structure Zoomable (d : Deg L (Form v)) (e : Euler v) : Prop where
  grade {ι : Type} [Fintype ι] {a : Side v ι} (ha : 0 ≤ a)
      {f} (hf : ∀ i, d.Adm (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, Usable d e c ∧ Near d f a (d.grade c) c.gradeF ε
  refine {c} (hc : Usable d e c)
      {ι : Type} [Fintype ι] {a : Side v ι} (ha : 0 ≤ a)
      {f} (hf : ∀ i, (d.grade c).Adm (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c' : FChain L) (r : c.Refine c'),
      Usable d e c' ∧ Near (d.grade c) f a (d.grade c') r.trF ε

end

/-- Degree transport ingredients. -/
class Transport : Prop where
  rules {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
      {d : Deg L (Form v)} {e : Euler v} (hd : d.EIGood e) : TransportRules d e

/-- Existence of successful refinements. -/
class Zoom : Prop where
  zoom {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
      {d : Deg L (Form v)} {e : Euler v} (hd : d.EIGood e) : Zoomable d e

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
