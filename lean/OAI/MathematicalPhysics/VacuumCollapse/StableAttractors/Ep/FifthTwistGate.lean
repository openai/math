module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistBare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock

/-!
# Full twist, gate and legs

`GateTwist` class. See `GateProof`.

Applies to nonlinear steps on trace families passing the twisted
shift test and size conditions; no plot hypothesis on untranslated
input traces. As in `Bare`, the physical cap `y` corresponds to width
cap `y - a` on traces; event velocity `d` in Minkowski width coordinates.

Also `RelayTwist` for the pared relay rule (priced).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth
variable [Epoch]

/-- Velocity hypothesis floor. Higher floor is due to elliptic cutoffs
and print legs. -/
def TwistRange (g : ℋ Gate) (y : ℝ) : Prop :=
  a ≤ y ∧ (1.1 * z ≤ y ∨ Ev g.zone.Supply)

/-- Trace data for full twist. -/
structure GateMoves (y : ℝ) (g : ℋ Gate) (f : ℋ (ℝ → LF)) (u : ℋ (ℝ → Feed))
    (d : ℋ (X 4)) (ω : ℋ (Addr → X 3 → ℝ)) : Prop where
  le : y ≤ 0.051
  range : TwistRange g y
  data : ∀ t : ℋ ℝ, K.Bd 0 t → ∃ c, StepData 0.051 c g (f t) (u t)
  lf : ∀ t : ℋ ℝ, K.Bd 0 t → LFGood y 1.001 (f t)
  plot : lfView.Plot .arc f
  fine : K.Fine (y - a) d
  shifts : ShiftGate g d ω
  inputs {i : ℋ Addr} : Ev (i ∈ g.ins) →
    K.TrTwists ((g.label i).proj.mv d) (ω i) (fun t => u t i)

/-- Displace in Minkowski width coordinates. -/
def minkMove [Cur] (g : Gate) (j : ℤ) (x d : X 4) : X 4 :=
  let s := sillAt g.addr j
  s.inv (s.coords x + H.val⁻¹ • d)

def minkWidth [Cur] (g : Gate) (j : ℤ) (x : X 4) : X 4 :=
  H.val • (sillAt g.addr j).coords x

/-- Displace in duct coordinates. Time in physical units; labels in
width units, convention at the root interaction gate. -/
def legMove [Cur] (c : Cell) (i : Addr) (x : X 4) (b : ℝ) (v : X 3) : X 4 :=
  let p := c.port i
  let l := c.tube p
  l.emb (X.cons (l.time x + b)
    (fromLocal p c.vertex (toLocal p c.vertex (l.labels x) + v)))

def LFRun [Cur] (g : Gate) (f : LF) (u : Feed) (c : Cell) (tag : FieldTag) : X 4 → ER.Ten ℂ :=
  c.run f (g.unprice u) tag .lf

/-- Shift conclusions: at launch and at receipt (also priced); for low fields
in both interaction and leg, including modified shift off gate contact. -/
structure GateTwistLaw (y : ℝ) (g : ℋ Gate) (f : ℋ (ℝ → LF)) (u : ℋ (ℝ → Feed))
    (d : ℋ (X 4)) (ω : ℋ (Addr → X 3 → ℝ)) (j : ℋ ℤ) : Prop where
  twist_launch {i : ℋ Addr} (hi : Ev (i ∈ g.ports)) :
    K.TrTwists ((g.label i).proj.mv d) (ω i) (fun t => launch (f t) g j (g.unprice (u t)) i)

  twist_step {i : ℋ Addr} {y₀ : ℝ} {T B : ℋ (X 3 → X 3)} (hi : Receipt g i y₀ T B) :
    K.TrTwists (T ((g.label i).proj.mv d)) (fun w => ω i (B w))
      (fun t => step (f t) g j (g.unprice (u t)) i)

  twist_priced {i : ℋ Addr} (hi : Ev (i ∈ g.links)) :
    K.TrTwists ((g.tx i).A.mv ((g.label i).proj.mv d)) (fun w => ω i ((g.tx i).back w))
      (fun t => g.step (f t) j (u t) i)

  gate_plot (tag : ℋ FieldTag) {x : ℋ (X 4)}
      (hx : (Cell.view (Cell.gate g j)).has x) :
    K.Plot .arc (fun t => LFRun g (f t) (u t) (Cell.gate g j) tag (minkMove g j x (t • d)))

  gate_extra (tag : ℋ FieldTag) {x : ℋ (X 4)}
      (hx : (Cell.view (Cell.gate g j)).has x)
      (hout : ¬ K.Bd 0 (minkWidth g j x))
      {d' : ℋ (X 4)} (hf : K.Fine (y - a) d')
      (hp : ∀ i : ℋ Addr, Ev (i ∈ g.ports) →
        K.Bd 0 ((g.label i).proj.mv (minkWidth g j x)) →
        Ev ((g.label i).proj.mv d' = (g.label i).proj.mv d)) :
    K.Plot .arc (fun t => LFRun g (f t) (u t) (Cell.gate g j) tag (minkMove g j x (t • d')))

  leg_plot (hy : 1.1 * z ≤ y)
      (tag : ℋ FieldTag) {i : ℋ Addr} (hi : Ev (i ∈ g.ports))
      {b : ℋ ℝ} (hb : K.Fine y b)
      {x : ℋ (X 4)} :
    let c : ℋ Cell := (Cell.gate g j).sail i
    (Cell.view c).has x →
    K.Plot .arc (fun t =>
      LFRun g (f t) (u t) c tag
        (legMove c i x (t*b) (t • (g.label i).proj.mv d)))

/-- Cap conclusions with a common screen. As in `Bare`, trace cap improvements
from any prior cap bound. -/
structure GateCapLaw (y : ℝ) (g : ℋ Gate) (f : ℋ LF) (u : ℋ Feed)
    (τ : ℋ (X 4)) (j : ℋ ℤ) : Prop where
  cap_launch {i : ℋ Addr} (hi : Ev (i ∈ g.ports)) {b c : ℝ} :
    Safe b c (launch f g j (g.unprice u) i) →
    Safe (y - a) c (launch f g j (g.unprice u) i)

  cap_step {i : ℋ Addr} {y₀ : ℝ} {T B : ℋ (X 3 → X 3)} (hi : Receipt g i y₀ T B)
      {b c : ℝ} :
    Safe b c (step f g j (g.unprice u) i) →
    Safe (y - a) c (step f g j (g.unprice u) i)

  cap_priced {i : ℋ Addr} (hi : Ev (i ∈ g.links)) {b c : ℝ} :
    Safe b c (g.step f j u i) →
    Safe (y - a) c (g.step f j u i)

  /-- Gate low fields: sharp cap off contact, tangentially everywhere. -/
  gate_plot (tag : ℋ FieldTag) {x : ℋ (X 4)}
      (hx : (Cell.view (Cell.gate g j)).has x) {d : ℋ (X 4)}
      (hd : K.Fine (y - a) d)
      (ht : K.Bd 0 (minkWidth g j x) → Ev (dotProduct τ d = 0)) :
    K.Plot .arc (fun t => LFRun g f u (Cell.gate g j) tag (minkMove g j x (t • d)))

  gate_cap (tag : ℋ FieldTag) :
    ((Cell.view (Cell.gate g j)).restrict (fun x => ¬ K.Bd 0 (minkWidth g j x))).Cap y
      (LFRun g f u (Cell.gate g j) tag)

  leg_cap (hy : 1.1 * z ≤ y)
      (tag : ℋ FieldTag) {i : ℋ Addr} (hi : Ev (i ∈ g.ports)) :
    let c : ℋ Cell := (Cell.gate g j).sail i
    (Cell.view c).Cap y (LFRun g f u c tag)

/-- Twists through full gate. -/
class GateTwist : Prop where
  law {y : ℝ} {g : ℋ Gate} {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
      {d : ℋ (X 4)} {ω : ℋ (Addr → X 3 → ℝ)}
      (h : GateMoves y g f u d ω) (j : ℋ ℤ) :
    GateTwistLaw y g f u d ω j

  cap {y c : ℝ} {g : ℋ Gate} {f : ℋ LF} {u : ℋ Feed}
      (h : StepData y c g f u) (hr : TwistRange g y)
      {τ : ℋ (X 4)} (ht : Glide (y - a) g τ)
      (j : ℋ ℤ) :
    GateCapLaw y g f u τ j

/-- Priced relay (including corrections in powers of pumps). -/
structure RelayLaws (g : ℋ Gate) (k i : ℋ Addr) (j : ℋ ℤ) : Prop where
  twist {y : ℝ} (hy : a ≤ y ∧ y ≤ 0.051)
      {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)} {v : ℋ (ℝ → Profile)}
      (data : ∀ t : ℋ ℝ, K.Bd 0 t → ∃ c, StepData 0.051 c g (f t) (u t))
      (hf : ∀ t : ℋ ℝ, K.Bd 0 t → LFGood y 1.001 (f t))
      (hp : lfView.Plot .arc f)
      {d : ℋ (X 4)} {ω : ℋ (Addr → X 3 → ℝ)}
      (hd : K.Fine (y - a) d) (hs : ShiftRow g k d ω)
      (hu : ∀ p : ℋ Addr, Ev (p ∈ g.ins) → Ev (p ≠ i) →
        K.TrTwists ((g.label p).proj.mv d) (ω p) (fun t => u t p))
      (hv : ∀ t : ℋ ℝ, K.Bd 0 t → ∃ c : ℝ, K.Rapid (0.051 - a) c (v t))
      (ht : K.Twists ((g.label i).proj.mv d) (leafFreq true g k i (ω i)) v) :
    let o := ((g.recipe.row k).out : ℋ Addr)
    K.Twists ((g.tx o).A.mv ((g.label o).proj.mv d))
      (fun w => ω o ((g.tx o).back w))
      (fun t => g.pricedRelay (f t) j k i 1 (u t) (v t))

  cap {y : ℝ} (hy : a ≤ y) {τ : ℋ (X 4)}
      (hg : GlideRow (y - a) g k τ)
      {f : ℋ LF} {u : ℋ Feed} {p : ℝ} (data : StepData y p g f u)
      {v : ℋ Profile} {q : ℝ} (hv : K.Rapid (y - a) q v)
      {b c : ℝ} :
    K.Rapid b c (g.pricedRelay f j k i 1 u v) →
    K.Rapid (y - a) c (g.pricedRelay f j k i 1 u v)

  screen {τ : ℋ (X 4)} (hs : SingleScreen (χ / 4) g k τ)
      {f : ℋ LF} {u : ℋ Feed} {p : ℝ} (data : StepData (a + χ / 4) p g f u)
      {v : ℋ Profile} {q : ℝ} (hv : K.Rapid (χ / 4) q v)
      {w : ℋ (X 3)} (hw : ¬ K.Negl (g.pricedRelay f j k i 1 u v w)) :
    let o := ((g.recipe.row k).out : ℋ Addr)
    ∃ y : ℋ (X 3),
      K.Bd (-(χ / 8)) (y - (g.label i).proj.mv
        (((g.label o).screen τ).mv ((g.tx o).back w))) ∧
      ¬ K.Negl (v y)

class RelayTwist : Prop where
  relay {g : ℋ Gate} (hg : OnBoard g)
      {k i : ℋ Addr} (h : RelayLink g k i) (j : ℋ ℤ) :
    RelayLaws g k i j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
