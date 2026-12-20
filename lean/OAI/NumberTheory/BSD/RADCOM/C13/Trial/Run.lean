module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Raw
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Helpers
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade
import OAI.NumberTheory.BSD.RADCOM.C13.StockAPI

/-!
# Running comparisons at a given box and tail
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section
variable [EvalTheory]

namespace Route

variable (r : Route) (B : Box)

abbrev mkrs := marks r.p
abbrev diag := r.mkrs.tail
abbrev pin := r.diag r.w r.A
abbrev ctr := r.mkrs.center (fun _ => r.w) (fun _ => r.A) r.t
abbrev ver := r.V.pen B B.mass

/-- Source for diagonal pricing. -/
abbrev token := basis r.p r.base r.T.E B

abbrev bid (e L : ℝ) (a c : ℚ) := cone r.p (r.src a c) B e L

end Route

structure Run (r : Route) (B : Box) (ta tw : ℚ) (e L : ℝ) where
  P : Pen r.T r.D.C
  F : Pen r.T r.D.C
  g : HMat ℕ → r.D.G.Arr
  f : r.D.C.Arr
  safe : Safe B ta tw e L
  height : 0 < B.h
  v : ta < r.w
  z : tw < r.A
  opens : OpenAt r.q r.b (Y r.d) (vw r.d r.w) (off r.w r.t) B B.mass (r.ver B) f
  deck : Deck r.M B (r.ver B) r.p F
  panel : Panel r.M (r.ver B) r.p ta tw P (restricted r.p ta tw F)
  relay : Relay r.s r.M r.o.J r.p B ta tw P g
  stable : Stable r.s r.M r.o.J r.p B ta tw P (restricted r.p ta tw F) g

end

namespace Run
variable [EvalTheory] {r : Route} {B : Box} {ta tw : ℚ} {e L : ℝ}
    (x : Run r B ta tw e L)

theorem start [Deal] [Grade] [RFTransport]
    (h : Safe B ta tw e L) (ht : 0 < B.h) (v : ta < r.w) (z : tw < r.A) :
    Nonempty (Run r B ta tw e L) := by
  obtain ⟨P,F,g,d,p,l⟩ := Deal.exists_deck r.i r.Q r.R r.K r.M r.j r.o r.v r.V r.Q' r.s
    r.p B ta tw r.stock.toAxis (r.stock.gen_eq ..) r.spread ht (r.balance B)
    h.ta_pos h.tw_pos
  obtain ⟨f,hf⟩ := r.opened.opens B B.mass
  exact ⟨P,F,g,f,h,ht,v,z,hf,d,p,l,Grade.stable r.i r.Q r.R r.K r.M r.j r.o r.v r.V r.Q' r.s
    r.p B ta tw P _ g r.stock.toAxis r.posts h.ta_pos h.tw_pos ht p l⟩

/-- F on the tail. -/
abbrev F₀ := restricted r.p ta tw x.F

/-- Final step from center to target. -/
abbrev ender := x.f * r.aim.Z.id

/-- A cone cut carried over F, matching (after a spectator)
on all simultaneous diagonal widths, on the tail. -/
structure Cargo (τ) (X : HMat ℕ → r.D.G.Cut) : Prop
    extends Amp.Primary r.mkrs x.F₀ ta tw X where
  eq {a c} : ta < a → tw < c →
    X (r.diag a c) = r.bid B e L a c τ * (r.D.η.ob r.H).full

lemma ctr_mem : r.ctr ∈ x.F₀.dom := x.panel.center_mem (fun _ => x.v) (fun _ => x.z) _

variable {a c : ℚ}

include x

lemma vpos (ha : ta < a) : 0 < a := x.safe.ta_pos.trans ha
lemma zpos (hc : tw < c) : 0 < c := x.safe.tw_pos.trans hc

variable (ha : ta < a) (hc : tw < c)
include ha hc

lemma diag_core : r.diag a c ∈ x.P.dom :=
  x.panel.diag_mem (fun _ => ha) (fun _ => hc)

lemma diag_mem : r.diag a c ∈ x.F₀.dom :=
  x.panel.diag_mem_full (fun _ => ha) (fun _ => hc)

lemma diag_core_obj : x.P.obj (r.diag a c) = r.token B a c := by
  refine (x.panel.diag_obj (fun _ => ha) (fun _ => hc)).trans ?_
  exact congrArg₂ (· * ·)
    (r.stock.base_obj (vw_dp (x.vpos ha)) ..) (literal r.M r.p _)

lemma diag_obj : x.F₀.obj (r.diag a c) = r.token B a c * r.H :=
  (x.panel.obj_full (x.diag_core ha hc)).trans
    (congrArg (· * r.H) (x.diag_core_obj ha hc))

omit hc in
lemma token_gen : r.D.η.ob (r.token B a c) = r.D.η.ob ((r.src a c).obj B B.mass) := by
  rw [Route.token,basis,Loom.obj]
  rwₒ [Sheet.Map.ob_mul, Sheet.Map.ob_mul, r.model.retro.eta (vw_dp (x.vpos ha))]
  rfl

end Run

class Boxing : Prop where
  pack [EvalTheory] {r : Route} {B : Box} {ta tw : ℚ} {e L : ℝ}
    (x : Run r B ta tw e L) {a c τ} :
    ta < a → tw < c →
    r.D.Reg (r.token B a c) (r.bid B e L a c τ) →
    ∃ X, x.Cargo τ X

class Receiving : Prop where
  move [EvalTheory] {r : Route} {B : Box} {ta tw : ℚ} {e L : ℝ}
    (x : Run r B ta tw e L) {τ X} :
    x.Cargo τ X →
    (r.D.η.arr x.ender).map (X r.ctr) = cone r.p r.aim B e L τ

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
