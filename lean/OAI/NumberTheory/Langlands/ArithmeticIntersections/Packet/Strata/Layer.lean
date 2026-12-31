module

public import OAI.NumberTheory.Langlands.PacketArray
public import OAI.NumberTheory.Langlands.CostWindow
public import OAI.NumberTheory.Langlands.PPHom

/-!
# Layered windows

P1 stabilization:windows rules on depth intervals. Stronger (for fidelity of an
output) than the Depth inequality used as stabilization input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped Ac NNReal

/-- Windows, coherently layered in depth. Only duration matters (`atDepth`); `lift`
identifies predicates for a subwindow as predicates in the corresponding interval
of the big window. Field `lift_map` says intertwining the PP map (aware of quotient:
add the bottom of that interval). Field `lift_mid`: surjectivity onto interval,
conveniently formulated to ask hitting any predicate clipped into the interval.

Layer depth convention: [0,a] first segment is the **lower** (=subobject) part,
[a,d] gives the quotient. -/
structure Layer (S : RankPP Mat) where
  atDepth : ℝ≥0 → S.Window
  /-- Window at depth d on the segment [t,t+d] in depth e. -/
  lift {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a} :
    (atDepth d).dst.pred a → (atDepth e).dst.pred a
  lift_gap {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a} (p q : (atDepth d).dst.pred a) :
    (atDepth e).dst.len.gap (lift t h p) (lift t h q) = (atDepth d).dst.len.gap p q
  lift_mid {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a} (p : (atDepth e).dst.pred a) :
    ∃ q, lift t h q = (p ⊓ lift t h ⊤) ⊔ lift t h ⊥
  lift_sp {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a} (p : S.pred a) :
    lift t h ((atDepth d).sp p) = ((atDepth e).sp p ⊓ lift t h ⊤) ⊔ lift t h ⊥
  lift_map {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a b} (f : Mor a b)
      (p : (atDepth d).dst.pred a) :
    lift t h ((atDepth d).dst.map f p) = (atDepth e).dst.map f (lift t h p) ⊔ lift t h ⊥
  lift_id {d} (h : 0 + d ≤ d) {a} (p : (atDepth d).dst.pred a) :
    lift 0 h p = p
  lift_seq {d e f : ℝ≥0} (s t : ℝ≥0) (h : t + d ≤ e) (k : s + e ≤ f)
      (l : s + t + d ≤ f) {a} (p : (atDepth d).dst.pred a) :
    lift s k (lift t h p) = lift (s + t) l p
  /-- Endpoint values. -/
  lift_ends {d e f : ℝ≥0} (h : d + e = f) (h₀ : 0 + d ≤ f) (a) :
    lift 0 h₀ (a := a) ⊥ = ⊥ ∧ lift d h.le (a := a) ⊤ = ⊤ ∧
      lift 0 h₀ (a := a) ⊤ = lift d h.le ⊥

namespace Layer
variable {S T : RankPP Mat}

instance : CoeFun (Layer S) (fun _ => ℝ≥0 → S.Window) := ⟨atDepth⟩
/-- A family of PP maps respecting layers. -/
structure Hom (K : Layer S) (L : Layer T) where
  onDepth : ∀ d, (K d).dst.Hom (L d).dst
  map_lift {d e : ℝ≥0} (t) (h : t + d ≤ e) {a} (p : (K d).dst.pred a) :
    onDepth e (K.lift t h p) = L.lift t h (onDepth d p)

instance {K : Layer S} {L : Layer T} :
    CoeFun (K.Hom L) (fun _ => ∀ d, (K d).dst.Hom (L d).dst) := ⟨Hom.onDepth⟩

end Layer

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
