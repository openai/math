module

public import OAI.Geometry.Langlands.EF.Currency.Tuning
import OAI.Geometry.Langlands.EF.Currency.Toll
import OAI.Geometry.Langlands.EF.CurrencyVolume

/-!
Reading API ports into gate-network pegs.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template Param

namespace Tuning

variable {k Z : ℕ} {p : Plan k Z} {c : Catalog p} (t : Tuning c)
variable {v h : ℕ}

def pins (x : Bool → t.param.Port v) : Pegs (p.size v)
  | none, b => bits (x b).1
  | some (s,z), b => bits ((x s).2 (z,b))

def stripe (x : Fin h → Bool → t.param.Port v) : Pegs (p.band v h) :=
  fun a => t.pins (x a.1) a.2

lemma demand_eq (x : Bool → t.param.Port v) : demand x = wireId (t.pins x) := by
  unfold demand
  apply congrArg iv (propext ?_ : _ = (∀ e, t.pins x e false = t.pins x e true))
  constructor
  · rintro ⟨d, cat⟩ (_|⟨b,i⟩)
    · exact congrArg bits d
    · exact congrArg bits (cat b i)
  · exact fun h => ⟨bits.injective (h none), fun b i => bits.injective (h (some (b,i)))⟩

/-- Read both ports of the node, filling *all* payloads and peg catalysts.
Only needs to be right on incident legs. -/
def sides (y : t.param.Port v × t.param.Port v) : Pegs (p.band v h) :=
  t.stripe (fun _ b => cond b y.1 y.2)

lemma sides_rw : Rewire (t.sides (v := v) (h := h)) := by
  have r b : Rewire (fun y : t.param.Port v × t.param.Port v => cond b y.1 y.2) := by
    cases b
    · exact .snd
    · exact .fst
  apply Rewire.pi
  rintro ⟨_, _|⟨s,z⟩⟩ <;> refine .pi fun b => ?_
  · exact .comp .bitFunc (r b).cfst
  · exact .comp .bitFunc ((r s).csnd.cget (z,b))

lemma agree (x : Fin h → Bool → t.param.Port v) (i z) :
    Agree leg (i,z) (t.stripe x) (t.sides (nodePorts x i)) := by
  have get j b (e : column j b = i) :
      cond b (nodePorts x i).1 (nodePorts x i).2 = x j b := by
    subst i
    cases b <;> simp [column,nodePorts]
  rintro ⟨j,_|⟨s,a⟩⟩ b e <;> simp only [sides, stripe, pins]
  · rw [get j b (congrArg Prod.fst e)]
  · rw [get j s (congrArg Prod.fst e)]

set_option backward.isDefEq.respectTransparency.types false in
lemma cheap {h : Span p} (e : Event c h) (n)
    (g : Gates leg (p.wires h.val) (p.band v h.val) (e.size n)) :
    CheapCtx (e.distance n) (bulk (fun x => g.value (t.stripe x))) := by
  refine gate_cheap (A := Fin h.val → Bool → BitVec (p.A*v))
    (C := Fin h.val → Bool → BitVec (Z*v)) g Prod.snd
    (fun a f => t.stripe (fun i b => (f i b, fun z => a z i b))) ?_
  rintro u a a' f f' ax center ⟨j, _|⟨s,z⟩⟩ b rfl
  · simp only [stripe, pins, center rfl]
  · simp only [stripe, pins, ax (z,b) rfl]


end Tuning

end OAI.Geometry.Langlands.EF.Currency
