module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Course
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Strike

/-!
# Ink criterion

Bright backing plus certified coins; no slowdown is needed. This is
useful when comparing to a many-column (ultraproduct) expansion; with
slowdowns we might need to synchronize slowdowns on both sides.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Pattern
open LatticeModifications PIT Supply Probe Filter

variable {σ D : Type} [AddCommGroup D] (p : Pattern σ D)
variable {I ι : Type} {M : Machine I}

/-- Ink meets value and acceptance requirements on this edict. -/
structure Funds (e : Edict M D ι) (x : ∀ i, Ink σ (M.R i)) : Prop where
  valued : ∀ᶠ i in e.st.U.f, ∀ r, 0 ≤ r → (M.bench i).rank ((x i).aux r) = r
  paid : ∃ r : Policy σ M, ∀ a,
    (p.forge r a).Bright (p.ray I a) e ∧
    (∀ᶠ i in e.st.U.f, ∀ cost A,
      Forge.Chip (p.width a) none (e.st.K i) e.st.F (e.st.K i).tokens cost A →
        (p.forge r a).Valid e.guard i cost () ((x i).coin a cost A))

structure Layout (e : Edict M D ι) (t : I → Print) : Prop where
  face : e.st.F = p.face
  plan : LoomPlan.Sound (fun i => Design.plan (t i)) e.st e.roles

variable {p} {e : Edict M D ι} {t : I → Print}
variable {x : ∀ i, Ink σ (M.R i)}

lemma Funds.ok (h : p.Funds e x) (l : p.Layout e t) :
    ∃ r : Policy σ M, (p.wheel t x r).Ok e (p.ray I) := by
  obtain ⟨r, hr⟩ := h.paid
  let plans i := Design.plan (t i)
  let smith a i := p.smith (t i) (x i) a
  have eqa (a) : p.wheel t x r a =
      strike (p.forge r a) (smith a) plans (p.index a) e.st.F := by
    rw [l.face]; rfl
  refine ⟨r, ?_, ?_⟩
  · intro a
    obtain ⟨bright, valid⟩ := hr a
    rw [eqa]
    have ready : (p.forge r a).Ready e.st e.guard e.roles
        (strike _ (smith a) plans (p.index a) e.st.F) := by
      apply strike_ready _ (smith a) _ l.plan bright.axis.supports bright.axis.nonneg h.valued
      exact valid.mono fun i vi _ A c => vi _ A { c with inside := c.legal }
    refine ⟨ready, bright.axis, bright.license _ ?_ _ ready.grows⟩
    exact { ready.usage with roles := .of_forall fun _ _ _ => trivial }
  · intro a b ne
    rw [eqa, eqa]
    exact strike_disjoint _ _ _ l.plan _ _ (p.index.injective.ne ne)

def Tender (p : Pattern σ D) (K : Kit) (t : Print) :=
  ∀ a j, Forge.Chip (p.width a) none K p.face K.tokens
    (p.mold t a).k ((p.mold t a).word (p.shape a) j)

variable [Finite σ]

lemma Funds.tender (h : p.Funds e x) (l : p.Layout e t) :
    ∀ᶠ i in e.st.U.f, p.Tender (e.st.K i) (t i) := by
  obtain ⟨_, y⟩ := h.ok l
  apply eventually_all.mpr
  intro a
  exact (y.deploy a).loaded.mono fun _ v j => by
    have g := v.chip j
    rw [l.face] at g
    exact { g with inside := g.legal }

lemma Funds.calibrated [Forge.DialLaw] (h : p.Funds e x) (l : p.Layout e t) (basic : e.Basic) :
    (p.count t x).ruler.Calibrated e (e.stencil 0 (p.ray I)) := by
  obtain ⟨_, y⟩ := h.ok l
  have ok := Forge.DialLaw.calibrated y basic
  exact ok

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Pattern
