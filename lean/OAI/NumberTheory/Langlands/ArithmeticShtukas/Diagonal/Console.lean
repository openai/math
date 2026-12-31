module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Weather
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp

/-!
# Amplification package for active stocks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
  (M : PackOn B K)

structure Console (P : WireSys K) (G : Stock K S) where
  amp : P.Amplifier M G.sys
  full : amp.Full
  dances : amp.Dances (.id S) G.ctrl.storage

namespace Console
open WireSys WireSys.Amplifier
variable {M} {P Q : WireSys K} {G H : Stock K S}
  (g : Console M P G) (h : Console M Q H)

/-- Horizontal specialization in and out, lifted to active. -/
def tie (r : P.Spec Q) (j : Q.Emb P) : Tie G H where
  inc := h.full.liftEmb g.amp j
  res := g.full.liftSpec h.amp r

theorem tie_laws (r : P.Spec Q) (j : Q.Emb P)
    (hr : ∀ {X} (p : Q.pred X), r.sp (j p) = p) :
    (g.tie h r j).Laws where
  res_inc p := by
    obtain ⟨i,p,rfl⟩ := h.full p
    change (g.full.liftSpec h.amp r).sp (h.full.liftEmb g.amp j (h.amp.close i p)) = _
    rw [liftEmb_close, liftSpec_close, hr]
  move_inc m _ p := liftSpec_move h.full j.spec h.dances g.dances m p
  move_res m _ p := liftSpec_move g.full r g.dances h.dances m p

variable {X : K}

/-- An exposure in a battery chart. -/
structure View (g : Console M P G) (p : G.sys.pred X) where
  idx : B.Chart
  cut : P.pred (M.bat idx ⊗ₒ X)
  eq : g.amp.close idx cut = p

def view (p : G.sys.pred X) : View g p :=
  (show Nonempty (View g p) from by
    obtain ⟨i,q,e⟩ := g.full p
    exact ⟨⟨i,q,e⟩⟩).some

variable {α : Type*} (bare : P.pred X → α)
  (active : ∀ i, P.pred (M.bat i ⊗ₒ X) → α)

open Classical in
/-- Read with passive priority, then use a view; no consistency required. -/
def expose (p : G.sys.pred X) : α :=
  if he : ∃ a, g.amp.base a = p then bare he.choose
  else active (g.view p).idx (g.view p).cut

theorem expose_base (a : P.pred X) :
    g.expose bare active (g.amp.base a) = bare a := by
  have he : ∃ x, g.amp.base x = g.amp.base a := ⟨a,rfl⟩
  rw [expose, dite_eq_left he, g.amp.base.injective he.choose_spec]

theorem expose_view (p : G.sys.pred X) (h : ¬ ∃ a, g.amp.base a = p) :
    g.expose bare active p = active (g.view p).idx (g.view p).cut :=
  dite_eq_right h

end Console

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
