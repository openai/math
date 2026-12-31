module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Rinse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Tables

/-!
# Funding a glance via earned receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

open scoped Ac

variable {P : M → Prop}

/-- The budgeting side, simultaneous over masks. -/
def Cashbox (x : Years K S) (U : UFrame I) (m : S.Records) (P : M → Prop)
    (r : Recipe U (x.lamp m) M) (ℓ : Qty)
    (b : Batch (x.machine m).N) : Prop :=
  WalletTab.Fund P (meal U (x.lamp m) b)
    (fun Ω => (due x U m r Ω ℓ b).tgt)
    (fun Ω => (due x U m r Ω ℓ b).cash)

section
attribute [local irreducible] tw DGCat.instCategoryObj DGCat.instPreadditiveObj
  meal mealMap DMap.h
/-- Funding at a station, uniform Ω. -/
lemma earn_credit
    {r : M → Row M (venue x U F m).C.Obj}
    {recipe : Recipe U (x.lamp m) M}
    {v} (k : WalletTab P ((gen x U F m).obj v) r)
    (q : (test x U F m).Packet)
    {ℓ} {b : Batch (x.machine m).N}
    {f : Tape (x.machine m) ((bill x U F m).plate v q.val).box b}
    (bank : Cashbox x U m P recipe ℓ b)
    (root : ∃ Ω, P Ω)
    (earns : ∀ {Ω} (h : P Ω),
      Earns x U m F recipe Ω (r Ω) v (k.e h).hom q ℓ b f)
    {D : Gleaner x U m} (good : D.Good 1) (e : Draw x U F m D) :
    k.Funded D.metal (see x U F m D q) := by
  obtain ⟨Ω,h⟩ := root
  obtain ⟨live,_⟩ := earns h
  exact k.fund (v := meal U (x.lamp m) b)
    (w := fun Ω => (due x U m recipe Ω ℓ b).tgt)
    (cash := fun Ω => (due x U m recipe Ω ℓ b).cash)
    good (see x U F m D q) bank
    ((take e v q live).hom ≫ D.up.map (mealMap U (x.lamp m) f))
    (fun pm => (earns pm).choose_spec D good e)

end
namespace Banco

variable {h : Perch x U F G m}

variable (P : M → Prop) (t : Trolley h M)

/-- Joint budgeting. -/
def Funds :=
  ∀ v p q, t.HotX v p → t.HotY q →
    Cashbox x U m P t.recipe (t.label v p q) (t.joint v p q)

variable {P t}
attribute [local irreducible] tw DGCat.instCategoryObj DGCat.instPreadditiveObj
  Earns WalletTab.Funded
section

variable (root : ∃ Ω, P Ω)
 {v : h.seed} {q : h.tY.Packet}
 {r : M → Row M h.X.Obj}
 (grant : ∀ {Ω}, P Ω → (cart t Ω).LeaseX v q (r Ω))

abbrev seatX :=
  (gen h.ex U F m).obj (t.inX v q (grant root.choose_spec).here)

def walletX : WalletTab P (seatX root grant) r where
  e pm := (grant pm).iso

lemma creditX
    (hot : t.HotY q)
    (paid : Funds P t)
    (p) (test : t.HotX v p)
    {D : Gleaner h.ex U m} (good : D.Good 1) (e : Draw h.ex U F m D) :
    (walletX root grant).Funded D.metal (see h.ex U F m D p) :=
  earn_credit (x := h.ex) (F := F) (v := t.inX v q (grant root.choose_spec).here)
    (b := t.joint v p q) (recipe := t.recipe) (f := t.cubeX v p q)
    (ℓ := t.label v p q) (walletX root grant) p
    (paid v p q test hot) root
    (fun pm => (grant pm).earns _ test)
    good e

end

section

variable (root : ∃ Ω, P Ω)
 {v : h.seed} {p : h.tX.Packet}
 {r : M → Row M h.Y.Obj}
 (grant : ∀ {Ω}, P Ω → (cart t Ω).LeaseY v p (r Ω))

abbrev seatY :=
  (gen h.ey U G m).obj (t.inY v p (grant root.choose_spec).here)

def walletY : WalletTab P (seatY root grant) r where
  e pm := (grant pm).iso

lemma creditY
    (hot : t.HotX v p)
    (paid : Funds P t)
    (q) (test : t.HotY q)
    {D : Gleaner h.ey U m} (good : D.Good 1) (e : Draw h.ey U G m D) :
    (walletY root grant).Funded D.metal (see h.ey U G m D q) :=
  earn_credit (x := h.ey) (F := G) (v := t.inY v p (grant root.choose_spec).here)
    (b := t.joint v p q) (recipe := t.recipe) (f := t.cubeY v p q)
    (ℓ := t.label v p q) (walletY root grant) q
    (paid v p q hot test) root
    (fun pm => (grant pm).earns _ test)
    good e

end

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
