module

public import OAI.NumberTheory.Langlands.AG.Dormant.Unspool
public import OAI.NumberTheory.Langlands.AG.EQC.Spans

/-! # Fuel for the flag algorithm -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

abbrev Pane.red (X : Pane k) := X.gd.redMap X.cap

class Fuel (C : Clock k) : Prop where
  /-- Principalize a thin ideal within support. -/
  principal (i : C.I) (I : QIdeal i.room.space) (h : I.FG) (e : i.room.gd.KeepsIdeal I)
    (c : I.vanishing ⊆ i.room.cap) (d : i.room.Thin I.vanishing) :
    Next i (fun j u => ∃ s, Cut j.atAge s ∧ s.ideal = I.pull u.f)
  /-- Generate along support. -/
  heat (i : C.I) (M : i.sheaves) (h : M.val.IsFinite) :
    Next i (fun j u => ∃ L, Seen j.atAge L ∧
      ∃ n, ((EQC.pull j.atAge.red).obj ((u.pull.obj M).tensor L.sheaf)).Spans n)

def Slim (C : Clock k) := ∀ i : C.I, i.room.Thin i.room.cap
def Fat (C : Clock k) := ∀ i : C.I, i.room.Full

structure Strict (X : Pane k) : Prop where
  ne : Nonempty X.space.Pt
  thin {s} (c : IsClosed s) (h : X.gd.Stable s) (p : s ≠ Set.univ) : X.Thin s

structure Fair (X : Pane k) : Prop where
  iso {L M : ELine X.gd} (e : L.sheaf ≅ M.sheaf) : X.price L = X.price M
  clip {s L M} (c : Cut X s) (a : Seen X L) (b : Seen X M)
    (e : (L.pull s.incGD).sheaf ≅ (M.pull s.incGD).sheaf) :
    X.price L - X.price (L.mul s.L) = X.price M - X.price (M.mul s.L)

/-- Basis from lines in the fields off a thin set. -/
def Splash (X : Pane k) (M : EQC X.gd) :=
  ∃ s, X.Thin s ∧
    ∃ (n : ℕ) (L : Fin n → ELine X.gd), (∀ i, Seen X (L i)) ∧
    ∃ f : ∀ i, (L i).sheaf ⟶ M,
    ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ (x : X.space A) (p : PrimeSpectrum A),
      point x p ∉ s →
      Function.Bijective (fun v : ∀ i, (L i).sheaf.val.obj x => ∑ i, (f i).hom.app x (v i))

class Flight (C : Clock k) : Prop where
  splash (i : C.I) (M : i.sheaves) (h : Coat i.room M) (s : Splash i.atAge M) :
    FlyNext i M

end OAI.NumberTheory.Langlands.AG.Dormant
