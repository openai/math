module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Mist
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Grant

/-!
# Ground for calibration

Family of replica geometries, indexed by word width k. At this layer
nothing about underlying primes, stages or even rates is needed.
We introduce an ideal of luminous (ambient-light) states with good
height and controlled radius. Such states will never depend on
phase points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Lab

structure Ground where
  G : ℕ → Geo finiteKit
  cone k : IsCone (G k)
  split k : Split (G k)
  D : ∀ k, Family (G k)
  stock k : StockLaw (D k)

attribute [instance] Ground.cone Ground.split

variable {A B : ℕ → Lab finiteKit}

namespace Ground
variable (g : Ground)

def Lit (x : ∀ k, State (g.G k) (A k)) : Prop :=
  ∃ K h, home.M 0.4031 K ∧ home.N 0.404 h ∧
    ∀ᶠ k in home.f, Light (g.D k) (K k) (h k) (x k)

/-- Ambient light band, contains any lit input eventually. -/
abbrev Band {k : ℕ} {C : Lab finiteKit} (x : State (g.G k) C) : Prop :=
  Light (g.D k) (EE 0.4038 k) (EE 0.404 k)⁻¹ x

namespace Lit
variable {g} {x : ∀ k, State (g.G k) (A k)} {y : ∀ k, State (g.G k) (B k)}

lemma band (hx : g.Lit x) : ∀ᶠ k in home.f, g.Band (x k) := by
  obtain ⟨K,h,m,n,b⟩ := hx
  filter_upwards [m.ev (b := 0.4038) (by norm_num) (by norm_num),n.ev,b] with k m n b
  exact b.weaken ((le_abs_self _).trans m) ((le_abs_self _).trans n)

lemma size (hx : g.Lit x) : home.M 0.4031 (fun k => dist (x k) 0) :=
  let ⟨_,_,m,_,b⟩ := hx
  m.lower (b.mono fun _ h => ⟨dist_nonneg,h.size⟩)

lemma push (hx : g.Lit x) (e : ∀ k, Gate (A k) (B k)) :
    g.Lit (fun k => push (e k) (x k)) :=
  let ⟨_,_,m,n,b⟩ := hx
  ⟨_,_,m,n,b.mono fun k h => (g.stock k).light_push h _⟩

lemma tens (hx : g.Lit x) (hy : g.Lit y) :
    g.Lit (fun k => x k ⊗ₑ y k) := by
  obtain ⟨_,_,m,n,b⟩ := hx
  obtain ⟨_,_,m',n',b'⟩ := hy
  refine ⟨_,_,m.add m',n.add n',?_⟩
  filter_upwards [b,b'] with k h h' using (g.stock k).light_tens h h'

lemma add (hx : g.Lit x) {z} (hz : g.Lit z) :
    g.Lit (fun k => coneAdd (x k) (z k)) := by
  obtain ⟨_,_,m,n,b⟩ := hx
  obtain ⟨_,_,m',n',b'⟩ := hz
  refine ⟨_,_,m.add m',n.add n',?_⟩
  filter_upwards [b,b'] with k h h' using (g.stock k).light_add h h'

lemma zero : g.Lit (fun k => (0 : State _ (A k))) :=
  ⟨_,_,.const 0,.zero,.of_forall fun k => (g.stock k).light_zero _⟩

lemma anchor {t : ℕ → ℝ}
    (ht : home.M 0.4031 (fun k => dist (anchor (g.G k) (A k) (t k)) 0)) :
    g.Lit (fun k => anchor (g.G k) (A k) (t k)) :=
  ⟨_,_,ht,.zero,.of_forall fun k => (g.stock k).light_anchor _ _⟩

variable {X Y : ℕ → Type} [∀ k, Finite (X k)] [∀ k, Finite (Y k)]
    [∀ k, Nonempty (X k)] [∀ k, Nonempty (Y k)]
    {u : ∀ k, Node (g.G k) (X k)} {v : ∀ k, Node (g.G k) (Y k)}

lemma tandem (hu : g.Lit u) (hv : g.Lit v) :
    g.Lit (fun k => tandem (u k) (v k)) := hu.tens hv

lemma send (hu : g.Lit u) (e : ∀ k, X k ≃ Y k) :
    g.Lit (fun k => sendBy (e k) (u k)) := hu.push (fun k => regate (e k))

lemma keep {z : ∀ k, Node (g.G k) (X k × Y k)} (hz : g.Lit z) :
    g.Lit (fun k => keep (z k)) :=
  let ⟨_,_,m,n,b⟩ := hz
  ⟨_,_,m,n,b.mono fun k h => (g.stock k).light_keep h⟩
end Lit
end Ground

end OAI.NumberTheory.Langlands.BlochKato.Cal
