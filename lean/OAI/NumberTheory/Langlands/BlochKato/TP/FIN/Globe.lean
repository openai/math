module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill

/-!
## Interface with the rational local argument

`Globe`: L data over a fixed Mill. Each wide vertex section (after
L) contributes in P; each wide edge section contributes in Q.
No H¹ or boundary coherence is asked here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

variable {R : Type} [Ring R]
variable {V E : Type} {x y : E → V}

structure Globe (M : Mill R x y) (p : ℕ) (X : Ob R) where
  P : Ob R
  Q : Ob R
  d : P →ₗ[R] Q
  read : Submodule R P
  obs : Submodule R Q
  a : (∀ i, (M.A i).L p) →ₗ[R] P
  b : (∀ i, (M.B i).L p) →ₗ[R] Q
  T : Ob R
  μ : T →ₗ[R] P
  flash : T →ₗ[R] Q
  nom : X →ₗ[R] T
  paper : X →ₗ[R] P

namespace Mill

variable (M : Mill R x y)

/-- Wide vertex section splits after `out`. -/
def Splits (p : ℕ) (a : ∀ i, (M.A i).L p) : Prop :=
  ∀ i, ∃ h s, ((M.out i).w.cycles 0).L p (a i) =
    ((M.t i).hw.cycles 0).L p h + ((M.t i).sw.cycles 0).L p s

/-- Wide edge section is in three-term sum. -/
def Spanned (p : ℕ) (b : ∀ i, (M.B i).L p) : Prop :=
  ∀ i, ∃ l r k, b i = (M.el i).L p l + (M.er i).L p r + (M.ek i).L p k

/-- Wide edge section splits with hot component locally spanned. -/
def Frayed (p : ℕ) (b : ∀ i, (M.B i).L p) : Prop :=
  ∀ i, ∃ h k,
    b i = ((M.w i).hw.cycles 0).L p h + (M.ek i).L p k ∧
      ∃ α β, ((M.cy i).h.cycles 0).L p h =
        ((M.fa i).h.cycles 0).L p α + ((M.fb i).h.cycles 0).L p β

end Mill

namespace Globe

variable {M : Mill R x y} {p : ℕ} {X : Ob R} (G : Globe M p X)

def base := G.paper + G.μ ∘ₗ G.nom
def beta := G.flash + G.d ∘ₗ G.μ

structure Rules : Prop where
  send (v) : v ∈ G.read → G.d v ∈ G.obs
  period (t) : G.beta t ∈ G.obs
  solve (w) : w ∈ G.obs → w ∈ LinearMap.range G.d →
    ∃! t, w - G.beta t ∈ G.read.map G.d
  rigid (v) : v ∈ G.read → G.d v = 0 → v = 0
  exam (t w) : G.d w = G.flash t ↔ ∃ e, G.nom e = t ∧ G.paper e = w
  joint (e) : G.nom e = 0 → G.paper e = 0 → e = 0
  cover (w) : ∃ a, G.a a - w ∈ G.read
  zero (a) : G.a a ∈ G.read → M.Splits p a
  move (a : ∀ i, (M.A i).L p) (b : ∀ i, (M.B i).L p) :
    (∀ i, b i = (M.evy i).L p (a (y i)) - (M.evx i).L p (a (x i))) →
    G.b b = G.d (G.a a)
  ample (b) : M.Spanned p b → G.b b ∈ G.obs

structure Strict : Prop extends G.Rules where
  reflect (a) : M.Splits p a → G.a a ∈ G.read
  lift (b) : G.b b ∈ G.obs → M.Frayed p b

structure Reflection (r : X → Prop) : Prop extends G.Rules where
  image (e a) : r e → G.a a - G.base e ∈ G.read → M.Splits p a

end Globe
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
