module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Products

/-!
# Public interface: horizontal kernel theorem for FIN

The pilot data are the diagram of decoded rational cap stalks on a finite board,
at one place p and two tail starts (plus a paid edge for period movement).
`Eye` is our target statement about this diagram. No hypotheses in this file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [Ring R] {V : Type} [AddCommGroup V] [Module R V]

/-- Columnwise application. -/
abbrev across {I : Type} {U : Type} [AddCommGroup U] [Module R U] (f : U →ₗ[R] V) :
    (I → U) →ₗ[R] (I → V) :=
  LinearMap.piMap fun _ => f

/-- Matrix-column multiplication. -/
def via {A I J : Type} [Fintype J] (c : A → Module.End R V) (M : Matrix I J A) :
    (J → V) →ₗ[R] (I → V) where
  toFun v i := ∑ j, c (M i j) (v j)
  map_add' v w := funext fun _ => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' r v := funext fun _ => by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

namespace Panel

variable (d : Panel p) (K : Kit p ι) (c : Light p → Module.End R V)

/-- Light frequency raise matrix. -/
def ladder (l u : IndexFn p) : Matrix ι ι (Light p) :=
  Matrix.of fun i j => (l.map₂ u fun a b => K.up a b).map (fun M => M i j)

/-- Restore lower modification a → C. -/
abbrev restore := via c (ladder K d.l d.u)

/-- Next raise C → B. -/
abbrev next := via c (ladder K d.u d.b)

end Panel

/-- Decoded cap diagram. V,D,E at deep start; U at width zero; P paid. -/
structure Pilot (R : Type) [Ring R] (K : Kit p ι) (J : Finset ℕ) where
  nom : Ob R
  V (x : ↥J) : Ob R
  U (x : ↥J) : Ob R
  D (e : Edge J) : Ob R
  E (e : Edge J) : Ob R
  P (e : Edge J) : Ob R
  gauge (x) : Gauge R p (V x)
  vertex (x) : Light p → Module.End R (V x)
  root (e) : Light p → Module.End R (D e)
  second (e) : Light p → Module.End R (D e)
  leaf (e) : Light p → Module.End R (E e)
  vx (e : Edge J) : V e.x →ₗ[R] D e
  vy (e : Edge J) : V e.y →ₗ[R] E e
  move (e) : (ι → E e) →ₗ[R] (ι → D e)
  ins (x) : nom →ₗ[R] U x
  pay (e) : D e →ₗ[R] P e
  wx (e : Edge J) : (K.Wide → U e.x) →ₗ[R] (K.Wide → P e)
  wy (e : Edge J) : (K.Wide → U e.y) →ₗ[R] (K.Wide → P e)

namespace Pilot

variable {K : Kit p ι} {J : Finset ℕ} (G : Pilot R K J) (d : Panel p)

abbrev X (x) := ι → G.V x
abbrev Y (e) := ι → G.D e
abbrev T := K.Pos → G.nom

abbrev g (x) : Gauge R p (G.X x) := Gauge.pi fun _ => G.gauge x
abbrev z (x) : Module.End R (G.X x) := across (G.vertex x d.beatZ)
abbrev zx (e) : Module.End R (G.Y e) := across (G.root e d.beatZ)
abbrev zy (e) : Module.End R (G.Y e) := across (G.second e d.beatZ)

abbrev v0 (x) := d.restore K (G.vertex x)
abbrev r (e) := d.next K (G.root e)
abbrev r0 (e) := G.r d e ∘ₗ d.restore K (G.root e)
abbrev t0 (e) := G.move e ∘ₗ d.restore K (G.leaf e)

def diff (e : Edge J) (a : G.X e.x) (b : G.X e.y) : G.Y e :=
  G.move e (across (G.vy e) b) - G.r d e (across (G.vx e) a)

structure Iris where
  N (x) : Submodule R (G.X x)
  O (e) : Submodule R (G.Y e)
  β (e) : G.T →ₗ[R] G.Y e
  s (x) : G.T →ₗ[R] (K.Wide → G.U x)
  u (x) : G.T → ℕ → G.X x

variable {G}

structure Reads (I : G.Iris) : Prop where
  vertex (x a) : G.v0 d x a ∈ I.N x
  root (e a) : G.r0 d e a ∈ I.O e
  leaf (e b) : G.t0 d e b ∈ I.O e
  tate_vertex : K.Tate → ∀ x, I.N x ≤ LinearMap.range (G.v0 d x)
  tate_edge : K.Tate → ∀ e, I.O e ≤ LinearMap.range (G.r0 d e) ⊔ LinearMap.range (G.t0 d e)
  crossed (e) : I.O e ≤ LinearMap.range (G.r d e)
  valid (e : Edge J) : ∀ a ∈ I.N e.x, ∀ b ∈ I.N e.y, G.diff d e a b ∈ I.O e
  low (x a) : Gauge.low p (G.z d x) (d.bass K.w) a ∈ I.N x
  shut (x) : (G.g x).Shut (I.N x)
  obs (e t) : I.β e t ∈ I.O e
  proj (x t i) : I.s x t (.inr i) = G.ins x (t i)
  period (e t) : G.wx e (I.s _ t) - G.wy e (I.s _ t) = Sum.elim (across (G.pay e) (I.β e t)) 0
  growth (x t) (k : ℤ) : ∀ᶠ n : ℕ in atTop, I.u x t (n+1) - I.u x t n ∈ (G.g x).ball (k - n)
  deep (x t n) : I.u x t (n+1) - I.u x t n ∈ LinearMap.range (G.z d x ^ n)
  jets (e t) (k : ℕ) : ∀ᶠ n in atTop,
    G.diff d e (I.u _ t n) (I.u _ t n) - I.β e t ∈ LinearMap.range (G.zx d e ^ k)
  nominal (x t n) : I.u x t n - I.u x t 0 ∈ I.N x
  separate (t t') : (∀ x, I.u x t 0 - I.u x t' 0 ∈ I.N x) → t = t'
  horizontal (a : ∀ x, G.X x) (b c : ∀ e, G.Y e) :
    (∀ e, G.diff d e (a _) (a _) +
        (Gauge.low p (G.zx d e) (d.bass K.w) (b e) +
          Gauge.low p (G.zy d e) (d.bass K.w) (c e)) ∈ I.O e) →
      ∃ t, ∀ x, a x - I.u x t 0 ∈ I.N x

/-- Target: existence of vertex and edge kernels and period witnesses,
including the horizontal detection law. -/
def Eye (G : Pilot R K J) (d : Panel p) : Prop := ∃ I : G.Iris, Reads d I

end Pilot

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
