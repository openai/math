module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual

/-!
# Marked sash access

A `Panel` gives access to coherent marked sashes around bridges for
one trial. This interface passes from detuned mark geometry to the
clean passage theory and palette (see Ci).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Code Hb Ultra Param Pass Bichar

local notation "ly" => Budget.level YY

def twist (g : Met) (faces : Socket → ℤ → Face) (screen : Socket → Spin.Pair)
    (e : Link) (i : ℤ) : ℂ :=
  let x := Socket.link e .stable
  Spin.ratio (g (faces x i).center) (screen x) (screen (.link e .unstable))

def Reel.atMark (r : Reel) (faces : Socket → ℤ → Face) (x : Socket) (i : ℤ) : Sash :=
  ⟨faces x i, r.μ * r.P * i⟩

def hasSocket [Built] (n : Hy Node) (s : End) (x : Hy Socket) : Prop :=
  Ev (x ∈ circuit.sockets ∧ x.bridge circuit = n ∧ x.side = s)

/-- The two sashes admit arbitrarily small peelers on the same seam.
When the center phases align, the peeler screens are obtained from the
given mark screens by a common rotation. -/
def PairPeels (r : Hy Reel) (s : End) (x y : Hy Sash) (e f : Hy Spin.Pair) : Prop :=
  ∀ ε : Hy ℝ, Std YY ε → Ev (0 < ε) →
    ∃ a b : Hy Address, Peeler r s x a ∧ Peeler r s y b ∧
      Ev (‖a.x.2‖ ≤ ε ∧ ‖b.x.2‖ ≤ ε ∧ a.i = b.i) ∧
      (Ev (x.face.phase x.face.center = y.face.phase y.face.center) →
        ∃ z : Hy ℂ, Ev (‖z‖ = 1 ∧
          r.screen s a = Spin.rot e z ∧ r.screen s b = Spin.rot f z))

lemma PairPeels.left {r : Hy Reel} {s : End} {x y : Hy Sash} {e f : Hy Spin.Pair}
    (h : PairPeels r s x y e f) :
    Peels r s x := by
  intro ε hs hp
  obtain ⟨a, _, ha, -, he, -⟩ := h ε hs hp
  exact ⟨a, ha, he.left⟩

variable [Scale] [Built]

/-- A reel supporting the marks for node `n`. -/
structure Thread (τ : Hy Trial) (P : Hy ℝ) (g clamp : Hy Met)
    (faces : Hy (Socket → ℤ → Face)) (screen : Hy (Socket → Spin.Pair))
    (n : Hy Node) (r : Hy Reel) : Prop where
  raw : Raw r
  period : Ev (r.P = P)
  geometry : Ev (r.g = g)
  globalMetric : Ev (r.clamp = clamp)
  rate : Ev (r.rate = bridgeRate n)
  slip : Ev (r.N = τ.N n.bank)
  spin : Ev (r.cell.Spins r.P r.g)
  pair {s : End} {x y : Hy Socket} (i : Hy ℤ) :
    hasSocket n s x → hasSocket n s y →
      PairPeels r s (r.atMark faces x i) (r.atMark faces y i) (screen x) (screen y)

/-- Marked sash and screen data. Here `g` is the metric used for mark
geometry and `clamp` the global extension (used in `FullBVP`).
All centers are absolute. -/
structure Panel (τ : Hy Trial) (P : Hy ℝ) (g clamp : Hy Met)
    (faces : Hy (Socket → ℤ → Face)) (screen : Hy (Socket → Spin.Pair)) : Prop where
  pos {x : Hy Socket} : Ev (x ∈ circuit.sockets) → ∀ i : Hy ℤ,
    Ev (let w := faces x i
        Spin.Pos (g w.center) (covGrad w (w.center 0) (sp w.center)) (screen x))
  size {x : Hy Socket} : Ev (x ∈ circuit.sockets) →
    ‖screen x‖ ≲[ly] 1
  separated {e f : Hy Link} :
    Ev (e ∈ circuit.links ∧ f ∈ circuit.links ∧ e ≠ f ∧ e.src = f.src ∧ e.dst = f.dst) →
      ∀ i : Hy ℤ, ‖twist g faces screen e i ^ 4 - twist g faces screen f i ^ 4‖ ≐[ly] 1
  reel {n : Hy Node} : Ev (n ∈ circuit.nodes) →
    ∃ r : Hy Reel, Thread τ P g clamp faces screen n r

namespace Thread

variable {τ : Hy Trial} {P : Hy ℝ} {g clamp : Hy Met} {faces : Hy (Socket → ℤ → Face)}
  {screen : Hy (Socket → Spin.Pair)} {n : Hy Node} {r : Hy Reel}
  (h : Thread τ P g clamp faces screen n r)

include h

lemma peels {s : End} {x : Hy Socket} (hx : hasSocket n s x) (i : Hy ℤ) :
    Peels r s (r.atMark faces x i) :=
  (h.pair i hx hx).left

variable {x y : Hy Socket} {i j : Hy ℤ}

lemma delta (hn : Ev ((i : ℝ) + τ.N n.bank = j)) :
    Ev ((r.atMark faces x i).delta (r.atMark faces y j) r = 0) := by
  filter_upwards [hn, h.slip] with _ hn hs
  simp only [Reel.atMark, Sash.delta, hs, ← hn]
  rw [mul_add, add_sub_cancel_left, sub_self]

lemma cross (hx : hasSocket n .stable x) (hy : hasSocket n .unstable y)
    (hn : Ev ((i : ℝ) + τ.N n.bank = j)) :
    Cross r (r.atMark faces x i) (r.atMark faces y j) :=
  ⟨h.peels hx _, h.peels hy _, fun g =>
    ev_not.mp (g.nz (.of_forall one_ne_zero)) (h.delta hn)⟩

end Thread

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
