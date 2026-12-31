module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Dye

/-! # Readings and links -/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open scoped Ac
open Badge Grid MeasureTheory

set_option autoImplicit false

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} {X Y : W}
  {Ω : Type} [TopologicalSpace Ω] {J : Joint H L Ω}
  {i : B.Emb H} {j : B.Emb L}

/-- Single-vertex data: a pin in one system, a bead in the other. -/
structure Bobbin (H L : WireSys W) (X : W) where
  dye : Dye H X
  bead : L.pred X

namespace Bobbin

def port (b : Bobbin H L X) (p : Port X Y) : Bobbin H L Y :=
  ⟨b.dye.port p, L.ten.port p b.bead⟩

theorem port_trans (b : Bobbin H L X) {Z : W} (p : Port X Y) (q : Port Y Z) :
    b.port (p.trans q) = (b.port p).port q := by
  simp only [port, Dye.port, TensorPP.port_trans]

variable [MeasurableSpace Ω]

/-- Single-vertex reading condition: a thin, nearly full-mass pin,
reading the bead at nearly maximum value on E. -/
structure Sound (b : Bobbin H L X)
    (J : Joint H L Ω) (i : B.Emb H) (v : Measure Ω) (E : Set Ω) (δ : ℝ) : Prop where
  unit : B.mass X = 1
  capped : b.dye.Capped i
  mass : 1 - δ ≤ b.dye.mass
  rank : |rk b.bead - v.real E| ≤ δ
  reads : v.real E - δ ≤ ∫ ω in E, b.dye.wash J b.bead ω ∂v

namespace Sound

variable {v : Measure Ω} {E : Set Ω} {δ : ℝ} {b : Bobbin H L X}

theorem fine (h : b.Sound J i v E δ) : b.dye.Fine i :=
  b.dye.fine h.capped

theorem small (h : b.Sound J i v E δ) : b.dye.mass ≤ 1 :=
  b.dye.mass_le h.fine h.unit

theorem port (h : b.Sound J i v E δ) (j : B.Emb L) (p : Port X Y) (hy : B.mass Y = 1) :
    (b.port p).Sound J i v E δ := by
  refine ⟨hy, b.dye.capped_port h.capped p, ?_, ?_, ?_⟩
  · simpa only [Bobbin.port, Dye.mass_port _ p (emb_one i h.unit) (emb_one i hy)] using h.mass
  · simpa only [Bobbin.port, rk_port_one p (emb_one j h.unit) (emb_one j hy)] using h.rank
  · simpa only [Bobbin.port, Dye.wash_port _ _ p (emb_one i h.unit) (emb_one i hy)] using h.reads

theorem mono (h : b.Sound J i v E δ) {ε} (hle : δ ≤ ε) :
    b.Sound J i v E ε :=
  ⟨h.unit, h.capped, (sub_le_sub_left hle _).trans h.mass,
    h.rank.trans hle, (sub_le_sub_left hle _).trans h.reads⟩

end Sound
end Bobbin

/-- One edge, good for both anchors; the last bound must be
independent of row error to allow a fixed reserved row. -/
structure Links (i : B.Emb H) (j : B.Emb L)
    (a : Bobbin L H X) (b : Bobbin H L X) (z : B.pred X) (r s : ℝ) : Prop where
  row : slack a.dye.w a.dye.k (j z) b.bead ≤ r + s
  col : slack b.dye.w b.dye.k (i z) a.bead ≤ s + r
  deficit : rk z - b.dye.read (i z) ≤ s

theorem slack_port (p : Port X Y) (hx : H.mass X = 1) (hy : H.mass Y = 1)
    (d : Dye H X) (u v : H.pred X) :
    slack (d.port p).w (d.port p).k (H.ten.port p u) (H.ten.port p v) =
      slack d.w d.k u v := by
  simp only [Dye.port, slack, ink, ← TensorPP.port_inf, rk_port_one p hx hy]

theorem Links.port {a b} {z : B.pred X} {r s} (h : Links i j a b z r s)
    (p : Port X Y) (hx : B.mass X = 1) (hy : B.mass Y = 1) :
    Links i j (a.port p) (b.port p) (B.ten.port p z) r s := by
  constructor
  · simpa only [Bobbin.port, emb_port, slack_port p (emb_one j hx) (emb_one j hy)] using h.row
  · simpa only [Bobbin.port, emb_port, slack_port p (emb_one i hx) (emb_one i hy)] using h.col
  · simpa only [Bobbin.port, emb_port, rk_port_one p hx hy,
      Dye.read_port _ p (emb_one i hx) (emb_one i hy)] using h.deficit

section
variable [MeasurableSpace Ω] (J i j) (v : Measure Ω) (E : Set Ω)

/-- Pin data for a single edge (both ends). -/
def Twill (ε : ℝ) (z : B.pred (X ⊗ₒ Y)) : Prop :=
  ∃ (a : Bobbin L H X) (b : Bobbin H L Y),
    a.Sound J.swap j v E ε ∧ b.Sound J i v E ε ∧
    Links i j (a.port (.inl ..)) (b.port (.inr ..)) z ε ε

open Filter

/-- Pin data on diagonal-stage edges. -/
def Twills (p : Bolts B) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, Twill J i j v E ε (p.P n n)

variable {J i j v E}

/-- Amplifying both wires preserves the pin data. -/
theorem Twill.port {X' Y' : W} {ε} {z} (h : Twill J i j v E ε z)
    (p : Port X X') (q : Port Y Y') (hx : B.mass X' = 1) (hy : B.mass Y' = 1) :
    Twill J i j v E ε (B.ten.port (p.tensor q) z) := by
  obtain ⟨a, b, ha, hb, l⟩ := h
  refine ⟨_, _, ha.port i p hx, hb.port j q hy, ?_⟩
  have hl := l.port (p.tensor q) (tensor_one ha.unit hb.unit) (tensor_one hx hy)
  rw [← Bobbin.port_trans, ← Bobbin.port_trans]
  rw [← Bobbin.port_trans, ← Bobbin.port_trans, Port.inl_trans_tensor, Port.inr_trans_tensor] at hl
  exact hl

end

end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
