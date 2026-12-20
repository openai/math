module

public import OAI.NumberTheory.BSD.C10.Local.Readout
public import OAI.NumberTheory.BSD.C11.B.Atlas
public import OAI.NumberTheory.BSD.C11.E.Grid.WordSlot
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj C11 HeckeWeil.AR

/-- The patch conditions to be achieved *before* choosing the letter. -/
structure Patch.Ready (P : Patch) (a ε : ℝ) : Prop extends Patch.Close P a ε where
  nonneg : 0 ≤ P.q
  upper : P.q ≤ a • (1 : QHerm Bool)
  offdiag : a / 40 ≤ (P.q.m false true).re

variable {N M : Stage} [N.Tensor] [M.Tensor] [M.Full]

/-- Integrality for the full endomorphisms of the spectator in powers. -/
def Honors {ι : Type} {B g : M.Obj} (S : Script (B ⊗ₒ g) ι)
    (F : AddFun N M) [F.Monoidal] {G : N.Obj} (l : F.Link G g) : Prop :=
  ∀ (w : Word (B ⊗ₒ g) ι)
    (p : Slot (Obj.tensor (fun _ : w.idx => g)) w.obj)
    (_ : ∀ i, p.comp (Slot.single _ i) = (w.slot i).comp (Slot.right B g))
    (e : (Obj.tensor (fun _ : w.idx => G)).End),
    let li := AddFun.Link.tensor (fun _ : w.idx => l)
    (S.col w).Integral (p.end (li.map li e))

variable [N.Full]
variable {pos row : Type} [Fintype pos] [Fintype row]
variable (s : Sites N) (L : Letter N pos row)
variable (b : row → M.Obj) (g : M.Obj)

structure Play where
  R : Readout s L b
  A : Atlas ((M.pi b) ⊗ₒ g) (pos × Bool)

namespace Play

/-- Row sector, including spectator. -/
def sector (r : row) : ((M.pi b) ⊗ₒ g).Cut :=
  (sectors b).block r ⊗ₛ ⊤

variable [DecidableEq pos] {s L b g}
variable (p : Play s L b g)

/-- Vertical matrix degree at a single letter. -/
abbrev degree := p.A.toScript.base.base

/-- Horizontal law at a single letter in the sector interval. -/
def law (r : row) (x : QCol (pos × Bool)) :=
  p.A.bLaw (.one ..) x ⊥ (sector b g r)

structure Good (P : Patch) (a ε : ℝ) : Prop where
  width : p.A.Width a
  dual : p.A.DualRaw a P L.schedule
  vol_g : g.vol = 1
  vol_b (r) : (b r).vol = L.wt.weight r
  integral_mask (S : Set row) :
    p.A.toScript.base.Integral (maskHom b S ⊗ₕ g.id)
  reg_sector (r) : p.degree.reg (sector b g r)
  d_sector (r) :
    p.degree.d (sector b g r) =
      L.wt.weight r • (L.schedule.mu P.q r - L.schedule.center P.q)
  law_sq (r x) : (p.law r x).Sq
  variance (r x) :
    ((p.law r x).shift (-((L.schedule.mu P.q r - L.schedule.center P.q).eval x))).second ≤
      L.wt.weight r * ε * ∑ i, ‖x i ()‖ ^ 4
  estimates : p.R.Estimates g p.degree

variable {p} {P : Patch} {a ε : ℝ}

theorem Good.vol_bare (h : p.Good P a ε) : (M.pi b).vol = 1 := by
  rw [vol_pi]
  simp_rw [h.vol_b]
  simpa using (L.wt.avg_univ (fun _ => (1 : ℝ))).symm

variable [M.TensorVol]

theorem Good.vol (h : p.Good P a ε) : ((M.pi b) ⊗ₒ g).vol = 1 := by
  rw [TensorVol.vol_tens, h.vol_g, mul_one, h.vol_bare]

theorem Good.len_sector (h : p.Good P a ε) (r) : len (sector b g r) = L.wt.weight r := by
  rw [sector, Cut.len_tens_top, h.vol_g, mul_one, len_sectors_block, h.vol_b]

end Play
end OAI.NumberTheory.BSD.C10
