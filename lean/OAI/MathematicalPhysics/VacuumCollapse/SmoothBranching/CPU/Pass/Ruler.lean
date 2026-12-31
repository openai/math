module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeBuilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChEngineDefs

/-!
# Short-step schedules for full passages

In Ci–k, chains are assigned short-step time grids. For actual wires, and
for the mark recipe that has to predict them, we schedule all paths together:
use a fixed periodic ruler, with one tick registered for each gate/link event.
A chain can start or end just *near* a tick (for gates). Its interior ticks
are exact; in particular they cut at all intermediate links.

See also Vn1 (feasibility).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Cal Hb Stab Ch
open Code (Link)

/-- A fixed periodic ruler. -/
class Ruler where
  tick : Hy (ℤ → ℝ)
  index : Hy (Socket → ℤ → ℤ)
  size : Hy ℝ
  stride : Hy ℕ

namespace Ruler

variable [Ruler] [UIdx]

structure Law [Device] [Gait] : Prop where
  pos : 0 < size
  small : size < Gait.step / 4
  gap {i j : ℤ} : i ≤ j →
    tick j - tick i ∈ Set.Icc (0.9 * size * (j - (i:ℝ))) (1.1 * size * (j - (i:ℝ)))
  echo_tick (i k : ℤ) : tick (i + k * stride) = tick i + cal.time k
  echo_index (x : Socket) (k : ℤ) : index x k = index x 0 + k * stride
  gate {a b : Arm} : a.gate = b.gate → index (.arm a) = index (.arm b)
  link (e : Link) (a b : End) : index (.link e a) = index (.link e b)
  order (x y : Socket) {i j : ℤ} : i < j → index x i + 2 ≤ index y j

structure Located (x : Socket) (i : ℤ) (t : ℝ) : Prop where
  near : |t - tick (index x i)| ≤ size / 20
  link {e : Link} {b : End} : x = .link e b → t = tick (index x i)

def grid (i j : ℤ) : Grid where
  time d := tick (i + d)
  lo := 0
  hi := (j - i).toNat

/-- Number of cuts and interior times; endpoint times are free. -/
structure Fits (g : Grid) (i j : ℤ) : Prop where
  count : (g.hi:ℤ) - g.lo = j - i
  time {k : ℕ} : g.lo < k → k < g.hi → g.time k = tick (i + k - g.lo)

end Ruler

class RulerOK [Device] [Gait] [Ruler] : Prop where
  std_tick : Std YY Ruler.tick
  std_index : Std YY Ruler.index
  std_size : Std YY Ruler.size
  std_stride : Std YY Ruler.stride
  law : Ev Ruler.Law

class RulerColors [Device] [Cal.Program] [Bench] [Stock] [Built] [Colors] [Ruler] : Prop where
  located {q : Hy Req} : IsTiny q → Ev (∀ x ∈ circuit.sockets, ∀ i,
    Ruler.Located x i ((Colors.face (factory q) x i).center 0))

namespace Ruler
variable [Ruler] [UIdx] {i j : ℤ}

lemma fits_grid (h : i ≤ j) : Fits (grid i j) i j where
  count := by simp only [grid]; omega
  time _ _ := by simp [grid]

namespace Fits
variable {g : Grid} (f : Fits g i j)
include f

lemma nonempty (h : i < j) : g.lo < g.hi := by
  have := f.count
  omega

lemma ends (s t : ℝ) : Fits (g.ends s t) i j where
  count := f.count
  time h h' := by
    rw [Grid.ends_lo] at h
    rw [Grid.ends_hi] at h'
    rw [Grid.ends_time, ite_eq_right h.ne', ite_eq_right h'.ne, f.time h h', Grid.ends_lo]

lemma sub {a b : ℕ} (ha : g.lo ≤ a) (hb : b ≤ g.hi)
    {k l : ℤ} (hk : i + a - g.lo = k) (hl : i + b - g.lo = l) :
    Fits (g.sub a b) k l where
  count := by rw [Grid.sub_hi, Grid.sub_lo]; omega
  time h h' := by
    rw [Grid.sub_lo, Grid.sub_time, f.time (ha.trans_lt h) (lt_of_lt_of_le h' hb)]
    congr 1
    omega

lemma tick_eq {c : ℕ} (h : g.lo < c) (h' : c < g.hi)
    {k : ℤ} (e : i + c - g.lo = k) : g.time c = tick k := by rw [← e, f.time h h']

variable [Device] [Gait] (law : Law)
include law

private theorem near (hs : |g.start - tick i| ≤ size / 10)
    (ht : |g.stop - tick j| ≤ size / 10) {k : ℕ} (ha : g.lo ≤ k) (hb : k ≤ g.hi) :
    |g.time k - tick (i + k - g.lo)| ≤ size / 10 := by
  rcases ha.eq_or_lt with rfl|ha
  · rwa [add_sub_cancel_right]
  rcases hb.eq_or_lt with rfl|hb
  · rwa [show i + g.hi - g.lo = j by have := f.count; omega]
  rw [f.time ha hb, sub_self, abs_zero]
  exact div_nonneg law.pos.le (by norm_num)

lemma spacing (hs : |g.start - tick i| ≤ size / 10) (ht : |g.stop - tick j| ≤ size / 10)
    {k l : ℕ} (h : g.lo ≤ k) (h' : k ≤ l) (h'' : l ≤ g.hi) :
    g.time l - g.time k ∈ Set.Icc (size / 2 * (l - (k:ℝ))) (2 * size * (l - (k:ℝ))) := by
  rcases h'.eq_or_lt with rfl|hlt
  · simp
  have hx := abs_le.mp (f.near law hs ht h (h'.trans h''))
  have hy := abs_le.mp (f.near law hs ht (h.trans h') h'')
  have ⟨hz, hz'⟩ := law.gap (show i + k - g.lo ≤ i + l - g.lo by omega)
  rw [show ((i + l - g.lo : ℤ) : ℝ) - ((i + k - g.lo : ℤ) : ℝ) = l - (k:ℝ) by
    push_cast; ring] at hz hz'
  have hl : (k:ℝ) + 1 ≤ l := by exact_mod_cast hlt
  have hh := mul_le_mul_of_nonneg_left hl law.pos.le
  constructor
  · linarith only [hh, law.pos, hx.2, hy.1, hz]
  · linarith only [hh, law.pos, hx.1, hy.2, hz']

end Fits
end Ruler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
