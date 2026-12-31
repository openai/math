module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Glint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Ribbon.Span
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Initial
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow

/-!
# Setup of the ultralimit
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

structure Mill where
  I : Type
  U : UFrame I
  r : I → c.Ribbon
  focus : Focus U r
  V : I → c.A.N
  rank (i) : c.A.W.rank (V i) = (r i).b.mass⁻¹
  pivots (b : ℝ) (hb : 0 < b) :
    ∀ᶠ i in U.f, Nonempty ((r i).Pivot (V i) b ((r i).b.mass*(r i).b.δ))
  zero : I → c.Pt
  tendsto : Tendsto (fun i => c.D.val (zero i)) U.f atTop

lemma deepPt (q : ℝ) : ∃ z, q < c.D.val z := by
  obtain ⟨a,ha⟩ := exists_gt (max 0 q)
  obtain ⟨ha,hq⟩ := max_lt_iff.mp ha
  exact ((c.D.sample a ha).eventually ((lt_mem_nhds hq).filter_mono nhdsWithin_le_nhds)).exists

lemma makeMill [HavePrior] :
    ∃ m : c.Mill, m.U.CI := by
  obtain ⟨I,U,ci,⟨b,h,small⟩,S,hS⟩ := Border.chooseFocus c.d.good ℝ c.d.P_pos
  let r (i : I) : c.Ribbon := ⟨b i,h.stable i,small i⟩
  have f : Focus U r := h
  choose V rank piv using fun i => (r i).troupe (r i).whole
    (mul_pos (r i).b.mass_pos (r i).b.pos) (S i)
  choose zero lt using fun i => c.deepPt ((b i).δ⁻¹)
  refine ⟨⟨I,U,r,f,V,rank,?_,zero,?_⟩,ci⟩
  · intro a ha
    exact (hS a).mono fun i hi => piv i _ hi ha
  · apply tendsto_atTop_mono (fun i => (lt i).le)
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h.tendsto, .of_forall fun i => (b i).pos⟩)

lemma close (z y : c.Pt) (q) (h : q ≤ min (c.D.val z) (c.D.val y)) :
    c.D.Close z y q := by
  exact (z.2.contact y.2).mono h

namespace Mill
variable {c} (m : c.Mill)

abbrev W := Wave c.D m.I

@[instance_reducible]
def atPt : m.W → m.I → c.Pt
  | .point x => x
  | .origin => m.zero

lemma deep {w : m.W} {q} (hw : w.Deep q) :
    ∀ᶠ i in m.U.f, q ≤ c.D.val (m.atPt w i) := by
  cases w
  · exact .of_forall hw
  · exact m.tendsto.eventually (eventually_ge_atTop q)

lemma close {w w' : m.W} {q} (h : w.Close w' q) :
    ∀ᶠ i in m.U.f, c.D.Close (m.atPt w i) (m.atPt w' i) q := by
  by_cases pair : w.Deep q ∧ w'.Deep q
  · filter_upwards [m.deep pair.1,m.deep pair.2] with i hw hw'
    exact c.close _ _ _ (le_min hw hw')
  cases w <;> cases w'
  · exact .of_forall h
  · exact (pair ⟨h,trivial⟩).elim
  · exact (pair ⟨trivial,h⟩).elim
  · exact (pair ⟨trivial,trivial⟩).elim

abbrev Aseq (_ : m.I) := c.A

structure Row where
  p : m.I → c.Plate
  size : ℝ
  fixed (i) : (p i).f.mass = size * (m.r i).b.mass

def whole (a : ℝ) : m.Row where
  p i := (m.r i).panel a
  size := max 0 a
  fixed i := (m.r i).b.layer_mass _

def spot (a : ℝ) (n : ℕ) (g : c.spin) : m.Row where
  p i := (m.r i).patch n g a
  size := max 0 a / (c.D.patch n).card
  fixed i := by
    rw [Ribbon.mass, show ((m.r i).panel a).f.mass = _ from (m.whole a).fixed i]
    rw [div_mul_eq_mul_div]; rfl

lemma shrink (a n g i) : (m.spot a n g).p i ≤ (m.whole a).p i := (m.r i).lesser n g a

lemma mono {a b} (h : a ≤ b) (i) : (m.whole a).p i ≤ (m.whole b).p i :=
  (m.r i).le h

variable [Serre.Available.{0}] [Brew]

abbrev E := m.U.brew m.Aseq
abbrev F := m.U.bconst c.A
abbrev spool := m.E.N
abbrev pass (i) := m.U.pass m.Aseq i
abbrev feed := m.U.feed m.Aseq
abbrev knit := m.U.feedMor m.Aseq
abbrev lift := m.E.W.wire
abbrev ev (t) := m.E.W.eval t
abbrev k {U V} (f : m.E.W.Mat U V) := m.E.W.coeff f

variable [HavePrior]

namespace Row
variable {m} (p : m.Row)

abbrev slot (i) := (p.p i).slot (m.V i)

omit [Serre.Available] [Brew] in
lemma size_slot (i) : c.A.W.rank (p.slot i) = p.size := by
  rw [slot,Plate.slot,c.A.R.rank_tensor,Plate.rank,p.fixed,m.rank]
  exact mul_inv_cancel_right₀ (m.r i).b.mass_pos.ne' _

def T : m.spool := m.feed p.slot ⟨p.size,.of_forall fun i => (p.size_slot i).le⟩

lemma rank (i) : c.A.W.rank (m.pass i p.T) = p.size := p.size_slot i

end Row

abbrev T (a) := (m.whole a).T
abbrev loom (i) (a) := (m.whole a).slot i

omit [Serre.Available] [Brew] [HavePrior] in
lemma size {a} (ha : 0 ≤ a) : (m.whole a).size = a := max_eq_right ha

end Mill

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
