module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.System
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Scales

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridSystem
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
variable {I : Type} [FrameIx I] [Finite I]

open Set

@[gcongr] theorem node_mono : Monotone m.node :=
  fun _ _ h => (inf_eq_left.mp (by rw [← m.node_inf,inf_eq_left.mpr h]))

theorem focus_zero : Focused 0 (m.node (0,0)) := by
  simpa using m.focused_node (i:=(0,0)) 0 le_rfl le_rfl

def lo (P : ℕ) := m.node (south P)
def hi (P : ℕ) := m.node (north P)

variable {P Q : ℕ}

omit [M : World] [Arith M] [BandRules M] in
theorem south_north (P : ℕ) : south P ≤ north P :=
  ⟨by change -(P:ℤ) ≤ P; omega, by change -(P:ℤ) ≤ P; omega⟩

theorem lo_hi (P : ℕ) : m.lo P ≤ m.hi P := m.node_mono (south_north P)

theorem lo_anti (le : P ≤ Q) : m.lo Q ≤ m.lo P :=
  m.node_mono ⟨neg_le_neg (by exact_mod_cast le),neg_le_neg (by exact_mod_cast le)⟩

theorem hi_mono (le : P ≤ Q) : m.hi P ≤ m.hi Q := by
  have h : (P:ℤ) ≤ Q := by exact_mod_cast le
  exact m.node_mono ⟨h,h⟩

@[simp] theorem ht_lo (P : ℕ) : tally (m.lo P) = -(2*P) := by
  simp [lo,south]
  ring

@[simp] theorem ht_hi (P : ℕ) : tally (m.hi P) = 2*P := by
  simp [hi,north]; ring

theorem focus_lo (P : ℕ) : Focused (24*P) (m.lo P) :=
  m.focused_node P le_rfl (south_north P)

theorem focus_hi (P : ℕ) : Focused (24*P) (m.hi P) :=
  m.focused_node P (south_north P) le_rfl

def box (P : ℕ) (I : Type) [FrameIx I] [Finite I] :=
  Icc (padSections I (m.lo P)) (padSections I (m.hi P))

def wideBox (P d : ℕ) (I : Type) [FrameIx I] [Finite I] :=
  Icc (padSections I (tune (-d) (m.lo P))) (padSections I (tune d (m.hi P)))

theorem box_unit (P : ℕ) : m.box P Unit = Icc (m.lo P) (m.hi P) := by simp [box]

theorem bound (P : ℕ) (I : Type) [FrameIx I] [Finite I] :
    padSections I (m.lo P) ≤ padSections I (m.hi P) :=
  tutti_mono I (m.lo_hi P)

theorem focus_box {X : m.Orb I} (hx : X ∈ m.box P I) : Focused (24*P) X :=
  Focused.between ((m.focus_lo P).padSections I) ((m.focus_hi P).padSections I) hx.1 hx.2

theorem focus_wideBox {X : m.Orb I} {d} (hx : X ∈ m.wideBox P d I) :
    Focused (24*P+d) X :=
  Focused.between (((m.focus_lo P).tune (by simp)).padSections I)
    (((m.focus_hi P).tune (by simp)).padSections I) hx.1 hx.2

theorem node_mem {i : ℤ × ℤ} (a : south P ≤ i) (b : i ≤ north P) :
    m.node i ∈ m.box P Unit := by
  rw [box_unit]; exact ⟨m.node_mono a,m.node_mono b⟩

theorem stack_mem {X : I → m.Orb Unit} :
    stack X ∈ m.box P I ↔ ∀ i, X i ∈ m.box P Unit := by
  rw [box]
  simp [m.box_unit,padSections,stack_le_stack,forall_and]

theorem box_mono (p : P ≤ Q) : m.box P I ⊆ m.box Q I :=
  Icc_subset_Icc (tutti_mono _ (m.lo_anti p)) (tutti_mono _ (m.hi_mono p))

open RealAPI in
theorem maps_thin {J : Type} [FrameIx J] [Finite J] {f : Matrix J I (★ ℂ)}
    (hf : Limits (sExp k) (-((c+3 : ℕ):ℝ)) f)
    {X : m.Orb I} {Y : m.Orb J}
    (hx : X ∈ m.box P I) (hy : Y ∈ m.box P J) : Maps f X Y := by
  refine Maps.mono ?_ hx.2 hy.1
  rw [padSections,padSections,maps_stacks]
  intro j i n
  apply m.exp_small n
  let u : ★ ℝ := -((c+2 : ℕ) : ★ ℝ)
  have t := (hf j i).lt_rpow m.huge_k.exp (y:=u) ((Limited.natCast _).neg)
    (by rw [show u = _ from rfl, st_neg,st_natCast]; push_cast; linarith)
  refine t.le.trans_eq ?_
  rw [← exp_log (rpow_pos_of_pos (exp_pos _) _),log_rpow (exp_pos _),log_exp]
  unfold u; push_cast; ring_nf

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridSystem
