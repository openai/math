module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Panel
import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-!
# Sheets

On any mask supported within a pitch we have a flag. It shares wide
triangles with sheets at higher shifts. On a full pitch even with the
driver, which gives lowering on every sub-sheet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Filter _root_.MeasureTheory Multiplicative RowGeometry

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}

/-- Full mask on Ioc. -/
def strip (x y : ℝ) : Cell G where
  carrier := {z | z.1.toAdd ∈ Ioc x y}
  measurableSet := measurableSet_Ioc.preimage (by fun_prop)
  compact := by
    let S := (ofAdd : ℝ → Multiplicative ℝ) '' Icc x y
    have sc : IsCompact S := isCompact_Icc.image (by fun_prop)
    have closed : IsClosed (S ×ˢ (univ : Set G)) := sc.isClosed.prod isClosed_univ
    apply (sc.prod isCompact_univ).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun z hz => ⟨⟨_,Ioc_subset_Icc_self hz,rfl⟩,trivial⟩) closed

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] in
lemma strip_layer (x y a : ℝ) : (strip x y : Cell G).layer a = slab x y a := by
  ext z
  by_cases hz : z.1.toAdd ∈ Ioc x y
  · rw [Cell.layer_mem (show z ∈ strip x y from hz), bar_mem _ _ ⟨hz,mem_univ _⟩]
  · rw [Cell.layer_notMem (show z ∉ strip x y from hz), bar_notMem _ _ (fun h => hz h.1)]

def Pitched (p : Nat.Primes) (U : Cell G) : Prop :=
  ∃ x, U ≤ strip x (x + logPrime p)

/-- Forward translate along the return, integer shifts. -/
def hop (p : Nat.Primes) (u : G) (j : ℤ) : TimeGroup G :=
  (ofAdd (logPrime p),u)^j

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] in
lemma hop_time (p : Nat.Primes) (u : G) (j : ℤ) :
    (hop p u j).1.toAdd = j * logPrime p := by
  simp [hop]

variable {U V W : Cell G}

omit [CompactSpace G] in
lemma right_mono (h : U ≤ V) (z : TimeGroup G) : U.right z ≤ V.right z := by
  intro w; rw [Cell.mem_right,Cell.mem_right]; exact fun hx => h hx

lemma right_strip (x y : ℝ) (z : TimeGroup G) :
    (strip x y).right z = strip (x + z.1.toAdd) (y + z.1.toAdd) := by
  ext w
  rw [Cell.mem_right]
  change (w.1 * z.1⁻¹).toAdd ∈ Ioc x y ↔ w.1.toAdd ∈ Ioc _ _
  rw [toAdd_mul,toAdd_inv,← sub_eq_add_neg, mem_Ioc, mem_Ioc,
      lt_sub_iff_add_lt,sub_le_iff_le_add]

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] in
lemma pitched_strip {x y} (le : y-x ≤ logPrime p) :
    Pitched p (strip x y : Cell G) :=
  ⟨x,fun _ hz => Ioc_subset_Ioc_right (by linarith : y ≤ x+logPrime p) hz⟩

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] in
lemma Pitched.mono (hu : Pitched p U) (le : V ≤ U) : Pitched p V := by
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,le.trans hx⟩

lemma Pitched.right (hu : Pitched p U) (z) : Pitched p (U.right z) := by
  obtain ⟨x,hx⟩ := hu
  have h := right_mono hx z
  rw [right_strip] at h
  exact (pitched_strip (by linarith)).mono h

lemma size_strip (x y : ℝ) : (strip x y : Cell G).size = max (y-x) 0 := by
  simpa [strip_layer,mass_slab] using ((strip x y : Cell G).mass_layer zero_le_one).symm

lemma size_right (U : Cell G) (z) : (U.right z).size = U.size := by
  have h := (U.right z).mass_layer zero_le_one
  rw [U.layer_right,mass_right,U.mass_layer zero_le_one,mul_one,mul_one] at h
  exact h.symm

def diffCell (U V : Cell G) : Cell G :=
  U.subcell (U.measurableSet_coe.diff V.measurableSet_coe) sdiff_subset

/-- Disjoint split. -/
def Halves (U V W : Cell G) : Prop :=
  U = V ⊔ W ∧ Disjoint (V : Set (TimeGroup G)) W

namespace Halves
variable (j : Halves U V W)
include j

section
omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma left : V ≤ U := j.1 ▸ le_sup_left
lemma right : W ≤ U := j.1 ▸ le_sup_right
lemma symm : Halves U W V := ⟨j.1.trans (sup_comm ..),j.2.symm⟩

omit j in
lemma diff (le : V ≤ U) : Halves U V (diffCell U V) := by
  constructor
  · ext z
    change z ∈ U ↔ z ∈ V ∨ z ∈ U ∧ z ∉ V
    have : z ∈ V → z ∈ U := fun h => le h
    tauto
  · exact Set.disjoint_left.mpr fun _ hz hd => hd.2 hz

end

lemma size : U.size = V.size + W.size := by
  rw [j.1]; unfold Cell.size
  rw [Cell.coe_sup]
  exact measureReal_union j.2 W.measurableSet_coe (h₁ := V.measure_lt_top.ne)
    (h₂ := W.measure_lt_top.ne)

omit [CompactSpace G] in
lemma shift (z) : Halves (U.right z) (V.right z) (W.right z) := by
  constructor
  · rw [j.1]
    ext x
    change _ ↔ x ∈ V.right z ∨ x ∈ W.right z
    simp only [Cell.mem_right]
    rfl
  · exact Set.disjoint_left.mpr fun _ h k =>
      Set.disjoint_left.mp j.2 ((Cell.mem_right _).mp h) ((Cell.mem_right _).mp k)

end Halves


namespace Track
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)

/-- Flag of actual conditions over a cell. -/
def sheet (hu : Pitched p U) : RowGeometry.Flag r.S where
  rect a d := r.panel d (U.layer a)
  rate := t.mult * U.size
  mono _ d0 ab de :=
    (r.panel_duration d0 de _).trans (r.panel_mono _ (Cell.layer_mono le_rfl ab))
  rank {a d} a0 d0 := by
    obtain ⟨x,hx⟩ := hu
    have le : U.layer a ≤ slab x (x + logPrime p) a := by
      rw [← strip_layer]
      exact Cell.layer_mono hx le_rfl
    rw [r.panel_rank (by linarith : x + logPrime p - x ≤ logPrime p) a0 le d0, U.mass_layer a0]
    ring
  skip_short _ z0 zd := r.skip_panel z0 zd _

lemma sheet_rect (hu : Pitched p U) (a d) : (r.sheet hu).rect a d = r.panel d (U.layer a) := rfl
lemma sheet_rate (hu : Pitched p U) : (r.sheet hu).rate = t.mult * U.size := rfl

lemma sheet_split (hu : Pitched p U) (j : Halves U V W) :
    (r.sheet hu).Split (r.sheet (hu.mono j.left)) (r.sheet (hu.mono j.right)) where
  rate := by rw [r.sheet_rate,j.size,r.sheet_rate,r.sheet_rate,mul_add]
  rect _ _ := by rw [r.sheet_rect,r.sheet_rect,r.sheet_rect,j.1,Cell.layer_sup,r.panel_sup]

lemma sheet_into (hu : Pitched p U) {s} (s0 : 0 ≤ s) :
    (r.sheet hu).Into (r.jump s) ((r.down s).sheet hu) :=
  fun _ _ => r.jump_panel s0 _ _

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [EvalRank] in
lemma pitch (x : ℝ) : Pitched p (strip x (x+logPrime p) : Cell G) :=
  ⟨x,le_rfl⟩

variable {D x : ℝ}

lemma pitch_share (pos : 0 < D) (bound : D ≤ logPrime p * Real.exp x) :
    (r.sheet (pitch x)).Share r.driver D := by
  apply RowGeometry.Flag.Share.of_rect pos
  · rw [r.sheet_rate,size_strip,add_sub_cancel_left,max_eq_left pp.le]; rfl
  intro a d b a0 d0 ab len
  rw [r.sheet_rect,strip_layer]
  exact r.panel_le_cam a0 le_rfl (a0.trans ab) d0
    (len.trans (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr ab)))

lemma sheet_lowers (pos : 0 < D) (bound : D ≤ logPrime p * Real.exp x)
    (hu : Pitched p U) (sub : U ≤ strip x (x+logPrime p)) {s} (s0 : 0 ≤ s) :
    (r.sheet hu).Lowers (r.jump s) D s ((r.down s).sheet hu) := by
  have large := (r.shifts s0).lowers (r.pitch_share pos bound)
    ((r.down s).pitch_share pos bound) (r.sheet_into _ s0)
  have j := Halves.diff sub
  exact (r.sheet_split (pitch x) j).lowers ((r.down s).sheet_split (pitch x) j)
    large rfl (r.sheet_into _ s0)

lemma shift_le (j : ℤ) {a b d : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b)
    (cost : ∀ z ∈ U, d ≤ (b-a) * aperture p z (z * hop p (h e) j)) :
    r.panel d ((U.right (hop p (h e) j)).layer a) ≤ r.panel d (U.layer b) := by
  apply r.panel_aligned j
  let s := hop p (h e) j
  intro z hz
  have m : z * s ∈ U.right s := by
    by_contra nm
    exact hz.ne' (Cell.layer_notMem nm a)
  have m₀ : z ∈ U := by simpa using (Cell.mem_right _).mp m
  change d ≤ (U.layer b z - (U.right s).layer a (z*s)) * _
  rw [Cell.layer_mem' m₀ (a0.trans ab), Cell.layer_mem' m a0]
  exact cost z m₀

lemma share_shift (hu : Pitched p U) (j : ℤ) (pos : 0 < D)
    (bound : ∀ z ∈ U, D ≤ aperture p z (z * hop p (h e) j)) :
    (r.sheet hu).Share (r.sheet (hu.right (hop p (h e) j))) D := by
  apply RowGeometry.Flag.Share.symm
  apply RowGeometry.Flag.Share.of_rect pos
  · rw [r.sheet_rate,r.sheet_rate,size_right]
  intro a d b a0 _ ab len
  exact r.shift_le j a0 ab fun z m =>
    len.trans ((mul_comm ..).trans_le
      (mul_le_mul_of_nonneg_left (bound z m) (sub_nonneg.mpr ab)))

end Track
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
