module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Pole

variable {ι : Type} [Fintype ι]

open Classical in
/-- Log local sup norms of a finite vector. Zero if the vector is zero. -/
def vecGrowth (x : ι → Qbar) : Pole :=
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  if hs : s.Nonempty then s.sup' hs (fun i => growth (x i)) else 0

/-- Minus log chordal distance, truncated below at zero. For distinct
projective points, using the max of absolute values of minors and the sup norms. -/
def contact (x y : ι → Qbar) : Pole :=
  (vecGrowth x + vecGrowth y -
    vecGrowth (fun ij : ι × ι => x ij.1 * y ij.2 - x ij.2 * y ij.1))⁺

end Pole

namespace Pencil

variable (P : Pencil)

def x0 (x : P.Point) : Qbar := (P.tX x).constantCoeff
def y0 (x : P.Point) : Qbar := (P.tY x).constantCoeff
def g0 (x : P.Point) (g : P.Gen) : Qbar := (P.tGen x g).constantCoeff

/-- Defined over a level with respect to the pencil data. In particular does not
require Taylor coefficients to belong to this level. -/
structure Based (x : P.Point) (F : Level) : Prop where
  x0 : P.x0 x ∈ F.toIntermediateField
  y0 : P.y0 x ∈ F.toIntermediateField
  g0 (g : P.Gen) : P.g0 x g ∈ F.toIntermediateField

/-- Fiber of the pencil over a finite value. -/
def affineFiber (z : Qbar) : Set P.Point := {x | P.y0 x = 1 ∧ P.x0 x = z}

def Clean (z : Qbar) : Prop := (P.affineFiber z).ncard = P.deg

/-- Over a finite value whose whole fiber is étale. -/
def Regular (x : P.Point) : Prop := P.y0 x = 1 ∧ P.Clean (P.x0 x)

def ht (x : P.Point) : ℝ := hgt (P.x0 x) / P.deg

/-- A fixed very ample power (needs the geometric case). -/
def very : ℕ := 2 * (Finset.univ.sup P.start + 1)

def embeddingVec (x : P.Point) : P.HMon P.very → Qbar :=
  fun m => (P.term x m.1).constantCoeff

open Classical in
/-- Contact in the fixed projective embedding. At good finite places this gives
exactly the common path length on the tree of disks using a smooth model.
Zero by convention on the diagonal. -/
def depth (x y : P.Point) : Pole :=
  if x = y then 0 else Pole.contact (P.embeddingVec x) (P.embeddingVec y)

def contact (v : AbsPlace) (x y : P.Point) : ℝ := P.depth x y (.inl v)

lemma mem_affineFiber {x : P.Point} {z : Qbar} :
    x ∈ P.affineFiber z ↔ P.y0 x = 1 ∧ P.x0 x = z := Iff.rfl

lemma y0_cases (x : P.Point) : P.y0 x = 1 ∨ (P.x0 x = 1 ∧ P.y0 x = 0) := by
  unfold y0 x0
  rcases P.good.frame x with h | h
  · left; simp [h]
  · right; exact ⟨by simp [h.1], h.2⟩

lemma tY_of_y0 {x : P.Point} (hx : P.y0 x = 1) : P.tY x = 1 := by
  rcases P.good.frame x with h | h
  · exact h
  · exact (one_ne_zero (hx.symm.trans h.2)).elim

lemma embeddingVec_eq (x : P.Point) (m : P.HMon P.very) :
    P.embeddingVec x m = P.g0 x m.1.gen * P.x0 x ^ m.1.x * P.y0 x ^ m.1.y := by
  simp [embeddingVec, PencilData.term, x0, y0, g0]

lemma depth_nonneg (x y : P.Point) : 0 ≤ P.depth x y := by
  unfold depth
  split
  · exact le_rfl
  · exact posPart_nonneg _

@[simp] lemma depth_self (x : P.Point) : P.depth x x = 0 := by simp [depth]
@[simp] lemma contact_self (v : AbsPlace) (x : P.Point) : P.contact v x x = 0 := by simp [contact]

lemma contact_nonneg (v : AbsPlace) (x y : P.Point) : 0 ≤ P.contact v x y :=
  P.depth_nonneg x y _

lemma Based.mono {P : Pencil} {x : P.Point} {F L : Level} (h : P.Based x F)
    (hle : F ≤ L) : P.Based x L :=
  let ht := Level.le_iff.mp hle
  ⟨ht h.x0, ht h.y0, fun g => ht (h.g0 g)⟩

open Filter in
lemma eventually_based (x : P.Point) : ∀ᶠ F in atTop, P.Based x F := by
  have aux (z : Qbar) : ∀ᶠ F : Level in atTop, z ∈ F.toIntermediateField := by
    obtain ⟨F,hF⟩ := Level.exists_mem z
    exact (eventually_ge_atTop F).mono fun _ h => Level.le_iff.mp h hF
  filter_upwards [aux (P.x0 x), aux (P.y0 x), eventually_all.mpr (fun g => aux (P.g0 x g))]
    with F hx hy hg
  exact ⟨hx, hy, hg⟩

lemma Based.embeddingVec {P : Pencil} {x : P.Point} {F : Level} (h : P.Based x F)
    (m : P.HMon P.very) : P.embeddingVec x m ∈ F.toIntermediateField := by
  rw [embeddingVec_eq]
  exact mul_mem (mul_mem (h.g0 _) (pow_mem h.x0 _)) (pow_mem h.y0 _)

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
