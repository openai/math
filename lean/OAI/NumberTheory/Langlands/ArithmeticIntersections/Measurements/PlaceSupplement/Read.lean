module

public import OAI.NumberTheory.Langlands.PrimeAct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResTensor
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Leaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Choir
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PrimeMatch

/-!
# Sector reader in the setting of Y,X,W

Sector can for instance be a place of a number field above `p`, with the arithmetic
prices taken on that number field. We inherit literal matrix actions by restricting
a single prime action. See `PrimeSector` for how the latter can be chosen with the
literal action property simultaneously on all small matrices.

Adapts the wire calculation from `Directed.System.PrimeCalibration` and the compatibility
calculation
from `PrimeMatch`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PlaceSupplement

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith OC Oscillator
open scoped Ac

/-! ## Restriction from the prime -/

variable {s : Scale} {B : Base} [SlopeTensor B.R] {d : Realization s B}
  {p : Nat.Primes} [(B.prime p).Central] {I : PrimeAct d p} {T : PlaceTower}

section

variable (I) (v : B.R.Place) [v.Central]

def atSector : Incarnation s v.L (QpBar p) where
  atom := d.atom
  map A C M := (B.prime p).resL v (I.map A C M)

variable [Grouping B.R] {I v}
  (hv : v.SectorOf (B.prime p)) (hi : I.Law T)

include hv hi

theorem bound (A C : Wire s) (M : Mat A.space C.space (QpBar p)) (h : M.Small)
    (t : ℝ) (ht : M.AtMost t) : v.HasBound ((atSector I v).map A C M) t :=
  hv.hasBound_resL (hi.bound A C M h t ht)

omit hv hi [Grouping B.R] in
private theorem descend {A C : Wire s} {M g}
    {f : Mor (I.inc.obj A) (I.inc.obj C)}
    (h : I.inc.map A C M = f)
    (k : (B.prime p).resL v f = g) : (atSector I v).map A C M = g :=
  (congrArg ((B.prime p).resL v) h).trans k

theorem incarnation : (atSector I v).Law Mat.Small where
  congr h k := congrArg ((B.prime p).resL v) (hi.inc.congr h k)
  id A := descend (hi.inc.id A) (hv.resL_aid _)
  seq h k := descend (hi.inc.seq h k) (hv.resL_seq _ _)
  add h k := descend (hi.inc.add h k) (hv.resL_add _ _)
  tensor h k := descend (hi.inc.tensor h k) (hv.resL_tensor _ _)
  braid A C := descend (hi.inc.braid A C)
    (hv.resL_map (tBraid (C := B.R.B) (d.toData.obj A) (d.toData.obj C)).hom)
  assoc A C D := descend (hi.inc.assoc A C D)
    (hv.resL_map (tAssoc (C := B.R.B) (d.toData.obj A) (d.toData.obj C) (d.toData.obj D)).hom)
  lUnit A := descend (hi.inc.lUnit A) (hv.resL_map (tLUnit (C := B.R.B) (d.toData.obj A)).hom)
  rUnit A := descend (hi.inc.rUnit A) (hv.resL_map (tRUnit (C := B.R.B) (d.toData.obj A)).hom)

end

/-! ## Calibration and dictionary -/

variable {W : Set B.R.Place}
  [∀ v : W, v.val.Central] {N : Type} {Q : System W N}
  {f : Frame s}

set_option backward.isDefEq.respectTransparency.types false in
private theorem wireCost (h : Q.Law f.m)
    (v : W) (w : Q.world v) (A : B.R.Bundle) (g : A.BoundedSlopes)
    (t : ℝ) (ht : 0 < t) :
    (Q.loc v w).cost (.leaf A 0) (.leaf A t) (aid _) =
      if A.rank = 0 then ⊥ else ↑(t * Real.log A.rank) := by
  split
  · rename_i z
    have ib : IsZeroA (C := B.R.B) A :=
      B.R.rk_eq_zero_bundle.mp ((B.R.rank_iso A.iso).trans z)
    rw [show aid (C := v.val.L) A = 0 from v.val.atL.map_isZero ib]
    exact (h.loc v w).zero (fun _ => g) (fun _ => g) (.const 0)
  · rename_i nz
    have pos : 0 < A.rank := lt_of_le_of_ne (B.R.rank_nonneg _) (Ne.symm nz)
    exact (h.wire v w g pos ht.le 0 0).trans (by rw [sub_zero])

theorem compatible [WireAPI] [Grouping B.R] (h : Q.Law f.m)
    {v : W} (hv : v.val.SectorOf (B.prime p)) (hi : I.Law T) (w : Q.world v) :
    Literal.Compatible (Q.loc v w) Bundle.BoundedSlopes
      (localBudget f p) (atSector I v.val) := by
  have good (A) := ((d.good ⊥).neutral_wire A).boundedSlopes
  refine ⟨?_, fun X => good (.leaf X), ?_, ?_⟩
  · have e : @(localBudget f p).Matrix = @Mat.Small _ _ _ := by
      funext _ _ _
      exact propext (localBudget_matrix_iff f)
    rw [e]
    exact incarnation hv hi
  · intro A C M hm c cost
    have pos : 0 < (f.m : ℝ) := Nat.cast_pos.mpr f.m_pos
    have hm' : M.AtMost (c / f.m) := by
      intro t ht
      filter_upwards [cost _ ((div_lt_iff₀ pos).mp ht), f.mul_k] with i a hK y x
      specialize a y x
      change Grade (M i y x) (-(t * (f.m : ℝ)) * (f.k i : ℝ)) at a
      rwa [Grade, neg_mul, neg_neg, mul_assoc, ← Nat.cast_mul, hK] at a
    have b := bound hv hi _ _ _ ((localBudget_matrix_iff f).mp hm) _ hm'
    have k := h.size_le v w (good A) (good C) b 0 0
    rwa [mul_div_cancel₀ _ pos.ne'] at k
  · intro X t ht
    have r : (d.atom X).rank = X.rank := (d.good ⊥).rank_wire (.leaf X)
    rw [← r]
    exact wireCost h v w _ (good (.leaf X)) t ht

def scene (h : Q.Law f.m) (v : W) (w : Q.world v) :
    Scene v.val.L (RayStar N) Bundle.BoundedSlopes :=
  ⟨Q.loc v w, (h.loc v w).toLaw⟩

theorem exists_reader [WireAPI] [Literal.BridgeTheorem] [Grouping B.R] [Nontrivial N]
    (h : Q.Law f.m) {v : W} (hv : v.val.SectorOf (B.prime p)) (hi : I.Law T) (w : Q.world v) :
    ∃ r, Literal.Bridge (scene h v w) (localBudget f p) (atSector I v.val) r :=
  Literal.BridgeTheorem.exists_reader _ (h.loc v w) (compatible h hv hi w)

/-- Feeding any such reader into Y,X,W. Can also do this at all samples in parallel. -/
def fixed (h : Q.Law f.m) {v : W} {w : Q.world v} {r}
    (hr : Literal.Bridge (scene h v w) (localBudget f p) (atSector I v.val) r) :
    FixedScene f p N where
  C := v.val.L
  good := Bundle.BoundedSlopes
  D := scene h v w
  bookLaw := h.loc v w
  cheap := h.cheap v w
  reader := r
  readerLaw := hr.readerLaw
  blends := hr.blends
  read_tag := hr.read_tag
  read_vertical := hr.read_vertical

/-!
## Finite-split dictionary: direct generalization of PF.Rail.Lamps

Marker for existence in any slot, then unshifted validity for the decompositions in our
incarnation. For applying PF.Rail.Slice.price_shift.
-/

open Clips Folio PF.Rail

theorem lit_exists {R : Arith} {W : Set R.Place} [SlopeTensor R]
    [∀ v : W, v.val.Central] [Arith.Compatible R] [SlideHN R]
    (v : W) {J : Type} [Finite J] {x : J → v.val.L}
    (hx : ∀ j, Bundle.BoundedSlopes (x j)) (s : J → ℝ) :
    ∃ P : BiproData x, Lit v P s := by
  obtain ⟨Q⟩ := BiproData.exists_data (lamps v x s)
  exact ⟨_, lit_chandelier v hx Q⟩

variable [WireAPI] [Grouping B.R] (h : Q.Law f.m)
  {v : W} (hv : v.val.SectorOf (B.prime p)) (hi : I.Law T) (w : Q.world v)

private theorem sheet_lit {a : Space s} {J : Type} [Finite J] (b : Slit a J) :
    Lit v (b.sheet (compatible h hv hi w).incarnation) 0 := by
  have small {a b : Space s} {M : Mat a b (QpBar p)}
      (mb : Boolean M) (g : a.grade = b.grade) :
      v.val.HasBound (leafMap (atSector I v.val) M) 0 := by
    apply bound hv hi (.leaf a) (.leaf b) M
      ((localBudget_matrix_iff f).mp (bool_matrix _ g mb))
    intro c hc
    refine .of_forall fun i y x => ?_
    rcases mb i y x with e|e
    · rw [e, norm_zero]; exact (Real.exp_pos _).le
    · rw [e, norm_one]; exact Real.one_le_exp (by positivity)
  exact
    { bounded := (compatible h hv hi w).good _
      incl j := by
        rw [Pi.zero_apply, neg_zero]
        exact small (b.in_bool _ j) rfl
      proj j := small (b.out_bool _ j) rfl }

theorem piles_lit {A : Wire s} (x : Leaves A) (j) :
    Lit v (x.piles (compatible h hv hi w).incarnation j) 0 := by
  have (y) (e) : Lit v
      (recast ((x.slit j).sheet (compatible h hv hi w).incarnation) y e) 0 := by
    subst y
    exact sheet_lit h hv hi w _
  exact this _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PlaceSupplement
