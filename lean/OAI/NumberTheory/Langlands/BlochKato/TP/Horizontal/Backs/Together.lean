module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Chill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Defect.Balance
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathMatrix
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.WouldMeet.Meet

/-!
# Landing together at the target width

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Fabric Scale Filter CX CX.Path
open scoped Studio.RowGrowth

variable {I : Batch}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : Panel K} {e : HS I K}
  {R : Type} [Ring R] {F : Fabric R (HD I K)} {b : Dust F}
  {x y : ℕ} {S : Finset (Place ℚ)}

variable [PaletteAPI K] [ForestTheorem] {aux : Place ℚ → Place ℚ}
  {J : Type} [Fintype J]


theorem Backs.together (U : Backs p b)
    (xy : x ≠ y) (bx : p.b x = 1) (by' : p.b y = 1) (he : e.Familiar p.P)
    (hS : S.Nonempty) (aside : ∀ v ∈ S, v ≠ aux v)
    {ok : b.Good {seam x y e}}
    {r : HB I} (nr : 0 ≤ r) {M : Matrix J J (Op b.X b.X {seam x y e} (badge S x r))}
    {nx : J → Needle b.X S aux x} {ny : J → Needle b.X S aux y}
    (fx : ∀ i, (nx i).Fits) (fy : ∀ i, (ny i).Fits)
    (defect : ∀ i, Defect ok (M i) (nx i) ny)
    {i j s : HB I} (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : 1 ≪ₚ s)
    {r'} {f : Op b.X b.X {seam x y e} r'} (rel : f.Relay (badge S y j)) :
    WouldMeet ((Path.cut b.X (Set.empty_subset {seam x y e}) 1).pow J)
      ((Path.cut b.X (Set.empty_subset {seam x y e}) 1).pow J ≫ₛ (op f 1).pow J ≫ₛ mat M 1)
      (-badge S x s) (fun k => (nx k).tail i) (fun k => (ny k).tail j) := by
  intro φ ψ hφ hψ
  have le : (-badge S x i : HD I K) ≤ -badge S x s := by simpa using hφ.le
  have pay : -badge S y j + r' + badge S x r ≤ -badge S x s := by
    simpa [add_assoc] using hψ.le

  refine ((hφ.lands _).uniq ((((cut_runs _ _ _ _).pow _).lands _).inc le)).trans ?_
  rw [hψ.uniq (((cut_runs _ _ _ _).pow _).seq
    (((op_runs f 1 le_rfl).pow J).seq (mat_runs M _ pay)))]
  funext k
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Op.mh_apply]
  exact (defect k).balance (fx k) fy (neg_nonpos.mpr (badge_nonneg hs.nonneg)) (badge_nonneg nr)
    (U.room he xy aside nr hs.nonneg)
    (fun _ hd => cold_edge (U.deep hd) xy bx by' hS he hs) hi hj le rel (neg_add_cancel _).le
    le_rfl pay

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
