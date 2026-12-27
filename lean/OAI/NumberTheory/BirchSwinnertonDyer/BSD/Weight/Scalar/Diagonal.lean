module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.TestingCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Str
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Snake

/-!
# Diagonal computation

Given the diagonal cohomology class as coevaluation, matching
degree-one classes suffice to balance the testing line, using
the total supertrace for a coefficient.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar


open QP hiding B

lemma trace_outer_sum {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    {ι : Type} [Fintype ι] (x : ι → M) (y : ι → M →ₗ[R] R)
    (h : ∀ a, ∑ i, y i a • x i = a)
    (T : Module.End R M) :
    LinearMap.trace R M T = ∑ i, y i (T (x i)) := by
  have e : ∑ i, (y i).smulRight (T (x i)) = T := by
    ext a
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul T, ← map_sum T,h]
  conv_lhs => rw [← e]
  simp [LinearMap.trace_smulRight]

variable {m : ℕ} {C E : QP K}

/-- Mod m cup product as bilinear map. -/
abbrev times : Hm C m →ₗ[ZMod m] Hm C m →ₗ[ZMod m] Hm C m :=
  (bCup_bilinear (pts C) (ZMod m)).map

lemma pb_times (f : E ⟶ C) (x y : Hm C m) :
    pb f (times x y) = times (pb f x) (pb f y) :=
  bPull_bCup _ x y

lemma times_un (x : Hm C m) : times x (un C m) = x :=
  bCup_bOne _

lemma times_deg {x y : Hm C m} {i j : ℤ}
    (hx : (Hm C m).Deg i x) (hy : (Hm C m).Deg j y) :
    (Hm C m).Deg (i+j) (times x y) :=
  (bCup _ _).deg hx hy

lemma times_comm {x y : Hm C m} {i j : ℤ} (h : i+j=2)
    (hx : (Hm C m).Deg i x) (hy : (Hm C m).Deg j y) :
    times x y = times y ((Hm C m).odd x) := by
  refine (bCup_comm_right x hy).trans (congrArg (times y) ?_)
  rw [hx.par, hx.odd, show j = 2-i by omega, sub_mul,
    tw_sub_apply, tw_self, tw_even _ (even_two_mul _)]

/-- A displayed Künneth decomposition of the diagonal with
coev properties, and other curve cohomology facts. -/
structure Knot (p : Pur m) (C : QP K) (dim : C.Dim 1) where
  vol : Hm C m →ₗ[ZMod m] ZMod m
  le : (Hm C m).LE 2
  top (z : PtsK C) (a) : vol a • p.cycle (mark_codim dim z) = (Hm C m).part 2 a
  ι : Type
  [fin : Fintype ι]
  x : ι → Hm C m
  y : ι → Hm C m
  deg (i) : ∃ j k, j+k=2 ∧ (Hm C m).Deg j (x i) ∧ (Hm C m).Deg k (y i)
  diag :
    ∑ i, times (pb (prodFst C C) (x i)) (pb (prodSnd C C) (y i)) =
    p.cycle (diagonal_codim dim)
  left : ∑ i, vol (x i) • y i = un C m
  right (a) : ∑ i, vol (times (y i) a) • x i = a

attribute [instance] Knot.fin

variable {p : Pur m} {dim : C.Dim 1}
variable {T : (Hm C m).Hom (Hm C m)}

lemma zmod_lin (T : (Hm C m).Hom (Hm C m)) : T.Linear (ZMod m) :=
  fun r a => ZMod.map_smul T r a

namespace Knot

variable (k : Knot p C dim)

lemma trace [Module.Free (ZMod m) (Hm C m)] [Module.Finite (ZMod m) (Hm C m)]
    (T : (Hm C m).Hom (Hm C m)) :
    k.vol (∑ i, times (T (k.x i)) (k.y i)) = str (ZMod m) T := by
  rw [str_eq (zmod_lin T), trace_outer_sum k.x (fun i => k.vol ∘ₗ times (k.y i)) k.right,
    map_sum]
  refine Finset.sum_congr rfl (fun i _ => congrArg k.vol ?_)
  obtain ⟨_,_,e,d,d'⟩ := k.deg i
  exact times_comm e (T.deg₀ d) d'

lemma twined [Module.Free (ZMod m) (Hm C m)] [Module.Finite (ZMod m) (Hm C m)]
    (T : (Hm C m).Hom (Hm C m)) (z : PtsK C) :
    ∑ i, times (T (k.x i)) (k.y i) = str (ZMod m) T • p.cycle (mark_codim dim z) := by
  rw [← k.trace, k.top]
  symm
  apply DG.deg_sum
  intro i _
  obtain ⟨_,_,e,d,d'⟩ := k.deg i
  exact (times_deg (T.deg₀ d) d').cast e

variable [ConnectedSpace (pts C)]
variable {f g : E ⟶ C} (tone : T (un C m) = un C m)
variable (match₁ : ∀ a, (Hm C m).Deg 1 a → pb f a = pb g (T a))
include k tone match₁

lemma offset (z : PtsK C) (a) :
    pb f a = pb g (T a) +
      k.vol a • (pb f (p.cycle (mark_codim dim z)) -
        pb g (T (p.cycle (mark_codim dim z)))) := by
  rw [smul_sub, ← pb_smul, ← pb_smul, ← ZMod.map_smul T, k.top]
  induction a using DG.induction with
  | add a b h h' => simp only [map_add]; rw [h,h']; abel
  | deg i a d =>
    rw [d.part]
    split_ifs with e
    · abel
    simp only [map_zero,sub_self,add_zero]
    rcases (show i<0 ∨ i=0 ∨ i=1 ∨ i>2 by omega) with h|rfl|rfl|h
    · rw [Betti_GE _ _ h d,map_zero,map_zero,map_zero]
    · obtain ⟨r,rfl⟩ := degree_zero d
      rw [ZMod.map_smul T,pb_smul,pb_smul,tone,pb_un,pb_un]
    · exact match₁ _ d
    · rw [k.le h d,map_zero,map_zero,map_zero]

variable [Module.Free (ZMod m) (Hm C m)] [Module.Finite (ZMod m) (Hm C m)]

lemma pair_diag (z z' : PtsK C) (r : ZMod m)
    (tz : T (p.cycle (mark_codim dim z)) = r • p.cycle (mark_codim dim z')) :
    pb (prodLift f g) (p.cycle (diagonal_codim dim)) =
      pb f (p.cycle (mark_codim dim z)) +
        (str (ZMod m) T - r) • pb g (p.cycle (mark_codim dim z')) := by
  let gap := pb f (p.cycle (mark_codim dim z)) - pb g (T (p.cycle (mark_codim dim z)))
  have eq (x y : Hm C m) :
      pb (prodLift f g) (times (pb (prodFst C C) x) (pb (prodSnd C C) y)) =
        pb g (times (T x) y) + times gap (pb g (k.vol x • y)) := by
    rw [pb_times,← pb_comp,← pb_comp]
    change times (pb f x) (pb g y) = _
    rw [k.offset tone match₁ z x,pb_times,pb_smul,map_add,map_smul, map_smul (times gap)]
    rfl
  simp only [← k.diag,map_sum,eq,Finset.sum_add_distrib]
  rw [← map_sum, ← map_sum, ← map_sum, k.left,k.twined T z',pb_un,times_un,pb_smul]
  dsimp only [gap]
  rw [tz,pb_smul,sub_smul]
  abel

omit match₁ in
theorem balanced {σ : K →+* K} (s : Step C.space σ) (r : ZMod m)
    (tz : ∀ z, T (p.cycle (mark_codim dim z)) =
      r • p.cycle (mark_codim dim (s.run z)))
    {a b : ℕ} (ha : (a : ZMod m) = -1) (hb : (b : ZMod m) = r - str (ZMod m) T) :
    Balanced m p C s T a b := by
  refine balanced_of_cycle dim s p T _ _ ?_ ha hb
  intro D e h z
  dsimp only
  rw [← pb_comp, ← pb_comp]
  have eta : prodLift (e ≫ prodFst _ _) (e ≫ prodSnd _ _) = e := rfl
  conv_lhs => rw [← eta]
  refine k.pair_diag tone ?_ _ _ _ (tz z)
  intro a d
  rw [pb_comp,pb_comp,h _ d]

end Knot

/-! ## Instantiate from Betti theory -/

def canonical (m : ℕ) : Pur m where
  gy d := d.gysin cx (ZMod m)
  res d _ c := d.residue c cx (ZMod m)
  pb_gy d d' _ _ sq a := d.pull_gysin cx d' sq a
  pb_res d _ c d' _ c' _ _ sq _ e a := d.pull_residue c cx d' c' sq e.symm a
  gy_pb_exact d _ c := (d.gysin_les c cx _).middle
  pb_res_exact d _ c := (d.gysin_les c cx _).right
  res_gy_exact d _ c := (d.gysin_les c cx _).left

lemma trace_mark (proj : C.Proj) (dim : C.Dim 1) (z : PtsK C) :
    C.trace proj cx (ZMod m) ((canonical m).cycle (mark_codim dim z)) = 1 :=
  C.trace_gysin_point_one proj dim cx (mark C z) _

lemma mark_trace [ConnectedSpace (pts C)] (proj : C.Proj) (dim : C.Dim 1) (z : PtsK C)
    (a : Hm C m) :
    C.trace proj cx (ZMod m) a • (canonical m).cycle (mark_codim dim z) =
    (Hm C m).part 2 a := by
  refine congrArg Subtype.val ((C.trace_top_bijective proj dim cx (ZMod m)).injective
    (a₁ := ⟨_, ((canonical m).deg_cycle (mark_codim dim z)).smul _⟩)
    (a₂ := ⟨_, DG.deg_part _ 2 a⟩) ?_)
  dsimp only
  rw [map_smul, trace_mark proj dim, smul_eq_mul,mul_one]
  exact (C.trace_part proj dim cx a).symm

lemma scene_codim (dim : C.Dim 1) :
    (C.scene cx).ClosedCodim ((C.scene cx).prod (C.scene cx)) (fun x => (x,x)) 1 :=
  Scene.ClosedCodim.graph (C.scene cx).hol_id (fun x => dim.cdim x)

lemma scene_diag (dim : C.Dim 1) :
    bPull (C.space.prodHomeo C.space cx).continuous (ZMod m)
      ((scene_codim dim).gysin _ (bOne _ _)) =
      (canonical m).cycle (diagonal_codim dim) := by
  let e := C.space.prodHomeo C.space cx
  have h :
      bPull e.symm.continuous (ZMod m) ((canonical m).cycle (diagonal_codim dim)) =
      (scene_codim dim).gysin _ (bOne _ _) := by
    have hh := (graph_scene_square dim (𝟙 C) cx).pull_gysin (bOne _ (ZMod m))
    rw [← ClosedCodim.gysin_def,bPull_bOne] at hh
    exact hh
  rw [← h,bPull_bPull]
  exact congr($(bPull_id _ _) _)

lemma of_scene_diag (dim : C.Dim 1) {ι : Type} [Fintype ι] {x y : ι → Hm C m}
    (h : ∑ i, bOuter _ _ _ (x i) (y i) =
      (scene_codim dim).gysin _ (bOne _ _)) :
    ∑ i, times (pb (prodFst C C) (x i)) (pb (prodSnd C C) (y i)) =
    (canonical m).cycle (diagonal_codim dim) := by
  rw [← scene_diag dim, ← h,map_sum]
  exact Finset.sum_congr rfl (fun i _ => (bPull_bOuter _ (x i) (y i)).symm)

lemma has_knot [ConnectedSpace (pts C)] (proj : C.Proj) (dim : C.Dim 1)
    (hk : (outer (pts C) (pts C) (ZMod m)).Kunneth (ZMod m)) :
    Nonempty (Knot (canonical m) C dim) := by
  let d := scene_codim dim
  have da : (Betti _ _).Deg 2 (d.gysin (ZMod m) (bOne _ _)) :=
    (d.gysin _).deg (deg_bOne ..)
  obtain ⟨ι,_,x,y,e,h⟩ := hk.exists_sum_deg da
  exact ⟨{
    vol := C.trace proj cx (ZMod m)
    le := C.B_le_of_proj proj dim cx _
    top := mark_trace proj dim
    ι := ι
    x := x
    y := y
    deg := h
    diag := of_scene_diag dim e
    left := by
      rw [C.trace_def]
      have hh := d.diagonal_left hk x y e (bOne _ _)
      simp only [bOne_bCup] at hh
      exact hh
    right := by
      rw [C.trace_def]
      exact d.diagonal_right hk x y e
  }⟩

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
