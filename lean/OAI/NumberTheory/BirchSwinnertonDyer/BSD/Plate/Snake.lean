module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pair.Kunneth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim.Purity

@[expose] public noncomputable section

/-!
# Diagonal coevaluation

For `u:U→X` inclusion into a compactification, view the Thom
class of its graph as an element of

    H of X × U supported in U × U.

Assume `extCup`, the exterior cup from compact × ordinary,
induces a Künneth isomorphism. For inclusion of pure-dimensional complex
manifolds (as an open complex submanifold), the above class then
satisfies a one-sided snake identity
for the Poincaré pairing (`snake`, `theta_isDiagonal`).

Proof: integrate along the X factor.
The class integrates to 1 by the fiber computation. Also left
cup from the first factor agrees with right cup from the second
factor on this class, using germs to make sense of the former.
This forces the snake identity.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function Set _root_.Topology Topology Filter

variable {U X Y : Type} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y]
  {u : U → X} {R : Type} [CommRing R]

namespace Sing

abbrev strip (u : U → X) (Y : Type) : Set (X × Y) :=
  Prod.fst ⁻¹' range u

omit [TopologicalSpace U] [TopologicalSpace X] in
theorem strip_fst (u : U → X) (Y : Type) :
    Tendsto Prod.fst (outside (strip u Y)) (outside (range u)) :=
  tendsto_principal_principal.mpr (fun _ h => h)

/-- Exterior cup from compact × ordinary. -/
def extCup (hu : IsOpenEmbedding u) (Y : Type) [TopologicalSpace Y] (R : Type) [CommRing R] :
    DG.Pair (CoCompact U R) (Co Y R) (CoIn (strip u Y) R) :=
  (kOuterRight (strip_fst u Y) R).comp (compactInside hu R) (Co Y R).id

theorem extCup_bilinear (hu : IsOpenEmbedding u) (Y : Type) [TopologicalSpace Y]
    (R : Type) [CommRing R] : (extCup hu Y R).Bilinear R :=
  (kOuterRight_bilinear ..).comp (compactInside_linear hu R R) (DG.id_linear _ R)

theorem coe_extCup (hu : IsOpenEmbedding u) (a : CoCompact U R) (b : Co Y R) :
    (extCup hu Y R a b : Co _ R) = outer X Y R (compactPush hu R a) b := rfl

theorem extCup_H (hu : IsOpenEmbedding u) (a : CompactBetti U R) (b : Betti Y R) :
    (extCup hu Y R).H a b =
      (kOuterRight (strip_fst u Y) R).H ((compactInside hu R).H a) b := by
  simp [extCup]

abbrev extCupL (hu : IsOpenEmbedding u) (Y : Type) [TopologicalSpace Y] (R : Type) [CommRing R] :
    CompactBetti U R →ₗ[R] Betti Y R →ₗ[R] BettiIn (strip u Y) R :=
  (extCup_bilinear hu Y R).H.map

theorem extCup_right (hu : IsOpenEmbedding u)
    (a : CompactBetti U R) (b c : Betti Y R) :
    (kRight _ R).H ((extCup hu Y R).H a b) (bPull continuous_snd R c) =
      (extCup hu Y R).H a (bCup Y R b c) := by
  rw [extCup_H, kOuterRight_eq_H, kRight_assoc, extCup_H, kOuterRight_eq_H, bPull_bCup]

theorem gAct_compactInside [T4Space X] (hu : IsOpenEmbedding u)
    (z : CoGerm (range u) R) (a : CoCompact U R) :
    gAct _ R z (compactInside hu R a) = compactInside hu R
      (kLeft _ R (gRestr hu.continuous (subset_refl _) R z) a) := by
  induction z using gInduction
  rw [gActWith_gMk,gRestr_gMk]
  exact (compactInside_kLeftWith ..).symm

theorem gAct_compactInside_H [T4Space X] (hu : IsOpenEmbedding u)
    (z : (CoGerm (range u) R).H) (a : CompactBetti U R) :
    (gAct _ R).H z ((compactInside hu R).H a) = (compactInside hu R).H
      ((kLeft _ R).H ((gRestr hu.continuous (subset_refl _) R).H z) a) := by
  induction z using DG.H_induction
  induction a using DG.H_induction
  simp [gAct_compactInside]

omit [TopologicalSpace U] [TopologicalSpace X] in
theorem strip_mapsTo (u : U → X) (Y : Type) :
    MapsTo Prod.fst (strip u Y) (range u) :=
  fun _ h => h

theorem extCup_left [T4Space X] (hu : IsOpenEmbedding u) (z : (CoGerm (range u) R).H)
    (a : CompactBetti U R) (b : Betti Y R) :
    (gAct _ R).H ((gPull continuous_fst (strip_mapsTo u Y) R).H z)
      ((extCup hu Y R).H a b) =
      (extCup hu Y R).H
        ((kLeft _ R).H ((gRestr hu.continuous (subset_refl _) R).H z) a) b := by
  rw [extCup_H, kOuterRight_eq_H, extCup_H, kOuterRight_eq_H]
  let p : R →+ R →+ R := .mul
  rw [← gAct_compactInside_H,
    ← gActWith_right_assoc_H p p p p mul_assoc,
    ← kPull_gActWith_H continuous_fst (strip_mapsTo u Y) (subset_refl _)]

abbrev stripSlice (u : U → X) (y : Y) (R : Type) [CommRing R] :
    (BettiIn (strip u Y) R).Hom (BettiIn (range u) R) :=
  (kPullIn (show Continuous fun x => (x,y) from continuous_id.prodMk continuous_const)
    (show _ ⊆ range u from subset_refl _) R).H

theorem stripSlice_extCup (hu : IsOpenEmbedding u) (y : Y)
    (a : CompactBetti U R) (b : Betti Y R) :
    stripSlice u y R ((extCup hu Y R).H a b) = bAtPt y b • (compactInside hu R).H a := by
  rw [extCup_H, kOuterRight_eq_H, stripSlice, kPull_kRightWith_H, kPull_kPull_H,
    bPull_bPull]
  erw [bPull_const X y, kPull_id, DG.Hom.H_id, DG.id_apply]
  exact kRight_bCnst ..

/-! ## Künneth reduction -/

theorem extCup_kunneth_iff [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [StronglyLocallyContractibleSpace X]
    [TopologicalSpace.MetrizableSpace Y] [StronglyLocallyContractibleSpace Y]
    {D : Type} [TopologicalSpace D] [StronglyLocallyContractibleSpace D] {f : D → X}
    (hu : IsOpenEmbedding u) (hf : IsClosedEmbedding f) (he : range f = (range u)ᶜ) :
    (extCup hu Y R).Kunneth R ↔ (relOuter hf.continuous Y R).Kunneth R := by
  rw [extCup, DG.Pair.kunneth_comp_iff _ _ (kOuterRight_bilinear ..)
    (compactInside_linear hu _ R) (DG.id_linear _ R) (compactInside_qi hu R) (by simp)]
  have ht : range (Prod.map f id) = (strip u Y)ᶜ := by
    ext; simp [range_prodMap,strip,he]
  exact DG.Pair.kunneth_congr_QI (kRelIn hf.continuous he.subset R) (Co Y R).id
    (kRelIn (hf.continuous.prodMap continuous_id) ht.subset R)
    (kRel_linear _ _ R R) (DG.id_linear _ R)
    (kRel_qi_closed hf he R) (by simp)
    (kOuterRight_bilinear ..) (relOuter_bilinear ..)
    (kRel_qi_closed (hf.prodMap .id) ht R)
    (fun a b => kRel_kOuterRightWith ..)

end Sing

open Sing

/-! ## Integration along first factor -/

namespace Stage.Orientation

variable {A : Stage U} (o : A.Orientation)
  {hu : IsOpenEmbedding u} (hk : (extCup hu Y R).Kunneth R)

def integrateStrip : BettiIn (strip u Y) R →ₗ[R] Betti Y R :=
  hk.lift ((LinearMap.lsmul R (Betti Y R)).comp (o.traceL R))

theorem integrateStrip_pair (a : CompactBetti U R) (b : Betti Y R) :
    o.integrateStrip hk ((extCup hu Y R).H a b) = o.trace R a • b := by
  rw [integrateStrip,DG.Pair.Kunneth.lift_pair]
  rfl

theorem deg_integrateStrip {n : ℕ} (hd : ∀ x, A.dim x = n)
    {k : ℤ} {z} (hz : (BettiIn (strip u Y) R).Deg k z) :
    (Betti Y R).Deg (k-n) (o.integrateStrip hk z) := by
  refine hk.deg_induction hz ?_ ?_
  · intro i j e x y hx hy
    rw [integrateStrip_pair]
    by_cases h : i = n
    · rw [show k - n = j by omega]; exact hy.smul _
    · rw [o.trace_zero hd hx h, zero_smul]; exact DG.deg_zero ..
  · intro _ _ _ _ h h'
    rw [map_add]; exact h.add h'

theorem integrateStrip_right (z : BettiIn (strip u Y) R) (c : Betti Y R) :
    o.integrateStrip hk ((kRight _ R).H z (bPull continuous_snd R c)) =
      bCup Y R (o.integrateStrip hk z) c := by
  induction z using hk.induction with
  | pair => rw [extCup_right,integrateStrip_pair,integrateStrip_pair,
      (bCup_bilinear Y R).smul_left]
  | add _ _ h h' => simp [h,h']

theorem bAtPt_integrateStrip_aux (y : Y) (z : BettiIn (strip u Y) R) :
    ∃ x, stripSlice u y R z = (compactInside hu R).H x ∧
      bAtPt y (o.integrateStrip hk z) = o.trace R x := by
  induction z using hk.induction with
  | pair x b =>
    refine ⟨bAtPt y b • x, ?_, ?_⟩
    · rw [stripSlice_extCup,(compactInside_linear hu R R).H.map_smul]
      rfl
    · rw [integrateStrip_pair,bAtPt_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | add _ _ h h' =>
    obtain ⟨x,hx,e⟩ := h
    obtain ⟨x',hx',e'⟩ := h'
    exact ⟨x+x', by simp [hx,hx'], by simp [e,e']⟩

theorem bAtPt_integrateStrip [T4Space X] [CompactSpace X]
    (y : Y) (z : BettiIn (strip u Y) R) (x : CompactBetti U R)
    (h : stripSlice u y R z = (compactInside hu R).H x) :
    bAtPt y (o.integrateStrip hk z) = o.trace R x := by
  obtain ⟨x',hx',e⟩ := o.bAtPt_integrateStrip_aux hk y z
  rw [e, (compactInside_qi hu R).injective (hx'.symm.trans h)]

end Stage.Orientation

/-! ## The diagonal -/

namespace Scene.ClosedCodim

variable {A : Scene U} {B : Scene X} {d : ℕ}
  (k : A.ClosedCodim (B.prod A) (fun y => (u y,y)) d)

omit [TopologicalSpace U] [TopologicalSpace X] in
theorem graph_strip (u : U → X) : range (fun y => (u y,y)) ⊆ strip u U := by
  rintro _ ⟨y,rfl⟩; exact mem_range_self y

/-- The diagonal class in strip supports. -/
def theta (R : Type) [CommRing R] : BettiIn (strip u U) R :=
  (kSubset (graph_strip u) R).H (k.thom R)

theorem deg_theta (R : Type) [CommRing R] :
    (BettiIn (strip u U) R).Deg (2*d) (k.theta R) :=
  (kSubset (graph_strip u) R).H.deg₀ (k.deg_thom R)

theorem kι_theta (R : Type) [CommRing R] :
    (kι _ R).H (k.theta R) = k.gysin R (bOne U R) :=
  kι_kIncl_H _ _

theorem theta_slice (R : Type) [CommRing R] (y : U) :
    stripSlice u y R (k.theta R) =
      (kSubset (singleton_subset_iff.mpr (mem_range_self y)) R).H
        (B.orientation.point (u y) 1) := by
  rw [theta, stripSlice, kPull_kIncl_H, ← (k.probe_graph y).pull_thom, kIncl_kPull_H]

theorem theta_right (b : Betti U R) :
    (kRight _ R).H (k.theta R) (bPull continuous_snd R b) =
      (kSubset (graph_strip u) R).H (k.purity R b) := by
  rw [theta, ← kIncl_kRightWith_H, thom, ← purity_mul_right, bPull_bPull]
  erw [bPull_id]
  simp

theorem theta_left (z : (CoGerm (range u) R).H) :
    (gAct _ R).H ((gPull continuous_fst (strip_mapsTo u U) R).H z)
      (k.theta R) =
      (kSubset (graph_strip u) R).H (k.purity R
        ((gRestr (show Continuous u from k.continuous.fst) (subset_refl _) R).H z)) := by
  rw [theta, gActWith_kSubset_H, ← k.purity_germ, onGerm, gRestr_gPull_H, gRestr_gPull_H]

variable (hD : ∀ y, Bijective (A.D B u y))
include k hD

theorem graph_dim (y : U) : A.dim y = 2*d := by
  have e : A.dim y = B.dim (u y) :=
    (LinearEquiv.ofBijective _ (hD y)).finrank_eq
  rw [e, ← two_cdim, (k.probe_graph y).dim]

theorem theta_slice_inside (hu : IsOpenEmbedding u) (R : Type) [CommRing R] (y : U) :
    stripSlice u y R (k.theta R) =
      (compactInside hu R).H (A.orientation.pointC y 1) := by
  have := B.metrizableSpace
  have e : u ⁻¹' {u y} = {y} := Set.ext fun _ => hu.injective.eq_iff
  have hp : A.orientation.PreservesAt B.orientation u y :=
    (k.hol.fst y).preservesAt (hD y)
  rw [theta_slice, ←compactInside_excise hu _ isCompact_singleton e.subset,
    A.orientation.kPullIn_point B.orientation hu.continuous e hp]
  rfl

variable [CompactSpace X] {hu : IsOpenEmbedding u}
  (hk : (extCup hu U R).Kunneth R)

theorem integrateStrip_theta :
    A.orientation.integrateStrip hk (k.theta R) = bOne U R := by
  have := B.metrizableSpace
  have hd := k.graph_dim hD
  apply bAtPt_ext _ (deg_bOne ..)
  · intro y
    rw [A.orientation.bAtPt_integrateStrip hk y _ _ (k.theta_slice_inside hD hu R y),
      A.orientation.trace_pointC hd, bAtPt_bOne]
  · exact (A.orientation.deg_integrateStrip hk hd (k.deg_theta R)).cast (by simp)

theorem integrateStrip_graph (b : Betti U R) :
    A.orientation.integrateStrip hk ((kSubset (graph_strip u) R).H (k.purity R b)) = b := by
  rw [← theta_right, A.orientation.integrateStrip_right, k.integrateStrip_theta hD]
  simp

include hk

variable {ι : Type*} [Fintype ι]

/-- Snake identity, with ordinary grading and left-first trace pairing. -/
theorem snake_left
    (x : ι → CompactBetti U R) (y : ι → Betti U R)
    (e : ∑ i, (extCup hu U R).H (x i) (y i) = k.theta R) (b : Betti U R) :
    ∑ i, (A.orientation.trace R ((kLeft _ R).H b (x i))) • y i = b := by
  have := B.metrizableSpace
  obtain ⟨z,rfl⟩ := (gRestr_qi_open hu rfl R).surjective b
  refine Eq.trans ?_ (k.integrateStrip_graph hD hk _)
  rw [← k.theta_left, ← e, map_sum, map_sum]
  simp_rw [extCup_left, A.orientation.integrateStrip_pair]

theorem snake
    (x : ι → CompactBetti U R) (y : ι → Betti U R)
    (e : ∑ i, (extCup hu U R).H (x i) (y i) = k.theta R) (b : Betti U R) :
    ∑ i, (A.orientation.pd R (x i) b) • y i = (Betti U R).odd b := by
  refine Eq.trans ?_ (k.snake_left hD hk x y e _)
  simp_rw [A.orientation.trace_left_even_mul (k.graph_dim hD) (even_two_mul _), DG.odd_odd]

theorem theta_isDiagonal :
    IsDiagonal (A.orientation.pd R) (extCupL hu U R) (k.theta R) := by
  obtain ⟨ι, _, x, y, e⟩ := hk.exists_sum (k.theta R)
  exact ⟨ι, _, x, y, e, k.snake hD hk x y e⟩

end Scene.ClosedCodim

/-! ## Linear algebra -/

variable {ι : Type*} [Fintype ι]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- One snake identity (plain, no parity). -/
def LeftSnake (p : M →ₗ[R] N →ₗ[R] R) (x : ι → N) (y : ι → M) : Prop :=
  ∀ a : M, ∑ i, p a (x i) • y i = a

namespace LeftSnake

variable {p : M →ₗ[R] N →ₗ[R] R} {x : ι → N} {y : ι → M} (h : LeftSnake p x y)
include h

theorem injective : Injective p := by
  intro a b e
  refine (h a).symm.trans (Eq.trans ?_ (h b))
  rw [e]

theorem lift (f : M →ₗ[R] R) : p.flip (∑ i, f (y i) • x i) = f := by
  ext a
  change p a _ = f a
  refine Eq.trans ?_ (congrArg f (h a))
  simp [mul_comm]

theorem surjective_flip : Surjective p.flip :=
  fun f => ⟨_,h.lift f⟩

theorem flip (hp : Injective p.flip) : LeftSnake p.flip y x :=
  fun b => hp (h.lift (p.flip b))

theorem perfect (hp : Injective p.flip) : p.IsPerfPair where
  bijective_left := ⟨h.injective, (h.flip hp).surjective_flip⟩
  bijective_right := ⟨hp, h.surjective_flip⟩

end LeftSnake

/-! ## Ordinary diagonal in compact case -/

namespace Sing

omit [TopologicalSpace X] in
theorem strip_id (X Y : Type) :
    outside (strip (@id X) Y) = ⊥ := by simp [strip,outside]

variable [T4Space X]

theorem kι_extCup_id (a : CoCompact X R) (b : Co Y R) :
    kι _ R (extCup .id Y R a b) = outer X Y R (kι _ R a) b := by
  simpa using coe_extCup .id a b

variable [CompactSpace X]

theorem kι_extCup_id_full (a : Betti X R) (b : Betti Y R) :
    (kι _ R).H ((extCup .id Y R).H ((compactFull X R).H a) b) = bOuter X Y R a b := by
  induction a using DG.H_induction; induction b using DG.H_induction
  rw [DG.Hom.H_cl,DG.Pair.H_cl,DG.Hom.H_cl,DG.Pair.H_cl]
  apply DG.cl_congr
  rw [kι_extCup_id]
  rfl

theorem extCup_kunneth_id :
    (extCup (X := X) .id Y R).Kunneth R ↔ (outer X Y R).Kunneth R :=
  DG.Pair.kunneth_congr_QI (kι _ R) (Co Y R).id (kι _ R)
    (kι_linear _ _ R) (DG.id_linear _ _) (kι_QI cocompact_eq_bot _) (by simp)
    (extCup_bilinear ..) (outer_bilinear ..) (kι_QI (strip_id X Y) R) kι_extCup_id

end Sing

variable [CompactSpace X]

namespace Stage.Orientation

variable {A : Stage X} (o : A.Orientation)

/-- Ordinary Poincaré pairing on a compact stage. -/
def classicPD (R : Type) [CommRing R] : Betti X R →ₗ[R] Betti X R →ₗ[R] R :=
  (bCup_bilinear X R).map.compr₂ (o.classicL R)

theorem classicPD_eq (a b : Betti X R) :
    o.classicPD R a b = o.classic R (bCup X R a b) := rfl

theorem pairAt_classicPD {n : ℕ} (h : ∀ x, A.dim x = n) (R : Type) [CommRing R] :
    PairAt (n:ℤ) (o.classicPD R) := by
  intro i j a b ha hb e
  rw [classicPD_eq, ← pd_compactFull]
  exact o.pairAt_pd h R ((compactFull X R).H.deg₀ ha) hb e

theorem classicPD_left (a b : Betti X R) :
    o.trace R ((kLeft _ R).H a ((compactFull X R).H b)) = o.classicPD R a b := by
  rw [← classic_kι, kι_kLeftWith_H, kι_kFull_H]; rfl

theorem classicPD_swap {n : ℕ} (h : ∀ x, A.dim x = n) (he : Even n)
    (a b : Betti X R) :
    o.classicPD R a b = o.classicPD R b ((Betti X R).odd a) := by
  rw [← classicPD_left, trace_left_even_mul _ h he, pd_compactFull]; rfl

theorem classicPD_perfect_of_snake {n : ℕ} (h : ∀ x, A.dim x = n) (he : Even n)
    {x y : ι → Betti X R} (hs : LeftSnake (o.classicPD R) x y) :
    (o.classicPD R).IsPerfPair := by
  apply hs.perfect
  intro a b e
  apply hs.injective
  ext c
  calc
    _ = o.classicPD R ((Betti X R).odd c) a := by
      rw [o.classicPD_swap h he _ a, DG.odd_odd]
    _ = o.classicPD R ((Betti X R).odd c) b := DFunLike.congr_fun e _
    _ = _ := by rw [o.classicPD_swap h he,DG.odd_odd]

end Stage.Orientation

namespace Scene.ClosedCodim

variable {A : Scene X} {d : ℕ}
  (k : A.ClosedCodim (A.prod A) (fun x => (x,x)) d)
  (hk : (outer X X R).Kunneth R)
  (x y : ι → Betti X R)

include hk

theorem diagonal_snake
    (e : ∑ i, bOuter X X R (x i) (y i) = k.gysin R (bOne X R)) :
    LeftSnake (A.orientation.classicPD R) x y := by
  have := A.metrizableSpace
  intro a
  simp_rw [← A.orientation.classicPD_left]
  refine snake_left (u := id) k (by intro; erw [Stage.D_id]; exact bijective_id)
    (extCup_kunneth_id.mpr hk) _ y ?_ a
  apply (kι_QI (strip_id X X) R).injective
  rw [kι_theta,map_sum]
  simp_rw [kι_extCup_id_full]
  exact e

include k

omit hk [CompactSpace X] in
theorem diagonal_dim (a : X) : A.dim a = 2*d :=
  graph_dim (u := id) k (by intro; erw [Stage.D_id]; exact bijective_id) a

theorem diagonal_perfect : (A.orientation.classicPD R).IsPerfPair := by
  obtain ⟨ι, _, x, y, e⟩ := hk.exists_sum (k.gysin R (bOne X R))
  exact A.orientation.classicPD_perfect_of_snake k.diagonal_dim (even_two_mul _)
    (k.diagonal_snake hk x y e)

theorem diagonal_left
    (e : ∑ i, bOuter X X R (x i) (y i) = k.gysin R (bOne X R))
    (a : Betti X R) :
    ∑ i, A.orientation.classic R (bCup X R a (x i)) • y i = a :=
  k.diagonal_snake hk x y e a

theorem diagonal_right
    (e : ∑ i, bOuter X X R (x i) (y i) = k.gysin R (bOne X R))
    (a : Betti X R) :
    ∑ i, A.orientation.classic R (bCup X R (y i) a) • x i = a := by
  have := k.diagonal_perfect hk
  exact (k.diagonal_snake hk x y e).flip
    (LinearMap.IsPerfPair.bijective_right _).injective a

theorem diagonal_parity
    (e : ∑ i, bOuter X X R (x i) (y i) = k.gysin R (bOne X R))
    (a : Betti X R) :
    ∑ i, A.orientation.classicPD R (x i) a • y i = (Betti X R).odd a := by
  refine Eq.trans ?_ (k.diagonal_snake hk x y e _)
  simp_rw [A.orientation.classicPD_swap k.diagonal_dim (even_two_mul _) ((Betti X R).odd a),
    DG.odd_odd]

theorem diagonal_isDiagonal :
    IsDiagonal (A.orientation.classicPD R) (bOuter_bilinear X X R).map
      (k.gysin R (bOne X R)) := by
  obtain ⟨ι, _, x, y, e⟩ := hk.exists_sum (k.gysin R (bOne X R))
  exact ⟨ι, _, x, y, e, k.diagonal_parity hk x y e⟩

end Scene.ClosedCodim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
