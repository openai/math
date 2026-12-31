module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual.ManifestStatement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDescent.Graphs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual.Extend
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Assembly of the spectator theorem from involution effectivity
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual

open CategoryTheory.Langlands

open scoped Ac

open Arith

variable {R : Arith}

/-!
## Cancellation of sliding maps on a neutral spectator

The generic, rational and integral graph arguments, using cut descent.
-/

section
open GraphDescent

lemma swap_eq {C : Ac} [Tensor C] (P X Y : C) :
    (spectatorSwap P X Y).hom = (tSwapRight P X Y).hom := by
  change (tAssoc ..).hom ≫ₐ P ◁ₐ (tBraid X Y).hom ≫ₐ (tAssoc ..).inv = _
  rw [← Mor.seq_assoc, ← tSwapRight_assoc, Mor.seq_assoc,
    IsoA.hom_inv, Mor.seq_aid]

lemma double_natural (Y : R.G) {X X' : R.G} (f : Mor X X') :
    (tRight Y).map ((tRight Y).map f) ≫ₐ (tSwapRight X' Y Y).hom =
      (tSwapRight X Y Y).hom ≫ₐ (tRight Y).map ((tRight Y).map f) :=
  tSwapRight_nat f (aid _) (aid _)

lemma replica (Y : R.G) {X : R.G} (S : Sb X) :
    ReplicaCut (P := X) (H := Y) ((tRight Y).sub S) := by
  rw [ReplicaCut, swap_eq]
  change _ = (tRight Y).sub ((tRight Y).map S.incl).range
  change (tSwapRight X Y Y).hom.push ((tRight Y).sub ((tRight Y).map S.incl).range) = _
  rw [(tRight_scales Y).exact.sub_range, ← Mor.range_seq, double_natural]
  exact (tSwapRight ..).hom_isIso.epic.range_seq _

lemma map_swap (A U : R.Bundle) :
    ((A.tensor U).tensor U).map ((A.tensor U).tensor U)
      (tSwapRight A.obj U.obj U.obj).hom = (tSwapRight A.gen U.gen U.gen).hom := by
  rw [tSwapRight_hom, Bundle.map_seq _ ((U.tensor A).tensor U),
      Bundle.map_seq _ (U.tensor (A.tensor U)), generic_wr,
      Bundle.map_tBraid_hom, Bundle.map_tAssoc_hom, tSwapRight_hom]
  erw [U.map_tBraid_hom (A.tensor U)]
  rfl

variable [DescentAPI] (scope : R.DescentScope)
variable (U : R.Bundle) (nu : U.Neutral) (pu : 0 < U.rank)

include scope nu pu

lemma gen_slides : Slides U.gen where
  cancel eq := (tRight_scales U.gen).faithful pu eq
  descend f hf := of_cut (tRight U.gen) (tRight_scales _).exact ((tRight_scales _).faithful pu)
    (fun X => tSwapRight X _ _) (double_natural _)
    (fun S h => DescentAPI.cuts scope _ U nu pu S (by rwa [ReplicaCut, swap_eq])) f hf

lemma slides_generic : Slides U.inGB where
  cancel {A B f g} eq := (gen_slides scope U nu pu).cancel
    (A := R.gb A) (B := R.gb B) (f := f) (g := g) eq
  descend {A B} f hf := (gen_slides scope U nu pu).descend
    (A := R.gb A) (B := R.gb B) f hf

lemma rat_wr_iff (A B : R.Bundle) (f : Mor A.gen B.gen) :
    (A.tensor U).Rat (B.tensor U) (f ▷ₐ U.gen) ↔ A.Rat B f := by
  refine ⟨reflect_rat A B U ?_ f, fun h => h.tensor U.rat_aid⟩
  intro X hx
  obtain ⟨Y, e, h⟩ := DescentAPI.rational scope _ U nu pu _ (replica U.gen X) hx
  exact ((tRight_scales U.gen).faithful pu).sub_injective e ▸ h

public lemma slides_bundle : Slides U.inB := by
  have sl := gen_slides scope U nu pu
  constructor
  · intro (A : R.Bundle) (B : R.Bundle) (f : Mor A.obj B.obj)
      (g : Mor A.obj B.obj) (eq : f ▷ₐ U.obj = g ▷ₐ U.obj)
    apply A.map_injective B
    apply sl.cancel
    rw [← generic_wr, ← generic_wr, eq]
  · intro (A : R.Bundle) (B : R.Bundle) (f : Mor (A.tensor U).obj (B.tensor U).obj)
    let X := A.tensor U
    let Y := B.tensor U
    intro (hf : f ▷ₐ U.obj ≫ₐ (tSwapRight B.obj U.obj U.obj).hom =
      (tSwapRight A.obj U.obj U.obj).hom ≫ₐ f ▷ₐ U.obj)
    obtain ⟨g, hg⟩ := sl.descend (A := A.gen) (B := B.gen) (X.map Y f) (by
      rw [← generic_wr, ← map_swap, ← map_swap, Bundle.map_seq_map, Bundle.map_seq_map, hf])
    have rat : A.Rat B g := (rat_wr_iff scope U nu pu A B g).mp (by
      rw [hg]; exact X.rat_map Y f)
    obtain ⟨k, hk⟩ := reflect_integral A B U pu g rat ⟨f, hg.symm⟩
    refine ⟨k, ?_⟩
    change k ▷ₐ U.obj = f
    apply X.map_injective Y
    rw [generic_wr, hk, hg]

end

/-!
## Descending a subobject by descending its bundle

Restrict the diagonal swap to the subobject. The braid restricts. Thus involution
effectivity gives the bundle; its inclusion map descends because it slides.
-/

lemma faithful_right (W : R.Bundle) (p : 0 < W.rank) :
    (tRight W.obj).Faithful := by
  rw [W.rank_eq_rk] at p
  refine (R.exact_right W.obj).faithful_iff.mpr ?_
  intro X (h : IsZeroA (X ⊗ₒ W.obj))
  have hr : R.rk X = 0 := by
    have hr := R.rk_eq_zero.mpr (IsTorsion.of_isZero h)
    rwa [R.rk_tensor, mul_eq_zero, or_iff_left p.ne'] at hr
  have := R.rk_eq_zero.mp hr
  apply R.deg_eq_zero.mp
  have hd := R.deg_eq_zero_of h
  rwa [R.deg_tensor_right, hr, zero_mul, zero_add,
       mul_eq_zero, or_iff_left p.ne'] at hd

section

variable {C : Ac} [Abel C] {X Y : C}

lemma mono_braid {i : Mor X Y} (hi : i.Monic) {s t : Mor X X} {v w : Mor Y Y}
    (hs : s ≫ₐ i = i ≫ₐ v) (ht : t ≫ₐ i = i ≫ₐ w)
    (h : v ≫ₐ w ≫ₐ v = w ≫ₐ v ≫ₐ w) :
    s ≫ₐ t ≫ₐ s = t ≫ₐ s ≫ₐ t := by
  apply hi.cancel.mp
  simp only [Mor.seq_assoc, hs, ht, raₐ% hs, raₐ% ht]
  rw [h]

variable [Tensor C]

lemma braid (W : C) (ex : (tRight W).Exact)
    {i : Mor X (Y ⊗ₒ W)} (hi : (i ▷ₐ W).Monic)
    {σ : Mor (X ⊗ₒ W) (X ⊗ₒ W)}
    (h : σ ≫ₐ i ▷ₐ W = i ▷ₐ W ≫ₐ (tSwapRight Y W W).hom) :
    σ ▷ₐ W ≫ₐ (tSwapRight X W W).hom ≫ₐ σ ▷ₐ W =
      (tSwapRight X W W).hom ≫ₐ σ ▷ₐ W ≫ₐ (tSwapRight X W W).hom := by
  have m : (i ▷ₐ W ▷ₐ W).Monic := ex.map_monic hi
  apply mono_braid (v := (tSwapRight Y W W).hom ▷ₐ W) m _
    (tSwapRight_nat i (aid _) (aid _)).symm
  · simp only [tSwapRight_hom]
    strings
  · rw [← wr_seq, h, wr_seq]

end

lemma lattice (W : R.Bundle) (p : 0 < W.rank) (h : Slides W.inB)
    (eff : InvolutionEffective W.inB)
    (P : R.Bundle) (S : Sb P.obj)
    (L : Sb (P.obj ⊗ₒ W.obj)) (lower : (tRight W.obj).sub S ≤ L)
    (swap : (tSwapRight P.obj W.obj W.obj).hom.push ((tRight W.obj).sub L) =
      (tRight W.obj).sub L) :
    ∃! T : Sb P.obj, S ≤ T ∧ (tRight W.obj).sub T = L := by
  let X := Bundle.of L.obj
  let i : Mor X.obj (P.obj ⊗ₒ W.obj) := L.incl
  let t := tSwapRight P.obj W.obj W.obj
  have ex := R.exact_right W.obj
  have m : (i ▷ₐ W.obj).Monic := ex.map_monic L.incl_monic
  -- Restrict.
  obtain ⟨σ, e⟩ := m.exists_lift (i ▷ₐ W.obj ≫ₐ t.hom) (by rw [Mor.range_seq]; exact swap.le)
  have inv : σ ≫ₐ σ = aid _ := by
    apply m.cancel.mp
    rw [Mor.seq_assoc, e, raₐ% e]
    rw [show t.hom ≫ₐ t.hom = aid _ from tSwapRight_invol .., Mor.seq_aid, Mor.aid_seq]
  obtain ⟨D, iso, eq⟩ := eff X.inB σ inv (braid W.obj ex m e)
  -- The upper inclusion.
  let f : IsoA (R.obj D ⊗ₒ W.obj) X.obj := R.obj.iso iso
  change f.hom ▷ₐ W.obj ≫ₐ σ = (tSwapRight (R.obj D) W.obj W.obj).hom ≫ₐ
    f.hom ▷ₐ W.obj at eq
  have move : (f.hom ≫ₐ i) ▷ₐ W.obj ≫ₐ t.hom =
      (tSwapRight (R.obj D) W.obj W.obj).hom ≫ₐ (f.hom ≫ₐ i) ▷ₐ W.obj := by
    rw [wr_seq, Mor.seq_assoc, ← e, raₐ% eq]
  obtain ⟨g, hg⟩ : ∃ g : Mor (R.obj D) P.obj, g ▷ₐ W.obj = f.hom ≫ₐ i :=
    h.descend (A := D) (B := P.inB) _ move
  have Lg : (tRight W.obj).sub g.range = L := by
    rw [ex.sub_range]
    change (g ▷ₐ W.obj).range = _
    rw [hg, f.hom_isIso.epic.range_seq]
    exact L.range_incl
  -- Lower bound and uniqueness by reflection.
  have refl := faithful_right W p
  refine ⟨g.range, ⟨refl.sub_le_sub.mp ?_, Lg⟩, fun _ h' =>
    refl.sub_injective (h'.2.trans Lg.symm)⟩
  rwa [Lg]

/-! ## Assembly -/


lemma powers [NeutralTensor R] (W : R.Bundle)
    (h : W.Neutral) (p : 0 < W.rank) (b : Block) :
    let U : R.Bundle := power W.inB b
    U.Neutral ∧ 0 < U.rank := by
  induction b using Ctx.induction with
  | one =>
    exact ⟨NeutralTensor.unit, show 0 < R.rank (tUnit R.G) by rw [R.rank_unit]; exact one_pos⟩
  | leaf _ => exact ⟨h, p⟩
  | pair x y hx hy =>
    let X : R.Bundle := power W.inB x
    let Y : R.Bundle := power W.inB y
    refine ⟨hx.1.tensor hy.1, ?_⟩
    change 0 < R.rank (X.gen ⊗ₒ Y.gen)
    rw [R.rank_tensor]
    exact mul_pos hx.2 hy.2

public lemma assemble [DescentAPI] (scope : R.DescentScope)
    (eff : ∀ U : R.Bundle, U.Neutral → 0 < U.rank → InvolutionEffective U.inB)
    (W : R.Bundle) (h : W.Neutral) (nw : ¬ IsZeroA W.obj) :
    Spectator W := by
  obtain ⟨_, ec⟩ := scope.1
  have := ec.full
  have p : 0 < W.rank := by
    rw [W.rank_eq_rk]
    exact lt_of_le_of_ne (R.rk_nonneg _) (Ne.symm (mt R.rk_eq_zero_bundle.mp nw))
  let U (b) : R.Bundle := power W.inB b
  have good := powers W h p
  have sl : ∀ b, Slides (power W.inB b) :=
    fun b => slides_bundle scope (U b) (good b).1 (good b).2
  refine {
    objects := fun _ => objects_of_involution sl (fun b => eff (U b) (good b).1 (good b).2)
    integral := maps_of_slides sl
    generic := maps_of_slides (fun b => slides_generic scope (U b) (good b).1 (good b).2)
    rational := ?_
    involution := eff W h p
    lattice := lattice W p (slides_bundle scope W h p) (eff W h p)
  }
  intro A B f n
  have test (i : Stage n) : Rational (inflate W.inGB n f i) ↔ Rational f :=
    rat_wr_iff scope (U i) (good i).1 (good i).2 A B f
  obtain ⟨i⟩ := exists_stage n
  exact ⟨fun hr j => (test j).mpr hr, fun hr => (test i).mp (hr i)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual
