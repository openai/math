import OAI.AlgebraicTopology.Excision
import OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
import OAI.Geometry.Manifold.Gluing.CollarGluing

/-!
Thickening each side of a collar gluing gives an open cover and the inclusion-exclusion formula for
Euler characteristic.
-/

namespace OAI.Geometry.Manifold.Gluing.CollarGluing

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap
  OAI.AlgebraicTopology.SingularHomology OAI.AlgebraicTopology.SingularHomology.Spheres
  OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
open scoped unitInterval
universe u
variable {k : Type u} [Field k] {A B W X : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace W] [TopologicalSpace X]
variable {a b w : ℤ}
variable {L : Collar A B} {R : Collar A W} (P : CollarGluing L R X)

abbrev leftThickening := range P.i ∪ range P.tube

lemma mem_tube_right (x) : P.j x ∈ range P.tube ↔ x ∈ range R.map := by
  rw [← P.range_tube_swap]; exact P.swap.mem_tube_left x

lemma mem_leftThickening (x : W) : P.j x ∈ leftThickening P ↔ x ∈ range R.map := by
  rw [leftThickening, mem_union, mem_tube_right, P.pushout.flip.mem_right_iff]; exact or_iff_right_of_imp (by rintro ⟨x, rfl⟩; exact ⟨(x, 0), rfl⟩)

lemma isOpen_leftThickening : IsOpen (leftThickening P) :=
  P.pushout.isOpen_iff _ |>.mpr ⟨(show P.i ⁻¹' leftThickening P =
        Set.univ from eq_univ_of_forall fun x => Or.inl (mem_range_self x)) ▸ isOpen_univ,
  (show P.j ⁻¹' leftThickening P = range R.map from Set.ext (P.mem_leftThickening)) ▸ R.emb.isOpen_range⟩

private def extensionSpan (L : Collar A B) : ClosedSpan A B (A×Half) :=
  ⟨L.boundary, Gluing.zeroSection, L.isClosedEmbedding_boundary, isClosedEmbedding_zeroSection⟩

private def includeLeft (x : B) : P.leftThickening := ⟨P.i x, Or.inl (mem_range_self _)⟩

private def includeCollar (x : A × Half) : P.leftThickening :=
  ⟨P.j (R.map x), (P.mem_leftThickening _).mpr (mem_range_self _)⟩

private lemma agree_boundary (x : A) :
    P.includeLeft (L.boundary x) = P.includeCollar (Gluing.zeroSection x) :=
  Subtype.ext (P.pushout.commutes x)

private lemma range_includeCollar : range P.includeCollar = Subtype.val ⁻¹' range P.j := by
  ext x; constructor
  · rintro ⟨x, rfl⟩; exact mem_range_self _
  rintro ⟨u, e⟩; obtain ⟨x, H⟩ := (P.mem_leftThickening u).mp (e ▸ x.2); exact ⟨x, Subtype.ext ((congrArg P.j H).trans e)⟩

private lemma range_includeLeft : range P.includeLeft = Subtype.val ⁻¹' range P.i := by
  ext x; constructor; rintro ⟨x, rfl⟩; exact mem_range_self _; rintro ⟨u, e⟩; exact ⟨_, Subtype.ext e⟩

private lemma extensionPushout : (extensionSpan L).IsPushout P.includeLeft P.includeCollar where
  closed_left := ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp P.pushout.closed_left.isEmbedding, P.range_includeLeft.symm ▸ P.pushout.closed_left.isClosed_range.preimage continuous_subtype_val⟩
  closed_right := ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp (P.pushout.closed_right.isEmbedding.comp R.emb.isEmbedding), P.range_includeCollar.symm ▸ P.pushout.closed_right.isClosed_range.preimage continuous_subtype_val⟩
  eq_iff x y := by
    constructor
    · intro p; obtain ⟨z, rfl, H⟩ := P.pushout.eq_iff x (R.map y) |>.mp (congrArg Subtype.val p)
      exact ⟨z, rfl, R.emb.injective H⟩
    rintro ⟨v, rfl, rfl⟩; exact P.agree_boundary _
  onto x := by rw [P.range_includeLeft,P.range_includeCollar]; exact P.pushout.onto x.1

-- Extend homotopy on the right cylinder across zero.

def thickeningEquiv : B ≃ₕ P.leftThickening := by
 let f := P.extensionPushout.i'; let g := P.extensionPushout.j'
 let c := L.boundaryMap.comp (ContinuousMap.fst : C(A×Half, A))
 have W (x) : ContinuousMap.id B ((extensionSpan L).a x) = c ((extensionSpan L).b x) := rfl
 let r := P.extensionPushout.lift (ContinuousMap.id B) c W
 have rB (x : B) : r (f x) = x := P.extensionPushout.desc_left _
 have rC (x : A×Half) : r (g x) = L.boundary x.1 :=
   P.extensionPushout.desc_right (f := ContinuousMap.id B) W x
 refine { toFun := f, invFun := r, left_inv := ?_, right_inv := ?_ }
 · rw [show r.comp f = ContinuousMap.id B from ContinuousMap.ext rB]

 let T := P.extensionPushout.product (I : Type)
 let H : C((A×Half)×I, P.leftThickening) :=
   g.comp ((halfFlow A).toContinuousMap.comp (Homeomorph.prodComm (A×Half) (I : Type)))
 let M := f.comp (ContinuousMap.fst : C(B×I, B))
 have w (x : A × I) :
     M (((extensionSpan L).prod (I : Type)).a x) = H (((extensionSpan L).prod (I : Type)).b x) := by
    change P.includeLeft (L.boundary x.1) = g (x.1, scaleHalf x.2 0); rw [show scaleHalf x.2 0 = 0 from Subtype.ext (mul_zero _)]; exact P.agree_boundary _
 let d : C(I × P.leftThickening, P.leftThickening) :=
   (T.lift M H w).comp (Homeomorph.prodComm (I : Type) P.leftThickening)
 have iB (x : B) (t : I) : d (t, f x) = f x := T.desc_left (x, t)
 have iC (x : A × Half) (t : I) : d (t, g x) = g ((halfFlow A) (t, x)) := T.desc_right w (x, t)
 refine ⟨{ __ := d
           map_zero_left := ?_
           map_one_left := ?_ }⟩
 · intro x; change d _=(f (r x)); rcases P.extensionPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
   · change d (0, f x) = f (r (f x)); rw [iB, rB]
   change d (0, g x) = f (r (g x)); rw [rC, iC, (halfFlow A).apply_zero x]; exact (P.agree_boundary x.1).symm
 intro x; change d _=x; rcases P.extensionPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩; exact iB x 1; exact (iC x 1).trans (congrArg g ((halfFlow A).apply_one x))

lemma thickening_inter : leftThickening P ∩ leftThickening P.swap = range P.tube := by
 rw [leftThickening, leftThickening, P.range_tube_swap]; ext x
 refine ⟨?_, fun m => ⟨Or.inr m, Or.inr m⟩⟩
 rintro ⟨(⟨y,rfl⟩|H),(k|J)⟩
 · obtain ⟨y, rfl⟩ := (P.pushout.mem_right_iff _).mp k; exact P.mem_tube_left _ |>.2 ⟨(y, 0), rfl⟩
 all_goals assumption

include P
lemma eulerCharacteristic (p : HasEulerChar k A a) (q : HasEulerChar k B b)
    (k' : HasEulerChar k W w) :
    HasEulerChar k X (b+w-a) := by
  apply HasEulerChar.inclusion_exclusion (A := P.leftThickening) (B := P.swap.leftThickening) _
    (HasEulerChar.of_homotopyEquiv P.thickeningEquiv q)
    (HasEulerChar.of_homotopyEquiv P.swap.thickeningEquiv k')
  · rw [thickening_inter]; apply HasEulerChar.of_homeomorph (P.isOpenEmbedding_tube.isEmbedding.toHomeomorph)
    let _ : ContractibleSpace (Band : Type) :=
      (convex_Ioo (𝕜 := ℝ) (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
    simpa using HasProductEulerChar.mul_right (HasProductEulerChar.contractible (X := Band)) p
  rw [P.isOpen_leftThickening.interior_eq,P.swap.isOpen_leftThickening.interior_eq]; intro x _; rcases P.pushout.onto x with h|h; exacts [Or.inl (Or.inl h),Or.inr (Or.inl h)]

end

end OAI.Geometry.Manifold.Gluing.CollarGluing
