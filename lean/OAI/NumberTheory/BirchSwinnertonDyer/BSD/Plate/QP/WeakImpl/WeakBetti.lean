module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl.WeakLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From the local calculation to Betti cohomology; affine vanishing
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

variable {X Y : QP ℂ} {I : Type} [Fintype I]

variable {d : ℕ}

/-- Relative Betti vanishing below d. -/
@[expose] public def Low (q : X ⟶ ga ℂ) (d : ℕ) : Prop :=
  (Sing.RelBetti ((Cut.scalar q.hom).ι.continuous_app (.id ℂ)) ℂ).GE d

lemma period_transfer (D : Dia (QP ℂ)) {n : ℤ} (h : D.dR.Vanishes n) :
    ((D.pt (.id ℂ)).B ℂ).Vanishes n :=
  h.of_surjective (D.per (.id ℂ)) (D.per_bijective _ Function.bijective_id).surjective

lemma rel_transfer (u : Y ⟶ X) [IsAffine X.space.scheme.left] [IsAffine Y.space.scheme.left]
    {n : ℤ} (h : (pull u).Fiber.H.Vanishes n) :
    (Sing.RelBetti (u.hom.continuous_app (.id ℂ)) ℂ).Vanishes n := by
  have hq := (pull u).fiberMap_qi ((Alg ℂ).pull u)
    _ _ (((Boundary.none Y).formsPull _ .alg u (Boundary.mapsTo_none ..)).RΓ_η)
    ((Boundary.none X).qi_η) ((Boundary.none Y).qi_η)
  exact period_transfer (Dia.pair u) (h.of_surjective _ hq.bijective.surjective)

public lemma Frame.dense_low {e : X ⟶ affine ℂ I} (f : Frame e d) (g : X ⟶ ga ℂ)
    [IsAffine X.space.scheme.left]
    {U : Set (Option I → ℂ)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, (Cut.scalar (perturb e g a).hom).Regular → Low (perturb e g a) d := by
  obtain ⟨a,ha,h⟩ := f.dense g ho hne
  refine ⟨a,ha, fun hr n hn => ?_⟩
  have := isAffine_of_isAffineHom (zeroIncl _ hr).hom.scheme.left
  exact rel_transfer _ (h hr hn)

lemma coeff_iff (S : Dia TopCat.{0}) (h : S.FiniteType)
    (K : Type) [Field K] [CharZero K] (n : ℤ) :
    (S.B K).Vanishes n ↔ (S.B ℚ).Vanishes n := by
  let s : ℚ →+* K := Rat.castHom _
  simpa only [add_zero] using
    DG.Hom.BC.vanishes_iff (j := n) (h.extB_bc s (field_flat _)) (field_faithfullyFlat _)

lemma coeff_transfer (D : Dia (QP ℂ)) (K : Type) [Field K] [CharZero K] {n : ℤ}
    (h : ((D.pt (.id ℂ)).B ℂ).Vanishes n) :
    ((D.pt (.id ℂ)).B K).Vanishes n :=
  (coeff_iff _ (D.finiteType_pt _) _ _).mpr ((coeff_iff _ (D.finiteType_pt _) _ _).mp h)

lemma high_of_dim (hd : X.Dim d) : (A X).LE d :=
  high (fun _ => by rw [X.space.finrank_tangent d])

lemma affine_complex [IsAffine X.space.scheme.left] (hd : X.Dim d)
    (K : Type) [Field K] [CharZero K] :
    (Sing.Betti (X.space.pt (.id ℂ)) K).LE d := by
  intro n hn
  exact coeff_transfer (Dia.of X) K (period_transfer _
    ((high_of_dim hd hn).H.of_surjective _ ((Boundary.none X).qi_η).bijective.surjective))

lemma high_cut (c : Cut X.space) (h : c.Regular) (hd : X.Dim d) :
    (A (X.zero c h)).LE ((d : ℤ) - 1) := by
  refine high (fun y => ?_)
  have := (X.zero_codim c h).rank y.pt
  rw [QP.rank, X.space.finrank_tangent d, QP.rank] at this
  omega

lemma rel_high (c : Cut X.space) (h : c.Regular)
    [IsAffine X.space.scheme.left] (hd : X.Dim d) :
    (Sing.RelBetti (c.ι.continuous_app (.id ℂ)) ℂ).LE d := by
  have := isAffine_of_isAffineHom (X.zeroι c h).hom.scheme.left
  intro n hn
  apply rel_transfer (X.zeroι c h)
  apply DG.Vanishes.H
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := (DG.Hom.Fiber.deg_iff _).mp hx
  exact Prod.ext (high_of_dim hd hn hx₁) (high_cut c h hd (by omega) hx₂)

lemma rel_single (q : X ⟶ ga ℂ) (h : (Cut.scalar q.hom).Regular)
    [IsAffine X.space.scheme.left] (hd : X.Dim d) (hl : Low q d)
    (K : Type) [Field K] [CharZero K] :
    (Sing.RelBetti ((Cut.scalar q.hom).ι.continuous_app (.id ℂ)) K).Single d := by
  let D := Dia.pair (zeroIncl q h)
  exact DG.single_iff.mpr
    ⟨fun _ hi => coeff_transfer D K (hl hi),
      fun _ hi => coeff_transfer D K (rel_high _ h hd hi)⟩

variable {k : Type} [Field k]

local instance affine_bc (X : QP k) [IsAffine X.space.scheme.left] (s : k →+* ℂ) :
    IsAffine (X.bc s).space.scheme.left := by
  obtain ⟨n,e,he⟩ := X.exists_affine_closed
  have := e.prop_bc _ he s
  have : IsAffine ((QP.affine k (Fin n)).bc s).space.scheme.left :=
    show IsAffine (QP.affine ℂ (Fin n)).space.scheme.left from inferInstance
  exact isAffine_of_isAffineHom (e.bc s).hom.scheme.left

public theorem affine_vanishing
    (X : QP k) (h : X.Dim d) (aff : IsAffine X.space.scheme.left) (s : k →+* ℂ)
    (K : Type) [Field K] [CharZero K] :
    (Sing.Betti (X.space.pt s) K).LE d :=
  affine_complex (h.bc s) K

lemma regular_of_bc {X : QP k} (c : Cut X.space) (s : k →+* ℂ)
    (h : (c.bc s).Regular) : c.Regular := by
  rw [← Cut.single_cross, Cross.iff_ac s]
  intro x
  rw [Cut.single_at]
  exact h.atPt (e := .id ℂ) x

public lemma finish {X : QP k} (s : k →+* ℂ) (q : X ⟶ ga k)
    (hd : X.Dim d) (aff : IsAffine X.space.scheme.left)
    (h : (Cut.scalar (q.bc s).hom).Regular)
    (hl : Low (q.bc s) d) :
    (Cut.scalar q.hom).Regular ∧ ∀ (K : Type) [Field K] [CharZero K],
      (Sing.pull ((Cut.scalar q.hom).ι.continuous_app s) K).Fiber.H.Single d :=
  ⟨regular_of_bc _ s h, fun K _ _ => rel_single (q.bc s) h (hd.bc s) hl K⟩

/-! Mayer–Vietoris for relative vanishing. -/

lemma bicart {A B C D : DG} {p : A.Hom B} {q : A.Hom C}
    {i : B.Hom D} {j : C.Hom D} (s : DG.Bicart p q i j) {n : ℤ}
    (hb : B.H.GE n) (hc : C.H.GE n) (hd : D.H.GE n) : A.H.GE n := by
  intro m hm x hx
  obtain ⟨y,rfl⟩ := (s.exact_left x).mp
    ⟨hb hm (p.H.deg₀ hx), hc hm (q.H.deg₀ hx)⟩
  rw [← hx, DG.Hom.part_apply, hd (show m - 1 < n by omega) (D.H.deg_part _ y), map_zero]

open _root_.Topology Topology

section On
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
  {f : S → T} (hf : Continuous f) (n : ℕ)

def On (U : Set T) : Prop :=
  (Sing.RelBetti (hf.restrictPreimage (s := U)) ℂ).GE n

lemma On.union {U V : Set T} (hu : IsOpen U) (hv : IsOpen V)
    (u : On hf n U) (v : On hf n V) (i : On hf n (U ∩ V)) :
    On hf n (U ∪ V) :=
  bicart
    ((Sing.MV.union hu hv).rel
      (Sing.MV.union (hu.preimage hf) (hv.preimage hf))
      (hf.restrictPreimage (s := U ∩ V)) hf.restrictPreimage
      hf.restrictPreimage (hf.restrictPreimage (s := U ∪ V))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ℂ) u v i

lemma On.empty : On hf n ∅ := by
  let : IsEmpty (f ⁻¹' (∅ : Set T)) := ⟨fun x => x.property⟩
  intro i _
  apply DG.Vanishes.H
  intro x _
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

lemma into {U : Set T} (b : S → U)
    (he : IsEmbedding (Subtype.val ∘ b))
    (hr : U ⊆ Set.range (Subtype.val ∘ b)) : IsHomeomorph b :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨IsEmbedding.subtypeVal.of_comp_iff.mp he, fun x =>
      let ⟨y,hy⟩ := hr x.property
      ⟨y,Subtype.ext hy⟩⟩

lemma On.iff {S' T' : Type} [TopologicalSpace S'] [TopologicalSpace T']
    {U : Set T} {g : S' → T'} (hg : Continuous g)
    {a : S' → S} {b : T' → T} (ha : IsEmbedding a) (hb : IsEmbedding b)
    (sq : ∀ x, b (g x) = f (a x))
    (ra : f ⁻¹' U ⊆ Set.range a) (rb : Set.range b = U) :
    On hf n U ↔ (Sing.RelBetti hg ℂ).GE n := by
  have mem y : b y ∈ U := rb ▸ Set.mem_range_self y
  have hA := into (U := f ⁻¹' U) (fun x => ⟨a x, show f (a x) ∈ U from sq x ▸ mem (g x)⟩) ha ra
  have hB := into (U := U) (fun y => ⟨b y, mem y⟩) hb rb.ge
  have e := (Sing.relPull_qi hg hf.restrictPreimage hA.continuous hB.continuous
    (fun x => Subtype.ext (sq x)) ℂ (Sing.pull_qi_homeomorph hA.homeomorph _)
    (Sing.pull_qi_homeomorph hB.homeomorph _)).bijective
  unfold On
  exact ⟨fun h => h.of_surjective _ e.surjective,
    fun h => h.of_injective _ e.injective⟩

end On

variable (q : X ⟶ ga ℂ)

/-- Low relative vanishing on a subset and its intersection with the cut. -/
public def LowOn (d : ℕ) (U : Set (X.space.pt (.id ℂ))) : Prop :=
  On ((Cut.scalar q.hom).ι.continuous_app _) d U

public lemma lowOn_empty : LowOn q d ∅ := On.empty ..

public lemma lowOn_union {U V} (hu : IsOpen U) (hv : IsOpen V)
    (u : LowOn q d U) (v : LowOn q d V) (i : LowOn q d (U ∩ V)) :
    LowOn q d (U ∪ V) :=
  On.union _ _ hu hv u v i

public lemma lowOn_univ : LowOn q d Set.univ ↔ Low q d :=
  On.iff _ _ _ IsEmbedding.id IsEmbedding.id (fun _ => rfl)
    (fun x _ => ⟨x,rfl⟩) Set.range_id

public lemma lowOn_range (u : Y ⟶ X) [IsOpenImmersion u.hom.scheme.left] :
    LowOn q d (Set.range (u.hom.app (.id ℂ))) ↔ Low (u ≫ q) d := by
  let C := Cut.scalar q.hom
  let B := Cut.scalar (u ≫ q).hom
  let a : B.zero.pt (.id ℂ) → C.zero.pt (.id ℂ) :=
    fun y => ⟨u.hom.app _ y.val,y.property⟩
  have eb := u.hom.isEmbedding_app (.id ℂ)
  have ea : IsEmbedding a :=
    (C.ι.isEmbedding_app (.id ℂ)).of_comp_iff.mp (eb.comp (B.ι.isEmbedding_app _))
  refine On.iff _ _ (B.ι.continuous_app _) ea eb (fun _ => rfl) ?_ rfl
  rintro ⟨x,hx⟩ ⟨y,e⟩
  change u.hom.app _ y = x at e
  subst x
  exact ⟨⟨y,hx⟩,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl
