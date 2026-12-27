module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RDisplay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.REdge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.LocalMaps
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat

/-!
# Clopen decompositions for GAGA
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GAGA

open BSD.Common CategoryTheory AlgebraicGeometry
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R]
variable {X : QP R} {I : Type} {Y : I → QP R}

structure Breakup (a : ∀ i, Y i ⟶ X) : Prop where
  open_ (i) : IsOpenImmersion (a i).hom.scheme.left
  closed (i) : IsClosedImmersion (a i).hom.scheme.left
  partition (p : X.space.scheme.left) : ∃! i, p ∈ Set.range (a i).hom.scheme.left

lemma Breakup.site {a : ∀ i, Y i ⟶ X} (h : Breakup a)
    (v : View R) (x : v.site X) : ∃! i, x ∈ Set.range (v.map (a i)) := by
  have e (i) : x ∈ Set.range (v.map (a i)) ↔
      (v.atPt x).support ∈ Set.range (a i).hom.scheme.left := by
    have := h.open_ i
    rw [v.mem_range_map, Sch.NatHom.range_allApp]; rfl
  simp_rw [e]
  exact h.partition _

theorem breakup_pure (X : QP R) (p : X.Proj) :
    ∃ (I : Type) (_ : Finite I) (Y : I → QP R) (a : ∀ i, Y i ⟶ X),
      Breakup a ∧ (∀ i, (Y i).Proj ∧ ∃ n, (Y i).Dim n) := by
  obtain ⟨s, fin, h⟩ := X.pieces
  exact ⟨s,fin,_,fun i => X.pieceι i,
    ⟨fun _ => inferInstance, fun _ => inferInstance, h⟩,
    fun i => ⟨X.piece_proj p i, i, X.piece_dim i⟩⟩

variable {k : Type} [Field k]

theorem breakup_points [IsAlgClosed k] (X : QP k) (d : X.Dim 0) :
    ∃ (I : Type) (_ : Finite I) (a : I → (QP.trivial k ⟶ X)), Breakup a := by
  have op (u : QP.trivial k ⟶ X) : IsOpenImmersion u.hom.scheme.left := by
    have : SmoothOfRelativeDimension 0 X.toTrivial.hom.scheme.left :=
      (X.prop_toTrivial _).mpr d
    exact (QP.section_codim _ X.toTrivial (Subsingleton.elim ..) 0).open_zero
  have : DiscreteTopology X.space.scheme.left := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun p => ?_
    obtain ⟨x,hx⟩ := X.space.exists_support_specializes p
    let u := X.trivialHomEquiv.symm x
    have ho := u.hom.scheme.left.isOpenEmbedding.isOpen_range
    have hp := hx.mem_open ho
      ((Sch.range_app_ac _ _).mp ⟨(), X.trivialHomEquiv.right_inv _⟩)
    have : Subsingleton (QP.trivial k).space.scheme.left :=
      (QP.trivial k).space.scheme.hom.homeomorph.injective.subsingleton
    rwa [(Set.subsingleton_range _).eq_singleton_of_mem hp] at ho
  have : Finite X.space.scheme.left := finite_of_compact_of_discrete
  let I := X.space.pt (.id k)
  have fin : Finite I := Finite.of_injective X.space.support Sch.support_injective
  refine ⟨I, fin, X.trivialHomEquiv.symm,
    fun _ => op _, fun _ => inferInstance, fun p => ?_⟩
  obtain ⟨x,rfl⟩ : p ∈ Set.range (X.space.support (f := .id k)) :=
    Sch.range_support.ge (isClosed_discrete _)
  simp_rw [← Sch.range_app_ac]
  refine ⟨x, ⟨(), X.trivialHomEquiv.right_inv _⟩, ?_⟩
  intro i hi
  obtain ⟨_,hi⟩ := hi
  exact (X.trivialHomEquiv.right_inv i).symm.trans hi

lemma trivial_indiscrete (v : View k) :
    IndiscreteTopology (v.site (QP.trivial k)) := by
  cases v with
  | alg =>
    have : Subsingleton (QP.trivial k).space.scheme.left :=
      (QP.trivial k).space.scheme.hom.homeomorph.injective.subsingleton
    exact Sch.All.inducing_support.indiscreteTopology
  | hol r =>
    have : Subsingleton ((View.hol r).site (QP.trivial k)) := ⟨fun _ _ => rfl⟩
    infer_instance

end GAGA

namespace Sheaf

open Filter Topology Function

variable {X : Type} [TopologicalSpace X] {A : Sheaf X}

lemma bijective_eval_indiscrete [IndiscreteTopology X] (x : X) :
    Bijective (A.eval x) := by
  have nx : 𝓝 x = ⊤ := IndiscreteTopology.nhds_eq _
  constructor
  · intro s t e
    have h := (s.good x).eq (t.good x) e
    rw [nx] at h
    exact Γ.ext (eventually_top.mp h)
  · intro a
    obtain ⟨s,hs,j,rfl⟩ := A.realize_joint a
    have h := hs.eventually
    rw [nx] at h
    exact ⟨Γ.mk s (eventually_top.mp h) j, rfl⟩

variable {I : Type} {Y : I → Type} [∀ i, TopologicalSpace (Y i)]

lemma display_of_partition {f : ∀ i, CMap (Y i) X}
    (inj : ∀ i, Injective (f i))
    (part : ∀ x, ∃! i, x ∈ Set.range (f i))
    {B : ∀ i, Sheaf (Y i)} {k : ℤ} {u : ∀ i, A.Map (f i) (B i) k}
    (iso : ∀ i, (u i).Bijective) : Display u := by
  intro x
  have : Subsingleton (InReach f x) :=
    ⟨fun a b => InReach.inj inj ((part x).unique ⟨a.y,a.eq⟩ ⟨b.y,b.eq⟩)⟩
  obtain ⟨i,⟨y,rfl⟩,_⟩ := part x
  exact DG.Display.of_subsingleton ⟨i,y,rfl⟩ (iso i y)

end Sheaf

lemma DG.Display.qi_of_components {I : Type} {A A' : DG} {B B' : I → DG}
    {u : ∀ i, A.Hom (B i)} {v : ∀ i, A'.Hom (B' i)}
    (h : Display u) (k : Display v) {f : A.Hom A'} {g : ∀ i, (B i).Hom (B' i)}
    (q : ∀ i, (g i).QI) (e : ∀ i x, g i (u i x) = v i (f x)) : f.QI := by
  apply (k.H.pre_iff _ (v := fun i => (v i).H.comp f.H) (fun _ _ => rfl)).mp
  exact h.H.post (fun i => (g i).H) (fun i => (q i).bijective)
    (fun i => DG.Hom.H_comm (e i))

namespace GAGA

private lemma qi_ev {X : Type} [TopologicalSpace X] [IndiscreteTopology X]
    (A : Sheaf X) (x : X) : (A.evR x).QI :=
  (A.qi_projR x).comp <| (A.R.eval x).qi_of_bijective (Sheaf.bijective_eval_indiscrete x)

private lemma qi_point {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [IndiscreteTopology X] [IndiscreteTopology Y]
    {A : Sheaf X} {B : Sheaf Y} {f : CMap Y X} {u : A.Map f B}
    (h : u.Bijective) (y : Y) : u.RΓ.QI := by
  apply (qi_ev B y).comp_left_iff.mp
  have : (B.evR y).comp u.RΓ = (u y).comp (A.evR (f y)) := by
    ext; exact u.evR_RΓ y _
  rw [this]
  exact ((u y).qi_of_bijective (h y)).comp (qi_ev _ _)

open BSD.Common CategoryTheory
open scoped BSD.Common.Analytic

variable {X Z : QP ℂ} {I : Type} [Finite I] {Y : I → QP ℂ}
  {a : ∀ i, Y i ⟶ X}

abbrev bareCmp (X : QP ℂ) :=
  ((Boundary.none X).formsHol (.id ℂ)).asGraded

def BareOK (X : QP ℂ) : Prop := (bareCmp X).RΓ.QI

lemma BareOK.point : BareOK (QP.trivial ℂ) := by
  have := trivial_indiscrete (k := ℂ) .alg
  have := trivial_indiscrete (.hol (.id ℂ))
  exact qi_point (u := bareCmp _) Boundary.formsHol_bijective_trivial ()

abbrev barePull (v : View ℂ) (f : Z ⟶ X) :=
  ((Boundary.none Z).formsPull (Boundary.none X) v f
    ((Boundary.none Z).mapsTo_none f)).asGraded

lemma Breakup.display (h : Breakup a) (v : View ℂ) :
    DG.Display (fun i => (barePull v (a i)).RΓ) := by
  have closed (i) := @View.isClosedEmbedding_map _ _ _ _ v (a i) (h.closed i)
  refine Sheaf.Display.RΓ
    (Sheaf.display_of_partition (fun i => (closed i).injective) (h.site v) ?_) closed
  intro i
  have := h.open_ i
  exact Boundary.formsPull_bijective_none v (a i)

lemma Breakup.ok (h : Breakup a) (q : ∀ i, BareOK (Y i)) : BareOK X := by
  refine (h.display .alg).qi_of_components (h.display (.hol (.id ℂ)))
    (g := fun i => (bareCmp (Y i)).RΓ) q ?_
  intro i
  refine Sheaf.Map.RΓ_comm' _ _ _ _ (fun _ => rfl) ?_
  intro y z
  exact congr($((Boundary.none (Y i)).formsHol_naturality (.id ℂ) (a i)
    ((Boundary.none _).mapsTo_none _)) y z)

lemma BareOK.zero (d : X.Dim 0) : BareOK X := by
  obtain ⟨_,_,_,h⟩ := breakup_points X d
  exact h.ok fun _ => .point

lemma BareOK.mix (p : X.Proj)
    (pure : ∀ Y : QP ℂ, Y.Proj → ∀ n, Y.Dim n → BareOK Y) : BareOK X := by
  obtain ⟨_,_,_,_,h,prop⟩ := breakup_pure X p
  apply h.ok
  intro i
  obtain ⟨q,_,d⟩ := prop i
  exact pure _ q _ d

end GAGA
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
