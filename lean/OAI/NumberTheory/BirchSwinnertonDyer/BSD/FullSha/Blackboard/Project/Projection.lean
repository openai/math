module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Scheme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniformComponents

/-!
# Pinning over an algebraically closed field

Take a finite linear projection. By generic smoothness choose an
étale fibre. It gives a pinset on all local tests.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open BSD.Common

namespace BSD.FullSha.Blackboard.Project

variable {K R : Type} [Field K] [CommRing R]

lemma section_open {Z Y : Scheme.{0}} (p : Z ⟶ Y) [Etale p]
    (s : Y ⟶ Z) (hs : s ≫ p = 𝟙 _) : IsOpenImmersion s := by
  have h := (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal
    (P := @IsOpenImmersion) (Q := MorphismProperty.diagonal @IsOpenImmersion)).mpr le_rfl
  refine h.of_postcomp s p ?_ ?_
  · change IsOpenImmersion (pullback.diagonal p)
    infer_instance
  · rw [hs]; infer_instance

section
variable [IsAlgClosed K] [IsLocalRing R]

open IsLocalRing

lemma split {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K)) [Etale p]
    (f : Spec (.of R) ⟶ Z) :
    ∃ s, s ≫ p = 𝟙 _ ∧ f = (f ≫ p) ≫ s := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty (f (closedPoint R))).closure
    isClosed_closure.isLocallyClosed
  let s := pointOfClosedPoint p z hc
  have hs : s ≫ p = 𝟙 _ := pointOfClosedPoint_comp ..
  have := section_open p s hs
  have hr : Set.range f ⊆ Set.range s := by
    rintro _ ⟨x,rfl⟩
    have : f x ⤳ z :=
      ((specializes_closedPoint x).map f.continuous).trans (specializes_iff_mem_closure.mpr hz)
    exact this.mem_open s.isOpenEmbedding.isOpen_range ⟨closedPoint K,pointOfClosedPoint_apply ..⟩
  refine ⟨s,hs,?_⟩
  rw [← IsOpenImmersion.lift_fac s f hr,Category.assoc _ s p, hs,Category.comp_id]

variable {X Y : Sch K}

open Sch

lemma descend_etale (u : X ⟶ Y) [Etale u.scheme.left]
    (y : Y.pt (.id K)) (i : K →+* R) (x : X.pt i)
    (h : u.app _ x = Y.map i rfl y) :
    ∃ z, u.app _ z = y ∧ x = X.map i rfl z := by
  have e : X.probe x ≫ u.scheme.left = spMap i ≫ Y.probe y := by
    rw [← probe_app,h,probe_map]
  obtain ⟨s,hs,he⟩ := split (pullback.snd _ _) (pullback.lift _ _ e)
  rw [pullback.lift_snd] at he
  let q := s ≫ pullback.fst _ _
  have hq : q ≫ u.scheme.left = Y.probe y := by
    unfold q
    rw [Category.assoc,pullback.condition, ← Category.assoc,hs,Category.id_comp]
  have hov : q ≫ X.scheme.hom = spMap (.id K) := by
    rw [← Over.w u.scheme, ← Category.assoc,hq, probe_over]
  obtain ⟨z,hz⟩ := exists_probe_of_over q hov
  refine ⟨z,Y.probe_injective ?_,X.probe_injective ?_⟩
  · rwa [probe_app,hz]
  · rw [probe_map,hz, ← Category.assoc, ← he,pullback.lift_fst]

lemma descend_open (u : X ⟶ Y) (y : Y.pt (.id K))
    (P : X.OpenSub) [Etale (P.ι ≫ u).scheme.left]
    (hP : ∀ x, u.scheme.left x = Y.support y → x ∈ P.opens)
    (i : K →+* R) (x : X.pt i)
    (h : u.app _ x = Y.map i rfl y) :
    ∃ z, u.app _ z = y ∧ x = X.map i rfl z := by
  have hx : P.contains x := by
    rw [OpenSub.contains_local]
    apply hP
    rw [← support_app,h,support_map]
  obtain ⟨z,hz,he⟩ := descend_etale (P.ι ≫ u) y i ⟨x,hx⟩ h
  exact ⟨z.val,hz,congrArg Subtype.val he⟩
end

variable {n g : ℕ}

lemma fibre [IsAlgClosed K] [CharZero K] {X Y : Sch K}
    [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
    [AlgebraicGeometry.IsIntegral Y.scheme.left] [QuasiCompact X.scheme.hom]
    (g : ℕ)
    [SmoothOfRelativeDimension g X.scheme.hom] [SmoothOfRelativeDimension g Y.scheme.hom]
    (u : X ⟶ Y) [IsFinite u.scheme.left] [Surjective u.scheme.left] :
    ∃ (y : Y.pt (.id K)) (r : ℕ) (W : Fin r → X.pt (.id K)),
      0 < r ∧ Function.Injective W ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (i : K →+* R) (x : X.pt i),
        u.app i x = Y.map i rfl y ↔ ∃ j, x = X.map i rfl (W j) := by
  obtain ⟨P,U,hg,hU,hP⟩ := u.exists_open_etale g
  obtain ⟨_,hy,y,rfl⟩ := Sch.dense_support.inter_open_nonempty _ U.isOpen ⟨_,hg⟩
  have hp (x) (hx : u.scheme.left x = Y.support y) : x ∈ P.opens := by
    apply hU
    rwa [Scheme.Hom.mem_preimage,hx]
  let s := u.app (.id K) ⁻¹' {y}
  have hs : s.Finite := Sch.finite_fiber_pt_over u y
  have : Nonempty s := by
    obtain ⟨z,hz⟩ := Sch.surjective_app_ac u _ y
    exact ⟨⟨z,hz⟩⟩
  let := hs.fintype
  let e := (Fintype.equivFin s).symm
  refine ⟨y, _, Subtype.val ∘ e, Fintype.card_pos, Subtype.val_injective.comp e.injective,?_⟩
  intro R _ _ i x
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := descend_open u y P hp i x h
    exact ⟨e.symm ⟨z,hz⟩, by rw [Function.comp_apply,e.apply_symm_apply]⟩
  · rintro ⟨j,rfl⟩
    rw [u.naturality,Function.comp_apply,show u.app _ _ = y from (e j).property]

abbrev Rows (g n : ℕ) := Fin (g+1) → Fin n → ℤ

def coeff (A : Rows g n) (t : Fin (g+1)) (j : Fin n) : R := A t j

def vals (A : Rows g n) (a : Fin n → R) (t : Fin (g+1)) : R :=
  coeff A t ⬝ᵥ a

variable (A : Rows g n) (s : Fin (g+1)) (v : Fin (g+1) → K)

def forms : Option (Fin g) → Fin n → K
  | none => coeff A s
  | some t => coeff A (s.succAbove t) - v (s.succAbove t) • coeff A s

lemma dot_none (i : K →+* R) (a) :
    (i ∘ forms A s v none) ⬝ᵥ a = vals A a s := by
  simp [Function.comp_def,forms,coeff,vals]
  rfl

lemma dot_some (i : K →+* R) (a) (t) :
    (i ∘ forms A s v (some t)) ⬝ᵥ a =
      vals A a (s.succAbove t) - i (v (s.succAbove t)) * vals A a s := by
  rw [vals,vals, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  congr 1
  ext
  simp [forms,coeff]

open PS

lemma free [IsLocalRing R] (i : K →+* R) {a} {x : Point (Fin (g+1)) R}
    (ha : x.Coords (vals A a)) :
    ∃ t, IsUnit ((i ∘ forms A s v t) ⬝ᵥ a) := by
  by_contra! hn
  obtain ⟨j,hj⟩ := x.exists_inChart
  suffices vals A a j ∈ IsLocalRing.maximalIdeal R from this ((ha.inChart_iff j).mp hj)
  have hs : vals A a s ∈ IsLocalRing.maximalIdeal R := by
    rw [← dot_none A s v i]; exact hn _
  clear hj
  induction j using s.succAboveCases with
  | x => exact hs
  | _ t =>
      rw [← sub_add_cancel (vals A a _) (i (v (s.succAbove t)) * vals A a s),
        ← dot_some]
      exact (IsLocalRing.maximalIdeal R).add_mem (hn _) (Ideal.mul_mem_left _ _ hs)

lemma cut (hs : v s = 1) (i : K →+* R)
    {x y : Point (Fin (g+1)) R} {a}
    (hx : x.Coords (vals A a)) (hy : y.Coords (i ∘ v)) :
    (IsUnit ((i ∘ forms A s v none) ⬝ᵥ a) ∧
      ∀ t, (i ∘ forms A s v (some t)) ⬝ᵥ a = 0) ↔ x = y := by
  simp only [dot_none,dot_some,sub_eq_zero]
  constructor
  · rintro ⟨hu,hz⟩
    have he : vals A a = vals A a s • (i ∘ v) := by
      funext t
      rw [Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_comm]
      induction t using s.succAboveCases with
      | x => rw [hs,map_one,one_mul]
      | _ t => exact hz t
    apply hx.unique
    rw [he]
    simpa [LineMod.Frame.coord_smul,hy.frame_coord] using!
      y.coords_frame (hu.unit⁻¹ • hy.frame)
  · rintro rfl
    have hv : (i ∘ v) s = 1 := by rw [Function.comp_apply,hs,map_one]
    refine ⟨?_,fun t => ?_⟩
    · rw [← hx.inChart_iff,hy.inChart_iff,hv]
      exact isUnit_one
    · rw [← mul_one (vals A a _), ← hv,hx.cross hy,mul_comm]
      rfl

public lemma exists_pins_ac [IsAlgClosed K] [CharZero K] (M : Sketch K n) :
    Nonempty (M.Pins M.G.dim) := by
  let g := M.G.dim
  have hd := M.G.abDim
  obtain ⟨A,hA⟩ := PS.exists_regular M.σ
  change Rows g n at A
  change PS.Regular M.σ A at hA
  have : Nonempty M.G.space.scheme.left :=
    ⟨M.G.space.support (0 : M.G.pts K)⟩
  have : Smooth M.G.space.scheme.hom := inferInstanceAs (Smooth M.G.scheme.hom)
  have : IsProper M.G.space.scheme.hom := M.proper
  have : SmoothOfRelativeDimension g M.G.space.scheme.hom := hd.smoothDim
  have : SmoothOfRelativeDimension g (PS K (Fin (g+1))).scheme.hom := by
    simpa using PS.smoothOfRelativeDimension K (Fin (g+1))
  have : Smooth (PS K (Fin (g+1))).scheme.hom := SmoothOfRelativeDimension.smooth g _
  have := PS.integral (Fin (g+1)) K
  have := hA.finite
  have := hA.surjective (by rw [Nat.card_fin])
  obtain ⟨y,r,W,hr,hW,h⟩ := fibre g hA.toPS
  obtain ⟨s,hy⟩ := Point.exists_inChart y
  refine ⟨{
    dim := fun i => (hd.bc i).dim
    r := r
    pos := hr
    W := W
    f := forms A s hy.normed
    sep := ?_
    free := ?_
    cut := ?_
  }⟩
  · intro R _ _ i j k he
    apply hW
    apply Sch.support_injective
    rw [← Sch.support_map i rfl (W j), ← Sch.support_map i rfl (W k)]
    exact congrArg M.G.space.support he
  · intro R _ _ i x a ha
    exact free A s _ i (hA.coords ha)
  · intro R _ _ i x a ha
    exact (cut A s _ hy.self i (hA.coords ha) (hy.coords.map i)).trans (h i x)

end BSD.FullSha.Blackboard.Project

end OAI.NumberTheory.BirchSwinnertonDyer
