module

public import OAI.NumberTheory.Langlands.AG.ProjB.Cell
import OAI.NumberTheory.Langlands.AG.Grass.Lift
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine cells via slicing

Suppose `E` is of positive rank and `t : E → O` surjective. The space of
vectors `v` with `t(v)=1` is a cell: an open in the projective bundle of
the dual, complementary to a hyperplane at infinity.

Here we allow arbitrary presentations of that space. The constructed map
to projective space is simply induced by evaluation at the universal vector.
Its injectivity and image can be checked directly on test points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace ProjB

open QC Space

variable {k : Type} [CommRing k] {X W : Space k} {n : ℕ}

private lemma kernel_trick {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {f g : M →ₗ[R] R} {s : M} (hf : f s = 1) (hg : g s = 1)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : f = g := by
  ext x
  have : g (x - f x • s) = 0 := h (LinearMap.mem_ker.mpr (by simp [hf]))
  rw [map_sub, map_smul, hg, smul_eq_mul, mul_one, sub_eq_zero] at this
  exact this.symm

namespace Slice

variable (E : Bund X) (t : E.obj ⟶ unit X)
  {A : CommAlgCat.{0} k} {x : X A}

private def dualVector : (QC.dual E).Sec where
  eval x := t.appL x
  naturality φ h := (E.obj.isBC φ h).ext fun m =>
    ((E.obj.isBC φ h).mapHom_apply ((unit X).mapL φ h) _ _).trans (t.naturality φ h m).symm

private def coord : (Grass.Q (QC.dual E) 1).Sec :=
  ((dualVector E t).pull (Grass.π _ 1)).map (Grass.q _ 1)

private def bidual (x : X A) :
    E.obj.obj x →ₗ[A] ((QC.dual E).obj x →ₗ[A] A) :=
  Module.Dual.eval A (E.obj.obj x)

private lemma bijective (x : X A) : Function.Bijective (bidual E x) := by
  have := (E.property x).finite
  have := (E.property x).projective
  exact Module.bijective_dual_eval A (E.obj.obj x)

private lemma surj_eval (v : E.obj.obj x) (hv : t.app x v = (1 : A)) :
    Function.Surjective (bidual E x v) := by
  change bidual E x v ((dualVector E t).eval x) = 1 at hv
  intro a
  exact ⟨a • ((dualVector E t).eval x), by rw [map_smul, hv, smul_eq_mul, mul_one]⟩

/-- Normalized vectors. -/
abbrev Normalized (A : CommAlgCat.{0} k) :=
  Σ x : X A, {v : E.obj.obj x // t.app x v = (1 : A)}

private def embed (z : Normalized E t A) : ProjB (QC.dual E) A :=
  ⟨z.1, LinearMap.ker (bidual E _ z.2.1), (HasRank.self A).equiv
    ((bidual E _ z.2.1).quotKerEquivOfSurjective (surj_eval E t _ z.2.2)).symm⟩

private lemma embed_inj : Function.Injective (embed E t (A := A)) := by
  rintro ⟨x,v,hv⟩ ⟨y,w,hw⟩ h
  obtain ⟨rfl,hpt⟩ := Grass.Point.mk.inj h
  have hk := congrArg QuotientPoint.kernel hpt.eq
  have : v = w := (bijective E x).1 (kernel_trick (s := (dualVector E t).eval x) hv hw hk.le)
  subst w
  rfl

private lemma embed_mem (z : Normalized E t A) :
    (coord E t).away.mem (embed E t z) := by
  rw [Sec.away_mem_iff _ (Grass.hasRank_Q _ _).isBundle]
  exact ⟨((bidual E _ z.2.1).quotKerEquivOfSurjective
    (surj_eval E t _ z.2.2)).toLinearMap, z.2.2⟩

private lemma of_mem {y : ProjB (QC.dual E) A} (hy : (coord E t).away.mem y) :
    ∃ z, embed E t z = y := by
  obtain ⟨c,hc⟩ := (Sec.away_mem_line (L := O1 _) (coord E t) y).mp hy
  obtain ⟨v,hv⟩ := (bijective E y.base).2
    (c.coeffL.toLinearMap.comp ((Grass.q _ _).appL y))
  have tv : bidual E _ v ((dualVector E t).eval _) = 1 := by
    rw [hv]
    change c.coeff ((coord E t).eval y) = _
    rw [← hc, Line.Frame.coeff_vec]
  refine ⟨⟨y.base, v, tv⟩, congrArg (Grass.Point.mk y.base) (QuotientPoint.ext ?_)⟩
  change LinearMap.ker (bidual E y.base v) = y.pt.kernel
  rw [hv, ← Grass.ker_q]
  ext m
  exact c.coeffL.map_eq_zero_iff

private lemma univ (ht : Surjective t) : (dualVector E t).nonvanishing = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  cases x with
  | point R x p =>
    obtain ⟨v,hv⟩ := ht x (1 : R)
    have : (dualVector E t).away.mem x :=
      (Sec.away_mem_iff _ (dual_isBundle E) x).mpr ⟨bidual E x v, hv⟩
    exact this p

variable (g : W ⟶ X) (s : ((pull g).obj E.obj).Sec)

private def pairing : (pull g).obj (QC.dual E) ⟶ unit W :=
  QC.Hom.mk' (fun w => bidual E _ (s.eval w)) (by
    intro A B w w' φ h u
    change happ _ (s.eval w') = _
    rw [← s.naturality φ h]
    exact happ_map (E := (Bund.pull g).obj E) (N := unit W) φ h _ _)

lemma cell (he : E.obj.HasRank (n+1)) (ht : Surjective t)
    (ts : ∀ ⦃R⦄ (w : W R), t.app (g.app w) (s.eval w) = (1 : R))
    (hb : ∀ R, Function.Bijective
      (fun w : W R => (⟨g.app w, s.eval w, ts w⟩ : Normalized E t R))) :
    Cell g n := by
  let j : W ⟶ ProjB (QC.dual E) :=
    Grass.lift g _ (unit_isLine W) (pairing E g s) (fun _ w => surj_eval E t _ (ts w))
  have : Mono j :=
    (Space.mono_iff_injective j).mpr fun R => (embed_inj E t).comp (hb R).1
  have r : Subsp.range j = (coord E t).away := by
    ext R y
    constructor
    · rintro ⟨w,rfl⟩
      exact embed_mem E t ⟨_,_,ts w⟩
    · intro hy
      obtain ⟨z,rfl⟩ := of_mem E t hy
      obtain ⟨w,rfl⟩ := (hb R).2 z
      exact ⟨w,rfl⟩
  have hj : OpenImm j := OpenImm.of_open _
    ((coord E t).isOpen_nonvanishing (Grass.hasRank_Q _ _).isBundle) (fun y => by
      change (Subsp.range j).mem y ↔ _
      rw [r]
      rfl)
  refine cell_of_section (HasRank.dual he) (univ E t ht) hj ?_
  rw [← range_ptMap_onSet (Set.range (ptMap j)), ← hj.range, r]
  exact range_ptMap_onSet _

end Slice
end ProjB
end OAI.NumberTheory.Langlands.AG
