module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Relative
import all OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.Ideal.Power
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The image of a high relative Frobenius is reduced over the algebraic closure
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

section
open Scheme.IdealSheafData

variable (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X]
  (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0)

lemma exists_kerFrob : ∃ n, (X.iterateFrobenius p h n).ker = X.nilradical := by
  obtain ⟨n,hn⟩ := X.nilradical.fg.exists_pow_le (J := ⊥) (by rw [X.support_nilradical]; exact le_top)
  refine ⟨n, Scheme.IdealSheafData.ext (funext fun U => ?_)⟩
  rw [Scheme.Hom.ker_apply]
  ext r
  have e : r ∈ RingHom.ker ((X.iterateFrobenius p h n).app U).hom ↔ r ^ p ^ n = 0 := by
    exact Iff.of_eq (congrArg (· = 0) (X.iterateFrobenius_app p h n U r))
  rw [e]
  refine ⟨fun hr => ⟨p^n,hr⟩, fun hr => ?_⟩
  have hle := hn U
  rw [ideal_pow] at hle
  exact hle ((Ideal.pow_le_pow_right
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le) (Ideal.pow_mem_pow hr _))

omit [AlgebraicGeometry.IsNoetherian X] in
lemma ker_nilradical {Y : Scheme.{0}} (f : X ⟶ Y) (j : Y ⟶ X)
    [IsSchemeTheoreticallyDominant f] [IsClosedImmersion j]
    (e : (f ≫ j).ker = X.nilradical) : IsReduced Y := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot,
    ← vanishingIdeal_top] at e
  have : IsReduced j.image := by
    change IsReduced j.ker.subscheme
    rw [e]
    infer_instance
  have : IsIso j.toImage := by infer_instance
  exact IsSchemeTheoreticallyDominant.isReduced (inv j.toImage)

end

variable {k K : Type} [Field k] [Field K] [PerfectField K]
  {X : SchFT k} {X' : SchFT K} {i : Sp K ⟶ Sp k}
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- One Frobenius exponent suffices for all factorizations. -/
public lemma reduced_image (c : SFT.Cart i X' X) (h : (p : Γ(Sp k, ⊤)) = 0) :
    ∃ n, ∀ {T Y : SchFT k} (e : SFT.Cart ((Sp k).iterateFrobenius p h n) T X)
      (f : X ⟶ Y) (j : Y ⟶ T) [IsSchemeTheoreticallyDominant f.hom]
      [IsClosedImmersion j.hom] (_ : f.hom ≫ j.hom = e.pb.relFrob)
      {Y' : SchFT K} (_ : SFT.Cart i Y' Y),
      IsReduced Y'.X := by
  let h' := Scheme.natCast_zero_Sp p (CharP.cast_eq_zero K p)
  have : AlgebraicGeometry.IsNoetherian X'.X := by
    have := LocallyOfFiniteType.isLocallyNoetherian X'.π
    have := (quasiCompact_iff_compactSpace X'.π).mp inferInstance
    exact {}
  obtain ⟨n,hn⟩ := exists_kerFrob X'.X p (X'.π.natCast_zero p h')
  obtain ⟨g,sq,he⟩ := X'.π.abs_as_rel p (X'.π.natCast_zero p h') n
  rw [he] at hn
  refine ⟨n, ?_⟩
  intro T Y e f j _ _ hcomp Y' d
  have bc := sq.twistFr_bc e.pb c.pb
  have : IsSFT g := MorphismProperty.of_isPullback bc inferInstance
  let T' : SchFT K := ⟨_,g⟩
  let t : SFT.Cart i T' T := ⟨_,bc⟩
  let f' := c.liftMap d f
  let j' := d.liftMap t j
  have hf : c.Comm d f' f := c.comm_liftMap d f
  have hj : d.Comm t j' j := d.comm_liftMap t j
  have : Flat d.hom := MorphismProperty.of_isPullback d.pb.flip inferInstance
  have := IsSchemeTheoreticallyDominant.of_isPullback hf.pb
  have : IsClosedImmersion j'.hom := MorphismProperty.of_isPullback hj.pb inferInstance
  apply ker_nilradical _ f'.hom j'.hom
  have eq : f'.hom ≫ j'.hom = sq.relFrob := by
    apply t.pb.hom_ext
    · rw [Category.assoc, hj.eq, hf.eq_assoc, hcomp]
      exact (sq.relFrob_natural e.pb c.pb.w).symm
    · rw [Category.assoc, j'.over, f'.over]
      exact sq.relFrob_snd.symm
  rw [eq]
  exact hn

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
