module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.FixedLocal
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate

/-! Logarithmic derivative is additive in the derivation. -/

public section

namespace OAI.NumberTheory.Transcendence.AGp

open _root_.AlgebraicGeometry

variable {S : Scheme.{0}} {G : AGp S} {R : Type} [CommRing R] {s : S.pt R}
  {D E : Derivation ℤ R R}

lemma Tan.ext_loc {x y : G.Tan s}
    (h : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra R A] (M : Submonoid R)
      [IsLocalization M A],
      G.tanMap (algebraMap R A) rfl x = G.tanMap (algebraMap R A) rfl y) :
    x = y :=
  ext (pt.ext (Derivation.dual_local_ext fun A _ _ _ M _ =>
    congrArg (fun z => z.pt.val) (h A M)))

section
variable [IsLocalRing R]

lemma dlogD_raw (h : D.Fixed s) (x : G.pt s) (r : G.alg.X.Raw) :
    derivRaw x r ((G.lieTan s).symm (G.dlogD s D h x)) =
      D (x.val.eval r) := by
  have e := eval_liftDual_add x ((G.lieTan s).symm (G.dlogD s D h x)) r
  rw [dualPt_symm_lieTan, pt_dlogD, add_sub_cancel, val_map, Scheme.pt.eval_map] at e
  exact congrArg TrivSqZeroExt.snd e.symm

private lemma dlogD_add_loc (h : D.Fixed s) (k : E.Fixed s) (a : (D+E).Fixed s)
    (x : G.pt s) :
    G.dlogD s (D+E) a x = G.dlogD s D h x + G.dlogD s E k x := by
  apply (G.lieTan s).symm.injective
  apply (translate x).injective
  apply Scheme.Hom.Tangent.ext_raw
  intro r
  rw [← derivRaw_apply, ← derivRaw_apply, map_add, map_add, dlogD_raw, dlogD_raw, dlogD_raw]
  rfl

end

lemma dlogD_add (h : D.Fixed s) (k : E.Fixed s) (a : (D+E).Fixed s)
    (x : G.pt s) :
    G.dlogD s (D+E) a x = G.dlogD s D h x + G.dlogD s E k x := by
  apply Tan.ext_loc
  intro A _ _ _ M _
  obtain ⟨D',c⟩ := D.exists_extension_localization A M
  obtain ⟨E',d⟩ := E.exists_extension_localization A M
  have e (y) : (D'+E') (algebraMap R A y) = algebraMap R A ((D+E) y) := by
    rw [Derivation.add_apply, Derivation.add_apply, c, d, map_add]
  rw [map_add, ← dlogD_map _ _ _ (a.map _ e) e,
      ← dlogD_map _ _ _ (h.map _ c) c, ← dlogD_map _ _ _ (k.map _ d) d]
  exact dlogD_add_loc ..

end OAI.NumberTheory.Transcendence.AGp
