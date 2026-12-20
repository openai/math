module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.CartierSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PFormula
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBFixed
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBIntegrate
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Lang
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.GM

/-! # Cartier exactness -/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence AGp Function

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {t : R} (h : PB p t)

namespace PB

section
variable {k : Type} [CommRing k] {A : AGp (Sp k)} {s s' : k →+* R}
  {ι : Type} (b : A.TanBasis ι) (e : (fro p h.char).comp s = s')
  (J : A.TanAt s' →ₗ[R] A.TanAt s)

lemma inj : Injective (A.mapPt _ e) :=
  fun _ _ eq => pt.ext (h.fro_map_injective (congrArg (·.val) eq))

lemma exact_dlog : Exact (A.mapPt _ e) (h.dlog b e) := by
  intro a
  rw [dlog_apply, LinearEquiv.map_eq_zero_iff, dlogD_eq_zero_iff]
  constructor
  · intro ha
    obtain ⟨x,hx⟩ := h.fixed_desc _ ha
    have over : A.alg.π.pt x = Sp.pt s := by
      apply h.fro_map_injective
      dsimp only
      rw [← Scheme.pt.pt_map, hx, Sp.pt_map, e]
      exact a.property
    exact ⟨A.mkPt x over, pt.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact h.fixed_of_fro x.val

variable [Finite ι]

lemma C_eq_zero_iff (cross : h.Cross e J) (v : A.TanAt s') :
    h.C b J (b.coord s' v) = 0 ↔
      v = A.pAction p h.char _ _ (h.fixed e) v := by
  rw [C_coord, sub_eq_zero, ← (b.coord s').injective.eq_iff (a := v),
    b.pAction_formula, cross v, tanMapPt, b.coord_tanMap,
    funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [comp_apply, Pi.add_apply, comp_apply, comp_apply, h.δ_iterate, fro_apply,
    ← h.pow_injective.eq_iff (a := h.π _)]
  rw [add_comm, sub_add, eq_comm (a := b.coord s' v i), sub_eq_self, sub_eq_zero]

lemma C_dlog (cross : h.Cross e J) (a : A.atPt s') :
    h.C b J (h.dlog b e a) = 0 := by
  rw [dlog_apply, C_eq_zero_iff h b e J cross, pAction_dlogD]
  exact dlogD_congr h.δ_frobIter.symm _

variable [StrictHenselian R]

lemma exact_C (cross : h.Cross e J) [Smooth A.alg.π] :
    Exact (h.dlog b e) (h.C b J) := by
  intro y
  constructor
  · obtain ⟨v,rfl⟩ := (b.coord s').surjective y
    rw [C_eq_zero_iff h b e J cross]
    intro eq
    obtain ⟨a,rfl⟩ := h.integrate _ _ eq.symm
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact h.C_dlog b e J cross a

lemma surj : Surjective (h.C b J) := by
  intro y
  obtain ⟨x,rfl⟩ := lang h.char ((b.coord s).toLinearMap.comp
    (J.comp (b.coord s').symm.toLinearMap)) y
  have eq : h.π ∘ fro p h.char ∘ x = x := funext fun _ => h.π_fro _
  exact ⟨fro p h.char ∘ x, by rw [C_apply, eq]; rfl⟩

end

/-! Specialization to Gm over ℤ. -/

private abbrev sR : ℤ →+* R := Int.castRingHom _

lemma eR : (fro p h.char).comp sR = sR := Subsingleton.elim ..

def bℤ : (GmGroup ℤ).TanBasis Unit where
  coord {T} _ s := (gmTan (Sp.pt s)).trans (LinearEquiv.funUnique Unit T T).symm
  naturality φ _ v := funext fun _ => gmTan_tanMap φ _ v

private abbrev J : Module.End R ((GmGroup ℤ).TanAt (sR (R := R))) := LinearMap.id
private abbrev U := gmPt (Sp.pt (sR (R := R)))
private abbrev W := AddEquiv.funUnique Unit R

lemma crossR : h.Cross h.eR J := by
  intro v
  apply (gmTan _).injective
  rw [gmTan_rpower, tanMapPt, gmTan_tanMap, fro_apply]
  rfl

lemma mapU (x) : p • U x = U ((GmGroup ℤ).mapPt _ h.eR x) := by
  rw [mapPt, U, gmPt_map]
  exact Additive.toMul.injective (Units.ext (fro_apply p h.char _).symm)

lemma mapD (x) : h.dlog₁ (U x) = W (h.dlog bℤ h.eR x) :=
  (gmTan_dlogD (h.fixed h.eR) x).symm

lemma mapC (y) : h.C₁ (W y) = W (h.C bℤ J y) := by
  obtain ⟨v,rfl⟩ := (bℤ.coord sR).surjective y
  rw [C_coord]
  rfl

include h in
lemma inj₁ : Injective (fun a : Additive (Rˣ) => p • a) :=
  fun _ _ e => Additive.toMul.injective <| Units.ext <| h.pow_injective <|
    congrArg (fun a => (a.toMul : R)) e

lemma exact_dlog₁ : Exact (fun a => p • a) h.dlog₁ := by
  change Exact (nsmulAddMonoidHom p) h.dlog₁
  exact (Exact.iff_of_ladder_addEquiv U U W
    (by exact AddMonoidHom.ext h.mapU) (by exact AddMonoidHom.ext h.mapD)).mpr
      (h.exact_dlog bℤ h.eR)

lemma C₁_dlog₁ (a) : h.C₁ (h.dlog₁ a) = 0 := by
  obtain ⟨x,rfl⟩ := U.surjective a
  rw [mapD, mapC, h.C_dlog bℤ h.eR J h.crossR, map_zero]

lemma exact_C₁ [StrictHenselian R] : Exact h.dlog₁ h.C₁ := by
  have : Smooth (GmGroup ℤ).alg.π := inferInstanceAs (Smooth (Gm ℤ).π)
  exact (Exact.iff_of_ladder_addEquiv U W W
    (by exact AddMonoidHom.ext h.mapD) (by exact AddMonoidHom.ext h.mapC)).mpr
      (h.exact_C bℤ h.eR J h.crossR)

lemma surj₁ [StrictHenselian R] : Surjective h.C₁ := by
  intro x
  obtain ⟨y,rfl⟩ := W.surjective x
  obtain ⟨z,rfl⟩ := h.surj bℤ J y
  exact ⟨_,h.mapC z⟩

end PB

public instance : Cartier where
  injective h e := h.inj e
  exact_dlog h b e := h.exact_dlog b e
  C_dlog h b e J c := h.C_dlog b e J c
  exact_C h b e J c _ _ := h.exact_C b e J c
  surjective h b J _ := h.surj b J
  injective₁ := PB.inj₁
  exact_dlog₁ := PB.exact_dlog₁
  C₁_dlog₁ := PB.C₁_dlog₁
  exact_C₁ := PB.exact_C₁
  surjective₁ := PB.surj₁

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
