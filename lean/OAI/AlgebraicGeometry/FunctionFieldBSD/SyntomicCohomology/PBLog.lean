module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dlog
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomTan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Fro

/-!
# Logarithmic and Cartier maps in coordinates

Let R be a characteristic p ring with unit p-basis element t.
Let s : k → R, and s' : k → R its Frobenius translate.
For a commutative group A over k we define

* dlog : A(s') → Lie(s') (logarithmic derivative), with respect
  to the Euler derivation of t;
* given an R-linear J : Lie(s') → Lie(s), C := π−J on Lie(s'),
  where π extracts the root constant coefficient.

We use given Lie coordinates (both for dlog and for C).
We also give the analogous scalar definitions for the unit group,
taking J = id.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

variable {p : ℕ} [Fact p.Prime] {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
    {A : AGp (Sp k)} {s s' : k →+* R} {u u' : k →+* S}
    {t : R} {t' : S} (h : PB p t) (h' : PB p t')
    {ι : Type} (b : A.TanBasis ι)
    (e : (fro p h.char).comp s = s')
    (J : A.TanAt s' →ₗ[R] A.TanAt s)

@[simp] lemma δ_fro (x : R) : h.δ (fro p h.char x) = 0 := by rw [fro_apply, h.δ_pow]
@[simp] lemma π_fro (x : R) : h.π (fro p h.char x) = x := by rw [fro_apply, h.π_pow]

lemma fro_injective : Injective (fro p h.char) :=
  LeftInverse.injective (g := h.π) h.π_fro

include e in
lemma fixed : h.δ.Fixed (Sp.pt s') := by
  subst s'
  exact (Derivation.fixed_sp _).mpr (fun x => h.δ_fro (s x))

def dlog : A.atPt s' →+ (ι → R) :=
  (b.coord s').toLinearMap.toAddMonoidHom.comp (A.dlogD _ _ (h.fixed e))

lemma dlog_apply (a : A.atPt s') :
    h.dlog b e a = b.coord s' (A.dlogD _ _ (h.fixed e) a) := rfl

def C : (ι → R) →+ (ι → R) :=
  h.π.compLeft ι - ((b.coord s).toLinearMap.comp
    (J.comp (b.coord s').symm.toLinearMap)).toAddMonoidHom

lemma C_apply (y : ι → R) :
    h.C b J y = h.π ∘ y - b.coord s (J ((b.coord s').symm y)) := rfl

lemma C_coord (v : A.TanAt s') :
    h.C b J (b.coord s' v) = h.π ∘ b.coord s' v - b.coord s (J v) := by
  rw [C_apply, LinearEquiv.symm_apply_apply]

lemma dlog_map (f : R →+* S) (ht : f t = t')
    (e' : (fro p h'.char).comp u = u') (hs : f.comp s' = u') (a : A.atPt s') :
    h'.dlog b e' (A.mapPt f hs a) = f ∘ h.dlog b e a := by
  rw [dlog_apply, dlog_apply, AGp.mapPt, AGp.dlogD_map _ _ (h.fixed e) _ (h.δ_map _ h' ht),
      b.coord_tanMap]

lemma C_map (J' : A.TanAt u' →ₗ[S] A.TanAt u)
    (f : R →+* S) (ht : f t = t')
    (hs : f.comp s = u) (hs' : f.comp s' = u')
    (comm : ∀ v, J' (A.tanMapPt f hs' v) = A.tanMapPt f hs (J v))
    (y : ι → R) :
    h'.C b J' (f ∘ y) = f ∘ h.C b J y := by
  obtain ⟨v,rfl⟩ := (b.coord s').surjective y
  have map : f ∘ b.coord s' v = b.coord u' (A.tanMapPt f hs' v) :=
    (b.naturality f hs' v).symm
  rw [map, C_coord, C_coord, comm]
  unfold AGp.tanMapPt
  rw [b.coord_tanMap, b.coord_tanMap]
  ext
  simp [h.π_map f h' ht]

def dlog₁ : Additive (Rˣ) →+ R where
  toFun a := (a.toMul⁻¹ : Rˣ) * h.δ a.toMul
  map_zero' := by simp
  map_add' a b := by
    simp only [toMul_add, Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul, mul_add]
    rw [add_comm]
    congr 1
    · rw [mul_comm _ (↑(a.toMul⁻¹) : R), mul_assoc, Units.inv_mul_cancel_left]
    · rw [mul_assoc, Units.inv_mul_cancel_left]

lemma dlog₁_apply (a : Additive (Rˣ)) :
    h.dlog₁ a = (a.toMul⁻¹ : Rˣ) * h.δ a.toMul := rfl

def C₁ : R →+ R := h.π - .id _

lemma C₁_apply (x : R) : h.C₁ x = h.π x - x := rfl

lemma dlog₁_map (f : R →+* S) (ht : f t = t') (a : Additive (Rˣ)) :
    h'.dlog₁ ((Units.map f.toMonoidHom).toAdditive a) = f (h.dlog₁ a) := by
  rw [dlog₁_apply, dlog₁_apply, map_mul, ← h.δ_map f h' ht]
  rfl

lemma C₁_map (f : R →+* S) (ht : f t = t') (x : R) :
    h'.C₁ (f x) = f (h.C₁ x) := by rw [C₁_apply, C₁_apply, map_sub, h.π_map f h' ht]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
