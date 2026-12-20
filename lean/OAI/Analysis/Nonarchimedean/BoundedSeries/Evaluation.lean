module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.Basic
public import OAI.Analysis.Nonarchimedean.MvBoundedSeries.Evaluation
public import OAI.Analysis.Nonarchimedean.Tate.Basic

/-!
# Restriction and evaluation on the open unit disc

We embed the unit Tate algebra in the bounded series, restrict to smaller
closed discs, and evaluate at points of norm less than one.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

/-! ## Restriction -/

section

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

open Filter
open scoped Topology

abbrev ofTate : Tate R 1 →+*₁ BoundedSeries R := MvBoundedSeries.ofTate

@[simp] theorem toPowerSeries_ofTate (f : Tate R 1) :
    toPowerSeries (ofTate f) = Tate.toPowerSeries f := rfl

@[simp] theorem coeff_ofTate (f : Tate R 1) (n) :
    coeff n (ofTate f) = Tate.coeff n f := rfl

@[simp] theorem ofTate_monomial (n) (a : R) :
    ofTate (Tate.monomial n a) = monomial n a := rfl

@[simp] theorem ofTate_X :
    ofTate (R := R) Tate.X = X := rfl

variable {t : Radius} (ht : t < 1)

abbrev restrict : BoundedSeries R →+*₁ Tate R t := MvBoundedSeries.restrict fun _ => ht

@[simp] theorem toPowerSeries_restrict (f : BoundedSeries R) :
    Tate.toPowerSeries (restrict ht f) = toPowerSeries f := rfl

@[simp] theorem coeff_restrict (f : BoundedSeries R) (n) :
    Tate.coeff n (restrict ht f) = coeff n f := rfl

@[simp] theorem restrict_monomial (n) (a : R) :
    restrict ht (monomial n a) = Tate.monomial n a := rfl

@[simp] theorem restrict_X : restrict (R := R) ht X = Tate.X := rfl

end

/-! ## Evaluation -/

section

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem hom_ext {f g : BoundedSeries R →+*₁ S}
    (hf : ‖f X‖ < 1)
    (hC : ∀ a, f (C a) = g (C a))
    (hX : f X = g X) : f = g :=
  MvBoundedSeries.hom_ext (fun _ => hf) hC (fun _ => hX)

variable [CompleteSpace S] (φ : R →+*₁ S) (x : S) (hx : ‖x‖ < 1)

/-- Map coefficients by `φ` and evaluate the resulting series at `x`. -/
def eval₂ : BoundedSeries R →+*₁ S :=
  MvBoundedSeries.eval₂ φ (fun _ => x) (fun _ => hx)

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  MvBoundedSeries.eval₂_C ..

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C ..

@[simp] theorem eval₂_X : eval₂ φ x hx X = x := MvBoundedSeries.eval₂_X ..

theorem eval₂_comp_restrict {r : Radius} (hr : r < 1) (h : ‖x‖ ≤ r) :
    (Tate.eval₂ φ x h).comp (restrict hr) = eval₂ φ x (h.trans_lt hr) :=
  MvBoundedSeries.eval₂_comp_restrict ..

theorem eval₂_comp_ofTate :
    (eval₂ φ x hx).comp ofTate = Tate.eval₂ φ x hx.le :=
  MvBoundedSeries.eval₂_comp_ofTate ..

@[simp] theorem eval₂_ofTate (f : Tate R 1) :
    eval₂ φ x hx (ofTate f) = Tate.eval₂ φ x hx.le f :=
  DFunLike.congr_fun (eval₂_comp_ofTate φ x hx) f

theorem eval₂_monomial (n : ℕ) (a : R) :
    eval₂ φ x hx (monomial n a) = φ a * x ^ n := by
  rw [← ofTate_monomial, eval₂_ofTate, Tate.eval₂_monomial]

theorem hasSum_eval₂ (f : BoundedSeries R) :
    HasSum (fun n => φ (coeff n f) * x ^ n) (eval₂ φ x hx f) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one (fun _ : Unit => hx)
  rw [← eval₂_comp_restrict φ x ht (ht' ()), ContractiveHom.comp_apply]
  simpa only [coeff_restrict] using Tate.hasSum_eval₂ φ x (ht' ()) (restrict ht f)

theorem comp_eval₂ [CompleteSpace T] (ψ : S →+*₁ T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (ψ x) ((ψ.norm_le _).trans_lt hx) :=
  MvBoundedSeries.comp_eval₂ ..

theorem eval₂_comp_map (ψ : T →+*₁ R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx :=
  MvBoundedSeries.eval₂_comp_map ..

@[simp] theorem eval₂_zero (h) :
    eval₂ φ 0 h = φ.comp constantCoeff :=
  MvBoundedSeries.eval₂_zero ..

end

end OAI.Analysis.Nonarchimedean.BoundedSeries
