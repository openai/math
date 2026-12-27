module
public import OAI.NumberTheory.BirchSwinnertonDyer.Iso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Bridge

/-!
# The representation on the fiber of proper pushforward of the unit

It computes the Mathlib big-site cohomology (geometric fiber),
after extension of scalars to ℂ.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped BSDSpec.Abelian

namespace BSD.Moon.Box

open Land BSDSpec.Moon

variable {p : Nat.Primes} [Algebra ℚ_[p] ℂ] {X Y : Land}
  {k : Type} [Field k] [Countable k]

theorem Cart.computes {f : X ⟶ spec k} {A : Box (spec k)}
    {e : pull f A ⟶ U p X} (he : Cart f e) (v : (spec k).Inv p) (hf : Proper f)
    (s : Pin k) (h : Adic p A) (w : ℕ) :
    Computes f.scm w p (rho s h w) := by
  exact Screen.bridge he v hf s h w

variable {f : X ⟶ Y} {A : Box Y} {e : pull f A ⟶ U p X}

theorem Cart.fiber_computes (he : Cart f e) (v : Y.Inv p) (hf : Proper f)
    (x : spec k ⟶ Y) (s : Pin k) (h : Adic p (pull x A)) (w : ℕ) :
    Computes (pullback.snd f.scm x.scm) w p (rho s h w) := by
  let P := (spec k).over (pullback.snd f.scm x.scm)
  let a : P ⟶ X := arrow (pullback.fst f.scm x.scm)
  let b : P ⟶ spec k := arrow (pullback.snd f.scm x.scm)
  have sq : PB a b f x := PB.of_scm (by
    unfold a b
    rw [arrow_scm, arrow_scm]
    exact IsPullback.of_hasPullback _ _)
  have c := he.pbc v hf (primary_U p X) sq
  rw [← show b.scm = _ from arrow_scm _]
  exact c.computes (v.pull x) (hf.bc sq) s h w

omit [Algebra ℚ_[p] ℂ] in
private theorem K_cart (v : Y.Inv p) (hf : Proper f) :
    ∃ e : pull f (K! f (U p X)) ⟶ U p X, Cart f e :=
  ⟨_, (cartR f (U p X)).base₀ ((K_proper v hf).deg (primary_U _ _))⟩

theorem R_computes {f : X ⟶ spec k} (v : (spec k).Inv p) (hf : Proper f)
    (s : Pin k) (h : Adic p (R f (U p X))) (w : ℕ) :
    Computes f.scm w p (rho s h w) :=
  (cartR f (U p X)).computes v hf s h w

theorem R_fiber_computes (v : Y.Inv p) (hf : Proper f)
    (x : spec k ⟶ Y) (s : Pin k) (h : Adic p (pull x (R f (U p X)))) (w : ℕ) :
    Computes (pullback.snd f.scm x.scm) w p (rho s h w) :=
  (cartR f (U p X)).fiber_computes v hf x s h w

theorem K_computes {f : X ⟶ spec k} (v : (spec k).Inv p) (hf : Proper f)
    (s : Pin k) (h : Adic p (K! f (U p X))) (w : ℕ) :
    Computes f.scm w p (rho s h w) := by
  obtain ⟨_, c⟩ := K_cart v hf
  exact c.computes v hf s h w

theorem K_fiber_computes (v : Y.Inv p) (hf : Proper f)
    (x : spec k ⟶ Y) (s : Pin k) (h : Adic p (pull x (K! f (U p X)))) (w : ℕ) :
    Computes (pullback.snd f.scm x.scm) w p (rho s h w) := by
  obtain ⟨_, c⟩ := K_cart v hf
  exact c.fiber_computes v hf x s h w

end BSD.Moon.Box

namespace BSDSpec.Moon.Computes

open AlgebraicGeometry
open BSDSpec.Trace

variable {K L : Type} [Field K] [Field L] [Countable K] [Countable L]
  {w : ℕ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} [IsProper f]
  {V : Rho (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)}

open BSD.Moon Box Land

lemma baseChange_impl (h : Computes f w ℓ V) (hne : ringChar K ≠ ℓ.val)
    (i : K →+* L) (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (r : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →*
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
    (hj : ∀ x, j (algebraMap K _ x) = algebraMap L _ (i x))
    (hr : ∀ σ x, j (r σ x) = σ (j x)) :
    Computes (pullback.snd f (Spec.map (CommRingCat.ofHom i))) w ℓ (V.pull r) := by
  have v : (spec K).Inv ℓ := fun x =>
    (mem_invert_pt ℓ x).mp ((mem_invert_spec ℓ (𝟙 _) x.top).mpr hne)
  let S := (spec K).over f
  let g : S ⟶ spec K := arrow f
  have eq : g.scm = f := arrow_scm _
  have hg : Proper g := by rw [Proper, eq]; infer_instance
  have unit : Adic ℓ (U ℓ S) := ⟨unit_cofin ℓ, (lives_constant ..).lisse.strat⟩
  let a := unit.R_proper v hg
  have k := R_computes v hg (Pin.std K) a w
  rw [eq] at k
  have iso := rho_pull (Pin.std K) a w (Pin.std L) (specMap i) j
    (by rw [specMap_ring]; exact DFunLike.ext _ _ hj) r (fun σ x => (hr σ x).symm)
  rw [← eq, ← specMap_scm]
  exact (R_fiber_computes v hg (specMap i) _ (a.pull _) w).of_iso
    (iso.trans ((k.unique h).pull r))

end BSDSpec.Moon.Computes

end OAI.NumberTheory.BirchSwinnertonDyer
