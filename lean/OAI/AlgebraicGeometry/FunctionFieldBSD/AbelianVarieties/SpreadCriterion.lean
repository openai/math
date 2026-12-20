module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.WeilCriterion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualConsequences
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Killed
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Quasi
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division

/-!
# Testing duality via prime-torsion

Compare with the actual dual. In equal dimensions it is enough that
the comparison kernel have no prime-torsion: in positive characteristic
this forces the kernel proper étale, hence finite, hence trivial.
-/

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {k : Type} [Field k] {X Y : AGp (Sp k)}

public lemma AbVar.iso_of_no_torsion (hx : X.AbVar) (hy : Y.AbVar)
    (dim : Y.dim ≤ X.dim) (f : X ⟶ Y) (p : ℕ) (hp : p.Prime) (hz : (p : k) = 0)
    (test : ∀ ℓ : ℕ, ℓ.Prime → ∀ {R : Type} [CommRing R] [IsNoetherianRing R]
      {s : Sp R ⟶ Sp k} (x : Sec X s), ℓ • x = 0 → Sec.map f x = 0 → x = 0) :
    IsIso f := by
  have m (ℓ : ℕ) (h : ℓ.Prime) : Mono (ℓ • 𝟙 (kernel f)) := by
    apply Preadditive.mono_of_cancel_zero
    intro T g hg
    rw [← cancel_mono (kernel.ι f), zero_comp]
    refine alg_injective (SFT.Hom.ext (Scheme.Hom.ext_ptOs _ _ (fun t => ?_)))
    have := LocallyOfFiniteType.isLocallyNoetherian T.alg.π
    have : IsNoetherianRing (T.alg.X.Os t) := inferInstanceAs (IsNoetherianRing (T.alg.X.presheaf.stalk t))
    let z : Sec T ((T.alg.X.ptOs t).hom ≫ T.alg.π) := ⟨_, rfl⟩
    refine Scheme.pt.ext (congrArg Sec.hom
      ((test ℓ h (Sec.map (g ≫ kernel.ι f) z) ?_ ?_).trans (Sec.map_zeroHom z).symm))
    · rw [Preadditive.comp_nsmul, Category.comp_id] at hg
      rw [← Sec.map_nsmulHom, ← Preadditive.nsmul_comp, hg, zero_comp, Sec.map_zeroHom]
    · rw [← Sec.map_comp, Category.assoc, kernel.condition, comp_zero, Sec.map_zeroHom]
  have := m p hp
  have := etale_of_mono_char (kernel f) p hz
  have := (isKernel_ι f).closed
  have := hx.proper
  have : IsProper (kernel f).alg.π := by rw [← (kernel.ι f).alg.over]; infer_instance
  have := etale_to_locallyQuasiFinite (kernel f).alg.π
  have fin := IsFinite.of_isProper_of_locallyQuasiFinite (kernel f).alg.π
  obtain ⟨n, hn, e⟩ := (kernel f).killed
  have : Mono (n • 𝟙 (kernel f)) := by
    clear e
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => rw [one_smul]; infer_instance
    | prime => exact m _ ‹_›
    | mul a b u v =>
      have := u (left_ne_zero_of_mul hn)
      have := v (right_ne_zero_of_mul hn)
      rw [mul_smul, ← Category.id_comp (b • _), ← Preadditive.nsmul_comp]
      infer_instance
  have z : 𝟙 (kernel f) = 0 := by rw [← cancel_mono (n • 𝟙 _), e, comp_zero, comp_zero]
  obtain ⟨_,_,_⟩ := hx.isogeny_of_finite hy.toGood f (hx.finite_of_kernel f fin) dim
  obtain ⟨g,hg⟩ := f.factor_quot (𝟙 _) (by rw [← Category.id_comp (kernel.ι f), z]; simp)
  have := f.epi_of_fpqc
  exact ⟨g, hg, by rw [← cancel_epi f, ← Category.assoc, hg, Category.id_comp, Category.comp_id]⟩

variable {S : Scheme.{0}} {A D : AGp S} {P : Bi A D} {u : Sp k ⟶ S}

public lemma IsBi.dual_of_torsion [DualTheory]
    (hA : A.AbVar) (hD : D.AbVar) (h : IsBi A D P)
    (a : Cart u X A) (d : Cart u Y D) (dim : X.dim ≤ Y.dim)
    (p : ℕ) (hp : p.Prime) (hz : (p : k) = 0)
    (test : ∀ ℓ : ℕ, ℓ.Prime →
      (P.pull (𝟙 _) (kernel.ι (ℓ • 𝟙 D))).FaithfulAt u) :
    IsDual X Y (P.base a d) := by
  have y := hD.of_cart d
  obtain ⟨Z,Q,q⟩ := DualTheory.exists_dual (hA.of_cart a)
  obtain ⟨f,hf,-⟩ := q.universal y _ (h.base a d)
  rw [← hf, q.pull_iff y]
  apply y.iso_of_no_torsion q.right (q.dim.le.trans dim) f p hp hz
  intro ℓ hl R _ _ s x hx w
  have row : (P.base a d).SameRow x 0 := by
    rw [← hf, Q.sameRow_pull_right,w,map_zero]
    intro; intros; rfl
  rw [P.sameRow_base a d rfl] at row
  apply (Sec.cart d rfl).injective
  obtain ⟨z,hz'⟩ := ((isKernel_ι (ℓ • 𝟙 D)).exact_sec (Sec.cart d rfl x)).mp
    (by rw [Sec.map_nsmulHom,Sec.map_id,← map_nsmul,hx,map_zero])
  rw [map_zero, ← hz'] at row ⊢
  rw [test ℓ hl s z 0, map_zero]
  rwa [P.sameRow_pull_right, map_zero]

end OAI.NumberTheory.Transcendence.AGp
