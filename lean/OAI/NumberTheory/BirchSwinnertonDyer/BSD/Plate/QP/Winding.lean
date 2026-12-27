module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Difference
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GalRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl

/-!
# Endpoint differences

Evaluation of a relative class by two points in one fiber,
via a degree −1 morphism of diagrams. This reads the evaluation on a loop
when it lifts with given endpoints, so gives an invariant under Galois.
We use this to prove the cyclotomic action on the winding class
(see `gal_evalLoop` and `gal_gm_winding`).

The winding class on Gₘ evaluates to 1 on the positive loop. Galois
transport from σ to τ scales this class by the inverse of
`cycl A (swapGal σ τ)`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Plate
noncomputable section
public section

namespace QP

open Sing BSD.Common
open scoped Analytic

variable {A Ω R : Type} [CommRing A] [GalTag A] [Field Ω] [IsAlgClosed Ω] [CommRing R]

lemma bAtPt_gal (X : QP R) (r : R →+* Ω) (σ τ : Ω →+* ℂ)
    (x : X.space.pt r) (a : X.B (σ.comp r) A) :
    bAtPt (X.space.map τ rfl x) (X.gal A r σ τ a) =
      bAtPt (X.space.map σ rfl x) a := by
  let T := trivial Ω
  let f : T ⟶ X.bc r := T.const x
  have h := gal_B (.id Ω) σ τ A f a
  have : Nonempty (T.pt (τ.comp (.id Ω))) := ⟨()⟩
  apply bCnst_injective (T.pt (τ.comp (.id Ω))) A
  rw [← bPull_const, ← gal_bCnst T (.id Ω) σ τ A, ← bPull_const]
  exact h.symm

private def delta {T E X : QP R} {u : E ⟶ X} {s t : T ⟶ E}
    (h : s ≫ u = t ≫ u) (b : R →+* ℂ) (M : Type) [AddCommGroup M] :
    (u.relB b M).Hom (T.B b M) (-1) :=
  (Dia.difference h).ev ((Sing M).pre (ptFunctor b))

private lemma evalLoop_delta {T E X : QP R} {u : E ⟶ X} {s t : T ⟶ E}
    (h : s ≫ u = t ≫ u) (b : R →+* ℂ) (M : Type) [AddCommGroup M]
    (w : T.space.pt b) {x : X.space.pt b}
    (p : Path x x)
    (hp : ∃ q : Path (s.hom.app b w) (t.hom.app b w), ∀ i, u.hom.app b (q i) = p i)
    (a : u.relB b M) :
    evalLoop (.mk p) (bRelOut (u.cont b) M a) =
      bAtPt w (delta h b M a) :=
  without_expected_type Dia.evalLoop_difference_mk (M := M) (ptFunctor b) h w p hp a

private lemma gal_delta {T E X : QP R} {u : E ⟶ X} {s t : T ⟶ E}
    (h : s ≫ u = t ≫ u) (r : R →+* Ω) (σ τ : Ω →+* ℂ) (a : u.relB (σ.comp r) A) :
    T.gal A r σ τ (delta h (σ.comp r) A a) =
      delta h (τ.comp r) A (u.relGal A r σ τ a) :=
  without_expected_type Dia.gal_naturality r σ τ (Dia.difference h) A a

private lemma gal_evalLoop_aux {T E X : QP R} (u : E ⟶ X) (s t : T ⟶ E)
    (h : s ≫ u = t ≫ u) (r : R →+* Ω) (σ τ : Ω →+* ℂ)
    (w : T.space.pt r)
    {x : X.space.pt (σ.comp r)} {x' : X.space.pt (τ.comp r)}
    (p : Path x x) (p' : Path x' x')
    (hp : ∃ q : Path (s.hom.app _ (T.space.map σ rfl w)) (t.hom.app _ (T.space.map σ rfl w)),
      ∀ i, u.hom.app _ (q i) = p i)
    (hp' : ∃ q : Path (s.hom.app _ (T.space.map τ rfl w)) (t.hom.app _ (T.space.map τ rfl w)),
      ∀ i, u.hom.app _ (q i) = p' i)
    (a : X.B (σ.comp r) A) (ha : u.B (σ.comp r) A a = 0) :
    evalLoop (.mk p') (X.gal A r σ τ a) = evalLoop (.mk p) a := by
  obtain ⟨a,rfl⟩ : ∃ z, bRelOut (u.cont (σ.comp r)) A z = a :=
    ((pull (u.cont (σ.comp r)) A).fiber_les.middle a).mp ha
  rw [u.gal_bRelOut, evalLoop_delta h _ A _ p hp, evalLoop_delta h _ A _ p' hp',
    ← gal_delta, bAtPt_gal]

/-- Galois invariance of evaluation on loops related by common lifted endpoints.
The loops are represented by paths admitting lifts along `u`, starting at images of `y` and ending at images of `z`. -/
theorem gal_evalLoop
    {X E : QP R} (u : E ⟶ X)
    (r : R →+* Ω) (σ τ : Ω →+* ℂ)
    (y z : E.space.pt r)
    (e : u.hom.app r y = u.hom.app r z)
    {x : X.space.pt (σ.comp r)} {x' : X.space.pt (τ.comp r)}
    (p : Path x x) (p' : Path x' x')
    (hp : ∃ q : Path (E.space.map σ rfl y) (E.space.map σ rfl z),
      ∀ t, u.hom.app _ (q t) = p t)
    (hp' : ∃ q : Path (E.space.map τ rfl y) (E.space.map τ rfl z),
      ∀ t, u.hom.app _ (q t) = p' t)
    (a : X.B (σ.comp r) A) (ha : u.B (σ.comp r) A a = 0) :
    evalLoop (.mk p') (X.gal A r σ τ a) = evalLoop (.mk p) a := by
  let T := trivial Ω
  let s : T ⟶ E.bc r := T.const y
  let t : T ⟶ E.bc r := T.const z
  have h : s ≫ u.bc r = t ≫ u.bc r := by
    apply (X.bc r).trivialHomEquiv.injective
    change u.hom.app r (E.space.map (.id Ω) rfl y) =
      u.hom.app r (E.space.map (.id Ω) rfl z)
    rw [E.space.map_id, E.space.map_id, e]
  exact without_expected_type gal_evalLoop_aux (A := A) (u.bc r) s t h (.id Ω) σ τ ()
    p p' hp hp' a ha

/-! ## Multiplicative group -/

open Real

lemma gmPow_lift_turnPath (b : R →+* ℂ) (n : ℕ) [NeZero n] (k : ℤ)
    (s t : (gm R).space.pt b)
    (hs : s.toMul.val = 1)
    (ht : t.toMul.val = Complex.exp (k * (2 * π * Complex.I / n))) :
    ∃ q : Path s t, ∀ i, (gmPow R n).hom.app b (q i) = (gmMark b).turnPath k i := by
  let z := k * (2 * π * Complex.I / n)
  refine ⟨⟨⟨fun i ↦ gmExp b ((i:ℝ) * z), (continuous_gmExp b).comp' (by fun_prop)⟩, ?_, ?_⟩, ?_⟩
  · apply Additive.toMul.injective
    apply Units.ext
    change (gmExp b _).toMul.val = _
    simp [gmExp_val, hs]
  · apply Additive.toMul.injective
    apply Units.ext
    change (gmExp b _).toMul.val = _
    rw [gmExp_val, ht]
    simp [z]
  · intro i
    apply Additive.toMul.injective
    apply Units.ext
    let u : ℂˣ := (gmExp b ((i:ℝ) * z)).toMul
    change (u ^ (n:ℤ)).val = _
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    unfold u
    rw [gmExp_val, turnPath_val, ← Complex.exp_nat_mul]
    congr 1
    unfold z
    have : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp

private lemma exists_root (σ : Ω →+* ℂ) (n : ℕ) [NeZero n] :
    ∃ z : Ωˣ, z.val ^ n = 1 ∧ σ z = Complex.exp (2 * π * Complex.I / n) := by
  have := σ.charZero
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  have hn := NeZero.ne n
  obtain ⟨m,-,hm⟩ := (hw.map_of_injective σ.injective).eq_pow_of_pow_eq_one
    (Complex.isPrimitiveRoot_exp n hn).pow_eq_one
  refine ⟨Units.mk0 (w^m) (pow_ne_zero _ (hw.ne_zero hn)), ?_, ?_⟩
  · rw [Units.val_mk0, pow_right_comm, hw.pow_eq_one, one_pow]
  · rw [Units.val_mk0, map_pow, hm]

private lemma gal_evalLoop_gm (r : R →+* Ω) (σ τ : Ω →+* ℂ)
    (n : ℕ) [NeZero n]
    (a : (gm R).B (σ.comp r) A) (ha : (gmPow R n).B (σ.comp r) A a = 0) :
    (cycMod ℚ n (swapGal σ τ)).val.val •
      evalLoop (gmMark (τ.comp r)).loop ((gm R).gal A r σ τ a)
    = evalLoop (gmMark (σ.comp r)).loop a := by
  obtain ⟨z,hz,hs⟩ := exists_root σ n
  let k := (cycMod ℚ n (swapGal σ τ)).val.val
  let s := Additive.ofMul (1 : Ωˣ)
  let t := Additive.ofMul z
  rw [← natCast_zsmul, ← evalLoop_zpow, CircleMark.loop_zpow]
  refine gal_evalLoop (gmPow R n) r σ τ s t ?_
    ((gmMark (σ.comp r)).turnPath 1) _ ?_ ?_ a ha
  · apply Additive.toMul.injective
    change (1 : Ωˣ) ^ (n:ℤ) = z ^ (n:ℤ)
    rw [one_zpow, zpow_natCast]
    exact Units.ext hz.symm
  · refine gmPow_lift_turnPath _ _ _ _ _ (map_one σ) ?_
    change σ z = _
    rw [hs, Int.cast_one, one_mul]
  · refine gmPow_lift_turnPath _ _ (k:ℤ) _ _ (map_one τ) ?_
    change τ z = _
    rw [cycMod_swapGal σ τ hz, hs, Int.cast_natCast, Complex.exp_nat_mul]

variable (r : R →+* Ω) (σ τ : Ω →+* ℂ)

private def windingFactor (A : Type) [CommRing A] [GalTag A] : A :=
  evalLoop (gmMark (τ.comp r)).loop
    ((gm R).gal A r σ τ ((gmMark (σ.comp r)).winding A))

private lemma map_windingFactor {B : Type} [CommRing B] [GalTag B] (f : A →+* B) :
    f (windingFactor r σ τ A) = windingFactor r σ τ B := by
  change f.toAddMonoidHom (evalLoop _ _) = _
  erw [← evalLoop_bCoeff, bCoeff_gal (gm R) r σ τ f,
    CircleMark.bCoeff_winding _ f]
  rfl

private lemma windingFactor_zmod (n : ℕ) [NeZero n] :
    windingFactor r σ τ (ZMod n) = ((cycl (ZMod n) (swapGal σ τ))⁻¹).val := by
  rw [cycl_zmod]
  apply (Units.mul_right_inj _).mp
  rw [Units.mul_inv]
  rw [← CircleMark.evalLoop_winding (gmMark (σ.comp r)),
    ← gal_evalLoop_gm r σ τ n, nsmul_eq_mul, ZMod.natCast_zmod_val]
  · rfl
  · refine (bPull_gmPow_winding (A := ZMod n) _ _).trans ?_
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod n),
      ZMod.natCast_self, zero_smul]

private lemma windingFactor_z (p : ℕ) [Fact p.Prime] :
    windingFactor r σ τ ℤ_[p] = ((cycl ℤ_[p] (swapGal σ τ))⁻¹).val := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_windingFactor, map_cycl_inv, windingFactor_zmod]

private lemma windingFactor_eq (B : Type) [CommRing B] [t : GalTag B] :
    windingFactor r σ τ B = ((cycl B (swapGal σ τ))⁻¹).val := by
  cases t with
  | fin =>
    rename_i B _ _
    have := neZero_ringChar B
    let f := ZMod.castHom (dvd_refl (ringChar B)) B
    rw [← map_windingFactor r σ τ f, windingFactor_zmod, map_cycl_inv]
  | z p => exact windingFactor_z ..
  | q p =>
    rw [← map_windingFactor r σ τ (algebraMap ℤ_[p] ℚ_[p]), windingFactor_z, map_cycl_inv]

/-- The positive winding class is Tate (−1). -/
theorem gal_gm_winding (A : Type) [CommRing A] [GalTag A] :
    (gm R).gal A r σ τ ((gmMark (σ.comp r)).winding A) =
      ((cycl A (swapGal σ τ))⁻¹).val • (gmMark (τ.comp r)).winding A := by
  rw [← windingFactor_eq r σ τ]
  exact ((gmMark _).evalLoop_smul_winding
    (((gm R).gal A r σ τ).deg₀ (CircleMark.deg_winding _))).symm

omit [GalTag A] in
private lemma close_winding (b c : R →+* Qbar) (h : (gm R).Close b c) (e : b = c) :
    h.hom.B qbarComplex.toRingHom A ((gmMark (arch c)).winding A) =
      (gmMark (arch b)).winding A := by
  subst c
  rw [h.hom_refl, Hom.B_id]
  rfl

theorem gact_gm_winding (b : R →+* Qbar) (A : Type) [CommRing A] [GalTag A]
    {g : GalAbs ℚ} (hg : g ∈ fixer b) :
    (gm R).gact b A g ((gmMark (arch b)).winding A) =
      ((cycl A g)⁻¹).val • (gmMark (arch b)).winding A := by
  have e : drift g b = b := hg
  have h : (gm R).Close b (drift g b) := by rw [e]; exact .refl ..
  rw [gact_eq _ _ _ h]
  erw [gal_gm_winding b qbarComplex.toRingHom (qbarComplex.toRingHom.comp g.toAlgHom.toRingHom) A,
    swapGal_qbar, (h.hom.B_linear _ A A), close_winding b _ h e.symm]
  rfl

theorem eventually_gact_gm_winding (b : R →+* Qbar) :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A],
      (gm R).gact b A g ((gmMark (arch b)).winding A) =
        ((cycl A g)⁻¹).val • (gmMark (arch b)).winding A := by
  filter_upwards [eventually_gact_bc (gm ℤ) (Int.castRingHom R) b] with g hg A _ _
  erw [hg A]
  exact gact_gm_winding _ A (by exact Subsingleton.elim ..)

end QP

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
