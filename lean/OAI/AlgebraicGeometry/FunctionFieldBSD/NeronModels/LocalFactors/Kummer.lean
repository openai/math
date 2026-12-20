module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalPoly
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Dual
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Galois
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.PicCoord

/-!
# Local H¹ (twisted) is the rational Tate module

By Kummer, Pic torsion, and self-duality up to isogeny. We record
the equivariance for inertia and geometric Frobenius.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

variable (K Kv : Type) [Field K] [Field Kv] [Algebra K Kv]

abbrev rootPt : (Sp K).pt (AlgebraicClosure Kv) :=
  Sp.pt (algebraMap _ _)

variable {K Kv}

lemma root_stable (σ : Gal Kv) : (rootPt K Kv).map σ = rootPt K Kv := by
  change (Sp.pt _).map _ = _
  rw [Sp.pt_map]
  exact congrArg _ (RingHom.ext (σ.restrictScalars K).commutes)

lemma tate_square {S : Scheme} (G : AGp S)
    {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {s : S.pt A} {t : S.pt B} {u : S.pt C} {v : S.pt D}
    {i : A →+* B} {j : A →+* C} {k : B →+* D} {l : C →+* D}
    {hi : s.map i = t} {hj : s.map j = u} {hk : t.map k = v} {hl : u.map l = v}
    {ℓ : ℕ} [Fact ℓ.Prime] (w : k.comp i = l.comp j) (x : Tate.V (G.pt s) ℓ) :
    Tate.map ℓ (G.map _ hk) (Tate.map ℓ (G.map _ hi) x) =
      Tate.map ℓ (G.map _ hl) (Tate.map ℓ (G.map _ hj) x) := by
  refine Tate.map_comm _ (fun y => ?_) x
  rw [AGp.map_map, AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr w) _

private abbrev barPt (K Kv : Type) [Field K] [Field Kv] [Algebra K Kv] :
    (Sp K).pt (bar K Kv) := Sp.pt (algebraMap _ _)

private lemma bar_stable (σ : Gal Kv) : (barPt K Kv).map (onBar K σ) = barPt K Kv := by
  unfold barPt
  rw [Sp.pt_map]
  exact congrArg _ (RingHom.ext (onBar K σ).commutes)

variable (Kv) [AGp.DualTheory] {A : AGp (Sp K)} (ℓ : ℕ) [Fact ℓ.Prime]

private lemma kummer_bar (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    ∃ e : Tate.V (A.pt (barPt K Kv)) ℓ ≃ₗ[ℚ_[ℓ]] H A Kv ℓ,
      ∀ q (σ : Gal Kv), geomFrob q σ → ∀ x,
        act A ℓ σ (e x) = q • e (Tate.map ℓ (A.map _ (bar_stable σ)) x) := by
  have := a.proper
  have : IsAlgClosed (bar K Kv) := IsAlgClosure.isAlgClosed K
  have hn : (ℓ : bar K Kv) ≠ 0 := by
    rw [← map_natCast (algebraMap K _)]
    exact (map_ne_zero _).mpr hℓ
  obtain ⟨z⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtBasis.nonempty hn
  let s := barPt K Kv
  let p := pullback.snd A.alg.π (Sp.map (algebraMap K (bar K Kv)))
  let e := Mu.picEquiv z p
  obtain ⟨t, ht⟩ := exists_tate_pic (s := s) ℓ (A.cart _) a
  change _ ≃ₗ[ℚ_[ℓ]] Tate.V (pullback A.alg.π (Sp.map (algebraMap K (bar K Kv)))).Pic ℓ at t
  refine ⟨t.trans e.symm, ?_⟩
  intro q σ hσ x
  have w : semi A σ ≫ p = p ≫ Sp.map (onBar K σ) := by
    unfold p semi pullback.map
    exact pullback.lift_snd ..
  have u : semi A σ ≫ (A.cart s.hom).alg.hom = (A.cart s.hom).alg.hom := by
    rw [AGp.cart_alg]
    change semi A σ ≫ pullback.fst _ _ = pullback.fst _ _
    unfold semi pullback.map
    exact (pullback.lift_fst ..).trans (Category.comp_id _)
  have r (n : ℕ) (z : bar K Kv) (hz : z^ℓ^n = 1) : (onBar K σ z)^q = z^1 := by
    rw [pow_one]
    apply Subtype.ext
    exact hσ z.val ⟨_, pow_pos (Fact.out : ℓ.Prime).pos n, congrArg Subtype.val hz⟩
  apply e.injective
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, map_nsmul, e.apply_symm_apply]
  have hw := Mu.picEquiv_semilinear z (onBar K σ) q 1 r (semi A σ) w (e.symm (t x))
  rw [one_smul, show Mu.picEquiv z p = e from rfl, e.apply_symm_apply] at hw
  exact hw.trans (congrArg _ (ht _ (bar_stable σ) (semi A σ) w u x))

/-- Kummer and self-duality, with twist given in the equivariance. -/
lemma kummer (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    ∃ e : Tate.V (A.pt (rootPt K Kv)) ℓ ≃ₗ[ℚ_[ℓ]] H A Kv ℓ,
      ∀ q (σ : Gal Kv), geomFrob q σ → ∀ x,
        act A ℓ σ (e x) = q • e (Tate.map ℓ (A.map _ (root_stable σ)) x) := by
  obtain ⟨e, he⟩ := kummer_bar Kv ℓ a hℓ
  have : IsAlgClosed (bar K Kv) := IsAlgClosure.isAlgClosed K
  have w : (barPt K Kv).map (algebraMap _ _) = rootPt K Kv := by
    rw [barPt, Sp.pt_map]
    rfl
  let t := LinearEquiv.ofBijective _ (changeClosure w a.toGood hℓ)
  refine ⟨t.symm.trans e, ?_⟩
  intro q σ hσ x
  obtain ⟨x, rfl⟩ := t.surjective x
  have comm : Tate.map ℓ (A.map _ (root_stable σ)) (t x) =
      t (Tate.map ℓ (A.map _ (bar_stable σ)) x) :=
    tate_square A (hi := w) (hl := w) (RingHom.ext fun _ => rfl) x
  rw [comm, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    t.symm_apply_apply, t.symm_apply_apply]
  exact he q σ hσ x

lemma finiteH (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    Module.Finite ℚ_[ℓ] (H A Kv ℓ) := by
  have := ab_finite (rootPt K Kv) ℓ a
  exact Module.Finite.equiv (kummer Kv ℓ a hℓ).choose

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
