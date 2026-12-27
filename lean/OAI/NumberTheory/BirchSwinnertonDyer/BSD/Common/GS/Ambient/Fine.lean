module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Along
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRExpansion


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open P4 Pool Log Hodge Module

variable {C : Context} (P : Pool C)
    {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    (τ : K →ₐ[ℚ] M) (j : M →ₐ[ℚ] AlgebraicClosure ℚ)
    {G : GS K} (a : Ambient ℚ G)

section Fields
variable {L : Type} [Field L]

private def onward {d : ℚ →+* M} (f : G.bc τ.toRingHom ⟶ a.Y.bc d) (t : M →+* L)
    {u : ℚ →+* L} (e : t.comp d = u) :
    (G.bc τ.toRingHom).bc t ⟶ a.Y.bc u :=
  e ▸ (f.bc t : (G.bc τ.toRingHom).bc t ⟶ a.Y.bc (t.comp d))

private lemma onward_enter {d} (h : τ.toRingHom.comp (algebraMap ℚ K) = d)
    (t : M →+* L) {u} (e : t.comp d = u)
    (h' : (t.comp τ.toRingHom).comp (algebraMap ℚ K) = u) :
    onward τ a (a.uConj _ h) t e = a.uConj _ h' := by
  subst d u
  rfl

lemma enter_enlarge [Algebra ℚ L] (σ : M →ₐ[ℚ] L) :
    (a.enlarge τ).enter σ = a.enter (σ.comp τ) :=
  onward_enter τ a τ.comp_algebraMap σ.toRingHom σ.comp_algebraMap (σ.comp τ).comp_algebraMap

end Fields

private lemma geoD_id (V : GS ℚ) [V.IsSplitSemiAV] :
    geoD P j (𝟙 _ : V.HomOver V M) = 𝟙 _ := by
  change geoD P j ((𝟙 V : V ⟶ V).baseChange M) = _
  rw [geoD_base, NatHom.id_cof]
  exact P.funD.map_id _

private lemma triangle {D : Type*} [Category* D]
    {A B C H V : D} {x : A ⟶ B} {y : B ⟶ C} {z : A ⟶ H} {w : C ⟶ H}
    {i : A ⟶ V} {q : B ⟶ V} {s : C ⟶ V} {r : H ⟶ V} [Mono r]
    (hx : x ≫ q = i) (hy : y ≫ s = q) (hz : z ≫ r = i) (hw : w ≫ r = s) :
    x ≫ y ≫ w = z := by rw [← cancel_mono r, Category.assoc, Category.assoc, hw, hy, hx, hz]

/-- Compare extension directly and in two steps, staying in the
base change of one ambient. Together with `join_walk` this gives
coherence for any changes of presentation. -/
lemma join_tower [G.IsSplitSemiAV] {N : Type} [Field N] [NumberField N]
    (σ : M →ₐ[ℚ] N) (i : N →ₐ[ℚ] AlgebraicClosure ℚ) :
    (a.joinD P τ (i.comp σ)).hom ≫
      ((a.enlarge τ).joinD P σ i).hom ≫
      ((a.enlarge τ).enlarge σ).walkD (a.enlarge (σ.comp τ)) P i (𝟙 _) =
      (a.joinD P (σ.comp τ) i).hom := by
  have k : ((a.enlarge τ).enlarge σ).u ≫ 𝟙 _ =
      𝟙 _ ≫ (a.enlarge (σ.comp τ)).u := enter_enlarge τ a σ
  refine triangle (a.joinD_i P τ (i.comp σ)) ((a.enlarge τ).joinD_i P σ i)
    (a.joinD_i P (σ.comp τ) i) ?_
  exact (walkD_lift _ _ _ _ k).trans (by rw [geoD_id, Category.comp_id])

namespace Playback

variable {P j τ} {L : Type} [Field L] [Algebra ℚ L]
    {D : Type*} [Category* D] [Preadditive D]
    {S : Sound L} {F : Raw C.R.W.AQ ⥤ D}
    (r : Playback P (j.comp τ) S F) (s : Playback P j S F)

/-- Local labels refine over a field enlargement (common realization).
In particular project input to σ-component to go from a column for σ ∘ τ to one for σ. -/
structure Refine : Prop where
  scalars (σ : M →ₐ[ℚ] L) (x) :
    (s.tone σ).scalar 1 ≫ (r.tone (σ.comp τ)).scalar x = (s.tone σ).scalar x
  start (V : GS ℚ) [V.IsSplitSemiAV] (σ : M →ₐ[ℚ] L) (x) :
    (s.tone σ).scalar 1 ≫ (r.input V (σ.comp τ)).col x = (s.input V σ).col x

variable {r s}

lemma Refine.bell [F.Additive] [G.IsSplitSemiAV] (h : Refine r s) (σ : M →ₐ[ℚ] L) (x) :
    (s.tone σ).scalar 1 ≫ (r.bell a (σ.comp τ)).col x ≫
      F.map (a.joinD P τ j).hom.rational =
      (s.bell (a.enlarge τ) σ).col x := by
  refine (cancel_mono (kernelObj (a.enlarge τ) P j F).i).mp ?_
  change _ ≫ F.map ((a.enlarge τ).dKer P j).i.rational = _
  rw [Category.assoc, Category.assoc, ← F.map_comp, ← rat_comp,
    joinD_i, bell_i, h.start]
  erw [bell_i, enter_enlarge]
  rfl

end Playback

private lemma finer_basis {D : Type*} [Category* D] [Preadditive D]
    {L : Type*} [Field L] {R T : D} (r s : Timbre L R)
    (h : ∀ x, s.scalar 1 ≫ r.scalar x = s.scalar x)
    {V : Type*} [AddCommGroup V] [Module L V] {ι : Type*} [Fintype ι]
    (b : Basis ι L V) (f : ι → (R ⟶ T)) (x) :
    s.scalar 1 ≫ (Inlet.basis b r f).col x = (Inlet.basis b s f).col x := by
  rw [Inlet.basis_col, Inlet.basis_col, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, h]

lemma prism_refine (σ : M →ₐ[ℚ] ℂ) (x) :
    (prism P j σ).scalar 1 ≫ (prism P (j.comp τ) (σ.comp τ)).scalar x =
      (prism P j σ).scalar x := by
  refine (prism_theta P j σ 1 (light (j.comp τ) (σ.comp τ) x) x ?_).trans (by rw [one_mul])
  intro γ e
  subst σ; rw [light_apply, ite_eq_left]; rfl

lemma complex_refine : (complex P (j.comp τ)).Refine (complex P j) where
  scalars := prism_refine P τ j
  start _ _ σ := finer_basis _ _ (prism_refine P τ j σ) _ _

variable {p : Nat.Primes} (L : Base p)

private lemma trace_one (s : K →ₐ[ℚ] L) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) :
    ∑ i, s (b i) * s (b.traceDual i) = 1 := by
  classical
  let e := IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)
  apply e.injective
  simp only [map_sum, map_mul, map_one]
  exact (Coeff.GeoMap.traceDual_sum b (e.comp s) (e.comp s)).trans (ite_eq_left rfl)

lemma frost_refine (σ : M →ₐ[ℚ] L) (x) :
    (frost L P j σ).scalar 1 ≫ (frost L P (j.comp τ) (σ.comp τ)).scalar x =
      (frost L P j σ).scalar x := by
  let c := (color P (j.comp τ)).push (readF L C)
  have u (k : K) :
      (frost L P j σ).scalar 1 ≫ c.scalar k =
        σ.comp τ k • (frost L P j σ).scalar 1 := by
    refine (frost_scale L P j σ 1 (τ k)).trans ?_
    rw [one_mul, frost_scalar]; rfl
  let b := finBasis ℚ K
  change _ ≫ (x • c.flash (σ.comp τ) b) = _
  simp only [Timbre.flash, Linear.comp_smul, Preadditive.comp_sum, u]
  simp_rw [smul_smul]
  rw [← Finset.sum_smul, trace_one, one_smul, ← frost_scalar]

lemma ice_refine : (ice L P (j.comp τ)).Refine (ice L P j) where
  scalars := frost_refine P τ j L
  start _ _ σ := finer_basis _ _ (frost_refine P τ j L σ) _ _

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
