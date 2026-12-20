module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Special
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LocalSetup
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.API
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Count
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Residue
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FinitePt
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth

/-!
# All-places local factors

Putting the special-fiber model and finite-field polynomial formula
together.
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

variable {B : Base} {A : AGp (Sp B.K)} {v : B.V}

attribute [local instance] locAlg

private lemma unique {P Q} (h : IsLocalPoly A v.K v.q P)
    (h' : IsLocalPoly A v.K v.q Q) : P = Q := by
  obtain ⟨ℓ,_,hℓ⟩ := FFPoly.exists_ell B.K
  obtain ⟨σ,hσ⟩ := h.exists_geom
  obtain ⟨_,d⟩ := h.detEq ℓ hℓ σ hσ
  obtain ⟨_,d'⟩ := h'.detEq ℓ hℓ σ hσ
  exact Polynomial.map_injective (algebraMap ℚ ℚ_[ℓ]) (RingHom.injective _)
    (Polynomial.funext fun _ => (d _).trans (d' _).symm)

lemma Models.det {ℓ : ℕ} [Fact ℓ.Prime] {M : Type} [AddCommGroup M] {f : M →+ M}
    (m : Models A v.K v.q ℓ f) (σ) (hσ : geomFrob v.q σ) :
    ∃ hs : ∀ x ∈ invSpace A v.K ℓ, act A ℓ σ x ∈ invSpace A v.K ℓ,
      ∀ T : ℚ_[ℓ], LinearMap.det (1 - T • Tate.map ℓ f) =
        LinearMap.det (1 - (T/v.q) • (act A ℓ σ).restrict hs) := by
  obtain ⟨e,he⟩ := m
  have hs (x) (hx : x ∈ invSpace A v.K ℓ) : act A ℓ σ x ∈ invSpace A v.K ℓ := by
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    rw [← show (e y).val = x from congrArg Subtype.val hy, he σ hσ]
    exact nsmul_mem (e _).property _
  refine ⟨hs, fun T => ?_⟩
  rw [← LinearMap.det_conj _ e]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  obtain ⟨x,rfl⟩ := e.surjective x
  change e (e.symm (e x) - T • Tate.map ℓ f (e.symm (e x))) =
    e x - (T/v.q) • (act A ℓ σ).restrict hs (e x)
  rw [e.symm_apply_apply,map_sub,map_smul]
  congr 1
  apply Subtype.ext
  change T • (e (Tate.map ℓ f x)).val = (T/v.q) • act A ℓ σ (e x)
  have h : (v.q : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [he σ hσ, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, div_mul_cancel₀ _ h]

variable [AGp.DualTheory] [Neron] [FFPoly.Available]
  (a : A.AbVar) (N : NeronModel B.η.hom A) {G : AGp (Sp v.k)}

include a in
private lemma local_poly (c : AGp.Cart v.pt.hom G N.G) (D : G.Core) :
    IsLocalPoly A v.K v.q (FFPoly.poly D.C).reverse := by
  obtain ⟨u⟩ := unram_place v
  refine ⟨u.exists_geom, fun ℓ _ h => finiteH _ _ a h, fun ℓ _ h σ hσ => ?_⟩
  have hk : (ℓ : v.k) ≠ 0 := fun e =>
    h ((CharP.cast_eq_zero_iff B.K B.p ℓ).mpr ((CharP.cast_eq_zero_iff _ B.p ℓ).mp e))
  obtain ⟨n,hn,bd⟩ := Components.geom_bounded D
  have m : Models A v.K v.q ℓ (D.C.map _ u.fr_pt) := by
    refine (transfer _ (Tate.map_bijective_of_bounded ℓ _ one_ne_zero hn ?_ bd)
      (D.i.naturality _ u.fr_pt)).mpr (u.special_model a N c ℓ h)
    intro x hx
    rw [one_smul]
    exact AGp.pt_injective D.i _ (hx.trans (map_zero _).symm)
  obtain ⟨hs,det⟩ := m.det σ hσ
  exact ⟨hs,fun T => ((FFPoly.result D.good).det _ ℓ hk _ u.qpow u.fr_pt T).trans (det T)⟩

attribute [local instance] AGp.finite_pt

omit [AGp.DualTheory] [Neron] [FFPoly.Available] in
private lemma pos_pts (G : AGp (Sp v.k)) : 0 < Nat.card G.ratPt := Nat.card_pos

include a in
private lemma result :
    ∃ P, IsLocalPoly A v.K v.q P ∧ LocalFactorFacts B N v P := by
  let G := N.G.baseChange v.pt.hom
  let c : AGp.Cart v.pt.hom G N.G := N.G.cart _
  have : Smooth G.alg.π := MorphismProperty.of_isPullback c.alg.pb inferInstance
  obtain ⟨D⟩ := AGp.core_nonempty (G := G)
  have loc := local_poly a N c D
  have r := FFPoly.result D.good
  have ev := (FFPoly.Spectral.eval_one_reverse _).trans (r.eval_one D.good.rdim_eq)
  have card : Nat.card G.ratPt = componentNumber N.G v.x * Nat.card D.C.ratPt :=
    Components.card c D
  refine ⟨_, loc, r.reverse_eval_zero, ?_, ?_, ?_, ?_⟩
  · have := pos_pts D.C
    have : 0 < Nat.card v.k := Nat.card_pos
    rw [ev]
    positivity
  · exact (mul_ne_zero_iff.mp (card ▸ (pos_pts G).ne')).1
  · let s := Sp.pt (RingHom.id v.k)
    have hs : v.pt.hom.pt s = v.pt := Scheme.pt.ext (by
      change Sp.map _ ≫ _ = _
      rw [Sp.map_id, Category.id_comp])
    have := D.good.smooth
    have d := (D.i.etale_iff s).mp inferInstance
    have cardlie : Nat.card (N.G.Lie v.pt) = Nat.card v.k ^ D.C.dim := by
      rw [← Nat.card_congr (c.d hs).toEquiv, ← Nat.card_eq_of_bijective _ d]
      exact Module.natCard_eq_pow_finrank
    rw [Base.localVolume, cardlie, ← Nat.card_congr (c.pt hs).toEquiv, card, ev,
      Nat.cast_pow, Nat.cast_mul]
    ring
  · intro H b h
    obtain ⟨E,e⟩ := AGp.core_id h
    refine ⟨(unique loc (local_poly a N b E)).trans (by rw [e]), ?_⟩
    apply mul_right_cancel₀ (pos_pts E.C).ne'
    rw [one_mul]
    exact (Components.card b E).symm.trans (by rw [e])

public instance : LocalFactors where
  exists_unique B A a v := by
    obtain ⟨N⟩ := Neron.exists_model B A a
    obtain ⟨P,h,_⟩ := result (v := v) a N
    exact ⟨P,h,fun _ h' => unique h' h⟩
  facts B A a N v _ hp := by
    obtain ⟨P,h,F⟩ := result (v := v) a N
    rwa [unique hp h]

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison

open LocalPoly

variable {B : Base} (v : B.V)

local instance : HenselianLocalRing v.Ô :=
  ⟨fun _ hf _ hx hd => HenselianRing.is_henselian _ hf _ hx (hd.map _)⟩

private lemma residueAction_iff {m : ℕ} (hm : m ≠ 0) (σ : Gal v.K) :
    residueAction v m σ ↔ geomFrob m σ := by
  have : Finite (IsLocalRing.ResidueField v.Ô) :=
    Finite.of_injective _ v.resEquiv.symm.injective
  exact residue_action_iff _ B.p hm (σ.restrictScalars v.Ô)

public instance : LocalSetup where
  localRing _ := local_integralClosure ..
  inertia_iff v σ := (residueAction_iff v one_ne_zero σ).trans (geomFrob_one ..)
  geometric_iff v σ := residueAction_iff v Nat.card_pos.ne' σ
  exists_lift v := (unram_place v).some.exists_geom

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
