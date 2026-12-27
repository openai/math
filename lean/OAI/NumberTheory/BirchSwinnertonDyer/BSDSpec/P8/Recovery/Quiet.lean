module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Modules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalPts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-! # Unramifiedness above the marking; restriction of Galois groups -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open BSD BSD.Common Abelian
variable {m : Mark} {ℓ : Nat.Primes} {K L : Base}
local notation "H" => K.fixingSubgroup
local notation "H'" => L.fixingSubgroup

variable [NumberField K]

lemma Mark.straighten (v : FPlace K) (h : v.p = m.p) :
    ∃ g : G, ∀ x, v.absClosure (axis K x) = m.w.abs (g x) := by
  obtain ⟨p, w, hp, m⟩ := m
  obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective w
  obtain ⟨σ, e⟩ := Prolong.conjugate w m
  have below : v.below ℚ = w := by
    rw [v.below_rat, show v.p = p from h, (Prolong.dvd_q_iff w p).mp hp]
    rfl
  obtain ⟨i, hi⟩ := FPlace.exists_lift_abs below

  let t : G := AlgEquiv.ofBijective (((axis K).symm.restrictScalars ℚ).toAlgHom.comp i)
    (AlgHom.normal_bijective ℚ Ω Ω _)
  refine ⟨σ⁻¹ * t⁻¹, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := t.surjective x
  change v.absClosure (axis K ((axis K).symm (i x))) = m.abs _
  rw [e, AlgEquiv.apply_symm_apply, hi]
  simp

lemma Mark.in_j (v : FPlace K) (h : v.p = m.p)
    (d : H) (hd : galAxis K d ∈ v.inertia) : (d : G) ∈ m.J := by
  obtain ⟨g, e⟩ := m.straighten v h
  let τ := g * (d : G) * g⁻¹
  have eq (x) : τ (g x) = g ((d : G) x) := by simp [τ]
  have root : m.I τ := by
    rw [v.mem_inertia_iff, v.mem_decomp_iff] at hd
    constructor
    · intro x
      obtain ⟨x, rfl⟩ := g.surjective x
      rw [eq, ← e, ← e, ← galAxis_axis]
      exact hd.1 _
    · intro x
      obtain ⟨x, rfl⟩ := g.surjective x
      rw [eq, ← map_sub, ← e, ← e, map_sub, ← galAxis_axis]
      exact hd.2 _
  have r := (inferInstance : m.J.Normal).conj_mem _ (m.iJ root) g⁻¹
  simpa [τ, ← mul_assoc] using r

lemma Mark.cyclotomic (hℓ : ℓ ≠ m.p)
    (g τ : G) (hτ : m.I τ) (d : H) (hd : (d : G) = g⁻¹ * τ * g) :
    cyc K ℓ (galAxis K d) = 1 := by
  obtain ⟨v, hv⟩ := m.exists_above K g
  obtain ⟨σ, hσ⟩ := hv.inertia d τ hτ hd
  have eq := cyc_inertia v (hv.prime.symm ▸ hℓ.symm) hσ
  rwa [map_mul, map_mul, map_inv, mul_comm _ (cyc K ℓ (galAxis K d)), mul_inv_cancel_right] at eq

namespace Quiet

lemma good {hℓ : ℓ ≠ m.p} {A : AV K} (q : Quiet m (rationalProbe ℓ hℓ) A) : GoodAt m A.spec := by
  intro v hv
  obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
  have p := (Prolong.dvd_q_iff w m.p).mp hv
  refine (good_spec A w).mpr ((A.goodAt_iff_inertia w ℓ (p ▸ hℓ)).mpr ?_)
  intro σ h
  obtain ⟨d, rfl⟩ := (galAxis K).surjective σ
  exact LinearMap.ext (fun x => congr($(q.eq d (m.in_j w p.symm d h)) x))

end Quiet

variable [Algebra K L]

variable (K L) in
/-- Scalar tower condition for the inclusion and the embedding via c. -/
def Along (c : G) : Prop :=
  ∀ x : K, c (algebraMap L Ω (algebraMap K L x)) = algebraMap K Ω x

namespace Along

variable {c : G} (p : Along K L c)

def route : AlgebraicClosure K →ₐ[K] AlgebraicClosure L where
  __ := (axis L).toRingEquiv.toRingHom.comp
    (c⁻¹.toRingEquiv.toRingHom.comp (axis K).symm.toRingEquiv.toRingHom)
  commutes' x := by
    change axis L (c⁻¹ ((axis K).symm _)) = _
    rw [AlgEquiv.commutes, ← p x, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
    exact (congrArg (axis L) (c.symm_apply_apply _)).trans ((axis L).commutes _)

omit [NumberField K]

lemma route_axis (x) : p.route (axis K x) = axis L (c⁻¹ x) := by
  change axis L (c⁻¹ ((axis K).symm _)) = _
  rw [AlgEquiv.symm_apply_apply]

lemma restrict (g : H') :
    ((galAxis K).symm (GalAbs.restrict p.route (galAxis L g)) : G) =
      c * (g : G) * c⁻¹ := by
  apply AlgEquiv.ext
  intro x
  apply (axis K).injective
  rw [← galAxis_axis, MulEquiv.apply_symm_apply]
  apply p.route.injective
  change p.route _ = p.route _
  rw [GalAbs.restrict_apply, route_axis, galAxis_axis, route_axis]
  simp

include K L in
lemma exists_along : ∃ c, Along K L c := by
  let i := (IsScalarTower.toAlgHom ℚ L Ω).comp (IsScalarTower.toAlgHom ℚ K L)
  let g : G := AlgEquiv.ofBijective (i.liftNormal Ω) (AlgHom.normal_bijective ℚ Ω Ω _)
  exact ⟨g⁻¹, fun x => g.symm_apply_eq.mpr (i.liftNormal_commutes Ω x).symm⟩

end Along

namespace Quiet

variable {R : Type} [CommRing R] {P : Probe R m.p}

omit [NumberField K] in
lemma any {A : AV K} (q : Quiet m P A)
    (σ : GalAbs K) (h : ((galAxis K).symm σ : G) ∈ m.J) :
    P.act A σ = 1 := by
  simpa using q.eq _ h

omit [NumberField K] in
lemma bc (le : m.J ≤ L.fixingSubgroup) {A : AV K} (q : Quiet m P A) :
    Quiet m P (A.bc (algebraMap K L)) where
  le := le
  eq g hg := by
    obtain ⟨c, p⟩ := Along.exists_along (K := K) (L := L)
    let w := galAxis L g
    have e : P.act A (GalAbs.restrict p.route w) = 1 := q.any _ (by
      rw [show w = galAxis L g from rfl, p.restrict]
      exact (inferInstance : m.J.Normal).conj_mem _ hg c)
    let r := AlgEquiv.ofBijective p.route ⟨p.route.injective, by
      intro x
      obtain ⟨x,rfl⟩ := (axis L).surjective x
      exact ⟨axis K (c x), by rw [p.route_axis]; exact congrArg _ (c.symm_apply_apply x)⟩⟩
    let f := A.mapPts p.route
    have surj : Function.Surjective (P.arrow f) := by
      intro x
      refine ⟨P.arrow (A.mapPts r.symm.toAlgHom) x, ?_⟩
      rw [P.chain, P.rewrite _ (.id _), P.id]
      · rfl
      intro y
      change A.mapPts _ (A.mapPts _ y) = y
      rw [GS.mapPts_mapPts, show p.route.comp r.symm.toAlgHom = .id _ _ from
        AlgHom.ext (fun y => r.apply_symm_apply y), GS.mapPts_id]
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨y,rfl⟩ := surj x
    change P.arrow _ (P.arrow f y) = P.arrow f y
    erw [P.chain, P.rewrite _ (f.comp (A.spec.act (GalAbs.restrict p.route w))) (fun z =>
      (A.mapPts_galRestrict p.route w z).symm), ← P.chain]
    exact congrArg _ (congr($(e) y))

variable [NumberField L]

lemma res (le : m.J ≤ K.fixingSubgroup) {A : AV L} (q : Quiet m P A) :
    Quiet m P (A.res K) where
  le := le
  eq g hg := by
    obtain ⟨c, p⟩ := Along.exists_along (K := K) (L := L)
    let fam := A.coindCoord_family p.route
    let proj (σ) := (A.coindCoord p.route σ).toAddMonoidHom
    refine AddMonoidHom.ext fun x => sub_eq_zero.mp (P.joint proj (fun y h =>
      fam.bijective.1 (funext fun s => (h _).trans (map_zero _).symm)) _ ?_)
    intro σ
    obtain ⟨r, rfl⟩ := (galAxis K).surjective σ
    have hd : c⁻¹ * ((r*g*r⁻¹ : H) : G) * c ∈ m.J := by
      have n : m.J.Normal := inferInstance
      have h : ((r*g*r⁻¹ : H) : G) ∈ m.J := n.conj_mem _ hg r
      simpa using n.conj_mem _ h c⁻¹
    let d : H' := ⟨_, q.le hd⟩
    have e : GalAbs.restrict p.route (galAxis L d) = galAxis K (r*g*r⁻¹) := by
      apply (galAxis K).symm.injective
      apply Subtype.ext
      rw [p.restrict, MulEquiv.symm_apply_apply]
      simp [d, ← mul_assoc]
    have mul : galAxis K r * galAxis K g =
        GalAbs.restrict p.route (galAxis L d) * galAxis K r := by
      rw [e, ← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [map_sub, sub_eq_zero]
    change P.arrow _ (P.arrow _ _) = _
    erw [P.chain, P.rewrite _ ((A.spec.act (galAxis L d)).comp (proj (galAxis K r))), ← P.chain]
    · exact congr($(q.eq d hd) _)
    intro z
    exact ((fam.right (galAxis K r) (galAxis K g) z).symm.trans
      (congrArg (fun σ => proj σ z) mul)).trans (fam.left _ _ z)

end Quiet
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
