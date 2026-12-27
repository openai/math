module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField

/-!
# Stalks as universal local probes

For `p : X.scheme.left`, `X.stalk p` is the usual structure sheaf stalk. The
point `X.localPt p` in it is universal for local probes with support specializing to
`p`; support equals `p` iff the lifting homomorphism is local.

The API includes the maps from charts, characterization as a localization,
functoriality under specialization and morphisms, and fraction fields in the
integral case.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory IsLocalRing

noncomputable section

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T}
variable (X : Sch R) (p : X.scheme.left)

/-- The structure sheaf stalk. -/
def stalk : Type := X.scheme.left.presheaf.stalk p

instance : CommRing (X.stalk p) := by unfold stalk; infer_instance
instance : IsLocalRing (X.stalk p) := by unfold stalk; infer_instance

instance : Algebra R (X.stalk p) :=
  (spPreimage (X.scheme.left.fromSpecStalk p ≫ X.scheme.hom)).toAlgebra

theorem localPt_aux :
    ∃ x : X.pts (X.stalk p), X.probe x = X.scheme.left.fromSpecStalk p :=
  exists_probe_of_over _ (spMap_spPreimage _).symm

def localPt : X.pts (X.stalk p) := (localPt_aux X p).choose

theorem probe_localPt : X.probe (X.localPt p) = X.scheme.left.fromSpecStalk p :=
  (localPt_aux X p).choose_spec

@[simp]
theorem support_localPt : X.support (X.localPt p) = p := by
  rw [support, probe_localPt]
  exact Scheme.fromSpecStalk_closedPoint

theorem localPt_inj {i j : X.stalk p →+* S} {hi : i.comp (algebraMap R _) = f}
    {hj : j.comp (algebraMap R _) = f}
    (h : X.map i hi (X.localPt p) = X.map j hj (X.localPt p)) :
    i = j := by
  have e := congrArg (X.probe ·) h
  rw [probe_map, probe_map, probe_localPt, cancel_mono] at e
  exact spMap_injective e

theorem localPt_inj' [Algebra R S] {i j : X.stalk p →ₐ[R] S}
    (h : X.mapPts i (X.localPt p) = X.mapPts j (X.localPt p)) :
    i = j :=
  AlgHom.coe_ringHom_injective (X.localPt_inj p h)

variable {X p}

private theorem lift_aux (x : X.pt f) (i : X.stalk p →+* S)
    (e : spMap i ≫ X.scheme.left.fromSpecStalk p = X.probe x) :
    ∃ h : i.comp (algebraMap R _) = f, X.map i h (X.localPt p) = x := by
  rw [← X.probe_localPt] at e
  refine ⟨spMap_injective ?_, X.probe_injective (by rw [probe_map, e])⟩
  rw [spMap_comp, ← probe_over (X.localPt p), ← Category.assoc, e, probe_over]


section
variable [IsLocalRing S]

theorem exists_map_localPt_of_eq {x : X.pt f} (h : X.support x = p) :
    ∃ (i : X.stalk p →+* S) (e : i.comp (algebraMap R _) = f),
      X.map i e (X.localPt p) = x ∧ IsLocalHom i := by
  subst p
  obtain ⟨e,he⟩ := lift_aux (p := X.support x) x (Scheme.stalkClosedPointTo (X.probe x)).hom
    (Scheme.Spec_stalkClosedPointTo_fromSpecStalk _)
  exact ⟨_,e,he,Scheme.isLocalHom_stalkClosedPointTo' _⟩

theorem exists_map_localPt {x : X.pt f} (h : X.support x ⤳ p) :
    ∃ (i : X.stalk p →+* S) (e : i.comp (algebraMap R _) = f),
      X.map i e (X.localPt p) = x := by
  obtain ⟨e,he⟩ := lift_aux (p := p) (X.localPt (X.support x))
    (X.scheme.left.presheaf.stalkSpecializes h).hom
    (by rw [probe_localPt]; exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
  obtain ⟨j,k,a,-⟩ := exists_map_localPt_of_eq (x := x) rfl
  rw [← he, map_map] at a
  exact ⟨_,_,a⟩

theorem exists_mapPts_localPt [Algebra R S] {x : X.pts S} (h : X.support x ⤳ p) :
    ∃ i : X.stalk p →ₐ[R] S, X.mapPts i (X.localPt p) = x := by
  obtain ⟨i,e,m⟩ := exists_map_localPt h
  exact ⟨⟨i,DFunLike.congr_fun e⟩,m⟩

theorem specializes_support_map_localPt (i : X.stalk p →+* S)
    (h : i.comp (algebraMap R _) = f) :
    X.support (X.map i h (X.localPt p)) ⤳ p := by
  rw [support, probe_map, probe_localPt, Scheme.Hom.comp_apply]
  exact Scheme.range_fromSpecStalk.subset ⟨_,rfl⟩

theorem support_map_localPt_iff (i : X.stalk p →+* S)
    (h : i.comp (algebraMap R _) = f) :
    X.support (X.map i h (X.localPt p)) = p ↔ IsLocalHom i := by
  constructor
  · intro e
    obtain ⟨j,hj,m,l⟩ := exists_map_localPt_of_eq e
    exact (X.localPt_inj p m) ▸ l
  · intro l
    rw [support_map, support_localPt]

end

variable {q : X.scheme.left}

def stalkRes (h : p ⤳ q) : X.stalk q →ₐ[R] X.stalk p :=
  (exists_mapPts_localPt (x := X.localPt p) (p := q) (by simpa)).choose

theorem map_stalkRes (h : p ⤳ q) :
    X.mapPts (stalkRes h) (X.localPt q) = X.localPt p :=
  (exists_mapPts_localPt (x := X.localPt p) (p := q) (by simpa)).choose_spec

theorem stalkRes_refl (p : X.scheme.left) :
    stalkRes (p := p) (q := p) (by rfl) = .id _ _ := by
  apply X.localPt_inj' p
  rw [map_stalkRes, mapPts_id]

theorem stalkRes_trans {r} (h : p ⤳ q) (k : q ⤳ r) :
    stalkRes (h.trans k) = (stalkRes h).comp (stalkRes k) := by
  apply X.localPt_inj' r
  rw [map_stalkRes, ← mapPts_mapPts, map_stalkRes, map_stalkRes]

namespace NatHom

variable {Y : Sch R} (u : X ⟶ Y)
variable {r : Y.scheme.left}

def stalkMap (e : u.scheme.left p = r) : Y.stalk r →ₐ[R] X.stalk p :=
  (exists_mapPts_localPt (x := u.onPts _ (X.localPt p)) (p := r) (by
    rw [onPts, support_app, support_localPt, e])).choose

theorem map_stalkMap (e : u.scheme.left p = r) :
    Y.mapPts (u.stalkMap e) (Y.localPt r) = u.onPts _ (X.localPt p) :=
  (exists_mapPts_localPt (x := u.onPts _ (X.localPt p)) (p := r) (by
    rw [onPts, support_app, support_localPt, e])).choose_spec

instance (e : u.scheme.left p = r) : IsLocalHom (u.stalkMap e).toRingHom := by
  apply (support_map_localPt_iff _ (u.stalkMap e).comp_algebraMap).mp
  change Y.support (Y.mapPts _ _) = r
  rw [map_stalkMap, onPts, support_app, support_localPt, e]

theorem stalkMap_eq (p : X.scheme.left) :
    (u.stalkMap (p := p) rfl).toRingHom = (u.scheme.left.stalkMap p).hom := by
  obtain ⟨h,m⟩ := lift_aux (p := u.scheme.left p) (u.app _ (X.localPt p))
    (u.scheme.left.stalkMap p).hom (by
      rw [probe_app, probe_localPt]
      exact Scheme.SpecMap_stalkMap_fromSpecStalk u.scheme.left)
  exact Y.localPt_inj _ ((u.map_stalkMap rfl).trans m.symm)

theorem stalkMap_bijective_of_open [IsOpenImmersion u.scheme.left]
    (e : u.scheme.left p = r) : Function.Bijective (u.stalkMap e) := by
  subst r
  change Function.Bijective (u.stalkMap (p := p) rfl).toRingHom
  rw [stalkMap_eq]
  exact (asIso (u.scheme.left.stalkMap p)).commRingCatIsoToRingEquiv.bijective

end NatHom

namespace AffChart

variable (c : X.AffChart) (hp : p ∈ c.opens)

theorem contains_localPt : c.contains (X.localPt p) ↔ p ∈ c.opens := by
  rw [contains_iff, support_localPt]

include hp

/-- Prime corresponding to a point. -/
def prime : PrimeSpectrum c.S :=
  ((c.mem_opens p).mp hp).choose

theorem probe_prime : X.probe c.pt (c.prime hp) = p :=
  ((c.mem_opens p).mp hp).choose_spec

theorem prime_eq (q : PrimeSpectrum c.S) (h : X.probe c.pt q = p) :
    c.prime hp = q :=
  (X.probe c.pt).isOpenEmbedding.injective ((c.probe_prime hp).trans h.symm)

theorem prime_eq_comap [IsLocalRing S] (i : c.S →+* S) (e : i.comp c.a = f) :
    c.prime hp = PrimeSpectrum.comap i (closedPoint S) ↔
      X.support (X.map i e c.pt) = p := by
  rw [support, probe_map, Scheme.Hom.comp_apply]
  change _ ↔ X.probe c.pt (PrimeSpectrum.comap i (closedPoint S)) = p
  exact ⟨fun h => h ▸ c.probe_prime hp, c.prime_eq hp _⟩

def germ : c.S →+* X.stalk p := c.lift (c.contains_localPt.mpr hp)

theorem germ_a : (c.germ hp).comp c.a = algebraMap R _ :=
  c.lift_a _

theorem map_germ : X.map _ (c.germ_a hp) c.pt = X.localPt p :=
  c.map_lift _

theorem prime_germ :
    PrimeSpectrum.comap (c.germ hp) (closedPoint _) = c.prime hp := by
  symm
  rw [prime_eq_comap _ _ _ (c.germ_a hp), map_germ, support_localPt]

theorem unit_germ (s : c.S) :
    IsUnit (c.germ hp s) ↔ s ∉ (c.prime hp).asIdeal := by
  rw [← prime_germ]
  exact notMem_maximalIdeal.symm

theorem germ_res {d : X.AffChart} (h : d ≤ c) (hd : p ∈ d.opens) :
    (d.germ hd).comp (res h) = c.germ hp :=
  (lift_mono h (d.contains_localPt.mpr hd)).symm

theorem stalkRes_germ (h : q ⤳ p) (hq : q ∈ c.opens) :
    (stalkRes h).toRingHom.comp (c.germ hp) = c.germ hq := by
  have e : X.map _ (stalkRes h).comp_algebraMap (X.map _ (c.germ_a hp) c.pt) =
      X.map _ (c.germ_a hq) c.pt := by
    rw [map_germ, map_germ]
    exact map_stalkRes h
  rw [map_map] at e
  exact c.map_inj e

theorem germ_ext {i j : X.stalk p →+* S}
    (h : i.comp (c.germ hp) = j.comp (c.germ hp)) : i = j := by
  have k : i.comp (algebraMap R _) = j.comp (algebraMap R _) := by
    rw [← c.germ_a hp, ← RingHom.comp_assoc, h]; rfl
  apply X.localPt_inj p (hi := k) (hj := rfl)
  rw [← c.map_germ hp, map_map]
  exact X.map_map_eq h.symm _ |>.symm

theorem stalk_isLocalization :
    letI := (c.germ hp).toAlgebra
    IsLocalization.AtPrime (X.stalk p) (c.prime hp).asIdeal := by
  let := (c.germ hp).toAlgebra
  let P := (c.prime hp).asIdeal
  let L := Localization.AtPrime P
  have u (s : P.primeCompl) : IsUnit (c.germ hp s) := (c.unit_germ hp s).mpr s.prop
  let j : L →+* X.stalk p := IsLocalization.lift u
  have ej : j.comp (algebraMap c.S L) = c.germ hp := IsLocalization.lift_comp u
  have m : X.support (X.map (algebraMap c.S L) rfl c.pt) = p :=
    (c.prime_eq_comap hp _ rfl).mp (PrimeSpectrum.ext
      (IsLocalization.AtPrime.under_maximalIdeal L P).symm)
  obtain ⟨i,k,e,-⟩ := exists_map_localPt_of_eq m
  rw [← c.map_germ hp, map_map] at e
  have ei := c.map_inj e
  have ji : j.comp i = .id _ := c.germ_ext hp (by rw [RingHom.comp_assoc, ei, ej]; rfl)
  have ij : i.comp j = .id _ :=
    IsLocalization.ringHom_ext P.primeCompl (by rw [RingHom.comp_assoc, ej, ei]; rfl)
  let e' : L ≃ₐ[c.S] X.stalk p := {
    j with
    invFun := i
    left_inv := DFunLike.congr_fun ij
    right_inv := DFunLike.congr_fun ji
    commutes' := DFunLike.congr_fun ej
  }
  exact IsLocalization.isLocalization_of_algEquiv P.primeCompl e'

end AffChart

section integral

variable (X p) [AlgebraicGeometry.IsIntegral X.scheme.left]

instance : IsDomain (X.stalk p) := by unfold stalk; infer_instance

def stalkFF : X.stalk p →ₐ[R] X.ff :=
  (exists_mapPts_localPt (p := p) (x := X.eta) (by
    rw [support_eta]; exact genericPoint_specializes p)).choose

theorem map_stalkFF : X.mapPts (X.stalkFF p) (X.localPt p) = X.eta :=
  (exists_mapPts_localPt (p := p) (x := X.eta) (by
    rw [support_eta]; exact genericPoint_specializes p)).choose_spec

instance : Algebra (X.stalk p) X.ff := (X.stalkFF p).toRingHom.toAlgebra

instance : IsScalarTower R (X.stalk p) X.ff :=
  .of_algebraMap_eq' (X.stalkFF p).comp_algebraMap.symm

theorem algebraMap_stalk_ff : algebraMap (X.stalk p) X.ff = (X.stalkFF p).toRingHom := rfl

variable {X p}

theorem stalkFF_res (h : p ⤳ q) :
    (X.stalkFF p).comp (stalkRes h) = X.stalkFF q := by
  apply X.localPt_inj' q
  rw [← mapPts_mapPts, map_stalkRes, map_stalkFF, map_stalkFF]

theorem AffChart.stalkFF_germ (c : X.AffChart) [Nontrivial c.S] (hp : p ∈ c.opens) :
    (X.stalkFF p).toRingHom.comp (c.germ hp) = c.toFF := by
  have h := X.map_stalkFF p
  rw [← c.map_germ hp, mapPts, map_map, ← c.map_toFF] at h
  exact c.map_inj h

instance : IsFractionRing (X.stalk p) X.ff := by
  obtain ⟨c,h⟩ := X.exists_affChart p
  have := c.nontrivial h
  let := c.toFF.toAlgebra
  let := (c.germ h).toAlgebra
  have : IsScalarTower c.S (X.stalk p) X.ff := .of_algebraMap_eq' (c.stalkFF_germ h).symm
  have := c.isFractionRing
  have := c.stalk_isLocalization h
  exact IsFractionRing.isFractionRing_of_isLocalization _ _ _
    (c.prime h).asIdeal.primeCompl_le_nonZeroDivisors

variable (X p) in
theorem stalkFF_injective : Function.Injective (X.stalkFF p) :=
  IsFractionRing.injective (X.stalk p) X.ff

theorem stalkRes_injective (h : p ⤳ q) : Function.Injective (stalkRes h) :=
  Function.Injective.of_comp (f := X.stalkFF p)
    (show Function.Injective ((X.stalkFF p).comp (stalkRes h)) from
      stalkFF_res h ▸ X.stalkFF_injective q)

theorem AffChart.germ_injective (c : X.AffChart) (hp : p ∈ c.opens) :
    Function.Injective (c.germ hp) := by
  have := c.nontrivial hp
  apply Function.Injective.of_comp (f := X.stalkFF p)
  change Function.Injective ((X.stalkFF p).toRingHom.comp _)
  rw [stalkFF_germ]
  exact c.toFF_injective

theorem NatHom.stalkFF_stalkMap {Y : Sch R} [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (u : X ⟶ Y) [IsDominant u.scheme.left] {r} (e : u.scheme.left p = r) :
    (X.stalkFF p).comp (u.stalkMap e) = u.ffMap.comp (Y.stalkFF r) := by
  apply Y.localPt_inj' r
  simp [← mapPts_mapPts, map_stalkMap, ← onPts_mapPts, map_stalkFF, map_ffMap]

variable (X) in
theorem stalkFF_generic : Function.Bijective (X.stalkFF (genericPoint _)) := by
  let p := genericPoint X.scheme.left
  have g : X.Generic (X.localPt p) := by
    intro q
    rw [probe_localPt]
    have h : X.scheme.left.fromSpecStalk p q ⤳ p :=
      Scheme.range_fromSpecStalk.subset ⟨_,rfl⟩
    exact (h.antisymm (genericPoint_specializes _)).eq
  obtain ⟨i,e⟩ := g.exists_mapPts_eta
  have s : (X.stalkFF p).comp i = .id _ _ := by
    apply X.eta_inj'
    rw [← mapPts_mapPts, e, map_stalkFF, mapPts_id]
  exact ⟨X.stalkFF_injective p, fun x => ⟨i x,DFunLike.congr_fun s x⟩⟩

end integral

end BSD.Common.Sch

end
end OAI.NumberTheory.BirchSwinnertonDyer
