module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelVertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesProperties

/-!
# Basepoint-free coordinates via dynamics

Comparing projectively equal systems over a DVR

On a smooth connected model of an abelian variety, two systems of sections
everywhere projectively equal on the generic fiber belong to isomorphic
bundles; and if the second system survives on the special fiber as well,
the first is a scalar multiple of the second under the isomorphism.

We also show a generic basepoint-free system can be extended so that at
least one coordinate survives somewhere on the special fiber. At the end
is a criterion (`dynamical`) to ensure actual basepoint-freeness there,
using the ability to move points so as to square a vanishing ideal,
incompatible with generic generation by a quasi-compactness argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR

open CategoryTheory Function Common LineBundle IsLocalRing

variable {I : Type} {R : Type} [CommRing R] {X : Sch R}
  {L M : LineBundle X}

/-- At any point over any field the two systems have the same (nonzero)
projective coordinates. -/
def Agree (s : I → L.Section) (t : I → M.Section) : Prop :=
  ∀ {F : Type} [Field F] {a : R →+* F} (x : X.pt a),
    ∃ (v : I → F) (_ : v ≠ 0)
      (e : (L.fiber x).Frame) (f : (M.fiber x).Frame),
      (∀ i, e.coord ((s i).app x) = v i) ∧ (∀ i, f.coord ((t i).app x) = v i)

lemma align [Finite I] [AlgebraicGeometry.IsIntegral X.scheme.left]
    {s : I → L.Section} {t : I → M.Section} (h : Agree s t) :
    ∃ e : L.Iso M, ∀ i, e.sections (s i) = t i := by
  have hs : Generated s := Generated.of_field _ fun x => by
    obtain ⟨_, hne, e, _, he, _⟩ := h x
    by_contra! hz
    exact hne (funext fun i => (he i).symm.trans (by rw [hz, map_zero]; rfl))
  have ht : Generated t := Generated.of_field _ fun x => by
    obtain ⟨_, hne, _, f, _, hf⟩ := h x
    by_contra! hz
    exact hne (funext fun i => (hf i).symm.trans (by rw [hz, map_zero]; rfl))
  have hPS : hs.toPS = ht.toPS := by
    apply Sch.hom_ext_eta
    obtain ⟨v, _, e, f, he, hf⟩ := h X.eta
    refine (hs.coords_toPS ⟨_, e⟩).unique ?_
    change PS.Point.Coords _ (fun i => e.coord ((s i).app _))
    rw [funext he, ← funext hf]
    exact ht.coords_toPS ⟨_, f⟩
  have : ∃ d : ((PS.hyperplane R I).pull hs.toPS).Iso M,
      ∀ i, d.sections ((PS.coord R i).pull hs.toPS) = t i := by
    rw [hPS]
    exact ⟨_, ht.iso_coord⟩
  obtain ⟨d, hd⟩ := this
  refine ⟨hs.iso.symm.trans d, fun i => ?_⟩
  change d.sections (hs.iso.sections.symm (s i)) = _
  rw [← hs.iso_coord, LinearEquiv.symm_apply_apply, hd]

open ModelExtension

lemma align_scale {K : Type} [Field K] (G : GS K) [G.IsAV] [Finite I]
    {L M : LineBundle G.space} {s : I → L.Section} {t : I → M.Section}
    (h : Agree s t) (e : L.Iso M) :
    ∃ c : K, ∀ i, e.sections (s i) = c • t i := by
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.scheme.hom
  obtain ⟨d, hd⟩ := align h
  obtain ⟨u, rfl⟩ := d.exists_scale e
  let o : G.space.Arg := .of (0 : G.pt (.id K))
  use o.eval u
  have hu : algebraMap K _ (o.eval u) = (u : G.space.Func) :=
    G.rigid_eval o (Sch.eval_algebraMap _ _)
  intro i
  rw [←hd]
  apply Section.ext
  intro S _ a x
  change G.space.eval x u • (d.sections (s i)).app x =
    a (o.eval u) • (d.sections (s i)).app x
  congr 1
  exact ((congrArg _ hu.symm).trans (Sch.eval_algebraMap _ _))

def Survives (t : I → M.Section) : Prop :=
  ∃ (k : Type) (_ : Field k) (a : R →+* k) (_ : IsLocalHom a)
    (x : X.pt a) (i : I), (t i).app x ≠ 0

variable [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "a" => algebraMap R K

variable (G : GS R) [G.IsSmooth] [(G.bc (algebraMap R K)).IsAV]
  {L M : LineBundle G.space}

theorem compare [G.FiniteType] [G.GeomConnected] [Finite I]
    (s : I → L.Section) (t : I → M.Section)
    (h : Agree (fun i => (s i).bc a) (fun i => (t i).bc a))
    (ht : Survives t) :
    ∃ (e : L.Iso M) (c : R), ∀ i, e.sections (s i) = c • t i := by
  have : AlgebraicGeometry.IsIntegral (G.space.bc a).scheme.left :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (G.bc a).scheme.hom
  obtain ⟨d, -⟩ := align h
  obtain ⟨e⟩ := cl_eq.mp (show L.cl = M.cl from connected_injective K G d.cl)
  obtain ⟨c, hc⟩ := align_scale (G.bc a) h (e.bc a)
  change ∀ i, M.bcSection a (e.sections (s i)) = c • M.bcSection a (t i) at hc
  suffices IsLocalization.IsInteger R c by
    obtain ⟨r, rfl⟩ := this
    exact ⟨e, r, fun i => restriction_injective K G M (by rw [map_smulₛₗ, hc])⟩
  by_cases hzero : c = 0
  · exact ⟨0, hzero.symm ▸ map_zero a⟩
  rcases (ValuationRing.iff_isInteger_or_isInteger R K).mp inferInstance c with hh|⟨r, hr⟩
  · exact hh
  obtain ⟨k, _, b, _, x, i, hi⟩ := ht
  have he : t i = r • e.sections (s i) := restriction_injective K G M (by
    rw [map_smulₛₗ, hc, hr, inv_smul_smul₀ hzero])
  rw [he] at hi
  change b r • _ ≠ _ at hi
  have hu : IsUnit r := IsLocalHom.map_nonunit _ (f := b)
    (isUnit_iff_ne_zero.mpr (fun hz => hi (by rw [hz, zero_smul])))
  exact ⟨↑(hu.unit⁻¹), by rw [map_units_inv, hu.unit_spec, hr, inv_inv]⟩

include K in
lemma trim (s : I → L.Section) (i : I) (hs : (s i).app (0 : G.pt (.id R)) ≠ 0) :
    ∃ (t : I → L.Section) (r : R), Survives t ∧ r ≠ 0 ∧ ∀ i, s i = r • t i := by
  let o : G.pt (.id R) := 0
  let e : (L.fiber o).Frame := Classical.ofNonempty
  generalize hz : e.coord ((s i).app o) = z
  have hnz : z ≠ 0 := hz ▸ (map_ne_zero_iff _ e.coord.injective).mpr hs
  clear hs
  induction z using WfDvdMonoid.induction_on_irreducible generalizing s with
  | zero => contradiction
  | unit u hu =>
    let k := ResidueField R
    let b := residue R
    refine ⟨s, 1, ⟨k, _, b, inferInstance, G.space.map b rfl o, i, ?_⟩, one_ne_zero, fun _ => (one_smul ..).symm⟩
    intro h
    apply (hu.map b).ne_zero
    rw [← hz, (L.map b rfl rfl).coord, (s i).naturality, h, map_zero]
  | mul z π hz0 hp ih =>
    by_cases h : Survives s
    · exact ⟨s, 1, h, one_ne_zero, fun _ => (one_smul ..).symm⟩
    have := integral K G
    have aux j : ∃ t, s j = π • t := by
      refine vertical_divisible hp.prime (ff_ne K G hp.prime) (s j) ?_
      intro k _ b hb x
      by_contra hne
      refine h ⟨k, _, b, ⟨fun m hm => ?_⟩, x, j, hne⟩
      by_contra hh
      have : m ∈ maximalIdeal R := hh
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hp,
        Ideal.mem_span_singleton] at this
      exact hm.ne_zero (zero_dvd_iff.mp (hb ▸ map_dvd b this))
    choose t ht using aux
    rw [ht] at hz
    change e.coord (π • (t i).app o) = _ at hz
    rw [map_smul, smul_eq_mul] at hz
    obtain ⟨v, r, hv, hr, hvr⟩ := ih t (mul_left_cancel₀ hp.ne_zero hz) hz0
    exact ⟨v, π*r, hv, mul_ne_zero hp.ne_zero hr, fun j => by rw [ht, hvr, mul_smul]⟩

theorem extend [Finite I] [G.FiniteType] {B : LineBundle (G.space.bc a)}
    {s : I → B.Section} (hs : Generated s) :
    ∃ (L : LineBundle G.space) (t : I → L.Section) (e : B.Iso (L.bc a)),
      Survives t ∧ ∀ i, e.sections (s i) = (t i).bc a := by
  obtain ⟨p, hp⟩ := pic_surjective K G B.cl
  induction p using Sch.Pics.induction with
  | _ L =>
  obtain ⟨d⟩ := cl_eq.mp (show B.cl = (L.bc a).cl from hp.symm)
  have hclear : ∃ (c : K) (t : I → L.Section), c ≠ 0 ∧
      ∀ i, c • d.sections (s i) = L.bcSection a (t i) := by
    let := Fintype.ofFinite I
    choose r hr v hv using fun i => section_clear K G L (d.sections (s i))
    let b := ∏ i, r i
    choose m hm using fun i => (show r i ∣ b from Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)
    use a b, fun i => m i • v i
    refine ⟨(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb, fun i => ?_⟩
    change ∀ i, L.bcSection a (v i) = _ at hv
    rw [map_smulₛₗ, hv, hm i, mul_comm, map_mul, mul_smul]
  obtain ⟨c, v, hc, hv⟩ := hclear
  let o : G.pt (.id R) := 0
  let x : (G.space.bc a).pt (.id K) := G.space.map a rfl o
  obtain ⟨i, hi⟩ := hs.field x
  have hvi : (v i).app o ≠ 0 := by
    intro hz
    have h0 : (L.bcSection a (v i)).app x = 0 :=
      ((v i).naturality a rfl rfl (x := o)).symm.trans (by rw [hz, map_zero])
    rw [← hv] at h0
    exact smul_ne_zero hc
      ((map_ne_zero_iff _ (d.app x).injective).mpr hi) h0
  obtain ⟨t, r, ht, hr, htr⟩ := trim K G v i hvi
  have ha := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr
  let u := (a r)⁻¹ * c
  have hu : IsUnit u := isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hc)
  let f := (G.space.bc a)
  use L, t, d.trans (.scale _ (hu.map (algebraMap K f.Func)).unit), ht
  intro i
  calc
    _ = u • d.sections (s i) := by
      apply Section.ext
      intro S _ b y
      change f.eval y (algebraMap K _ u) • d.app y ((s i).app y) = _
      rw [Sch.eval_algebraMap]
      rfl
    _ = _ := by
      rw [show u = (a r)⁻¹ * c from rfl, mul_smul, hv, htr, map_smulₛₗ, inv_smul_smul₀ ha]
      rfl

open scoped nonZeroDivisors

omit [IsDiscreteValuationRing R] in
private lemma field_of_disjoint {S : Type} [CommRing S] (g : R →+* S) (J : Ideal S)
    (h : Disjoint (J : Set _) (R⁰.map g : Set S)) :
    ∃ (F : Type) (_ : Field F) (b : S →+* F), Injective (b.comp g) ∧ J ≤ RingHom.ker b := by
  obtain ⟨P, _, hp, hd⟩ := J.exists_le_prime_disjoint _ h
  refine ⟨P.ResidueField, _, algebraMap _ _, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hne
    refine Set.disjoint_left.mp hd (show g r ∈ P from ?_)
      ⟨r, mem_nonZeroDivisors_of_ne_zero hne, rfl⟩
    rw [← P.ker_algebraMap_residueField]
    exact hr
  · rwa [P.ker_algebraMap_residueField]

omit [IsDiscreteValuationRing R] in
/-- Generic basepoint-freeness gives a uniform lower bound on a fixed
noetherian local test ring: the coordinates cannot be arbitrarily small
m-adically. Otherwise product the witnesses and reduce modulo a prime
containing all "small" sequences but disjoint from nonzero scalars in R,
to contradict generic basepoint-freeness on a field. -/
lemma bound {L : LineBundle X} [AlgebraicGeometry.QuasiCompact X.scheme.hom]
    {s : I → L.Section} (hs : Generated (fun i => (s i).bc a))
    {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {f : R →+* S} (hf : Injective f) :
    ∃ n : ℕ, ∀ u : L.Total f, ∃ i, u.coord (s i) ∉ maximalIdeal S ^ n := by
  by_contra! h
  choose v hv using h
  let T (_ : ℕ) := S
  let g : R →+* (ℕ → S) := RingHom.pi fun _ => f
  have : AlgebraicGeometry.QuasiCompact L.frames.scheme.hom := by
    rw [← Over.w L.framesProj.scheme]
    infer_instance
  obtain ⟨u, hu⟩ := L.frames.pi_surjective_local (fun _ => f) v
  change L.Total g at u
  let J := Ideal.pi fun n : ℕ => maximalIdeal S ^ n
  have hJ i : u.coord (s i) ∈ J := by
    intro n
    have hun : L.mapTotal (Pi.evalRingHom T n) (show _ = f from rfl) u = v n := congrFun hu n
    have he := hv n i
    rw [← hun, mapTotal_coord] at he
    exact he
  let D := R⁰.map g
  have hd : Disjoint (J : Set _) (D : Set (ℕ → S)) := by
    rw [Set.disjoint_left]
    rintro _ hr ⟨r, hn, rfl⟩
    refine nonZeroDivisors.ne_zero hn (hf ?_)
    have : f r ∈ ⨅ n : ℕ, maximalIdeal S ^ n := Ideal.mem_iInf.mpr hr
    rw [map_zero]
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top', Ideal.mem_bot] at this
  obtain ⟨F, _, b, hi, hb⟩ := field_of_disjoint g J hd
  obtain ⟨k, hk⟩ : ∃ k : K →+* F, b.comp g = k.comp a :=
    ⟨IsFractionRing.lift hi, RingHom.ext fun r => (IsFractionRing.lift_algebraMap (K := K) hi r).symm⟩
  let w := L.mapTotal b hk u
  obtain ⟨i, hi⟩ := hs.field (f := k) w.point
  apply hi
  change (s i).app _ = _
  apply w.frame.coord.injective
  rw [map_zero]
  exact (mapTotal_coord u b hk (s i)).trans (hb (hJ i))

/-- Dynamical trick for proving basepoint-freeness on the model: if
coordinates in J can always be 'doubled' to coordinates in J², a basepoint
at x violates the uniform bound over the local ring at x. -/
theorem dynamical [G.FiniteType] {s : I → L.Section}
    (hs : Generated (fun i => (s i).bc a))
    (step : ∀ {S : Type} [CommRing S] {f : R →+* S}
      (u : L.Total f) (J : Ideal S), (∀ i, u.coord (s i) ∈ J) →
      ∃ v : L.Total f, ∀ i, v.coord (s i) ∈ J ^ 2) :
    Generated s := by
  apply Generated.of_field
  intro F _ b x
  by_contra! hz
  let p := G.space.support x
  let S := G.space.stalk p
  let f := algebraMap R S
  have := integral K G
  have hf : Injective f := by
    obtain ⟨c⟩ := center K G
    have h : Injective (algebraMap R G.space.ff) := by
      rw [c.w]; exact c.base.injective.comp (IsFractionRing.injective R K)
    rw [IsScalarTower.algebraMap_eq R S _] at h
    exact fun _ _ e => h (congrArg (algebraMap S G.space.ff) e)
  have := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian G.space.scheme.hom
  have : IsNoetherianRing S :=
    (inferInstance : IsNoetherianRing (G.space.scheme.left.presheaf.stalk p))
  obtain ⟨n, hn⟩ := bound K hs hf
  have aux (m : ℕ) : ∃ u : L.Total f, ∀ i, u.coord (s i) ∈ maximalIdeal S ^ (m+1) := by
    induction m with
    | zero =>
      obtain ⟨g, hg, hx, -⟩ := Sch.exists_map_localPt_of_eq (x := x) rfl
      let e : (L.fiber (G.space.localPt p)).Frame := Classical.ofNonempty
      refine ⟨⟨_, e⟩, fun i => ?_⟩
      rw [pow_one]
      intro h
      apply (h.map g).ne_zero
      change g (e.coord _) = _
      rw [(L.map g hg hx).coord, (s i).naturality, hz, map_zero]
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := step u _ hu
      rw [← pow_mul] at hv
      exact ⟨v, fun i => Ideal.pow_le_pow_right (by omega) (hv i)⟩
  obtain ⟨u, hu⟩ := aux n
  obtain ⟨i, hi⟩ := hn u
  exact hi (Ideal.pow_le_pow_right (by omega) (hu i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR
