module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Strand.Score

/-! Spreading disjointness of zero loci; lifting a triple. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx

variable {R k : Type} [CommRing R] [Field k] {X : Sch R} {C : Ctx X}
variable {g : R →+* k}

lemma spread [UniversallyClosed X.scheme.hom] {w z : C.Code} {x y : C.Palette}
    (hx : Tone w x) (hy : Tone z y) (c : Cuts (C.steep g x) (C.steep g y))
    (d : R) (hd : g d ≠ 0) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k),
      b.comp a = g ∧ Etale (spMap a) ∧
      Cuts (C.steep a x) (C.steep a y) ∧ IsUnit (a d) := by
  obtain ⟨U,e⟩ := hx.open
  obtain ⟨V,j⟩ := hy.open
  let Z := ((U:Set X.scheme.left) ∪ V)ᶜ
  have spot {T : Type} [CommRing T] (a : R →+* T) (s : (C.bc a).Sample) :
      X.bcProj a s.spot ∉ Z ↔ s.probe (C.steep a x) ≠ 0 ∨ s.probe (C.steep a y) ≠ 0 := by
    rw [Sample.spot,Sch.support_bc]
    change ¬¬ (s.unbc.spot ∈ U ∨ s.unbc.spot ∈ V) ↔ _
    rw [not_not,e,j]
    rfl

  let W := X.scheme.hom '' Z
  have cl : IsClosed W := X.scheme.hom.isClosedMap _ (U.isOpen.union V.isOpen).isClosed_compl
  have ne : spMap g (IsLocalRing.closedPoint k) ∈ Wᶜ := by
    intro h
    change IsLocalRing.closedPoint k ∈ (spMap g) ⁻¹' (X.scheme.hom '' Z) at h
    rw [← Scheme.image_preimage_eq_of_isPullback (X.isPullback_bc g)] at h
    obtain ⟨p,hp,-⟩ := h
    obtain ⟨s,rfl⟩ := Sample.surjective (C.bc g) p
    exact (spot g s).mpr (c s) hp

  obtain ⟨_,⟨r,rfl⟩,hr,t⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    ne cl.isOpen_compl
  have gr : IsUnit (g r) := by
    change g r ∉ IsLocalRing.maximalIdeal k at hr
    exact IsLocalRing.notMem_maximalIdeal.mp hr
  change R at r
  let a := algebraMap R (Localization.Away (r*d))
  have unit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (r*d)) (r*d)
  rw [map_mul,Commute.isUnit_mul_iff (Commute.all ..)] at unit

  have hs : IsUnit (g (r*d)) := by rw [map_mul]; exact gr.mul (isUnit_iff_ne_zero.mpr hd)
  refine ⟨_,_,a,IsLocalization.Away.lift _ hs,
    RingHom.ext (IsLocalization.Away.lift_eq (S := Localization.Away (r*d)) _ hs),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr ?_),
    fun s => (spot a s).mp ?_,unit.2⟩
  · infer_instance
  · intro h
    have hw : X.scheme.hom (X.bcProj a s.spot) ∈ W := ⟨_,h,rfl⟩
    refine (t ?_) hw
    rw [← Scheme.Hom.comp_apply,(X.isPullback_bc a).w,Scheme.Hom.comp_apply]
    change a r ∉ ((X.bc a).scheme.hom s.spot).asIdeal
    exact fun mem => (Ideal.IsPrime.ne_top') (Ideal.eq_top_of_isUnit_mem _ mem unit.1)


namespace Strand

variable {S T : Type} [CommRing S] [CommRing T]
variable {a : R →+* S}
variable {D : Ctx (X.bc g)}
variable (i : D ⟶ C.bc g)

def reread (b : S →+* k) (co : b.comp a = g) :
    (C.bc a).Palette →+* D.Palette := by
  subst g
  exact (retouch i).toRingHom.comp ((C.bc a).steep b)

def Landed (n : ℕ) (U : Two D.Code) (V : Three C.Code) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k) (co : b.comp a = g),
  Etale (spMap a) ∧
  ∃ y, Triple (tri (Code.bc a) V) y ∧ fee n y = 0 ∧ Cuts y.1 y.2.1 ∧
    ∃ x, Pair U x ∧ tri (reread i b co) y = claim n x

-- Going from a provisional landing (unit away from a denominator,
-- cuts only on the geometric fiber) to a full one.
lemma reread_triangle {b : S →+* k} {r : S →+* T} {s : T →+* k}
    (e : s.comp r = b) (co : b.comp a = g) (h : s.comp (r.comp a) = g)
    (x : (C.bc a).Palette) :
    reread i s h ((C.bc a).steep r x) = reread i b co x := by
  subst b
  subst g
  rfl

variable {n : ℕ} {U : Two D.Code} {V : Three C.Code}

lemma ground [UniversallyClosed X.scheme.hom]
    (et : Etale (spMap a)) (b : S →+* k) (co : b.comp a = g)
    {d : S} (hd : b d ≠ 0)
    (y : Three (C.bc a).Palette) (hy : Triple (tri (Code.bc a) V) y)
    (he : d • fee n y = 0)
    (x : Two D.Palette) (hx : Pair U x)
    (c : Cuts (claim n x).1 (claim n x).2.1)
    (w : tri (reread i b co) y = claim n x) :
    Landed i n U V := by
  have : UniversallyClosed (X.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (P := @UniversallyClosed) (X.isPullback_bc a) inferInstance
  have c₀ : Cuts ((C.bc a).steep b y.1) ((C.bc a).steep b y.2.1) := by
    subst g
    rw [← w] at c
    exact Cuts.of_refinement i (hy.left.steep b) (hy.right.steep b) c

  obtain ⟨T,_,r,s,e,et',ct,u⟩ := spread hy.left hy.right c₀ d hd
  have h : s.comp (r.comp a) = g := by rw [← RingHom.comp_assoc,e,co]
  refine ⟨T,_,_,_,h, by rw [spMap_comp]; infer_instance, tri ((C.bc a).steep r) y,
    ⟨hy.left.steep r,hy.right.steep r,hy.cross.steep r⟩,?_,ct,x,hx,?_⟩
  · have hh := congrArg ((C.bc a).steep r) he
    rw [steep_smul,map_fee,map_zero] at hh
    exact u.smul_eq_zero.mp hh
  · rw [← w]
    exact Prod.ext (reread_triangle i e co h _) (Prod.ext
      (reread_triangle i e co h _) (reread_triangle i e co h _))

lemma reread_cloth (b : S →+* k) (co : b.comp a = g) (A : Cloth C) (x : A.I → S) :
    reread i b co (A.showAt (.bc C a) x) = (A.dawned i).showHome (b ∘ x) := by
  subst g
  change retouch i ((C.bc a).steep b _) = _
  rw [Cloth.showAt,Screen.bc_lay,Cloth.showHome_eq]
  simp only [map_sum,steep_smul,map_smul]
  rfl

lemma reread_many (b : S →+* k) (co : b.comp a = g) (P : Three (Cloth C)) (x : J P → S) :
    tri (reread i b co) (many P (.bc C a) x) =
      many (tri (Cloth.dawned i) P) (.home D) (b ∘ x) :=
  Prod.ext (reread_cloth i b co ..)
    (Prod.ext (reread_cloth i b co ..) (reread_cloth i b co ..))

lemma sail [UniversallyClosed X.scheme.hom] [IsAlgClosed k]
    {G : Gate (X.bc g)} (sn : Snip n U G)
    (e : V.1 * V.2.1 = V.2.2^(n+1))
    (w : tri (sun i) V = claim n U)
    {H} (h : Fits U H)
    {P : Three (Cloth C)}
    (hl : Roll i V.1 P.1) (hr : Roll i V.2.1 P.2.1) (hc : Roll i V.2.2 P.2.2)
    {Q} (hq : Roll i (V.1 * V.2.1) Q) :
    Landed i n U V := by
  let P' := tri (Cloth.dawned i) P
  have p : Toned V P := ⟨hl.mono,hr.mono,hc.mono⟩
  have hp : Tracks (claim n U) P' := by
    rw [← w]; exact ⟨hl.optimal,hr.optimal,hc.optimal⟩
  have hq' : Cloth.Basis (target n U) (Q.dawned i) := by
    change Cloth.Basis ((claim n U).1 * (claim n U).2.1) _
    rw [← w]
    simpa [tri] using hq.optimal

  obtain ⟨d,hd,cover⟩ := hq.cover
  obtain ⟨F,t⟩ := write_tax p e cover

  obtain ⟨T,_,a,b,co,et,y,e,x,hx,c,w⟩ := score (g := g) sn h hp hq' F hd
    (fun z => by rw [Algebra.smul_def]; exact t (dawn i) z)
    (fun z v => by rw [Algebra.smul_def]; exact t.rate (dawn i) z v)

  refine ground i et b co (d := a d) (by rw [← co] at hd; exact hd)
    _ (p.bc a y) ?_ x hx c ((reread_many ..).trans w)
  have e' := t (.bc C a) y
  rw [show F.app a y = (0:Q.I → T) from e, Cloth.showAt_zero] at e'
  rw [Algebra.smul_def]
  exact e'.symm

end Strand

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
