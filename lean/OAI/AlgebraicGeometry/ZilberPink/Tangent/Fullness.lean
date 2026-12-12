module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Paths
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Coordinate
import OAI.NumberTheory.Transcendence.PeriodSystems.GenericEtaleLoops
import OAI.AlgebraicGeometry.EtaleOpenImmersions
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
Connectedness, fullness at a smooth coordinate.
Route fullness from OAI.NumberTheory.Transcendence.IteratedPeriods.LensFull.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {A R W : Type} [CommRing A] [CommRing R] [CommRing W]

open Polynomial PrimeSpectrum

private lemma abovePt {t : A} {e : ℕ+} (p : PrimeSpectrum (Root t e)) (x : PrimeSpectrum A)
    (h : t ∈ x.asIdeal) (hp : comap (Root.base t e) p = x)
    (f) : AdjoinRoot.mk _ f ∈ p.asIdeal ↔ Polynomial.eval 0 f ∈ x.asIdeal := by
  subst x
  change Root.base t e t ∈ p.asIdeal at h
  rw [← Root.pow] at h
  have hm := p.isPrime.mem_of_pow_mem _ h
  conv_lhs => rw [← modByMonic_add_div f X, modByMonic_X, map_add,map_mul]
  exact Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hm)

lemma Root.connected [PreconnectedSpace (PrimeSpectrum A)]
    (t : A) (e : ℕ+) (x : A →+* ℂ) (hx : x t = 0) :
    ConnectedSpace (PrimeSpectrum (Root t e)) := by
  let y := lift t e x 0 (by rw [hx,zero_pow e.pos.ne'])
  let p : PrimeSpectrum (Root t e) := ⟨RingHom.ker y, RingHom.ker_isPrime y⟩
  let g := comap (base t e)
  have h : t ∈ (g p).asIdeal := show y (base t e t) = 0 from
    (lift_base ..).trans hx
  have := finite t e
  have : Module.Free A (Root t e) := .of_basis (AdjoinRoot.powerBasisAux' (monic t e))
  have ho : IsOpenMap g := isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  have hc : IsClosedMap g := isClosedMap_comap_of_isIntegral _ Algebra.IsIntegral.isIntegral
  have aux (s : Set (PrimeSpectrum (Root t e))) (hs : IsClopen s) (hne : s.Nonempty) : p ∈ s := by
    have cl : IsClopen (g '' s) := ⟨hc s hs.isClosed,ho s hs.isOpen⟩
    obtain ⟨q,hq,eq⟩ := (cl.eq_univ (hne.image g)).ge (Set.mem_univ (g p))
    have : p = q := PrimeSpectrum.ext (by
      ext a
      obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective a
      exact (abovePt p _ h rfl f).trans (abovePt q _ h eq f).symm)
    rwa [this]
  have : PreconnectedSpace (PrimeSpectrum (Root t e)) := preconnectedSpace_iff_clopen.mpr fun s hs => by
    rcases s.eq_empty_or_nonempty with r|r
    · exact .inl r
    · exact .inr (Set.eq_univ_iff_forall.mpr fun q => of_not_not fun hn =>
        (aux sᶜ hs.compl ⟨q,hn⟩ (aux s hs r)))
  exact ⟨⟨p⟩⟩

lemma Clear.regular [Algebra ℚ A] {t : A} (h : Clear t) : t ∈ nonZeroDivisors A := by
  let := (axis t).toAlgebra
  have : Module.Flat ℚ[X] A := h.flat
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  have : (X : ℚ[X]) • y = 0 := by
    rw [Algebra.smul_def]; change axis t X * _ = _; rwa [axis_X]
  exact (smul_eq_zero.mp this).resolve_left X_ne_zero

lemma Edge.clear (E : Edge R W) : Clear E.t := E.smooth

lemma Edge.loc_injective (E : Edge R W) : Function.Injective E.loc := by
  let := E.loc.toAlgebra
  have := E.away
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr E.clear.regular)

lemma Edge.connected (E : Edge R W) : ConnectedSpace (PrimeSpectrum E.A) := by
  have := E.conn
  have : PreconnectedSpace (PrimeSpectrum E.A) := ((denseRange_comap_iff_ker_le_nilRadical E.loc).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot E.loc).symm.mpr E.loc_injective]; exact bot_le)).preconnectedSpace
    (continuous_comap E.loc)
  exact ⟨(inferInstance : (Nonempty (PrimeSpectrum W))).map (comap E.loc)⟩

open _root_.AlgebraicGeometry

variable [Algebra ℚ A]

private lemma irr {t : A} (h : Clear t) [ConnectedSpace (PrimeSpectrum A)] :
    IrreducibleSpace (Sp A) := by
  have : ConnectedSpace (Sp A) := ‹ConnectedSpace (PrimeSpectrum A)›
  have : Smooth (Sp.map (algebraMap ℚ A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr h.smooth)
  have := (Sp.map (algebraMap ℚ A)).isIntegral_of_smooth
  infer_instance

lemma Clear.conn {t : A} (h : Clear t) [ConnectedSpace (PrimeSpectrum A)]
    [Algebra A W] [IsLocalization.Away t W] :
    ConnectedSpace (PrimeSpectrum W) := by
  have := irr h
  have hi := IsLocalization.injective W (Submonoid.powers_le.mpr h.regular)
  have : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial W := hi.nontrivial
  have : Nonempty (Sp W) := inferInstanceAs (Nonempty (PrimeSpectrum W))
  have : IsOpenImmersion (Sp.map (algebraMap A W)) := .of_isLocalization t
  have := (Sp.map (algebraMap A W)).isOpenEmbedding.irreducibleSpace
  exact inferInstanceAs (ConnectedSpace (Sp W))

lemma Edge.full (E : Edge R W) (u v : W →+* ℂ) :
    Function.Surjective (send (x := u) (y := v) E.loc rfl rfl) := by
  let := E.loc.toAlgebra
  have := E.away
  have := E.connected
  have := irr E.clear
  have : Smooth (Sp.map (algebraMap ℚ E.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr E.clear.smooth)
  have : IsOpenImmersion (Sp.map E.loc) := IsOpenImmersion.of_isLocalization E.t (S := W)
  suffices ∀ {a b} (i : (Sp.map E.loc).pt (Sp.pt u) = a) (j : (Sp.map E.loc).pt (Sp.pt v) = b),
      Function.Surjective (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath (Sp.map E.loc) i j) from this (seat E.loc rfl) (seat E.loc rfl)
  intro a b i j
  cases i; cases j
  exact OAI.AlgebraicGeometry.EtalePath.surjective_map_of_openImmersion (Sp.map (algebraMap ℚ E.A)) (Sp.map E.loc) (EtalePathAction.seat u) (EtalePathAction.seat v)

end OAI.AlgebraicGeometry.ZilberPink.Tangent
