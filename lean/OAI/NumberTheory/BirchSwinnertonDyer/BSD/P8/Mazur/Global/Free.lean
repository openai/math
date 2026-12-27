module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Ballast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# H¹: torsion-freeness; freeness under residual vanishing
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global

open Common Function P6 Length Brand CRep Module
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G]

/-! ### Saturation -/

section

variable [IsLocalRing R] {M : CRep R G}
variable {I : Type} [Finite I] (b : Basis I R M)
variable (van : ∀ x : M, (∀ g i, ¬ IsUnit (b.repr (M.coboundary x g) i)) →
  ∀ i, ¬ IsUnit (b.repr x i))
include van

lemma surj_dual : Surjective M.coboundary.dualMap := by
  classical
  have := Free.of_equiv b.equivFun.symm
  have := Module.Finite.of_basis b
  rcases eq_top_or_exists_le_coatom M.coboundary.dualMap.range with h | ⟨L,max,le⟩
  · exact LinearMap.range_eq_top.mp h
  have := isSimpleModule_iff_isCoatom.mpr max
  obtain ⟨i,hi⟩ : ∃ i, b.dualBasis i ∉ L := by
    by_contra! h
    exact max.1 (top_unique (by rw [← b.dualBasis.span_eq]
                                exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)))
  have hn : L.mkQ (b.dualBasis i) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero L).mp hi
  obtain ⟨v,e⟩ := projective_lifting_property _ L.mkQ
    (IsSimpleModule.toSpanSingleton_surjective R hn)
  obtain ⟨x,rfl⟩ := (evalEquiv R M).surjective v
  have hx (f : Dual R M) : f x • L.mkQ (b.dualBasis i) = L.mkQ f :=
    DFunLike.congr_fun e f
  have : ¬ IsUnit (b.dualBasis i x) := by
    rw [Basis.dualBasis_apply]
    refine van x (fun g j u => ?_) _
    let l := (b.coord j).comp (Z1.eval g)
    exact hn <| u.smul_eq_zero.mp
      ((hx (M.coboundary.dualMap l)).trans
        ((Submodule.Quotient.mk_eq_zero L).mpr (le ⟨l,rfl⟩)))
  have u := (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left this
  exact (hn <| u.smul_eq_zero.mp (by rw [sub_smul, one_smul, hx, sub_self])).elim

lemma section_exists : ∃ s : M.H1 →ₗ[R] M.Z1, ∀ x, H1.mk (s x) = x := by
  choose v hv using fun i => surj_dual b van (b.coord i)
  let l := b.equivFun.symm.toLinearMap.comp (LinearMap.pi v)
  have hl (x) : l (M.coboundary x) = x :=
    b.equivFun.symm_apply_eq.mpr (funext fun i => DFunLike.congr_fun (hv i) x)
  let f := LinearMap.id - M.coboundary.comp l
  have ker : M.coboundary.range ≤ f.ker := by
    rintro _ ⟨x,rfl⟩
    exact sub_eq_zero.mpr (congrArg M.coboundary (hl x).symm)
  refine ⟨M.coboundary.range.liftQ f ker, fun y => ?_⟩
  obtain ⟨z,rfl⟩ := H1.mk_surjective y
  change H1.mk (z - M.coboundary _) = _
  rw [map_sub, H1.mk_coboundary, sub_zero]

lemma saturated [CompactSpace M] [T2Space M] [IsDomain R] (x : M.H1) (d : R)
    (h : ∀ f : Dual R M.H1, d ∣ f x) : ∃ y, x = d • y := by
  obtain ⟨s,hs⟩ := section_exists b van
  have hall (g : G) : ∃ v, s x g = d • v := by
    choose r hr using fun i => h ((b.coord i).comp ((Z1.eval g).comp s))
    obtain ⟨v,rfl⟩ := b.equivFun.surjective r
    exact ⟨v, b.equivFun.injective (by rw [map_smul]; exact funext hr)⟩
  choose v hv using hall
  suffices ∃ z : M.Z1, s x = d • z by
    obtain ⟨z,hz⟩ := this
    exact ⟨H1.mk z, by rw [← map_smul, ← hz, hs]⟩
  by_cases hd : d = 0
  · exact ⟨0, Z1.ext fun g => by rw [hv, hd, zero_smul, zero_smul]; rfl⟩
  have := Free.of_equiv b.equivFun.symm
  have e := smul_right_injective M hd
  refine ⟨.mk v ?_ ?_, Z1.ext hv⟩
  · apply ((continuous_const_smul d).isClosedEmbedding e).isEmbedding.continuous_iff.mpr
    dsimp only [Function.comp_def]
    exact funext hv ▸ (s x).continuous
  · intro g k
    apply e
    dsimp only
    rw [smul_add, ← map_smul, ← hv, ← hv, ← hv, Z1.mul]

end

/-! ### A rank-one saturated module over a UFD -/

section

variable [IsDomain R] [UniqueFactorizationMonoid R]
variable {A : Type} [AddCommGroup A] [Module R A]
variable (sat : ∀ (x : A) (d : R), (∀ f : Dual R A, d ∣ f x) → ∃ y, x = d • y)
include sat

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma probe {x : A} (hx : x ≠ 0) : ∃ f : Dual R A, f x ≠ 0 := by
  by_contra! h
  obtain ⟨y,hy⟩ := sat x 0 (by simpa)
  exact hx (hy.trans (zero_smul ..))

omit [UniqueFactorizationMonoid R] in
lemma cancel {d : R} (hd : d ≠ 0) {x y : A} (he : d • x = d • y) : x = y := by
  by_contra h
  obtain ⟨f,hf⟩ := probe sat (sub_ne_zero.mpr h)
  exact mul_ne_zero hd hf (show d • f (x-y) = 0 by
    rw [← map_smul, smul_sub, he, sub_self, map_zero])

omit [IsDomain R] in
lemma primitive {x : A} (hx : x ≠ 0) :
    ∃ z : A, z ≠ 0 ∧ ∀ d : R, (∀ f : Dual R A, d ∣ f z) → IsUnit d := by
  obtain ⟨f,hf⟩ := probe sat hx
  let s := {r : R | r ∈ Set.range f ∧ r ≠ 0}
  have hs : s.Nonempty := ⟨_,⟨_,rfl⟩,hf⟩
  let w : WellFounded (@DvdNotUnit R _) := wellFounded_dvdNotUnit
  obtain ⟨⟨z,hz⟩,nz⟩ := w.min_mem s hs
  refine ⟨z, fun e => nz (by rw [← hz, e, map_zero]), fun d hd => ?_⟩
  obtain ⟨y,rfl⟩ := sat z d hd
  rw [map_smul, smul_eq_mul, mul_comm] at hz
  have ny : f y ≠ 0 := fun e => nz (by rw [← hz, e, zero_mul])
  by_contra hu
  exact w.not_lt_min s ⟨⟨_,rfl⟩,ny⟩ ⟨ny, d, hu, hz.symm⟩

lemma line (P : Ideal R) [P.IsPrime] (t : A →ₗ[R] Localization.AtPrime P)
    [IsLocalizedModule P.primeCompl t] :
    Nonempty (A ≃ₗ[R] R) := by
  have i : Injective t := by
    intro x y h
    obtain ⟨c,hc⟩ := IsLocalizedModule.exists_of_eq (S := P.primeCompl) h
    exact cancel sat (show (c.val : R) ≠ 0 from fun e => c.property (e ▸ P.zero_mem)) hc
  obtain ⟨x,hx⟩ : ∃ x : A, x ≠ 0 := by
    obtain ⟨⟨x,c⟩,hx⟩ := IsLocalizedModule.surj P.primeCompl t 1
    change c.val • 1 = t x at hx
    rw [Algebra.smul_def, mul_one] at hx
    exact ⟨x,fun e => (IsLocalization.map_units (Localization.AtPrime P) c).ne_zero (by rw [hx,e,map_zero])⟩
  obtain ⟨z,hz,h⟩ := primitive sat hx
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton R A z) ⟨?_,?_⟩).symm⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro d hd
    by_contra hn
    exact hz (cancel sat hn (hd.trans (smul_zero _).symm))
  intro y
  obtain ⟨a,b,c,ha,hb⟩ := IsLocalization.surj₂ P.primeCompl _ (t z) (t y)
  have na : a ≠ 0 := by
    intro e
    rw [e,map_zero] at ha
    exact mul_ne_zero ((map_ne_zero_iff _ i).mpr hz) (IsLocalization.map_units _ c).ne_zero ha
  have eq : a • y = b • z := i (by rw [map_smul,map_smul,Algebra.smul_def,Algebra.smul_def,← ha,← hb]; ring)
  obtain ⟨a',b',c',rel,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors a na b
  have e : a' • y = b' • z :=
    cancel sat (left_ne_zero_of_mul na) (by rw [← mul_smul, ← mul_smul, eq])
  have u := h a' (fun f => rel.dvd_of_dvd_mul_left
    ⟨f y, show b' • f z = a' • f y by rw [← map_smul, ← map_smul, e]⟩)
  obtain ⟨v,hv⟩ := u.dvd (a := b')
  exact ⟨v, cancel sat u.ne_zero (show a' • (v • z) = _ by rw [← mul_smul, ← hv, e])⟩

end

/-! ### Crew consequence -/

variable {E : EC ℚ} {S : Finset Primes} {hs : E.Eligible p S} {τ : Branch p}

@[expose] public def Vanished (hs : E.Eligible p S) (τ : Branch p) : Prop :=
  ∀ x : Crew hs τ, (∀ g i, ¬ IsUnit ((Crew hs τ).coboundary x g i)) →
    ∀ i, ¬ IsUnit (x i)

public theorem free (h : Vanished hs τ)
    (P : Ideal (Λ p)) [P.IsPrime]
    (lin : LocalizedModule P.primeCompl (Crew hs τ).H1 ≃ₗ[Localization.AtPrime P]
      Localization.AtPrime P) :
    Nonempty ((Crew hs τ).H1 ≃ₗ[Λ p] Λ p) := by
  let b : Basis _ (Λ p) (Crew hs τ) := Pi.basisFun (Λ p) E.cofShape
  have := Brand.compact p
  have : CompactSpace (Crew hs τ) := inferInstanceAs (CompactSpace (E.cofShape → Λ p))
  have : T2Space (Crew hs τ) := inferInstanceAs (T2Space (E.cofShape → Λ p))
  let e := lin.restrictScalars (Λ p)
  let f := LocalizedModule.mkLinearMap P.primeCompl (Crew hs τ).H1
  have := IsLocalizedModule.of_linearEquiv P.primeCompl f e
  refine line (saturated b ?_) P (e.toLinearMap.comp f)
  intro x
  simp only [b, Pi.basisFun_repr]
  exact h x

/-! ### Without residual vanishing: torsion-freeness -/

open Patch
open PowerSeries (C)

lemma gain {r v : Λ p} (hr : r ≠ 0)
    (hits : ∀ g, r ∣ (E.gear p (wind τ) g - 1).det * v) : r ∣ v := by
  obtain ⟨k,hk⟩ := E.exists_comm_det p
  change E.axle p k ≠ 0 at hk
  let a : Λ p := C (E.axle p k)
  have ha : a ≠ 0 := (map_ne_zero_iff _ PowerSeries.C_injective).mpr hk
  obtain ⟨q,hq⟩ := exists_ne p
  let g := (ratPlace q).arithFrob
  let b := (E.gear p (wind τ) g - 1).det
  have hb : ¬ (p.val : Λ p) ∣ b := by
    have rich : Rich p (wind τ g) :=
      rich_char_nat τ _ q.prop.one_lt _ (cyc_arithFrob (ratPlace q) hq)
    have i : IsUnit (-1 : Matrix E.cofShape E.cofShape ℤ_[p]).det :=
      isUnit_one.neg.map (Matrix.detMonoidHom)
    have h := richDet rich _ (E.cof.act p g) i
    rw [map_neg,map_one,← sub_eq_neg_add] at h
    exact h
  have rel : IsRelPrime a b := by
    obtain ⟨n,hn⟩ := p_dvd p hk
    have h := (vertical_prime p).irreducible.isRelPrime_iff_not_dvd.mpr hb
    exact h.pow_left.of_dvd_left hn
  have h := hits (EC.axis k)
  rw [E.axle_det] at h
  obtain ⟨x,hx⟩ : r ∣ a * v := h
  obtain ⟨y,hy⟩ : r ∣ b * v := hits g
  have : b * x = a * y := mul_left_cancel₀ hr (by linear_combination a*hy - b*hx)
  obtain ⟨u,rfl⟩ := rel.dvd_of_dvd_mul_left ⟨_,this⟩
  exact ⟨u,mul_left_cancel₀ ha (by rw [hx]; ring)⟩

public theorem plain (r : Λ p) (hr : r ≠ 0) (x : (Crew hs τ).H1) (hx : r • x = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  obtain ⟨v,hv⟩ := (H1.mk_eq_zero_iff (r • z)).mp (by rw [map_smul,hx])
  have hit (i) : r ∣ v i := by
    refine gain (E := E) (τ := τ) hr (fun g => ?_)
    let M := E.gear p (wind τ) g - 1
    have h : act M v = r • z (GalS.proj ℚ S g) := by
      dsimp only [M]
      rw [sub_act,one_act]
      exact congrArg (fun f : (Crew hs τ).Z1 => f (GalS.proj ℚ S g)) hv
    have e := congrArg (act M.adjugate) h
    rw [← mul_act, Matrix.adjugate_mul, smul_act, one_act, act_smul] at e
    exact ⟨_,congrFun e i⟩
  choose w hw using hit
  have eq : v = r • (w : Crew hs τ) := funext hw
  rw [eq,map_smul] at hv
  refine (H1.mk_eq_zero_iff _).mpr ⟨w,Z1.ext fun g => funext fun i => ?_⟩
  exact mul_left_cancel₀ hr (congrArg (fun f : (Crew hs τ).Z1 => f g i) hv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global
