module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Surplus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato.Via
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vessel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Branch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.API

/-!
# Transport of the one-sided inequalities

Different isogenous curves, varying the vanes, supports, and denominators.

As in the statement translation we can use étale cohomology for the
source and target. This avoids having to pick common supports for H²:
the intrinsic module is the compact sheaf cohomology on Spec ℤ[1/p].
For H¹ use the absolute cocycle presentation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Patch Brand _root_.CategoryTheory CategoryTheory Function Comparator.Kato
open Nat (Primes)

noncomputable section

variable {p : Primes}

section
variable {R : Type} [CommRing R] {T : Submonoid R}
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {t : R}

private lemma cancel (f : X →ₗ[R] Y) (g : Y →ₗ[R] X) (h : ∀ x, g (f x) = t • x)
    (ht : t ∈ T) : Bijective (localized T g ∘ localized T f) := by
  have e : (localized T g).comp (localized T f) =
      LinearMap.lsmul (Localization T) _ (algebraMap R _ t) := by
    rw [localized,localized,Port.comp, show g.comp f = LinearMap.lsmul R _ t from
      LinearMap.ext h,Port.map_lsmul]
  rw [← LinearMap.coe_comp,e]
  exact (IsLocalization.map_units (Localization T) (⟨t,ht⟩ : T)).smul_bijective

private lemma local_bij (f : X →ₗ[R] Y) (g : Y →ₗ[R] X)
    (h : ∀ x, g (f x) = t • x) (k : ∀ y, f (g y) = t • y)
    (ht : t ∈ T) : Bijective (localized T f) :=
  ⟨(cancel f g h ht).1.of_comp, (cancel g f k ht).2.of_comp⟩

variable {M N : CRep R Γ} [CompactSpace M] [CompactSpace N]
    {m : M.Spool} {n : N.Spool} {s : BSDSpec.Kato.Shelf p}

private def wound (P : Coil s m 2 X) (Q : Coil s n 2 Y) (f : M ⟶ N) :
    X →ₗ[R] Y where
  __ := P.map Q (.of f)
  map_smul' r := P.map_smul Q (.of f) r r (map_smul f.hom r)

private lemma wound_comp (P : Coil s m 2 X) (Q : Coil s n 2 Y) (f : M ⟶ N) (g : N ⟶ M)
    (h : ∀ x, g (f x) = t • x) (x) :
    wound Q P g (wound P Q f x) = t • x := by
  rw [← P.map_scale, ← show (Wire.of g).comp (.of f) = .scale t from Wire.ext h,
    ← P.map_comp Q]
  rfl

omit [CompactSpace M] [CompactSpace N] in
private lemma board_comp (P : Panel p M X) (Q : Panel p N Y) (f : M ⟶ N) (g : N ⟶ M)
    (h : ∀ x, g (f x) = t • x) (x) :
    Q.linear P g (P.linear Q f x) = t • x := by
  rw [← P.map_scale, ← show (Wire.of g).comp (.of f) = .scale t from Wire.ext h,
    ← P.map_comp Q]
  rfl

end

variable {E E' : EC ℚ} {τ : Branch p} {S S' : Finset Primes} {n : ℕ}

open _root_.Matrix Matrix PowerSeries
open scoped PowerSeries.WithPiTopology

local notation "R" => Λ p
local notation "Z" => ℤ_[p]

open P4 GS.NatHom in
private lemma pullback (A : Type) [CommRing A] (u : E.toGS ⟶ E'.toGS) (w)
    (h : u ≫ w = n • 𝟙 _) (x) :
    w.cof.matrix.castInt A *ᵥ (u.cof.matrix.castInt A *ᵥ x) = (n : A) • x := by
  rw [mulVec_mulVec, ← castInt_mul, ← Coeff.comp_matrix, ← comp_cof, h,
    show (n • (𝟙 E.toGS)).cof = n • cof (𝟙 E.toGS) from map_nsmul (GS.cofHom ..) ..,
    Coeff.nsmul_matrix,id_cof,Coeff.id_matrix,castInt_nsmul,castInt_one,
    smul_mulVec,one_mulVec,Nat.cast_smul_eq_nsmul]

private def way (hs : E.Eligible p S) (hs' : E'.Eligible p S') (τ : Branch p)
    (u : E.toGS ⟶ E'.toGS) :
    (Crew hs τ).absGal ⟶ (Crew hs' τ).absGal where
  hom := actL R (u.cof.matrix.castInt R)
  cont := IsModuleTopology.continuous_of_linearMap _
  comm g _ := by
    have e : u.cof.matrix.castInt R = (u.cof.matrix.castInt Z).map C :=
      Matrix.ext fun _ _ => by simp
    change act _ (act (wind τ g • (E.cof.act p g).map C) _) =
      act (wind τ g • (E'.cof.act p g).map C) (act _ _)
    rw [e,← mul_act,← mul_act,Matrix.mul_smul,
      Matrix.smul_mul,← Matrix.map_mul,← Matrix.map_mul,u.cof.act]

private lemma way_back (hs : E.Eligible p S) (hs' : E'.Eligible p S') (τ : Branch p)
    (u : E.toGS ⟶ E'.toGS) (w) (h : u ≫ w = n • 𝟙 _) (x) :
    way hs' hs τ w (way hs hs' τ u x) = (n : R) • x := by
  change act _ (act (u.cof.matrix.castInt R) _) = _
  rw [act_eq,act_eq]
  exact pullback R u w h x

private lemma coil (hs : E.Eligible p S) (τ : Branch p) :
    Nonempty (Coil (Cabinet.shelf p) ((Crew hs τ).layerSpool.res (GalS.proj ℚ S))
      2 (minimal p (Crew hs τ))) := by
  obtain ⟨r⟩ := Cabinet.reading_nonempty p R
  obtain ⟨f,hf⟩ := Minimal.etLimit (Crew hs τ).layerSpool hs.mem (unramCrew hs τ) _ r
  exact ⟨⟨f,hf⟩⟩

private lemma depth (hs : E.Eligible p S) (hs' : E'.Eligible p S')
    (u : E.toGS ⟶ E'.toGS) (w) (h : u ≫ w = n • 𝟙 _) (h' : w ≫ u = n • 𝟙 _)
    {T : Submonoid (Λ p)} (ht : (n : R) ∈ T) :
    gauge T (minimal p (Crew hs τ)) = gauge T (minimal p (Crew hs' τ)) := by
  obtain ⟨P⟩ := coil hs τ
  obtain ⟨Q⟩ := coil hs' τ
  exact (LinearEquiv.ofBijective _ (local_bij _ _
    (wound_comp P Q _ _ (way_back hs hs' τ u w h))
    (wound_comp Q P _ _ (way_back hs' hs τ w u h')) ht)).length_eq

variable {y : E.cofShape → ℤ} {y' : E'.cofShape → ℤ} {b b' : ℤ_[p]}
    {z : Γ → E.cofShape → Λ p} {z' : Γ → E'.cofShape → Λ p}
    (h : E.Kato S τ y b z) (h' : E'.Kato S' τ y' b' z')

local notation "P" => crew h.eligible τ
local notation "Q" => crew h'.eligible τ

private lemma calls_pilot :
    (P).cls ⟨z,inCalls _ h⟩ = forgetPr _ (pilot h) :=
  galois_cls_of _ _ _ ⟨_,(pilot h).property.1⟩ (pilot_val h)

local notation "walk" => way h.eligible h'.eligible τ

private lemma pails (u : E.toGS ⟶ E'.toGS) (a d r : R)
    (e : a • (fun g => u.cof.matrix.castInt _ *ᵥ z g) =
      d • z' + r • E'.mast y' τ) :
    a • ((P).linear Q (walk u)) ((P).cls ⟨z,inCalls _ h⟩) =
      d • (Q).cls ⟨z',inCalls _ h'⟩ := by
  let c := cob p (Crew h'.eligible τ).absGal (fun i => (y' i : R))
  have hc : (Q).cls c = 0 := ((Q).zero _).mpr ⟨_,fun _ => rfl⟩
  have eq : a • (Wire.of (walk u)).call ⟨z,inCalls _ h⟩ =
      d • (⟨z',inCalls _ h'⟩ : crewCalls _ τ) + r • c := by
    refine Subtype.ext (funext fun g => ?_)
    change a • act (u.cof.matrix.castInt R) (z g) = _
    rw [act_eq]
    exact congrFun e g
  change a • (P).map Q _ _ = _
  rw [Panel.map_cls, ← map_smul, eq, map_add, map_smul, map_smul, hc, smul_zero, add_zero]

/-- Comparison between two instances of the minimal accounting. -/
public lemma aligned_iso (u : E.toGS ⟶ E'.toGS) (w)
    (eu : u ≫ w = n • 𝟙 _) (ew : w ≫ u = n • 𝟙 _)
    (v : Ideal (Λ p)) [v.IsPrime] (hv : v.height = 1) (hn : (n : R) ∉ v) :
    Aligned h h' v := by
  let T := v.primeCompl
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))
  obtain ⟨k,ku,hu⟩ := h.isogeny u ⟨n,pos,w,eu,ew⟩ h'.vane
  obtain ⟨l,kw,-⟩ := h'.isogeny w ⟨n,pos,u,ew,eu⟩ h.vane

  have rel : (n : Z) = l*k := by
    obtain ⟨x,hx⟩ := h.vane.pair_cast Z
    have hw := kw (u.cof.matrix.castInt _ *ᵥ x)
    rw [pullback _ _ _ eu, ku, E.brace_smul_right, hx, mul_one, mul_one] at hw
    exact hw
  have kmem : C k ∈ T := fun hk => hn (by
    rw [← map_natCast (C : Z →+* R), rel, map_mul]
    exact v.mul_mem_left _ hk)
  obtain ⟨c,hc,r,e⟩ := (hu.mono (Finset.subset_union_left (s₂ := S'))).unique
    (h'.mono Finset.subset_union_right)
  rw [← mul_assoc c, map_mul, map_mul, map_mul] at e
  refine aligned_of h h' v hv (depth _ _ u w eu ew hn)
    (LinearEquiv.ofBijective _ (local_bij _ _
      (board_comp P Q _ _ (way_back _ _ _ u w eu))
      (board_comp Q P _ _ (way_back _ _ _ w u ew)) hn))
    (C k) kmem (C c) ((map_ne_zero_iff C C_injective).mpr hc) ?_
  unfold holding entry shift
  rw [LinearEquiv.ofBijective_apply, localized, Port.on_inb, algebraMap_smul,
    algebraMap_smul, ← map_smul _ (C c * C k * C b), ← map_smul,
    ← calls_pilot h, ← calls_pilot h']
  exact congrArg _ (pails h h' u _ _ _ e)

/-- Independence of alignments from supports and all other choices. -/
public lemma aligned {y₂ b₂ z₂} (h₂ : E.Kato S' τ y₂ b₂ z₂)
    (v : Ideal (Λ p)) [v.IsPrime] (hv : v.height = 1) : Aligned h h₂ v :=
  aligned_iso (n := 1) h h₂ (𝟙 _) (𝟙 _) (by simp) (by simp) v hv
    (by rw [Nat.cast_one]; exact v.primeCompl.one_mem)

/-- It suffices to rescue at one support. -/
@[expose] public def Rescue (A : EC ℚ) (τ : Branch p)
    (v : Ideal (Λ p)) [v.IsPrime] : Prop :=
  ∃ S y b z, ∃ h : A.Kato S τ y b z, Safe h v

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
