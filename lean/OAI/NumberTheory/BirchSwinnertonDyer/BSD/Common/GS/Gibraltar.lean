module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Feeder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Anchor.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict

/-!
# Inflation-restriction over a finite Galois extension
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory Function CRep

attribute [local irreducible] galPts

variable {K L : Type} [Field K] [Field L]
    (G : GS K) [G.LocallyFiniteType] (D : Slice)

local notation "M" => D.rep G.galPts
local notation "N_" i:max => D.rep (galPts (G.bc i))

private lemma turn {i k : K →+* L} {f : L →+* L} (hc : f.comp i = k)
    (j : GalLift i) (j' : GalLift k) (s : GalLift f) (g : GalAbs K)
    (h : ∀ x, j'.hom (g x) = s.hom (j.hom x)) :
    (∀ b, g * j.restrict (s.restrict b) = j'.restrict b * g) ∧
    ∃ v : (N_ i).res s.restrict ⟶ N_ k,
      (∀ x : M, v (G.liftSlice D j x) = G.liftSlice D j' ((M).ρ g x)) ∧
        ∀ x, mapH1 s.restrict v x = G.feed D f hc x := by
  subst k
  refine ⟨(s.comp j).restrict_conj j' g h,
    (G.bc i).liftSlice D s,fun x => Subtype.ext ?_,
    fun x => ((G.bc i).bcSlice_apply D s x).symm⟩
  have hx := G.galLift_conj (s.comp j) j' g h x
  rw [galLift_comp] at hx
  exact hx.symm

variable [Algebra K L] [FiniteDimensional K L]
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

local notation "ι" => algebraMap K L
local notation "J" => GalLift.ofAlgHom j
local notation "φ" => GalAbs.restrict j
local notation "u" => G.liftSlice D J

private lemma bij : Bijective u := by
  let e : G.galPts.res φ ≃+ (G.bc ι).galPts :=
    AddEquiv.ofBijective (G.galLift J).hom.toAddMonoidHom
      ⟨G.galLift_injective J, G.galLift_surjective J (GalAbs.lift_surjective j)⟩
  exact ⟨fun _ _ h => Subtype.ext (e.injective (Subtype.ext_iff.mp h)),
    fun x => ⟨D.map e.symm.toAddMonoidHom x,Subtype.ext (e.apply_symm_apply x.val)⟩⟩

private lemma bijH : Bijective (u).H1 := by
  have := Hom.isIso_of_bijective_discrete u (bij G D j)
  exact (h1Congr (asIso u)).bijective

omit [FiniteDimensional K L] in
private lemma proc (x : G.S1 D) :
    G.bcSlice D ι x = (u).H1 ((M).restH1 φ x) := by
  rw [G.bcSlice_apply D J,mapH1_eq]; rfl

private lemma inject (inj : Injective ((M).restH1 φ)) : Injective (G.bcSlice D ι) := by
  intro _ _ h
  rw [proc G D j,proc G D j] at h
  exact inj ((bijH G D j).injective h)

variable [IsGalois K L]

local notation "q" => GalAbs.quotient (GalAbs.embedding j)

section
omit [FiniteDimensional K L]

private lemma conjugate_lift (g : GalAbs K) :
    ∃ s : GalLift (q g).toAlgHom.toRingHom, ∀ x, j (g x) = s.hom (j x) := by
  let e := GalAbs.liftEquiv j
  let h := (j.comp (g.toAlgHom.comp e.symm.toAlgHom)).toRingHom
  have hj x : h (j x) = j (g x) := by
    change j (g (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨GalLift.ofHom h (RingHom.ext fun x => ?_),fun x => (hj x).symm⟩
  change h (algebraMap _ _ x) = algebraMap _ _ (q g x)
  rw [← GalAbs.embedding_commutes j, hj, ← GalAbs.quotient_apply,
    GalAbs.embedding_commutes]

private lemma conj (g : GalAbs K) :
    ∃ (ψ : GalAbs L →ₜ* GalAbs L) (v : (N_ ι).res ψ ⟶ N_ ι),
      (∀ b, g * φ (ψ b) = φ b * g) ∧
      (∀ x : M, v (u x) = u ((M).ρ g x)) ∧
      ∀ x, mapH1 ψ v x = G.deck D (q g).toAlgHom x := by
  obtain ⟨s,h⟩ := conjugate_lift j g
  obtain ⟨hψ,v,hv,hdeck⟩ := turn G D (q g).toAlgHom.comp_algebraMap J J s g h
  exact ⟨_,v,hψ,hv,hdeck⟩

include G D in
private lemma normal (g : GalAbs K) (b : GalAbs L) : ∃ a, g * φ a = φ b * g := by
  obtain ⟨ψ,_,hψ,-⟩ := conj G D j g
  exact ⟨_,hψ b⟩

end

variable [CharZero L]

private lemma passes (hn : ∀ x, Anchor.Fixed (M) φ x → x = 0) :
    Injective (G.bcSlice D ι) ∧
    ∀ x : (G.bc ι).S1 D, (∃ y, G.bcSlice D ι y = x) ↔
      ∀ g : Gal(L/K), G.deck D g.toAlgHom x = x := by
  refine ⟨inject G D j (Anchor.inj (M) φ (normal G D j) hn),fun x => ?_⟩
  constructor
  · rintro ⟨_,rfl⟩ g; rw [deck_bcSlice]
  intro hx
  obtain ⟨x,rfl⟩ := (bijH G D j).surjective x
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  obtain ⟨y,hy⟩ := Anchor.lifts (M) φ (normal G D j) hn (GalAbs.restrict_isOpenEmbedding j) z <| by
    intro g
    obtain ⟨ψ,v,hψ,hv,eq⟩ := conj G D j g
    exact Anchor.climbs_of_fixed (M) φ u (bij G D j) g ψ v
      (GalAbs.restrict_injective j) hψ hv z ((eq _).trans (hx _))
  use H1.mk y
  rw [proc G D j,restH1_mk,hy]
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
private lemma point (x : M) (hx : Anchor.Fixed (M) φ x) :
    ∃ y : G.pts L, (G.bc ι).galPoint y = (u x).val := by
  refine (G.bc ι).galPoint_surj _ fun b => ?_
  have h : (N_ ι).ρ b (u x) = u x :=
    ((u).comm b x).symm.trans (congrArg u (hx b))
  exact Subtype.ext_iff.mp h

/-- Inflation-restriction: with no invariants, restriction identifies H¹
with deck invariants. -/
public theorem bcSlice_pass {p : Nat.Primes} (hD : D ≤ .pri p) (h : NoP (G.pts L) p) :
    Injective (G.bcSlice D ι) ∧
    ∀ x, (∃ y, G.bcSlice D ι y = x) ↔
      ∀ g : Gal(L/K), G.deck D g.toAlgHom x = x := by
  let j := GalAbs.lift K L
  refine passes G D j fun x hx => ?_
  obtain ⟨y,hy⟩ := point G D j x hx
  have hym : (G.bc ι).galPoint y ∈ (Slice.pri p).cut _ := by rw [hy]; exact hD _ (Subtype.property _)
  obtain ⟨a,ha⟩ := hym
  rw [← map_nsmul,map_eq_zero_iff _ (G.bc ι).galPoint_injective] at ha
  rw [h.pri ⟨a,ha⟩,map_zero] at hy
  exact (bij G D j).injective ((Subtype.ext hy.symm).trans (map_zero _).symm)

omit [CharZero L] in
private lemma exp (g : GalAbs K) :
    ∃ a, φ a = g ^ Module.finrank K L := by
  apply (GalAbs.mem_range_restrict j _).mpr
  intro x
  rw [← GalAbs.quotient_apply,map_pow,← IsGalois.card_aut_eq_finrank,pow_card_eq_one']
  rfl

include j in
private lemma stable (hs : Surjective (G.extend K L))
    (hn : ∀ x : G.pts L, Module.finrank K L • x = 0 → x = 0) :
    Injective (G.bcSlice D ι) := by
  refine inject G D j (Anchor.inj_stable (M) φ (normal G D j) ?_ _ (exp j) ?_)
  · intro x hx g
    obtain ⟨y,hy⟩ := point G D j x hx
    obtain ⟨y,rfl⟩ := hs y
    have e : G.galPoint y = x.val :=
      G.galLift_injective J ((G.galLift_galPoint J y).trans hy)
    exact Subtype.ext (by rw [Slice.rep_ρ_val,← e,ρ_galPoint])
  · intro x hx he
    obtain ⟨y,hy⟩ := point G D j x hx
    have e : Module.finrank K L • u x = 0 :=
      (map_nsmul _ _ _).symm.trans ((congrArg u he).trans (map_zero _))
    rw [hn y ((G.bc ι).galPoint_injective (by
      rw [map_nsmul,map_zero,hy]; exact Subtype.ext_iff.mp e)),map_zero] at hy
    exact (bij G D j).injective ((Subtype.ext hy.symm).trans (map_zero _).symm)

/-- Inflation-restriction: injectivity on H¹ (any slice) if points
come from downstairs and have no torsion at the degree. -/
public theorem bcSlice_stable (hs : Surjective (G.extend K L))
    (hn : ∀ x : G.pts L, Module.finrank K L • x = 0 → x = 0) :
    Injective (G.bcSlice D ι) :=
  stable G D (GalAbs.lift K L) hs hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
