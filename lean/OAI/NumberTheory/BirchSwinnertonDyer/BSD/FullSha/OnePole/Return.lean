module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.OnePole.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spreadable.SpreadComposite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-!
# A returning arc over an open in the parameter line
See `OnePole.exists_returns`: we take a finite étale "arc" near 0
all of whose sheets go through the identity, and extend it over an
open neighbourhood of the generic origin in the parameter line over our base.

The moving witness (a point near 0 in valuation terms but not mapping to
the identity) is carried around through several constructions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common CategoryTheory AlgebraicGeometry

namespace OnePole

open Polynomial IsLocalRing
open scoped nonZeroDivisors

variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]

private lemma disk_loc [Algebra R K] [IsFractionRing R K]
    [Algebra R[X] (Disk K)]
    (h : (algebraMap R[X] (Disk K)).comp C = (algebraMap K _).comp (algebraMap R K))
    (ht : algebraMap R[X] (Disk K) X = t K) :
    ∃ M : Submonoid R[X], IsLocalization M (Disk K) ∧ ∀ p ∈ M, p.eval 0 ≠ 0 := by
  let a := algebraMap R[X] (Disk K)
  let m := (maximalIdeal _).comap a
  have hm : X ∈ m := by
    change algebraMap R[X] (Disk K) X ∈ maximalIdeal _
    rw [ht]; exact (irr_t K).not_isUnit
  refine ⟨m.primeCompl, ?_, fun p hp hep => hp (m.mem_of_dvd ?_ hm)⟩
  case refine_2 =>
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  let B := Localization.AtPrime m
  let b := algebraMap R[X] B
  have hb (x : R⁰) : IsUnit ((b.comp C) x.val) := by
    have hu := (IsLocalization.map_units K x).map (algebraMap K (Disk K))
    rw [← RingHom.comp_apply, ← h] at hu
    exact IsLocalization.map_units B (⟨C x.val, fun hn => hn hu⟩ : m.primeCompl)
  obtain ⟨g, hg, gt⟩ := exists_eval_local (K := K) (IsLocalization.lift hb) (b X) (by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m B]
    exact Ideal.mem_map_of_mem b hm)

  have ga : g.comp a = b := Polynomial.ringHom_ext' (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, hg, IsLocalization.lift_comp])
    (by rw [RingHom.comp_apply, ht, gt])
  have ha (x : m.primeCompl) : IsUnit (a x.val) := not_not.mp x.property
  let f : B →+* Disk K := IsLocalization.lift ha
  have fb : f.comp b = a := IsLocalization.lift_comp ha
  have gf : g.comp f = RingHom.id _ := IsLocalization.ringHom_ext m.primeCompl (by
    rw [RingHom.comp_assoc, fb, ga, RingHom.id_comp])
  have fg : f.comp g = RingHom.id _ := by
    apply disk_ext
    · apply IsLocalization.ringHom_ext R⁰
      rw [RingHom.id_comp, RingHom.comp_assoc, ← h, ← RingHom.comp_assoc,
        RingHom.comp_assoc a g f, ga, fb]
    · rw [RingHom.comp_apply, gt, ← RingHom.comp_apply, fb, ht, RingHom.id_apply]
  exact IsLocalization.isLocalization_of_algEquiv _ {
    __ := f
    invFun := g
    left_inv := RingHom.congr_fun gf
    right_inv := RingHom.congr_fun fg
    commutes' := RingHom.congr_fun fb
  }


/-- Valuation witness of moving near 0. -/
structure Witness (K : Type) [Field K] where
  F : Type
  [field : Field F]
  [ac : IsAlgClosed F]
  V : ValuationSubring F
  v : K →+* V
  r : V
  small : r ∈ maximalIdeal V

attribute [instance] Witness.field Witness.ac

variable {Y : Sch R} {G : GS R}

def Dead (u : Y ⟶ G.space) {a : R →+* S} (y : Y.pt a) :=
  u.app a y = (0 : G.pt a)

def Launched (f : R →+* K) (u : Y ⟶ G.space) (w : Witness K)
    (a : R →+* S) (r : S) (j : S →+* w.V) : Prop :=
  ∃ (E : Sch S) (y : E ⟶ Y.bc a),
    IsFinite E.scheme.hom ∧ Etale E.scheme.hom ∧
    (∀ {B : Type} [CommRing B] (i : S →+* B) (k : K →+* B), i.comp a = k.comp f → i r = 0 →
      ∀ z : E.pt i, Dead u (y.app i z)) ∧
    ∃ z : E.pt j, ¬Dead u (y.app j z)

def Returns (f : R →+* K) (u : Y ⟶ G.space) (w : Witness K) (p : R[X]) : Prop :=
  ∀ {B : Type} [CommRing B] (a : R →+* B) (r : B), IsUnit (p.eval₂ a r) →
    ∀ j : B →+* w.V, j.comp a = w.v.comp f → j r = w.r →
      Launched f u w a r j

variable {f : R →+* K} {u : Y ⟶ G.space} {w : Witness K} {p : R[X]}


lemma Returns.dvd (h : Returns f u w p) {d : R[X]} (hd : p ∣ d) :
    Returns f u w d :=
  fun a r e => h a r (isUnit_of_dvd_unit (map_dvd (eval₂RingHom a r) hd) e)

lemma Returns.bc (h : Returns f u w p) (b : R →+* S) {g : S →+* K} (e : g.comp b = f) :
    Returns g (G := G.bc b) (u.bc b) w (p.map b) := by
  subst f
  intro B _ a r hu j hj hr
  rw [eval₂_map] at hu
  obtain ⟨E, y, hf, he, h0, hm⟩ := h _ r hu j (by rw [← RingHom.comp_assoc, hj, RingHom.comp_assoc]) hr
  refine ⟨E, y, hf, he, ?_, hm⟩
  intro C _ i k hc
  exact h0 i k (by rw [← RingHom.comp_assoc, hc, RingHom.comp_assoc])

lemma Launched.base {a : R →+* S} {r : S} {j : S →+* w.V}
    (h : Launched f u w a r j)
    (c : S →+* T) {b : R →+* T} {s : T} {i : T →+* w.V}
    (hb : c.comp a = b) (hs : c r = s) (hi : i.comp c = j) :
    Launched f u w b s i := by
  subst b s j
  obtain ⟨E, y, hf, he, h0, hm⟩ := h
  exact ⟨E.bc c, y.bc c,
    MorphismProperty.of_isPullback (E.isPullback_bc c) hf,
    MorphismProperty.of_isPullback (E.isPullback_bc c) he,
    fun i k hc => h0 (i.comp c) k hc, hm⟩


private lemma moves_iff {a : R →+* S} {b : R →+* T}
    {c : T →+* S} (h : c.comp b = a)
    {E : Sch S} {y : E ⟶ Y.bc a} {E' : Sch T} {y' : E' ⟶ Y.bc b}
    (e : E'.bc c ≅ E) (he : e.hom ≫ y = y'.bc c ≫ (Y.bcEq h).hom)
    {B : Type} [CommRing B] (i : S →+* B) :
    (∃ z, ¬Dead u (y'.app (i.comp c) z)) ↔ ∃ z, ¬Dead u (y.app i z) := by
  subst a
  have eq (z) : y'.app (i.comp c) z = y.app i (e.hom.app i z) :=
    congr($(he.symm).app i z)
  constructor
  · rintro ⟨z, hz⟩; rw [eq] at hz; exact ⟨_, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := (Sch.isIso_iff_app e.hom).mp inferInstance i |>.surjective z
    exact ⟨z, by rwa [eq]⟩


private lemma away_ext [Algebra R[X] S] (p : R[X]) [IsLocalization.Away p S]
    {i j : S →+* T} {a : R →+* S} {r : S}
    (ha : (algebraMap R[X] S).comp C = a) (hr : algebraMap R[X] S X = r)
    (h : i.comp a = j.comp a) (e : i r = j r) : i = j := by
  subst a r
  exact IsLocalization.ringHom_ext (Submonoid.powers p) (Polynomial.ringHom_ext' h e)

private lemma returns_of_launched [Algebra R[X] S] (p : R[X]) [IsLocalization.Away p S]
    {a : R →+* S} {r : S} {j : S →+* w.V}
    (ha : (algebraMap R[X] S).comp C = a) (hr : algebraMap R[X] S X = r)
    (hj : j.comp a = w.v.comp f) (he : j r = w.r)
    (h : Launched f u w a r j) :
    Returns f u w p := by
  intro B _ b s hu i hi e
  change IsUnit (eval₂RingHom b s p) at hu
  let c : S →+* B := IsLocalization.Away.lift p hu
  have hc : c.comp (algebraMap R[X] S) = eval₂RingHom b s :=
    RingHom.ext (IsLocalization.Away.lift_eq p hu)
  have hb : c.comp a = b := by rw [← ha, ← RingHom.comp_assoc, hc]; ext; simp
  have hs : c r = s := by rw [← hr, ← RingHom.comp_apply, hc]; simp
  exact h.base c hb hs (away_ext p ha hr (by rw [RingHom.comp_assoc, hb, hi, hj])
    (by rw [RingHom.comp_apply, hs, e, he]))


private lemma spread [Algebra R K] [IsFractionRing R K] (hY : Y.FP)
    {j : Disk K →+* w.V} (hj : j.comp (algebraMap K _) = w.v) (he : j (t K) = w.r)
    (h : Launched (algebraMap R K) u w ((algebraMap K _).comp (algebraMap R K)) (t K) j) :
    ∃ p : R[X], p.eval 0 ≠ 0 ∧ Returns (algebraMap R K) u w p := by
  let a := (algebraMap K (Disk K)).comp (algebraMap R K)
  let := (eval₂RingHom a (t K)).toAlgebra
  have hc : (algebraMap R[X] (Disk K)).comp C = a := RingHom.ext fun _ => eval₂_C _ _
  have hr : algebraMap R[X] (Disk K) X = t K := eval₂_X _ _
  obtain ⟨M, _, hM⟩ := disk_loc hc hr
  let D := RingNet.locNet (Disk K) M
  let b := RingNet.locBase (Disk K) M
  let b₀ : D.Base a := {
    of i := (b.of i).comp C
    map_of h := by rw [← RingHom.comp_assoc, b.map_of h]
    ι_of i := by rw [← RingHom.comp_assoc, b.ι_of i, hc]
  }
  obtain ⟨E, y, fin, et, h0, m⟩ := h
  have fp : E.FP := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨i, E', y', _, ⟨fin', et'⟩, e, eq⟩ :=
    (spreadable_finite_etale.eventually_source b₀ hY fp y ⟨fin, et⟩).exists
  let s := b.of i X
  have hs : D.ι i s = t K := (RingHom.congr_fun (b.ι_of i) X).trans hr

  have hcomp (B : Type) [CommRing B] (g : Disk K →+* B) :
      (g.comp (D.ι i)).comp (b₀.of i) = (g.comp (algebraMap K _)).comp (algebraMap R K) := by
    rw [RingHom.comp_assoc, b₀.ι_of]; rfl
  let : Algebra R[X] (D.obj i) := inferInstanceAs (Algebra R[X] (Localization.Away i.val))
  have : IsLocalization.Away i.val (D.obj i) := inferInstanceAs (IsLocalization.Away _ (Localization.Away i.val))
  refine ⟨i.val, hM _ i.mem, returns_of_launched i.val (a := b₀.of i) (r := s)
    (j := j.comp (D.ι i)) rfl rfl (by rw [hcomp, hj]) (by rw [RingHom.comp_apply, hs, he])
    ⟨E', y', fin', et', ?_, (moves_iff _ e eq j).mpr m⟩⟩
  intro B _ l k hkl hls
  obtain ⟨g, hg, ht⟩ := exists_eval k 0 (fun _ _ => zero_mem _)
  obtain rfl : g.comp (D.ι i) = l :=
    away_ext i.val (a := b₀.of i) (r := s) rfl rfl
      (by rw [hcomp, hg, hkl]) (by rw [RingHom.comp_apply, hs, ht, hls])
  by_contra! hn
  obtain ⟨z, hz⟩ := (moves_iff _ e eq g).mp hn
  exact hz (h0 g k (by rw [← RingHom.comp_assoc, hg]) ht z)


lemma Dead.map {a : R →+* S} {b : R →+* T} {x : Y.pt a}
    (h : Dead u x) (i : S →+* T) (hi : i.comp a = b) :
    Dead u (Y.map i hi x) := by
  rw [Dead, u.naturality, h]; exact map_zero (G.map _ hi)

lemma Dead.unique {f : R →+* S} (hu : Function.Injective (u.app f)) {x y : Y.pt f}
    (hx : Dead u x) (hy : Dead u y) : x = y := hu (hx.trans hy.symm)

theorem exists_returns [Algebra R K] [IsFractionRing R K] (hY : Y.FP)
    (hu : ∀ {B : Type} [CommRing B] (i : R →+* B), Function.Injective (u.app i))
    {x : (Y.bc (algebraMap R K)).pt (.id K)} (hx : Dead u x) (A : Arc x) :
    ∃ (w : Witness K) (p : R[X]), p.eval 0 ≠ 0 ∧ Returns (algebraMap R K) u w p := by
  obtain ⟨F, _, _, V, k, hk, hm⟩ := A.moving
  let w : Witness K := ⟨F, V, (k.comp A.g).comp (algebraMap K _), _, hk⟩
  refine ⟨w, spread hY (j := k.comp A.g) rfl rfl
    ⟨Sch.spec A.g, (Y.bc _).ofPt A.y, ?_, ?_, ?_, ⟨k, rfl⟩, ?_⟩⟩
  · exact (Sch.prop_model_iff (@IsFinite) (Sch.specModel _) _).mp
      ((IsFinite.SpecMap_iff _).mpr A.finite)
  · exact (Sch.prop_model_iff (@Etale) (Sch.specModel _) _).mp
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr A.etale)

  · rintro B _ i _ _ he ⟨z, rfl⟩
    change Dead u ((Y.bc (algebraMap R K)).map z rfl A.y)
    rw [A.zero z he]
    exact hx.map _ rfl
  · intro h
    apply hm
    exact Dead.unique (hu _) h (hx.map _ rfl)

end OnePole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
