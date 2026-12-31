module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.AG.Branch.Split.Visible
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Separating geometric pairs on an étale neighborhood

For an integral map with open diagonal, separate two points above an
algebraically closed field by integral element b. Factor a monic relation
over the field into coprime factors separating b's values. Lift factorization
on an étale neighborhood, so each point of the double fiber is already safe
on some neighborhood (identical projections, or distinguished by the clopen
from such a factorization). By the compactness argument in Visible, get a
single étale cover with a clopen partition into monomorphisms.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Branch.Split

open _root_.CategoryTheory Space

section
open Polynomial

variable {A K L : Type} [CommRing A] [Field K] [Field L]


lemma isolate [IsAlgClosed K] (p : K[X]) (hp : p.Monic)
    (v : K →+* L) (x y : L) (hx : (p.map v).eval x = 0) (hne : x ≠ y) :
    ∃ f g : K[X], f.Monic ∧ g.Monic ∧ f * g = p ∧ IsCoprime f g ∧
      (f.map v).eval x = 0 ∧ (f.map v).eval y ≠ 0 := by
  have h := (mem_roots (hp.map v).ne_zero).mpr hx
  rw [(IsAlgClosed.splits _).roots_map, Multiset.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨g, he, hg⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp.ne_zero a
  have m := (monic_X_sub_C a).pow (rootMultiplicity a p)
  have m' := m.of_mul_monic_left (he ▸ hp)
  have hi := (rootMultiplicity_pos hp.ne_zero).mpr ((mem_roots hp.ne_zero).mp ha)
  refine ⟨_, g, m, m', he.symm,
    ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hg).pow_left, ?_, ?_⟩
  · simp [hi.ne']
  · simpa using pow_ne_zero (rootMultiplicity a p) (sub_ne_zero.mpr hne.symm)

open UniversalCoprimeFactorizationRing

lemma factor [Algebra A K] [IsAlgClosed K] (p : A[X]) (hp : p.Monic)
    (v : K →+* L) (x y : L) (hx : (p.map (v.comp (algebraMap A K))).eval x = 0)
    (hne : x ≠ y) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (i : D →ₐ[A] K)
      (F G : D[X]), Algebra.Etale A D ∧
      F * G = p.map (algebraMap A D) ∧ IsCoprime F G ∧
      (F.map (v.comp i.toRingHom)).eval x = 0 ∧
      (F.map (v.comp i.toRingHom)).eval y ≠ 0 := by
  rw [← map_map] at hx
  obtain ⟨f, g, m, m', he, hc, a, b⟩ := isolate _ (hp.map _) v x y hx hne
  let p' := MonicDegreeEq.mk p hp rfl
  have h : p.natDegree = f.natDegree + g.natDegree := by
    rw [← m.natDegree_mul m', he, hp.natDegree_map]
  let D := UniversalCoprimeFactorizationRing _ _ h p'
  let t := homEquiv D _ _ h p' (.id _ _)
  obtain ⟨i, hi⟩ := (homEquiv K _ _ h p').surjective
    ⟨(MonicDegreeEq.mk f m rfl, MonicDegreeEq.mk g m' rfl), he, hc⟩
  refine ⟨D, _, _, i, t.1.1.val, t.1.2.val, inferInstance, t.2.1, t.2.2, ?_⟩
  have e := homEquiv_comp_fst D _ _ h p' (.id _ _) i
  rw [AlgHom.comp_id, hi] at e
  have e' : t.1.1.val.map i.toRingHom = f := congrArg Subtype.val e.symm
  rw [← map_map, e']
  exact ⟨a, b⟩

end

variable {k : Type} [CommRing k] {X : Space k} {A D : CommAlgCat.{0} k}

lemma clopen (u : ∀ {R}, X R → R)
    (nat : ∀ {R S} (φ : R ⟶ S) x, u (X.map φ x) = φ (u x))
    (h : ∀ {R} (x : X R), ∃ v, u x * v = 0 ∧ IsCoprime (u x) v) :
    ∃ s : Set X.Pt, IsClopen s ∧
      ∀ {R} (x : X R) p, point x p ∈ s ↔ u x ∈ p.asIdeal := by
  let s := {p | (Pt.lift (X := X) (fun x p => u x ∈ p.asIdeal) (by
    intro R S φ x p
    rw [nat]
    rfl)) p}
  have e {R} (x : X R) p : point x p ∈ s ↔ u x ∈ p.asIdeal := Iff.rfl
  refine ⟨s, ⟨(pt_isClosed _).mpr (fun _ x =>
    isOpen_compl_iff.mp (PrimeSpectrum.isOpen_basicOpen (a := u x))),
    (pt_isOpen _).mpr ?_⟩, e⟩
  intro R x
  obtain ⟨v, hv, hc⟩ := h x
  convert PrimeSpectrum.isOpen_basicOpen (a := v) using 1
  ext p
  change u x ∈ p.asIdeal ↔ v ∉ p.asIdeal
  constructor
  · rintro h₁ h₂
    obtain ⟨a, b, e⟩ := hc
    apply p.isPrime.one_notMem
    rw [← e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ h₂)
  · intro hn
    exact (p.isPrime.mem_or_mem (show u x * v ∈ p.asIdeal from hv ▸ Ideal.zero_mem _)).resolve_right hn

open Polynomial

abbrev ring {A B : CommAlgCat.{0} k} (φ : A ⟶ B) := φ.hom.toRingHom

/-- A function and integral equation. -/
structure Root (f : X ⟶ Spec A) where
  val {R} : X R → R
  nat : ∀ {R S} (φ : R ⟶ S) x, val (X.map φ x) = φ (val x)
  p : Polynomial A
  monic : p.Monic
  root : ∀ {R} (x : X R), (p.map (ring (f.app x))).eval (val x) = 0

lemma disting {f : X ⟶ Spec A} (hf : IntegralMap f) {R} {x y : X R} (h : x ≠ y) :
    ∃ b : Root f, b.val x ≠ b.val y := by
  obtain ⟨B, ⟨e⟩⟩ := hf.affine.isAffine (.spec _)
  obtain ⟨φ, he⟩ : ∃ φ, Spec.map φ = e.hom ≫ f := ⟨_, ofPoint_app_id _⟩
  have he' : e.inv ≫ Spec.map φ = f := by simp [he]
  let g {S} (z : X S) : B ⟶ S := e.inv.app z
  obtain ⟨b, hb⟩ : ∃ b, g x b ≠ g y b := by
    by_contra! hn
    exact h ((equivOfIso e.symm _).injective (ConcreteCategory.hom_ext _ _ hn))
  have ih : IntegralMap (Spec.map φ) :=
    he.symm ▸ (IntegralMap.of_isIso e.hom).comp hf
  obtain ⟨p, hp, r⟩ := (integralMap_spec _).mp ih b
  refine ⟨⟨fun z => g z b, ?_, p, hp, ?_⟩, hb⟩
  · intro S T a z
    have he'' : g (X.map a z) = g z ≫ a := e.inv.naturality a z
    rw [he'']
    rfl
  · intro S z
    have hz : ring (f.app z) = (ring (g z)).comp (ring φ) := by rw [← he']; rfl
    rw [hz, ← map_map]
    change eval ((ring (g z)) b) _ = _
    rw [eval_map_apply, ← eval₂_eq_eval_map, show p.eval₂ (ring φ) b = 0 from r, map_zero]

lemma Root.part {f : X ⟶ Spec A} (b : Root f)
    (a : A ⟶ D) (F G : Polynomial D)
    (h : F * G = b.p.map (ring a)) (hc : IsCoprime F G) :
    ∃ s : Set (pb f (Spec.map a)).Pt, IsClopen s ∧
      ∀ {R} (x : pb f (Spec.map a) R) p, point x p ∈ s ↔
        (F.map (ring x.1.2)).eval (b.val x.1.1) ∈ p.asIdeal := by
  refine clopen (X := pb f (Spec.map a)) (fun x => (F.map (ring x.1.2)).eval (b.val x.1.1)) ?_ ?_
  · intro R S φ x
    change eval (b.val (X.map φ x.1.1)) (F.map ((ring φ).comp _)) = _
    rw [← map_map, b.nat]
    exact eval_map_apply (ring φ) _
  · intro R x
    let g := ring x.1.2
    let v := b.val x.1.1
    refine ⟨(G.map g).eval v, ?_, hc.map ((evalRingHom v).comp (mapRingHom g))⟩
    rw [← eval_mul, ← Polynomial.map_mul, h, map_map,
      show g.comp (ring a) = ring (f.app x.1.1) from congrArg ring x.2.symm]
    exact b.root _

local notation "𝒜" x:max => CommAlgCat.of k x

lemma sweep {f : X ⟶ Spec A} (hf : IntegralMap f)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    (i : A ⟶ 𝒜 K) (p) :
    ∃ s : Step (Spec.map i), p ∈ portion f s.eq := by
  induction p using Pt.inductionField with
  | point L z =>
    obtain ⟨⟨x, y⟩, e⟩ := z
    let v : 𝒜 K ⟶ 𝒜 L := x.1.2
    have ev : y.1.2 = v := e.symm
    by_cases he : x.1.1 = y.1.1
    · obtain rfl : x = y := Subtype.ext (Prod.ext he e)
      let s := Step.nil (Spec.map i) (.spec _)
      exact ⟨s, Or.inl ⟨point ((leg f s.eq).app x) ⊥, rfl⟩⟩
    obtain ⟨b, hb⟩ := disting hf he
    let := i.hom.toAlgebra
    have hx : (b.p.map ((ring v).comp (algebraMap A K))).eval (b.val x.1.1) = 0 := by
      have h := b.root x.1.1
      rw [x.2] at h
      exact h
    obtain ⟨D, _, _, w, F, G, et, h, hc, ex, ey⟩ := factor b.p b.monic
      (show K →+* L from ring v) _ _ hx hb
    let := Algebra.compHom D (algebraMap k A)
    have : IsScalarTower k A D := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k A K := .of_algebraMap_eq fun _ => (i.hom.commutes _).symm
    let a : A ⟶ 𝒜 D := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A D)
    let c : 𝒜 D ⟶ 𝒜 K := CommAlgCat.ofHom (w.restrictScalars k)
    have eq : Spec.map c ≫ Spec.map a = Spec.map i := congrArg Spec.map
      (show a ≫ c = i from ConcreteCategory.hom_ext _ _ w.commutes)
    have et' : Etale (Spec.map a) :=
      locally_spec.mpr (RingHom.etale_algebraMap.mpr et)
    obtain ⟨s, cs, hs⟩ := b.part a F G h hc
    refine ⟨⟨_, .spec _, _, _, eq, et'⟩, Or.inr ⟨s, cs, ?_, ?_⟩⟩
    · change point ((leg f eq).app x) ⊥ ∈ s
      exact (hs _ _).mpr (Ideal.mem_bot.mpr ex)
    · change point ((leg f eq).app y) ⊥ ∉ s
      rw [hs]
      change ¬ (F.map (ring (c ≫ y.1.2))).eval (b.val y.1.1) ∈ (⊥ : Ideal L)
      rw [ev, Ideal.mem_bot]
      exact ey

lemma visible {f : X ⟶ Spec A} (hf : IntegralMap f)
    (d : IsOpen (diagRange f)) :
    ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Spec A),
      Etale u ∧ Function.Surjective (ptMap u) ∧ Visible (pull f u) := by
  apply pack (.spec _)
  intro y
  induction y using Pt.inductionField with
  | point K x =>
    let L := AlgebraicClosure K
    let v : 𝒜 K ⟶ 𝒜 L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k K L)
    let i := x ≫ v
    let t := (ptSpec (𝒜 L)).symm ⊥
    have ht : ptMap (Spec.map i) t = point (X := Spec A) x ⊥ := by
      change point ((Spec A).map v x) ⊥ = _
      rw [point_map]
      congr
      exact (Subsingleton.elim (α := PrimeSpectrum K) _ _)
    rw [← ht]
    exact near (.spec _) hf (.spec _) d (sweep hf L i) t

public theorem separate {f : X ⟶ Spec A} (hf : IntegralMap f)
    (d : OpenImm (Space.diagonal f)) :
    ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Spec A),
      Etale u ∧ Function.Surjective (ptMap u) ∧
      ∃ (ι : Type) (_ : Finite ι) (s : ι → Set (pb f u).Pt),
        (∀ x, ∃! i, x ∈ s i) ∧ (∀ i, IsClopen (s i)) ∧
        ∀ i, Mono (((pb f u).onSet (s i)).ι ≫ pb.snd f u) := by
  obtain ⟨B, u, et, sj, h⟩ := visible hf d.isOpen
  exact ⟨_, _, et, sj, h.partition (Diag.base _ d (pb.isPullback f u))
    ((hf.pb_snd _).affine.isAffine (.spec _)) (.spec _)⟩

end OAI.NumberTheory.Langlands.AG.Branch.Split
