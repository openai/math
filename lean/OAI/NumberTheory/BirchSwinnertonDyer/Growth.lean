module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine.Comparator
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Affine

open BSD.Common CategoryTheory

variable {K : Type} [Field K] (A : GS K) [A.IsAV] (ι : Type) [Finite ι]

open Equiv

namespace Power

abbrev X := GS.pi fun _ : ι => A
abbrev Y := (X A ι).space

variable {ι}

abbrev rot (g : Perm ι) : Y A ι ⟶ Y A ι :=
 { app := fun _ x i => x (g i)
   naturality := by intros; rfl }

local instance (g : Perm ι) : IsIso (rot A g) := by
  refine ⟨rot A g⁻¹, ?_, ?_⟩ <;> ext S _ f x <;> funext i
  · change x (g (g⁻¹ i)) = x i
    exact congrArg _ (apply_symm_apply g i)
  · change x (g⁻¹ (g i)) = x i
    exact congrArg _ (symm_apply_apply g i)

open AlgebraicGeometry

local instance : AlgebraicGeometry.IsIntegral A.space.scheme.left :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.scheme.hom

local instance (g : Perm ι) : IsIso (rot A g).scheme.left :=
  (Sch.isIso_scheme_iff _).mpr inferInstance

def ρ (g : Perm ι) : (Y A ι).ff →ₐ[K] (Y A ι).ff := (rot A g).ffMap

lemma map_eta (g : Perm ι) (i : ι) : A.mapPts (ρ A g) ((Y A ι).eta i) = (Y A ι).eta (g i) :=
  congrFun (rot A g).map_ffMap i

def action : Perm ι →* ((Y A ι).ff →ₐ[K] (Y A ι).ff) where
  toFun := ρ A
  map_one' := by
    apply Sch.eta_inj'; funext i
    exact (map_eta A 1 i).trans (A.mapPts_id _).symm
  map_mul' := by
    intro g h
    apply Sch.eta_inj'; funext i
    change A.mapPts _ ((Y A ι).eta i) = A.mapPts ((ρ A g).comp (ρ A h)) ((Y A ι).eta i)
    rw [← GS.mapPts_mapPts, map_eta, map_eta, map_eta, Perm.mul_apply]

lemma η_sep [CharZero K] (hd : 0 < A.dim) {i j : ι} (h : i ≠ j) {m : ℕ} (hm : 0 < m) :
    (m • (Y A ι).eta i : A.pts _) ≠ m • (Y A ι).eta j := by
  intro e
  let J := fun _ : ι => A
  have E : m • GS.piπ J i = m • GS.piπ J j := by
    apply (GS.forgetSpace K).map_injective
    have : IsSeparated A.space.scheme.hom := inferInstanceAs (IsSeparated A.scheme.hom)
    apply Sch.hom_ext_eta (X := Y A ι) (Y := A.space)
    change (m • GS.piπ J i).app _ _ = (m • GS.piπ J j).app _ _
    rwa [GS.nsmul_app, GS.nsmul_app]
  have e' := congrArg (GS.piι J i ≫ ·) E
  simp only [Preadditive.comp_nsmul, GS.piι_π_same, GS.piι_π_ne J h, smul_zero] at e'
  rw [← GS.finrank_lie] at hd
  have := Module.nontrivial_of_finrank_pos hd
  obtain ⟨x,hx⟩ := exists_ne (0 : A.Lie)
  replace e' := congrArg (fun f : A ⟶ A => f.lie x) e'
  simp at e'
  change m • x = 0 at e'
  rw [← Nat.cast_smul_eq_nsmul K] at e'
  exact smul_ne_zero (by exact_mod_cast hm.ne') hx e'

-- Generic orbit-algebra construction.
lemma orbit {G C L : Type} [Monoid G] [Finite G] [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] [CommRing L] [Algebra K L]
    (r : G →* (L →ₐ[K] L)) (f : C →ₐ[K] L) :
    ∃ (B : Subalgebra K L) (_ : Algebra.FiniteType K B) (f' : C →ₐ[K] B)
      (r' : G →* (B →ₐ[K] B)), B.val.comp f' = f ∧ ∀ g, B.val.comp (r' g) = (r g).comp B.val := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := C)
  let v : G × s → L := fun (g,x) => r g (f x)
  let B := Algebra.adjoin K (Set.range v)
  have fg : B.FG := Subalgebra.fg_def.mpr ⟨_, Set.finite_range v, rfl⟩
  have h : (⊤ : Subalgebra K C) ≤ B.comap f := by
    rw [← hs]
    refine Algebra.adjoin_le fun x hx => ?_
    change f x ∈ B
    exact Algebra.subset_adjoin ⟨(1, ⟨x,hx⟩), by simp [v]⟩
  have hh (g) : B ≤ B.comap (r g) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨t,x⟩,rfl⟩
    change r g (r t (f x)) ∈ B
    exact Algebra.subset_adjoin ⟨(g * t, x), by simp [v]⟩
  let r' : G →* (B →ₐ[K] B) := {
    toFun := fun g => ((r g).comp B.val).codRestrict B (fun x => hh g x.2)
    map_one' := by
      ext x
      change r 1 x = x.1
      rw [map_one]; rfl
    map_mul' := by
      intro g t; ext x
      change r (g * t) x = r g (r t x)
      rw [map_mul]; rfl }
  exact ⟨B, B.fg_iff_finiteType.mp fg, f.codRestrict B (fun x => h trivial), r', rfl, fun _ => rfl⟩

lemma generic [CharZero K] (hd : 0 < A.dim) {i j : ι} (h : i ≠ j) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (_ : IsDomain B) (r : Perm ι →* (B →ₐ[K] B)) (x : ι → A.pts B),
      (∀ g t, A.mapPts (r g) (x t) = x (g t)) ∧ ∀ m : ℕ, 0 < m → m • x i ≠ m • x j := by
  obtain ⟨c, hc⟩ := Sch.exists_affChart_nontrivial (Y A ι)
  let := c.a.toAlgebra
  have : LocallyOfFiniteType (Y A ι).scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (X A ι).scheme.hom)
  have : Algebra.FiniteType K c.S := c.finiteType
  let f : c.S →ₐ[K] (Y A ι).ff :=
    ⟨c.toFF, DFunLike.congr_fun c.toFF_a⟩
  obtain ⟨B,hB,f',r,ef,er⟩ := orbit (action A) f
  let x : ι → A.pts B := fun t => A.mapPts f' (c.pt t)
  have η (t) : A.mapPts B.val (x t) = (Y A ι).eta t := by
    unfold x
    rw [GS.mapPts_mapPts, ef]
    exact congrFun c.map_toFF t
  refine ⟨B, inferInstance, inferInstance, hB, inferInstance, r, x, ?_, ?_⟩
  · intro g t
    have inj : Function.Injective (A.mapPts B.val) :=
      A.map_injective_sep Subtype.val_injective _
    apply inj
    rw [GS.mapPts_mapPts, er, ← GS.mapPts_mapPts, η, η]
    exact map_eta A g t
  · intro m hm e
    replace e := congrArg (A.mapPts B.val) e
    rw [map_nsmul, map_nsmul, η, η] at e
    exact η_sep A hd h hm e

end Power

variable [NumberField K] {ι}

lemma fields {B G : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] [IsDomain B]
    [Group G] [Finite G] (r : G →* (B →ₐ[K] B)) :
    ∃ d, ∀ x : B, x ≠ 0 →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (q : B →ₐ[K] L) (s : G →* (L →ₐ[K] L)),
        Module.finrank ℚ L = d ∧ q x ≠ 0 ∧ ∀ g, (s g).comp q = q.comp (r g) := by
  let := Algebra.compHom B (algebraMap ℚ K)
  have : Algebra.FiniteType ℚ B :=
    Algebra.FiniteType.trans (S := K) inferInstance inferInstance
  let : MulSemiringAction G B := {
    smul := fun g x => r g x
    one_smul := fun x => show r 1 x = x by simp
    mul_smul := fun g t x => show r (g * t) x = r g (r t x) by simp
    smul_zero := fun g => map_zero (r g)
    smul_one := fun g => map_one (r g)
    smul_add := fun g => map_add (r g)
    smul_mul := fun g => map_mul (r g) }
  obtain ⟨d,h⟩ := specializes B G
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨m,hm,fd,e,inv,out⟩ := h x hx
  let := Ideal.Quotient.field m
  have := NumberField.of_module_finite ℚ (B ⧸ m)
  let q := Ideal.Quotient.mkₐ K m
  let s (g) := Ideal.Quotient.liftₐ m (q.comp (r g))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (inv g _ hx))
  have w (g b) : s g (q b) = q (r g b) := rfl
  have sur : Function.Surjective q := Ideal.Quotient.mkₐ_surjective K m
  let s' : G →* ((B ⧸ m) →ₐ[K] B ⧸ m) := {
    toFun := s
    map_one' := AlgHom.ext <| sur.forall.mpr fun b => by
      simp [w]
    map_mul' := fun g t => AlgHom.ext <|
      sur.forall.mpr fun b => by simp [w] }
  refine ⟨_, _, this, inferInstance, q, s', ?_,
    fun h => out (Ideal.Quotient.eq_zero_iff_mem.mp h), fun _ => rfl⟩
  refine Eq.trans ?_ e
  congr 1
  exact Subsingleton.elim _ _

lemma tuples (hd : 0 < A.dim) {i j : ι} (h : i ≠ j) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (s : Perm ι →* (L →ₐ[K] L)) (P : ι → A.pts L),
      (∀ g t, A.mapPts (s g) (P t) = P (g t)) ∧ ¬IsOfFinAddOrder (P i - P j) := by
  obtain ⟨B,_,_,_,_,r,x,rx,sep⟩ := Power.generic A hd h
  obtain ⟨d,dense⟩ := fields r
  obtain ⟨m,hm,kill⟩ := killed ⟨A, inferInstance⟩ d
  let I := {b : B // b ≠ 0}
  choose L fld nf alg q s deg out comm using (fun b : I => dense b b.2)
  have joint (u v : B) (H : ∀ b, q b u = q b v) : u = v := by
    by_contra hn
    exact out ⟨u-v, sub_ne_zero.mpr hn⟩ (by simp [H])
  obtain ⟨b,hb⟩ : ∃ b, A.mapPts (q b) (m • x i) ≠ A.mapPts (q b) (m • x j) := by
    by_contra! e
    exact sep m hm (A.maps_ext (fun b => (q b).toRingHom)
      (fun b => (q b).comp_algebraMap) joint e)
  refine ⟨L b, _, nf b, _, s b, fun t => A.mapPts (q b) (x t), ?_, ?_⟩
  · intro g t
    rw [GS.mapPts_mapPts, comm, ← GS.mapPts_mapPts, rx]
  · intro tors
    apply hb
    rw [map_nsmul, map_nsmul, ← sub_eq_zero, ← smul_sub]
    exact kill _ (deg b) _ tors

lemma independent {M : Type} [AddCommGroup M] (P : Option ι → M)
    (r : Perm (Option ι) → (M →+ M)) (hr : ∀ g t, r g (P t) = P (g t))
    (k : ι) (h : ¬IsOfFinAddOrder (P (some k) - P none)) :
    LinearIndependent ℤ (fun i => P (some i) - P none) := by
  classical
  let := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c eqn
  let t := ∑ i, c i
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_zero] at eqn
  change _ = t • P none at eqn
  have van (i) : c i + t = 0 := by
    let x := some i
    have e := congrArg (r (swap x none)) eqn
    simp only [map_sum, map_zsmul, hr, swap_apply_right] at e
    replace e := congrArg₂ (· - ·) eqn e
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at e
    · change c i • P x - c i • P (swap x none x) = _ at e
      have z : (c i + t) • (P x - P none) = 0 := by
        rw [swap_apply_left] at e
        rw [add_smul, smul_sub, smul_sub, e]
        abel
      replace z := congrArg (r (swap x (some k))) z
      rw [map_zsmul, map_sub, map_zero, hr, hr, swap_apply_left,
          swap_apply_of_ne_of_ne (by simp [x]) (by simp)] at z
      by_contra hz
      exact h (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨_,hz,z⟩)
    · intro j _ hj
      rw [swap_apply_of_ne_of_ne (by simpa [x]) (by simp), sub_self]
    · simp
  have ht : (1 + (Fintype.card ι : ℤ)) * t = 0 := by
    have z : ∑ i, (c i + t) = 0 := by simp [van]
    rw [Finset.sum_add_distrib] at z
    rw [add_mul, one_mul]
    simpa using z
  have tz := (mul_eq_zero.mp ht).resolve_left (by positivity)
  simpa only [tz, add_zero] using van

def regular (G : Type) [Group G] (n : ℕ) : G →* Perm (Option (Fin n × G)) where
  toFun := fun g => optionCongr (prodCongr (Equiv.refl _) (Equiv.mulLeft g))
  map_one' := Equiv.ext <| by
    rintro (_|⟨i,y⟩)
    · rfl
    · change some (i,1*y) = some (i,y)
      rw [one_mul]
  map_mul' := fun g t => Equiv.ext <| by
    rintro (_|⟨i,y⟩)
    · rfl
    · change some (i,g*t*y) = some (i,g*(t*y))
      rw [mul_assoc]

open IntermediateField BSDSpec.P8.Affine

lemma grow (B : AV K) (hd : 0 < B.dim) (G : Type) [Group G] [Finite G] (n : ℕ) (hn : 1 ≤ n) :
    ∃ (L F : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (_ : IsGalois L F),
      Nonempty (Gal(F/L) ≃* G) ∧ (B.spec.over L).IsAV ∧ Orbits F (B.spec.over L) n := by
  let a : Fin n := ⟨0, hn⟩
  obtain ⟨F,_,_,_,s,P,hr,h⟩ := tuples B.toGS hd (Option.some_ne_none (a, (1 : G)))
  let Q := fun i => P (some i) - P none
  have lin : LinearIndependent ℤ Q :=
    independent P (fun g => B.mapPts (s g)) hr _ h
  let r := (algEquivEquivAlgHom K F).symm.toMonoidHom.comp (s.comp (regular G n))
  have eqv (g i t) : B.mapPts (r g).toAlgHom (Q (i,t)) = Q (i,g*t) := by
    change B.mapPts (s (regular G n g)) _ = _
    unfold Q
    rw [map_sub, hr, hr]; rfl
  have inj : Function.Injective r := by
    intro g g' e
    have q : Q (a,g*1) = Q (a,g'*1) := by rw [← eqv, e, eqv]
    simpa using congrArg Prod.snd (lin.injective q)
  let L := fixedField r.range
  let w := subgroupEquivAlgEquiv r.range
  let φ : G ≃* Gal(F/L) := (MonoidHom.ofInjective inj).trans w
  have gal : IsGalois L F := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [finrank_fixedField_eq_card]
    exact Nat.card_congr w.symm.toEquiv
  let e := prodCongr (Equiv.refl (Fin n)) φ.symm.toEquiv
  refine ⟨L,F,_,inferInstance,_,_,inferInstance,_,gal,⟨φ.symm⟩,
    (overAV r.range B).spec_isAV, Q ∘ e, lin.comp e e.injective, ?_⟩
  intro g i t
  obtain ⟨g,rfl⟩ := φ.surjective g
  change B.mapPts (r g).toAlgHom (Q (i,φ.symm t)) = Q (i,φ.symm (φ g * t))
  rw [eqv, map_mul, φ.symm_apply_apply]

end BSD.P8.Affine

namespace BSDSpec.P8.Affine

public theorem growth : Growth where
  unbounded := by
    intro _ _ _ B G _ _ n h hd hn
    exact BSD.P8.Affine.grow h.av (by rwa [← h.av.spec_dim]) G n hn
  lower := by
    intros _ _ _ _ _ _ _ _ _ n _ _ _ _ τ h orbits
    exact lower h.av n orbits τ

end BSDSpec.P8.Affine

end OAI.NumberTheory.BirchSwinnertonDyer
