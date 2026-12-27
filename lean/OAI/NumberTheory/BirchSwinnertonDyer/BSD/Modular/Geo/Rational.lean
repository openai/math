module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.FiniteLift

/-!
# Rational subfields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open IntermediateField

section
variable {k F : Type} [Field k] [Field F]

/-- The subfield k(x). -/
def line (k : Type) [Field k] [Algebra k F] (x : F) : Subfield F :=
  Subfield.closure (insert x (Set.range (algebraMap k F)))

namespace line

variable [Algebra k F]

lemma self (k : Type) [Field k] [Algebra k F] (x : F) : x ∈ line k x :=
  Subfield.subset_closure (Set.mem_insert _ _)

lemma const (x : F) (a : k) : algebraMap _ _ a ∈ line k x :=
  Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨a,rfl⟩)

variable {x : F}

lemma le {U : Subfield F} (c : ∀ a : k, algebraMap _ F a ∈ U) (hx : x ∈ U) :
    line k x ≤ U :=
  Subfield.closure_le.mpr (Set.insert_subset_iff.mpr ⟨hx,by rintro _ ⟨a,rfl⟩; exact c a⟩)

lemma mono {y : F} (hx : x ∈ line k y) : line k x ≤ line k y :=
  le (const y) hx

lemma maps {L : Type} [Field L] (f : F →+* L) {U : Subfield L}
    (c : ∀ a : k, f (algebraMap _ _ a) ∈ U) (hx : f x ∈ U) :
    Set.MapsTo f (line k x : Set F) U :=
  fun _ ha => le (U := U.comap f) c hx ha

lemma ext {L : Type} [CommRing L] (f g : F →+* L)
    (c : ∀ a : k, f (algebraMap _ _ a) = g (algebraMap _ _ a)) (hx : f x = g x) :
    ∀ y ∈ line k x, f y = g y :=
  fun _ ha => le (U := f.eqLocusField g) c hx ha

lemma fixes {f : F ≃+* F}
    (c : ∀ a : k, f (algebraMap _ _ a) = algebraMap _ _ a) (hx : f x = x) :
    Fixes (line k x) f :=
  ext f.toRingHom (RingHom.id _) c hx

end line

open Polynomial in
lemma Modest.rat (h : Modest k) : Modest (RatFunc k) :=
  (h.polynomial.prod h.polynomial).of_surjective
    (f := fun z : k[X] × k[X] => algebraMap _ _ z.1 / algebraMap _ _ z.2) fun x =>
      let ⟨a,b,_,h⟩ := IsFractionRing.div_surjective k[X] x; ⟨(a,b),h⟩

namespace RF

variable [IsAlgClosed k]

open Polynomial in
@[elab_as_elim] lemma induct {P : RatFunc k → Prop} (r : RatFunc k)
    (const : ∀ c : k, P (algebraMap k _ c))
    (linear : ∀ c : k, P (RatFunc.X - algebraMap k _ c))
    (mul : ∀ x y, P x → P y → P (x*y))
    (inv : ∀ x, P x → P x⁻¹) : P r := by
  have hp (p : k[X]) : P (algebraMap _ _ p) := by
    induction p using poly_ac_induction with
    | const c => simpa using const c
    | linear c => simpa using linear c
    | mul _ _ h g => rw [map_mul]; exact mul _ _ h g
  obtain ⟨a,b,-,e⟩ := IsFractionRing.div_surjective k[X] r
  rw [← e, div_eq_mul_inv]
  exact mul _ _ (hp a) (inv _ (hp b))

lemma top : line k (RatFunc.X : RatFunc k) = ⊤ := by
  refine top_unique fun r ht => ?_
  clear ht
  induction r using induct with
  | const => exact line.const _ _
  | linear => exact sub_mem (line.self _ _) (line.const _ _)
  | mul _ _ h g => exact mul_mem h g
  | inv _ h => exact inv_mem h

lemma ext {F : Type} [CommRing F] (f g : RatFunc k →+* F)
    (c : ∀ a : k, f (algebraMap _ _ a) = g (algebraMap _ _ a))
    (e : f RatFunc.X = g RatFunc.X) (x) : f x = g x :=
  line.ext f g c e x (by rw [top]; trivial)

variable [Algebra k F] {x : F}

lemma hom (h : Transcendental k x) : ∃ f : RatFunc k →ₐ[k] F, f RatFunc.X = x :=
  exists_rat_map x fun a => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (trans_iff.mp h a))

def eval (h : Transcendental k x) : RatFunc k →ₐ[k] F := (hom h).choose

@[simp] lemma X (h : Transcendental k x) : eval h RatFunc.X = x := (hom h).choose_spec

lemma range (h : Transcendental k x) :
    Set.range (eval h) = (line k x : Set F) := by
  let f := (eval h).toRingHom
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    refine line.maps f (k := k) (x := RatFunc.X) ?_ ?_ (by rw [top]; trivial : a ∈ line k _)
    · intro c
      exact ((eval h).commutes c).symm ▸ line.const x c
    · exact (X h).symm ▸ line.self _ _
  · exact line.le (U := f.fieldRange) (fun c => ⟨_,(eval h).commutes c⟩) ⟨_,X h⟩

lemma mem (h : Transcendental k x) (a) : eval h a ∈ line k x :=
  show eval h a ∈ (line k x : Set F) from (range h) ▸ Set.mem_range_self a

lemma of_mem (h : Transcendental k x) {y} (hy : y ∈ line k x) :
    ∃ a, eval h a = y := show y ∈ Set.range (eval h) from (range h).symm ▸ hy

lemma modest (h : Transcendental k x) (hk : Modest k) : Modest (line k x) :=
  show Modest (line k x : Set F) from (range h) ▸ hk.rat.range _

end RF

@[elab_as_elim] lemma line.induct [Algebra k F] [IsAlgClosed k] {x : F}
    (h : Transcendental k x) {P : F → Prop} {y} (hy : y ∈ line k x)
    (const : ∀ c : k, P (algebraMap k _ c))
    (linear : ∀ c : k, P (x - algebraMap k _ c))
    (mul : ∀ a b, P a → P b → P (a*b)) (inv : ∀ a, P a → P a⁻¹) : P y := by
  obtain ⟨r,rfl⟩ := RF.of_mem h hy
  clear hy
  induction r using RF.induct with
  | const => rw [AlgHom.commutes]; exact const _
  | linear => rw [map_sub,RF.X,AlgHom.commutes]; exact linear _
  | mul _ _ u v => rw [map_mul]; exact mul _ _ u v
  | inv _ u => rw [map_inv₀]; exact inv _ u

end

variable {q : Nat.Primes} {F K : Type}
  [NormedField F] [IsUltrametricDist F] [NormedAlgebra (Cp q) F] {x : F}

namespace Fresh

section Normal

private def Good (q : Nat.Primes) {F : Type} [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (Cp q) F] (x a : F) : Prop :=
  ∃ (c : Cp q) (y : F), a = algebraMap _ _ c * y ∧ ‖y‖ = 1 ∧
    red y ∈ line (kq q) (red x)

private lemma normal (hx : Fresh q x) {a} (ha : a ∈ line (Cp q) x) : Good q x a := by
  refine line.induct hx.trans ha ?_ ?_ ?_ ?_
  · intro c
    exact ⟨c,1,(mul_one _).symm,norm_one,by rw [red_one]; exact one_mem _⟩
  · intro c
    rcases le_or_gt ‖c‖ 1 with hc|hc
    · refine ⟨1,_,by rw [map_one,one_mul],(hx.sub_scalar c).trans (max_eq_left hc),?_⟩
      rw [((red_self hx.norm.le).sub ((red_self hc).map_alg F)).eq]
      exact sub_mem (line.self _ _) (line.const _ _)
    · have hp := one_pos.trans hc
      have hne : algebraMap _ F c ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_algebraMap']; exact hp.ne')
      have h : Red (x / algebraMap _ F c - 1) (-1) := by
        rw [sub_eq_add_neg]
        simpa using (Red.lt_iff.mpr
          (show ‖x / algebraMap _ F c‖ < 1 by
            rwa [norm_div,hx.norm,norm_algebraMap',div_lt_one hp])).add Red.one.neg
      refine ⟨c,_,?_,h.norm (by simp),h.eq.symm ▸ neg_mem (one_mem _)⟩
      rw [mul_sub,mul_div_cancel₀ _ hne,mul_one]
  · rintro _ _ ⟨c,y,rfl,hy,hry⟩ ⟨d,z,rfl,hz,hrz⟩
    exact ⟨c*d,y*z,by rw [map_mul,mul_mul_mul_comm],by simp [norm_mul,hy,hz],
      ((red_self hy.le).mul (red_self hz.le)).eq.symm ▸ mul_mem hry hrz⟩
  · rintro _ ⟨c,y,rfl,hy,hry⟩
    exact ⟨c⁻¹,y⁻¹,by rw [mul_inv,map_inv₀],by simp [hy],
      ((red_self hy.le).inv (red_ne.mpr hy)).eq.symm ▸ inv_mem hry⟩

lemma red_closure (hx : Fresh q x) {a} (ha : a ∈ (line (Cp q) x).topologicalClosure) :
    red a ∈ line (kq q) (red x) := by
  by_cases h : ‖a‖ ≤ 1
  swap
  · rw [red_out h]
    exact zero_mem _
  obtain ⟨b,hb,e⟩ := closure_approx _ ha one_pos
  obtain ⟨c,y,rfl,hy,hry⟩ := normal hx hb
  have h' := (red_self h).congr e
  have hc := h'.le
  rw [norm_mul,norm_algebraMap',hy,mul_one] at hc
  rw [h'.same (((red_self hc).map_alg F).mul (red_self hy.le))]
  exact mul_mem (line.const _ _) hry

lemma value_closure (hx : Fresh q x) {a} (ha : a ∈ (line (Cp q) x).topologicalClosure) :
    ∃ c : Cp q, ‖c‖ = ‖a‖ := by
  by_cases h : a = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨b,hb,e⟩ := closure_approx _ ha (norm_pos_iff.mpr h)
  obtain ⟨c,y,rfl,hy,-⟩ := normal hx hb
  refine ⟨c, Eq.trans ?_ (NA.eq ((norm_sub_rev _ _).trans_lt e))⟩
  rw [norm_mul,hy,mul_one,norm_algebraMap']

end Normal

variable [Algebra ℂ F] [IsScalarTower ℂ (Cp q) F]
  [NormedField K] [IsUltrametricDist K] [NormedAlgebra (Cp q) K]
  [Algebra ℂ K] [IsScalarTower ℂ (Cp q) K]

lemma norm_eval_semi (hx : Fresh q x) {σ : Gq q}
    (g : RatFunc ℂ →+* K) (hg : Above σ g) (hy : Fresh q (g RatFunc.X)) (r) :
    ‖g r‖ = ‖RF.eval hx.trans_complex r‖ := by
  induction r using RF.induct with
  | const c =>
    rw [hg,AlgHom.commutes,← from_arch q K,← from_arch q F,norm_algebraMap',
      norm_algebraMap',norm_atGal]
  | linear c =>
    rw [map_sub,map_sub,hg,AlgHom.commutes,RF.X,fresh_complex.mp hy,fresh_complex.mp hx,
      norm_atGal]
  | mul _ _ h g => simp only [map_mul,norm_mul,h,g]
  | inv _ h => simp only [map_inv₀,norm_inv,h]

lemma norm_eval (hx : Fresh q x) {y : K} (hy : Fresh q y) (r : RatFunc ℂ) :
    ‖RF.eval hy.trans_complex r‖ = ‖RF.eval hx.trans_complex r‖ :=
  hx.norm_eval_semi (RF.eval hy.trans_complex).toRingHom
    ((above_one q).mpr (RF.eval hy.trans_complex).commutes)
    (by rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom, RF.X]; exact hy) _

private lemma exists_semi_aux {K : Type} [Field K] (j : ℂ →+* K)
    (y : K) (h : ∀ c, y ≠ j c) :
    ∃ g : RatFunc ℂ →+* K, (∀ c : ℂ, g (algebraMap _ _ c) = j c) ∧ g RatFunc.X = y := by
  let := j.toAlgebra
  obtain ⟨g,e⟩ := RF.hom (trans_iff.mpr h)
  exact ⟨g.toRingHom,g.commutes,e⟩

lemma exists_semi (hx : Fresh q x) (σ : Gq q) :
    ∃ g : RatFunc ℂ →+* F, Above σ g ∧ g RatFunc.X = x :=
  exists_semi_aux ((algebraMap ℂ F).comp (atGal q σ).toRingHom) x
    (fun _ => trans_iff.mp hx.trans_complex _)

end Fresh

lemma line_place (q : Nat.Primes) {F : Type} [Field F] [Algebra ℂ F] [Algebra (Cp q) F]
    [IsScalarTower ℂ (Cp q) F] (x : F) : line ℂ x = line (Cp q) x := by
  refine le_antisymm (line.le (fun a => ?_) (line.self _ _)) (line.le (fun a => ?_) (line.self _ _))
  · rw [← from_arch q F]
    exact line.const _ _
  · rw [← to_arch q F]
    exact line.const _ _

lemma RF.trans_map {k F L : Type} [Field k] [Field F] [Field L] [IsAlgClosed k]
    [Algebra k F] [Algebra k L] (f : F →ₐ[k] L) {x : F} (hx : Transcendental k x) :
    Transcendental k (f x) :=
  trans_iff.mpr fun a => (f.commutes a) ▸ f.injective.ne (trans_iff.mp hx a)

variable [NormedField K] [IsUltrametricDist K] [NormedAlgebra (Cp q) K]
  [Algebra ℂ F] [Algebra ℂ K]
  [IsScalarTower ℂ (Cp q) F] [IsScalarTower ℂ (Cp q) K]

lemma Above.res_commutes {σ : Gq q} {f : F →+* K}
    (h : Above σ f) (hi : σ ∈ Iq q) (hf : ∀ a, ‖f a‖ = ‖a‖) (x : kq q) :
    Res.map f hf (algebraMap _ _ x) = algebraMap _ _ x := by
  have ex := (over_atGal_iff q f σ).mp h (teich x)
  rw [← teich_gq,kq.smul_Iq hi] at ex
  exact (((teich_red x).map_alg F).map f hf).unique ((teich_red x).map_alg K) ex

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
