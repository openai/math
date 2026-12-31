module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam.Smooth

/-!
# Through boost identity

This finishes the through operator theory (`ADS`).
For the impact formula (here, in its adjoint boost form), we
verify it first on zonal harmonics. We don't need the singular
kernel to have any pointwise derivative. On these harmonics the
boosted density splits in two neighboring degrees (proved via a
Legendre identity). The key is what happens *after* applying the
singular through kernel. On the equator orthogonal to the boost
direction, what's left from each neighbor is simply a tangential
derivative times a symbol, combining to the impact symbol by
another Legendre identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set KS2 Through
attribute [local instance] through

section
variable [Zoom]

/-! ## Angular derivative in direction B -/

def D (B : Fin 3 → K) (f : KS2 → K) (x : KS2) : K := B ⬝ᵥ grad f x
def X (B : Fin 3 → K) (x : KS2) : K := B ⬝ᵥ x.1

variable {r : ℝ} (B : Fin 3 → K) {f : KS2 → K}

lemma cycle (A B C : Fin 3 → K) : A ⬝ᵥ cross3 B C = cross3 C A ⬝ᵥ B := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, arr3_0, arr3_1, arr3_2]
  ring

lemma D_R (x : KS2) :
    D B f x = ∑ i, cross3 x.1 B i * kRderiv i f x :=
  cycle ..

variable [KmanTheory]

lemma pull (hf : SmoothZ f univ) (x : KS2) :
    HasDifZ (fun a => f (KSph.toSph a)) x.1 B (D B f x) := by
  rcases hf with ⟨_,hf⟩
  rw [D_R]
  exact hasDifZ_pull_ks2 (hf.hol x (mem_univ _)) B

lemma D_smul (hf : SmoothZ f univ) (c : K) (x : KS2) :
    D B (c • f) x = c * D B f x := by
  have h : SmoothZ (c • f) univ := (SmoothZ.const c).smul hf
  exact (pull B h x).difZ.symm.trans ((pull B hf x).const_smul c).difZ

lemma smooth_X : SmoothZ (X B) univ := by
  unfold X dotProduct
  exact .sum (fun i _ => .mul (.const _) ((tightZ_ksph_val 2).smoothZ.apply i))

lemma D_X [ArcTheory] (A : Fin 3 → K) (x : KS2) :
    D B (X A) x = A ⬝ᵥ B - X B x * X A x := by
  have coord (i) : HasDifZ (fun a => a i) x.1 B (B i) :=
    (HasDifZ.id (x := x.1) (v := B)).apply i
  have h : HolAt krad x.1 :=
    ⟨0,(tightZ_krad 3).regularZ le_rfl |>.hol x.1 (exactPrice_ksph_val x)⟩
  have r := h.hasDifZ B
  have e : difZ krad x.1 B = X B x := by
    have d := r.mul r
    simp_rw [← pow_two, krad_sq, KSph.krad_val, mul_one,one_mul] at d
    have d' : HasDifZ (fun a => a ⬝ᵥ a) x.1 B (B ⬝ᵥ x.1 + x.1 ⬝ᵥ B) := by
      unfold dotProduct
      rw [← Finset.sum_add_distrib]
      exact .sum fun i _ => (coord i).mul (coord i)
    rw [dotProduct_comm x.1 B] at d'
    unfold X; linarith only [d.uniq d']
  have d := r.mul (pull B (smooth_X A) x)
  simp_rw [X, ← smul_eq_mul, ← dotProduct_smul,
    KSph.krad_smul_toSph] at d
  rw [e, KSph.toSph_val_self, KSph.krad_val, one_smul, dotProduct_smul] at d
  rw [eq_sub_iff_add_eq']
  exact d.uniq (.sum fun i _ => (coord i).const_smul (A i))

/-! ## Regular superpositions -/

section

variable {A R : Type} [Reps A R] (μ : MeasureZ A)

/-- Compact superposition of angular densities. -/
structure Family (r : ℝ) (ρ : A → KS2 → K) : Prop where
  nn : 0 ≤ r
  regular : ∀ t ∈ μ.set, RegularZ r (ρ t) univ
  lifts : LiftsOn (Function.uncurry ρ) (μ.set ×ˢ univ)

def mix (ρ : A → KS2 → K) (x : KS2) := ∫ᶻ t, ρ t x ∂μ

namespace Family

variable {μ} {ρ : A → KS2 → K} (h : Family μ r ρ)
include h

omit [KmanTheory] in
lemma slice (x : KS2) : LiftsOn (fun t => ρ t x) μ.set :=
  h.lifts.comp (.pair .id (.const x)) fun _ e => ⟨e,trivial⟩

variable [IntegrationTheory] [GenericTheory] [μ.Finite]

omit [KmanTheory] in
lemma smooth : SmoothZ (mix μ ρ) univ :=
  (regular_integral μ h.regular h.lifts).smoothZ

lemma D_mix (x : KS2) :
    D B (mix μ ρ) x = mix μ (fun t => D B (ρ t)) x := by
  obtain ⟨p,hp⟩ := exists_price B
  let z := mon (r-p)
  have nz : z ≠ 0 := (mon_pos _).ne'
  let v := z • B
  have hv : Price r v := ((Price.mon _).smul hp).mono (by linarith)
  let y (s : K) := KSph.toSph (x.1 + s • v)
  have probe {f : KS2 → K} (hf : SmoothZ f univ) :
      HasDifZ (fun s => f (y s)) 0 z⁻¹ (D B f x) := by
    intro q
    simpa only [y,zero_add,zero_smul,add_zero,v,smul_assoc,inv_smul_smul₀ nz] using pull B hf x q
  have a (t) (ht : t ∈ μ.set) : Arc (fun s => ρ t (y s)) := by
    refine ((h.regular t ht).hol x (mem_univ _)).pull_ksph h.nn
      ((Arc.const x.val).add (Arc.id.smul (.const v))) fun s hs => ?_
    change High 0 s at hs
    change High r (_ - _)
    simpa only [add_sub_cancel_left,zero_add] using hs.smul_price hv
  have d := hasDifZ_integralZ_arc (f := fun s t => ρ t (y s)) z⁻¹ a
    (fun _ _ => (h.slice _).integrableZ) zero_mem_delta
  exact ((probe h.smooth).uniq d).trans
    (integralZ_congr fun t ht => (probe (h.regular t ht).smoothZ).difZ)

end Family
end

lemma regular_cross (hr : 0 ≤ r)
    {J : KS2 → Fin 3 → K} (hJ : RegularZ r J univ) (i : Fin 3) :
    RegularZ r (fun x => cross3 x.1 (J x) i) univ := by
  have h (m n : Fin 3) : RegularZ r (fun x => x.1 m * J x n - x.1 n * J x m) univ :=
    let v := (tightZ_ksph_val 2).regularZ hr
    ((v.apply m).mul (hJ.apply n)).sub ((v.apply n).mul (hJ.apply m))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

namespace Family

variable {A R : Type} [Reps A R] {μ : MeasureZ A} {ρ : A → KS2 → K}
variable (h : Family μ r ρ)
include h

lemma lifts_D : LiftsOn (fun z => D B (ρ z.1) z.2) (μ.set ×ˢ univ) := by
  simp_rw [D_R]
  refine LiftsOn.sum fun i _ => LiftsOn.mul ?_ ?_
  · exact (regular_cross h.nn (RegularZ.const B) i).liftsOn.comp (.snd .id) fun _ _ => trivial
  · exact LiftOp.liftsOn h.nn (fun _ _ e _ _ => ⟨e.1,trivial⟩)
      (fun t x e => (h.regular t e.1).hol x (mem_univ _)) h.lifts

lemma lifts_boost :
    LiftsOn (Function.uncurry fun t => boostAdj B (ρ t)) (μ.set ×ˢ univ) := by
  have l : LiftsOn (fun z => X B z.2) (μ.set ×ˢ univ) :=
    (smooth_X B).liftsOn.comp (.snd .id) fun _ _ => trivial
  exact (((LiftsOn.const (3 : K)).mul l).mul h.lifts).sub (h.lifts_D B)

omit [KmanTheory] in
lemma op {M} {a} (o : Op a M) : Family μ r (fun t => M (ρ t)) :=
  ⟨h.nn, fun t e => o.regular h.nn (h.regular t e), o.lifts h.regular h.lifts⟩

lemma boost_mix [IntegrationTheory] [GenericTheory] [μ.Finite] :
    boostAdj B (mix μ ρ) = mix μ (fun t => boostAdj B (ρ t)) := by
  funext x
  change _ - D B (mix μ ρ) x = ∫ᶻ t, 3 * X B x * ρ t x - D B (ρ t) x ∂μ
  rw [D_mix B h, integralZ_sub, integralZ_const_mul]
  rfl

end Family

def Boost (τ : K) (x : KS2) (f : KS2 → K) : Prop :=
  τ.sin * D B (impact τ f) x =
    τ.cos * D B (total τ f) x + full τ (boostAdj B f) x

variable {B} {τ : K} {x : KS2}

section
variable [Peter] [IntegrationTheory] [GenericTheory] [KAreaRender] [ArcTheory] [ElemTheory]

lemma Family.boost {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] {ρ : A → KS2 → K}
    (h : Family μ r ρ) (ht : τ.sin ≠ 0)
    (p : ∀ t ∈ μ.set, Boost B τ x (ρ t)) : Boost B τ x (mix μ ρ) := by
  have commute {M} {a} (o : Op a M) :
      D B (M (mix μ ρ)) x = ∫ᶻ t, D B (M (ρ t)) x ∂μ := by
    have e : M (mix μ ρ) = mix μ (fun t => M (ρ t)) :=
      funext (o.good.integral μ h.regular h.lifts)
    rw [e]
    exact (h.op o).D_mix B x
  have e : full τ (mix μ (fun t => boostAdj B (ρ t))) x =
      ∫ᶻ t, full τ (boostAdj B (ρ t)) x ∂μ :=
    (clip_green (cos_inside ht)).result_integral μ (h.lifts_boost B) x
  rw [Boost, commute (op_impact τ), commute (op_total τ), h.boost_mix, e,
    ← integralZ_const_mul, ← integralZ_const_mul, ← integralZ_add]
  exact integralZ_congr p

omit [Peter] [IntegrationTheory] [GenericTheory] [KAreaRender] [ArcTheory] [ElemTheory] in
lemma smooth_D (hf : SmoothZ f univ) : SmoothZ (D B f) univ := by
  rw [funext (D_R B)]
  exact .sum fun i _ =>
    .mul (regular_cross le_rfl (RegularZ.const B) i).smoothZ (smooth_R hf i)

omit [Peter] [IntegrationTheory] [GenericTheory] [KAreaRender] [ArcTheory] [ElemTheory] in
lemma smooth_boostAdj (hf : SmoothZ f univ) : SmoothZ (boostAdj B f) univ :=
  (((SmoothZ.const (3 : K)).mul (smooth_X B)).mul hf).sub (smooth_D hf)

lemma Boost.smul (p : Boost B τ x f) (ht : τ.sin ≠ 0) (hf : SmoothZ f univ) (c : K) :
    Boost B τ x (c • f) := by
  have e : boostAdj B (c • f) = c • boostAdj B f := by
    funext y
    change 3 * X B y * (c * f y) - D B (c • f) y =
      c * (3 * X B y * f y - D B f y)
    rw [D_smul B hf,mul_sub,mul_left_comm]
  have l : Lifts (boostAdj B f) := (smooth_boostAdj hf).liftsOn
  have s : full τ (c • boostAdj B f) = c • full τ (boostAdj B f) :=
    (clip_green (cos_inside ht)).result_smul l c
  rw [Boost, (op_impact τ).good.smul hf, (op_total τ).good.smul hf,
    D_smul B ((op_impact τ).smooth hf), D_smul B ((op_total τ).smooth hf), e,s,
    Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_left_comm τ.cos, ← mul_add]
  exact congrArg (c * ·) p

end

/-! ## Zonal harmonics and neighbors -/

def Z (l : K) (y x : KS2) : K := legendre l (y.1 ⬝ᵥ x.1)

section
variable [Peter]
variable {l : K}

section
omit [KmanTheory]

lemma deg_smul (h : HasDegree l f) (c : K) : HasDegree l (c • f) :=
  ⟨(LiftsOn.const c).smul h.1, by rw [spec.project_smul h.1,h.2]⟩

lemma deg_add {g} (h : HasDegree l f) (h' : HasDegree l g) : HasDegree l (f + g) :=
  ⟨h.1.add h'.1, by rw [spec.project_add h.1 h'.1,h.2,h'.2]⟩

lemma deg_sub {g} (h : HasDegree l f) (h' : HasDegree l g) : HasDegree l (f - g) :=
  ⟨h.1.sub h'.1, by rw [spec.project_sub h.1 h'.1,h.2,h'.2]⟩

lemma degZ (hl : l ∈ labels) (y : KS2) : HasDegree l (Z l y) := by
  have eq : (2*l+1)⁻¹ • KS2.kernel l y = Z l y := by
    have h := hl.1
    exact funext fun x => inv_mul_cancel_left₀ (by positivity : (2*l+1) ≠ 0) _
  exact eq ▸ deg_smul (Peter.kernel_deg l y) _

lemma smooth_degree (h : HasDegree l f) : SmoothZ f univ := by
  rw [← h.2]
  exact project_smooth h.1 l

omit [Peter] in
lemma Z_symm (l : K) (x y : KS2) : Z l x y = Z l y x :=
  congrArg (legendre l) (dotProduct_comm x.1 y.1)

end

lemma DZ [ArcTheory] (hl : l ∈ labels) (B : Fin 3 → K) (y x : KS2) :
    D B (Z l y) x =
      (X B y - X B x * (y.1 ⬝ᵥ x.1)) * legendreD l (y.1 ⬝ᵥ x.1) := by
  have h : HolAt (legendre l) (X y.1 (KSph.toSph x.1)) := legHol l (dot_bound ..)
  have c := (pull B (smooth_X y.1) x).comp h
  have s := h.difZ_dir_smul (D B (X y.val) x) 1
  rw [smul_eq_mul,mul_one] at s
  rw [s, KSph.toSph_val_self, D_X, dotProduct_comm y.1 B] at c
  exact (pull B (smooth_degree (degZ hl y)) x).uniq c

omit [KmanTheory] in
lemma fam_Z {w : KS2 → K} (hw : Lifts w) (hl : l ∈ labels) :
    ∃ r, Family kProb2 r (fun y => w y • Z l y) := by
  obtain ⟨p,hp⟩ := exists_price l
  let r := max (-p) 0
  have hr : 0 ≤ r := le_max_right ..
  have pr : Price (-r) l := hp.mono (neg_le.mpr (le_max_left ..))
  refine ⟨r,hr,fun y _ => spec.regular hr pr (deg_smul (degZ hl y) (w y)),?_⟩
  exact (hw.comp (.fst .id) (fun _ _ => trivial)).smul
    ((Peter.regular_zonal hr pr).liftsOn.mono (subset_univ _))

variable [KAreaRender] [IntegrationTheory] [GenericTheory]

lemma deg_DZ (hl : l ∈ labels) (B : Fin 3 → K) (y : KS2) :
    HasDegree l (fun x => D B (Z l x) y) := by
  constructor
  · obtain ⟨r,F⟩ := fam_Z (LiftsOn.const (1 : K)) hl
    simp only [one_smul] at F
    exact (F.lifts_D B).comp (f := fun x : KS2 => (x,y))
      (.pair .id (.const y)) fun _ _ => ⟨trivial,trivial⟩
  · funext x
    let ρ := fun z => KS2.kernel l x z • Z l z
    obtain ⟨r,F⟩ : ∃ r, Family kProb2 r ρ :=
      fam_Z (Peter.kernel_deg l x).1 hl
    have eq : Z l x = mix kProb2 ρ := by
      funext t
      rw [Z_symm, ← congrFun (degZ hl t).2 x]
      exact integralZ_congr fun z _ =>
        congrArg (fun u : K => KS2.kernel l x z • u) (Z_symm ..)
    calc
      _ = mix kProb2 (fun z => D B (ρ z)) y := integralZ_congr fun z _ =>
        (D_smul B (smooth_degree (degZ hl z)) _ y).symm
      _ = _ := by rw [← F.D_mix, ← eq]

section

omit [KmanTheory] [KAreaRender] [IntegrationTheory] [GenericTheory]

omit [Peter] in
lemma label_inc (hl : l ∈ labels) : l+1 ∈ labels :=
  ⟨add_nonneg hl.1 zero_le_one,hl.2.add .one⟩

/-- Neighbor derivative identities (including the endpoints). -/
lemma adjacent (hl : l ∈ labels) {z : K} (hz : |z| ≤ 1) :
    legendreD (l+1) z - z * legendreD l z = (l+1) * legendre l z ∧
    legendreD l z - z * legendreD (l+1) z = -(l+1) * legendre (l+1) z := by
  have q := Peter.legendre_deriv (label_inc hl) hz
  rw [add_sub_cancel_right] at q
  have p : (1-z^2) * legendreD l z = (l+1) * (z * legendre l z - legendre (l+1) z) := by
    linear_combination Peter.legendre_deriv hl hz + Peter.legendre_rec hl hz
  by_cases e : 1-z^2 ≠ 0
  · constructor <;> apply mul_left_cancel₀ e
    · linear_combination q - z * p
    · linear_combination p - z * q
  push Not at e
  have z0 : z ≠ 0 := fun h => by rw [h] at e; simp at e
  have u := Peter.legendre_ode l z hz
  have v := Peter.legendre_ode (l+1) z hz
  rw [e,zero_mul] at p q u v
  constructor <;> apply mul_left_cancel₀ (mul_ne_zero two_ne_zero z0)
  · linear_combination z * u - v + (l+2) * p
  · linear_combination z * v - u - l * q

end

variable [ArcTheory]

omit [KAreaRender] [IntegrationTheory] [GenericTheory] in
lemma neighbor (hl : l ∈ labels) (B : Fin 3 → K) (y x : KS2) :
    (l+1) * (X B x * Z (l+1) y x) + D B (Z (l+1) y) x =
      (l+1) * (X B y * Z l x y) - D B (Z l x) y := by
  rw [DZ (label_inc hl), DZ hl, Z, Z, dotProduct_comm x.val]
  obtain ⟨p,q⟩ := adjacent hl (abs_le.mpr (dot_bound y x))
  linear_combination X B x * q + X B y * p

/-- The two pieces of the boosted density (normalization omits the
division by `2l+1`). -/
def below (l : K) (B : Fin 3 → K) (f : KS2 → K) (x : KS2) :=
  l * (X B x * f x) + D B f x

def above (l : K) (B : Fin 3 → K) (f : KS2 → K) (x : KS2) :=
  (l+1) * (X B x * f x) - D B f x

lemma degBelow_next (hl : l ∈ labels) (B : Fin 3 → K) (y : KS2) :
    HasDegree l (below (l+1) B (Z (l+1) y)) := by
  convert deg_sub (deg_smul (deg_smul (degZ hl y) (X B y)) (l+1)) (deg_DZ hl B y) using 1
  funext x
  rw [below, neighbor hl, Z_symm l x y]
  rfl

lemma degAbove (hl : l ∈ labels) (B : Fin 3 → K) (y : KS2) :
    HasDegree (l+1) (above l B (Z l y)) := by
  have n := label_inc hl
  convert deg_add (deg_smul (deg_smul (degZ n y) (X B y)) (l+1)) (deg_DZ n B y) using 1
  funext x
  rw [above, ← neighbor hl, Z_symm (l+1) x y]
  rfl

/-! ## Symbol relation -/

section

omit [Peter] [KmanTheory] [ArcTheory] [GenericTheory] [KAreaRender] [IntegrationTheory]

/-- Convenient odd coefficients multiplied by one neighbor factor.
The remaining denominators are harmless even at l=2. -/
def dn (w l : K) : K :=
  (2 * legendre (l-1) w - w * l * (l-1)) / ((l-1)*l*(l+1))
def up (w l : K) : K :=
  (2 * legendre (l+1) w - w * (l+1) * (l+2)) / (l*(l+1)*(l+2))

lemma odd_coeff {n : K} (o : K.cos (K.pi*n) = -1) (w : K) :
    coeff w n = (2*legendre n w - w*n*(n+1)) / quart n := by
  rw [coeff,o,quart_eq]
  unfold eig
  ring

lemma coeff_up (p : active l) (w : K) :
    (l+3) * coeff w (l+1) = up w l := by
  have o : K.cos (K.pi*(l+1)) = -1 := by
    rw [mul_add,mul_one,K.cos_add,cos_even p.1]; simp
  rw [odd_coeff o,quart,up, add_sub_cancel_right,
    show l+1+1=l+2 by ring,show l+1+2=l+3 by ring]
  have t := p.2
  field_simp

lemma coeff_dn (p : active l) (hi : 2 < l) (w : K) :
    (l-2) * coeff w (l-1) = dn w l := by
  have o : K.cos (K.pi*(l-1)) = -1 := by
    rw [sub_eq_add_neg, mul_add, mul_neg_one, K.cos_add,cos_even p.1]; simp
  rw [odd_coeff o,quart,dn, sub_add_cancel,
    show l-1-1=l-2 by ring,show l-1+2=l+1 by ring]
  have a := sub_pos.mpr hi
  have b := sub_pos.mpr (one_lt_two.trans hi)
  have c := p.2
  field_simp

end

omit [KmanTheory] [ArcTheory] [GenericTheory] [KAreaRender] [IntegrationTheory] in

lemma symbol_relation (hl : l ∈ labels) (p : active l) (ht : τ.sin ≠ 0) :
    (2*l+1)*(τ.cos * sumSymbol τ l - τ.sin * impactSymbol τ l) =
      dn τ.cos l + up τ.cos l := by
  have d := Peter.legendre_deriv hl (K.abs_cos_le_one τ)
  rw [← eq_sub_of_add_eq (K.sin_sq_add_cos_sq τ)] at d
  have j := Peter.legendre_rec hl (K.abs_cos_le_one τ)
  have a := sub_pos.mpr (one_lt_two.trans_le (even_two_le p))
  have b := p.2
  unfold active at p
  rw [sum_symbol _ b.ne',valSymbol, impactSymbol, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    regSymbol,poissonSymbol,timeSymbol,ite_eq_left p,ite_eq_left p,ite_eq_left p,dn,up]
  field_simp
  linear_combination 4 * (2*l+1) * d - 2*l*(l-1) * j

/-! ## The boost at one frequency -/

variable [ElemTheory]

omit [KmanTheory] [ArcTheory] [ElemTheory] in
lemma full_zero_at (ht : τ.sin ≠ 0) (d : HasDegree l f) (z : f x = 0) :
    full τ f x = 0 :=
  ((clip_green (cos_inside ht)).mode_limit d x).uniq
    (by simp only [z,smul_zero]; exact .const _)

omit [KmanTheory] in
lemma full_degree (ht : τ.sin ≠ 0) (d : HasDegree l f)
    (hl : l ∈ labels) (gt : 1 < l) (x : KS2) :
    full τ f x = coeff τ.cos l * f x :=
  let p := cos_inside ht
  let c := clip_green p
  (c.mode_limit d x).uniq ((c.limit_coef (T_mid p) hl gt).smul (.const _))

omit [KmanTheory] [ArcTheory] [ElemTheory] in
lemma full_smul (ht : τ.sin ≠ 0) (hf : Lifts f) (c : K) :
    full τ (c • f) = c • full τ f :=
  (clip_green (cos_inside ht)).result_smul hf c

omit [KmanTheory] [ArcTheory] [ElemTheory] in
lemma full_add {g} (ht : τ.sin ≠ 0) (hf : Lifts f) (hg : Lifts g) :
    full τ (f+g) = full τ f + full τ g :=
  (clip_green (cos_inside ht)).result_add hf hg

omit [KmanTheory] in
lemma full_dn (ht : τ.sin ≠ 0) (p : active l)
    (hl : (l-1) ∈ labels) (d : HasDegree (l-1) f) (x : KS2) :
    (l-2) * full τ f x = dn τ.cos l * f x := by
  rcases (even_two_le p).eq_or_lt with e|e
  · rw [← e, dn, show (2:K)-1 = 1 by norm_num,
      Peter.legendre_linear _ (K.abs_cos_le_one τ)]
    ring
  · rw [full_degree ht d hl (by linarith only [e]), ← mul_assoc, coeff_dn p e]

omit [Peter] [KmanTheory] [ArcTheory] [ElemTheory] [KAreaRender] [GenericTheory] [IntegrationTheory] in
lemma label_dec (hl : l ∈ labels) (p : active l) : l-1 ∈ labels :=
  ⟨sub_nonneg.mpr (one_le_two.trans (even_two_le p)),hl.2.sub .one⟩

lemma full_split (ht : τ.sin ≠ 0) (hB : X B x = 0)
    (hl : l ∈ labels) (p : active l)
    (hf : SmoothZ f univ)
    (lo : HasDegree (l-1) (below l B f))
    (hi : HasDegree (l+1) (above l B f)) :
    (2*l+1) * full τ (boostAdj B f) x =
      -(dn τ.cos l + up τ.cos l) * D B f x := by
  have e : (2*l+1) • boostAdj B f = (-(l-2)) • below l B f + (l+3) • above l B f := by
    funext y
    change (2*l+1) * (3*X B y*f y - D B f y) =
      -(l-2) * below l B f y + (l+3) * above l B f y
    unfold below above
    ring
  change ((2*l+1) • full τ (boostAdj B f)) x = _
  rw [← full_smul ht (smooth_boostAdj hf).liftsOn, e,
    full_add ht (deg_smul lo _).1 (deg_smul hi _).1, full_smul ht lo.1, full_smul ht hi.1,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, neg_mul,
    full_dn ht p (label_dec hl p) lo,
    full_degree ht hi (label_inc hl) (lt_add_of_pos_left _ p.2), ← mul_assoc (l+3), coeff_up p,
    below, above, hB]
  ring

lemma boost_active (ht : τ.sin ≠ 0) (hB : X B x = 0)
    (hl : l ∈ labels) (p : active l) (y : KS2) : Boost B τ x (Z l y) := by
  have d := degZ hl y
  have s := smooth_degree d
  have lo := degBelow_next (label_dec hl p) B y
  rw [sub_add_cancel] at lo
  rw [Boost, (op_impact τ).pure s d, (op_total τ).pure s d, D_smul B s, D_smul B s]
  have nl := hl.1
  apply mul_left_cancel₀ (by positivity : 2*l+1 ≠ 0)
  linear_combination - D B (Z l y) x * symbol_relation hl p ht -
    full_split ht hB hl p s lo (degAbove hl B y)

lemma boost_const (ht : τ.sin ≠ 0) (hB : X B x = 0)
    (d : HasDegree 0 f) : Boost B τ x f := by
  have s := smooth_degree d
  have z (y : KS2) : D B f y = 0 := by
    obtain ⟨b,e⟩ := spec.deg_zero.mp d
    exact (pull B s y).uniq (by rw [e]; exact .const _)
  have d' : HasDegree 1 (boostAdj B f) := by
    obtain ⟨b,e⟩ := spec.deg_zero.mp d
    have q : boostAdj B f = (3*b) • X B := by
      funext y
      change 3 * X B y * f y - D B f y = (3*b) * X B y
      rw [z, e]
      ring
    rw [q]
    exact deg_smul (spec.deg_one.mpr ⟨B, funext fun y => dotProduct_comm ..⟩) _
  have h : boostAdj B f x = 0 := by
    change 3 * X B x * f x - D B f x = 0
    rw [z,hB,mul_zero,zero_mul,sub_self]
  rw [Boost, (op_impact τ).pure s d, (op_total τ).pure s d, D_smul B s, D_smul B s, z,
    full_zero_at ht d' h]
  simp

lemma boost_project (ht : τ.sin ≠ 0) (hB : X B x = 0) (hf : EvenZ r f)
    (hl : l ∈ labels) : Boost B τ x (project l f) := by
  rcases hl.1.eq_or_lt with e|e
  · subst l; exact boost_const ht hB (spec.project_deg hf.reg.liftsOn _)
  by_cases j : IntK (l/2)
  swap
  · rw [project_odd hf hl j]
    exact boost_const ht hB (spec.deg_zero.mpr ⟨0,rfl⟩)
  obtain ⟨_,F⟩ := fam_Z ((LiftsOn.const (2*l+1)).mul hf.reg.liftsOn) hl
  have q : project l f = mix kProb2 (fun y => ((2*l+1)*f y) • Z l y) := by
    refine funext fun z => integralZ_congr fun y _ => ?_
    beta_reduce
    rw [KS2.kernel, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Z,dotProduct_comm,mul_right_comm]
  rw [q]
  exact F.boost ht (fun y _ =>
    (boost_active ht hB hl ⟨j,e⟩ y).smul ht (smooth_degree (degZ hl y)) _)

lemma boost (ht : τ.sin ≠ 0) (hf : EvenZ r f) (hB : X B x = 0) : Boost B τ x f := by
  obtain ⟨q,hq,s⟩ := hf.reg.smoothZ.exists_regularZ_ge 0
  have F : Family (band q) q (fun l => project l f) := by
    refine ⟨hq,fun l _ => ?_,
      (spec.liftsOn_project s.liftsOn).mono (prod_mono (fun _ e => (band_label e).2) .rfl)⟩
    by_cases h : project l f = 0
    · rw [h]; exact .const _
    exact spec.regular hq (support_project hq s h).2 (spec.project_deg s.liftsOn _)
  have e : mix (band q) (fun l => project l f) = f := funext (reconstruct hq s)
  rw [← e]
  exact F.boost ht (fun _ hn => boost_project ht hB hf (band_label hn))

end

/-! ## Adjoint formulas -/

variable {J : KS2 → Fin 3 → K}

private lemma reg_adj (hr : 0 ≤ r) (hJ : RegularZ r J univ) :
    RegularZ r (gradAdj J) univ := by
  unfold gradAdj
  exact .neg (.sum fun i _ => (regular_cross hr hJ i).op (kRderiv i) hr)

private lemma smooth_adj (hJ : SmoothZ J univ) : SmoothZ (gradAdj J) univ :=
  let ⟨_,hr,hJ⟩ := hJ.exists_regularZ_ge 0
  (reg_adj hr hJ).smoothZ

variable [ArcTheory]

private lemma R_prod {g} (hf : SmoothZ f univ) (hg : SmoothZ g univ) (i : Fin 3) (x : KS2) :
    kRderiv i (fun x => f x * g x) x =
      kRderiv i f x * g x + f x * kRderiv i g x := by
  rcases hf with ⟨_,hf⟩
  rcases hg with ⟨_,hg⟩
  have d := ((hf.hol x (mem_univ _)).has_kRderiv i).mul
    ((hg.hol x (mem_univ _)).has_kRderiv i)
  rw [KSph.toSph_val_self] at d
  exact d.difZ

variable [KAreaRender] [KFrameIBP]

lemma gradAdj_pair (hf : SmoothZ f univ) (hJ : SmoothZ J univ) :
    (∫ᶻ x, f x * gradAdj J x ∂kProb2) = ∫ᶻ x, J x ⬝ᵥ grad f x ∂kProb2 := by
  let g i := fun x : KS2 => cross3 x.1 (J x) i
  obtain ⟨_,hr,hJ⟩ := hJ.exists_regularZ_ge 0
  have hg (i) : SmoothZ (g i) univ := (regular_cross hr hJ i).smoothZ
  rw [← sub_eq_zero, ← integralZ_sub]
  calc
    _ = ∫ᶻ x, -∑ i, kRderiv i (fun y => g i y * f y) x ∂kProb2 := by
      refine integralZ_congr fun x _ => ?_
      change f x * (-(∑ i, kRderiv i (g i) x)) - D (J x) f x = _
      rw [mul_neg,mul_comm,D_R]
      simp only [R_prod (hg _) hf, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [neg_add, sub_eq_add_neg]
    _ = 0 := by
      rw [integralZ_neg,integralZ_sum,neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have s := (hg i).mul hf
      rw [kProb_integral (smooth_R s i).liftsOn,kArea2_kRderiv i s,smul_zero]

variable [Peter] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable {T : KS2 → K}

omit [KFrameIBP] in
lemma dipAdj_even (hr : 0 ≤ r) (τ : K) (hT : RegularZ r T univ) (hJ : RegularZ r J univ) :
    EvenZ r (dipAdj τ T J) := by
  have a := (op_totalTime τ).good.evenZ hr hT
  have b := (op_impact τ).good.evenZ hr (reg_adj hr hJ)
  exact ⟨fun x => congrArg₂ (·+·) (a.even x) (b.even x),a.reg.add b.reg⟩

omit [IntegrationTheory] in
lemma dipAdj_pair (τ : K) (hf : SmoothZ f univ) (hT : SmoothZ T univ) (hJ : SmoothZ J univ) :
    (∫ᶻ x, f x * dipAdj τ T J x ∂kProb2) =
      ∫ᶻ x, T x * totalTime τ f x + J x ⬝ᵥ grad (impact τ f) x ∂kProb2 := by
  simp only [dipAdj,Pi.add_apply,mul_add]
  rw [integralZ_add,integralZ_add,
    ← (op_totalTime τ).pair hf hT,
    ← (op_impact τ).pair hf (smooth_adj hJ),
    gradAdj_pair ((op_impact τ).smooth hf) hJ]
  exact congrArg (· + _) (integralZ_congr fun _ _ => mul_comm ..)

end

theorem throughTheory [Peter] [KmanTheory] [KBridgeTheory] [ArcTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] : ThroughTheory where
  smooth_val := regular_val.smoothOp
  smooth_time := regular_time.smoothOp
  smooth_reg := regular_reg.smoothOp
  smooth_poisson := regular_poisson.smoothOp
  good_total := fun τ => (op_total τ).good
  good_totalTime := fun τ => (op_totalTime τ).good
  good_impact := fun τ => (op_impact τ).good
  val_neg := fun τ _ _ => val_neg τ
  time_neg := fun τ _ _ => time_neg τ
  reg_neg := fun τ _ _ => reg_neg τ
  val_project := fun τ => (op_val τ).project_eq
  poisson_project := op_poisson.project_eq
  lap_poisson := lap_poisson
  val_hasDifZ := fun τ _ h => val_hasDifZ τ h
  total_hasDifZ := fun ht _ h => total_hasDifZ ht h
  reg_eq := fun τ _ h => reg_eq τ h
  gradAdj_reg := fun hr _ h => reg_adj hr h
  dipAdj_evenZ := fun hr τ _ t _ j => dipAdj_even hr τ t j
  gradAdj_pair := fun h _ j => gradAdj_pair h j
  dipAdj_pair := fun τ _ _ h t _ j => dipAdj_pair τ h t j
  full_error := fun ht _ h hp q _ e qe x =>
    (clip_green (cos_inside ht)).error ⟨q,e,qe⟩ h hp x |>.sub_symm
  full_eq := fun ht _ h => full_eq ht h
  boost := fun ht _ h _ _ b => boost ht h b
  full_add := fun ht _ _ h e => full_add ht h e
  full_smul := fun ht _ h => full_smul ht h
  oval_error := fun h hp q _ e qe x => clip_oval.error ⟨q,e,qe⟩ h hp x |>.sub_symm
  oval_price := clip_oval.result_price
  oval_add := clip_oval.result_add
  oval_smul := clip_oval.result_csmul
  oval_pair := clip_oval.result_pair
  oval_conj := clip_oval.result_conj
  oval_rotate := clip_oval.result_rotate
  oval_neg := clip_oval.result_neg
  oval_lifts := clip_oval.result_lifts
  oval_liftsOn := clip_oval.result_liftsOn
  oval_integral := clip_oval.result_integral
  oval_arc := fun a h _ => clip_oval.result_arc a h
  oval_reg := fun hr _ h => clip_oval.regular hr h
  oval_eq := oval_eq

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Beam.throughTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam
