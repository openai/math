module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Layout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Inputs for traversing a sheet by one coordinate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding
open CategoryTheory Filter
open Common TruncPath
open scoped Topology Analytic

/-!
## Finite-map coordinates

By an elementary variation on Noether normalization, any given function on
an affine curve is the difference of two finite-map coordinates.
-/

section

open Polynomial

section Perturb
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

private lemma powers_span {x : A} (h : (aeval (R := k) x).Finite) :
    ∃ B : Set A, B.Finite ∧
    ∀ y : A, y ∈ Submodule.span k {v | ∃ i : ℕ, ∃ b ∈ B, x^i*b = v} := by
  let := (aeval (R := k) x).toRingHom.toAlgebra
  have h : Module.Finite (Polynomial k) A := h
  obtain ⟨B, f⟩ := h.fg_top
  refine ⟨B, B.finite_toSet, fun y => ?_⟩
  have hy : y ∈ Submodule.span k[X] (↑B : Set A) := f.symm ▸ Submodule.mem_top
  let M := Submodule.span k {v | ∃ i : ℕ, ∃ b ∈ (↑B : Set A), x^i*b = v}
  suffices ∀ p : k[X], p • y ∈ M by simpa only [one_smul] using this 1
  induction hy using Submodule.span_induction with
  | mem b hb =>
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ih ih' => rw [add_smul]; exact M.add_mem ih ih'
    | monomial i a =>
      change aeval x (monomial i a) * b ∈ M
      rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
      exact M.smul_mem a (Submodule.subset_span ⟨i, b, hb, rfl⟩)
  | zero => simp
  | add _ _ _ _ ih ih' =>
    intro p; rw [smul_add]; exact M.add_mem (ih p) (ih' p)
  | smul _ _ _ ih => intro p; rw [← mul_smul]; apply ih

private lemma perturb {x : A} (h : (aeval (R := k) x).Finite) (z : A) :
    ∀ᶠ n : ℕ in atTop, (aeval (R := k) (x^n + z)).Finite := by
  obtain ⟨B, hB, f⟩ := powers_span h
  let S (n : ℕ) : Set A := Set.image2 (fun i b => x^i*b) (Set.Iio n) B
  have event (y : A) : ∀ᶠ n in atTop, y ∈ Submodule.span k (S n) := by
    have hy := f y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, b, hb, rfl⟩ := hy
      filter_upwards [eventually_gt_atTop i] with n hn
      exact Submodule.subset_span ⟨i, hn, b, hb, rfl⟩
    | zero => simp
    | add _ _ _ _ ih ih' =>
      filter_upwards [ih, ih'] with _ h h'; exact Submodule.add_mem _ h h'
    | smul _ _ _ ih => filter_upwards [ih] with _ h; exact Submodule.smul_mem _ _ h
  filter_upwards [eventually_gt_atTop 0, (eventually_all_finite hB).mpr
    (fun b _ => event (z*b))] with n hn hz
  let φ := aeval (R := k) (x^n+z)
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  let M := Submodule.span k[X] (S n)
  have sub : Submodule.span k (S n) ≤ M.restrictScalars k :=
    Submodule.span_le.mpr fun _ hy => Submodule.subset_span hy
  have base (b) (hb : b ∈ B) : b ∈ M :=
    Submodule.subset_span ⟨0, hn, b, hb, by simp⟩
  have stable (v) (hv : v ∈ M) : x*v ∈ M := by
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [mul_add]; exact M.add_mem h h'
    | smul _ _ _ h => rw [mul_smul_comm]; exact M.smul_mem _ h
    | mem v hv =>
      obtain ⟨i, (hi : i+1 ≤ n), b, hb, rfl⟩ := hv
      rw [← mul_assoc, ← pow_succ']
      rcases hi.eq_or_lt with eq|lt
      · have w := M.smul_mem X (base b hb)
        change aeval (R := k) _ X * b ∈ M at w
        rw [aeval_X, add_mul] at w
        rw [eq]
        simpa using M.sub_mem w (sub (hz b hb))
      · exact Submodule.subset_span ⟨_, lt, b, hb, rfl⟩
  have htop : M = ⊤ := by
    have sub' : Submodule.span k {v | ∃ i : ℕ, ∃ b ∈ B, x^i*b = v} ≤
        M.restrictScalars k := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, b, hb, rfl⟩
      induction i with
      | zero => rw [pow_zero, one_mul]; exact base b hb
      | succ i ih => rw [pow_succ', mul_assoc]; exact stable _ ih
    exact top_unique fun y _ => sub' (f y)
  exact ⟨htop ▸ (show M.FG from Submodule.fg_span ((Set.finite_Iio _).image2 _ hB))⟩

end Perturb

section Curve
open AlgebraicGeometry

variable {V : Sch Ω}

abbrev Plane := (GS.Ga Ω).space

attribute [local instance] Sch.locallyQuasiFinite_of_etale
variable (z : V ⟶ Plane) [Etale z.scheme.left]

include z in
lemma plane_lft : LocallyOfFiniteType V.scheme.hom := by
  have : LocallyOfFiniteType Plane.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga Ω).scheme.hom)
  rw [← Over.w z.scheme]
  infer_instance

variable [V.Aff]
-- Compare Noether normalization in [`Curve`](../../../CommonGraph/GraphCover/Curve.lean).
include z in
private lemma initial : ∃ x : V.Func, (aeval (R := Ω) x).Finite := by
  let e : Plane.scheme ≅ (GS.Ga.model Ω).obj :=
    Sch.compareModel _ _
  have d : ringKrullDim V.Func ≤ 1 := calc
    _ ≤ topologicalKrullDim V.scheme.left := by
      rw [← Dimension.spec]
      exact Dimension.le_lqf (inv V.funcProbe)
    _ ≤ _ := Dimension.le_lqf z.scheme.left
    _ ≤ _ := Dimension.le_lqf e.hom.left
    _ = _ := by
      change topologicalKrullDim (Spec (.of (Polynomial Ω))) = 1
      simp [Dimension.spec, Dimension.field]
  have : Algebra.FiniteType Ω V.Func := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp
      ((V.prop_func (@LocallyOfFiniteType)).mp (plane_lft z)))
  cases subsingleton_or_nontrivial V.Func
  · exact ⟨0, .of_surjective _ fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨n, φ, inj, fin⟩ := exists_finite_inj_algHom_of_fg Ω V.Func
  rw [Dimension.normalization Ω n φ.toRingHom inj fin] at d
  have d : n ≤ 1 := by exact_mod_cast d
  let a := ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) Ω)
  let σ := aeval (R := Ω) a
  have h : σ.comp (MvPolynomial.aeval fun _ : Fin n => X) = AlgHom.id _ _ := by
    ext i
    simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
      σ, aeval_X, AlgHom.coe_id, id_eq]
    unfold a; rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]; intro j _ ne; omega
  refine ⟨φ a, ?_⟩
  rw [show aeval (φ a) = φ.comp σ by ext; simp [σ]]
  exact fin.comp (AlgHom.Finite.of_surjective _ fun p => ⟨_, DFunLike.congr_fun h p⟩)

include z in
lemma split (w : V.Func) :
    ∃ f g : V.Func, (aeval (R := Ω) f).Finite ∧ (aeval (R := Ω) g).Finite ∧
      g - f = w := by
  obtain ⟨x, hx⟩ := initial z
  obtain ⟨n, f, g⟩ := ((perturb hx 0).and (perturb hx w)).exists
  exact ⟨_, _, f, g, by abel⟩

end Curve

variable {V : Sch Ω}

def hor : Plane.Func := Plane.mkFunc (fun x => x) (fun _ _ _ => rfl)

lemma eval_hor {R : Type} [CommRing R] {a : Ω →+* R} (x : Plane.pt a) :
    Plane.eval x hor = (x : R) :=
  Plane.eval_mkFunc _ _ x

def screen (f : V.Func) : V ⟶ Plane where
  app _ x := V.eval x f
  naturality i h x := Sch.eval_map_apply i h x f

open AlgebraicGeometry in
lemma screen_finite [V.Aff] {f : V.Func} (h : (aeval (R := Ω) f).Finite) :
    IsFinite (screen f).scheme.left := by
  have : Plane.Aff := inferInstanceAs (GS.Ga Ω).Aff
  have pull : (screen f).pullFun hor = f := Sch.func_ext fun x =>
    (Sch.eval_pullFun _ x _).trans (eval_hor _)
  rw [show aeval f = (screen f).pullFun.comp (aeval hor) by ext; simp [pull]] at h
  exact ((Sch.prop_pullFun _ (@IsFinite)).mpr ((IsFinite.SpecMap_iff _).mpr
    (AlgHom.Finite.of_comp_finite h)))

end

/-!
## A fine, adelically bounded grid
-/

section

open Polynomial Metric Complex P2

variable {b n : ℕ}

def pearls (n : ℕ) : Set Ω := {w | 0 < n ∧ w^n = 1}

def grid (b n : ℕ) : Set Ω :=
  (fun p : Ω × Ω => b * (p.1+p.2)) '' (pearls n ×ˢ pearls n)

lemma grid_finite (hn : 0 < n) : (grid b n).Finite ∧ (grid b n).ncard ≤ n^2 := by
  classical
  have e : pearls n = ↑(nthRoots n (1 : Ω)).toFinset := by
    ext; simp [pearls, hn, mem_nthRoots]
  have h : (pearls n).Finite := e ▸ Finset.finite_toSet _
  have c : (pearls n).ncard ≤ n := by
    rw [e, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots ..)
  refine ⟨(h.prod h).image _, (Set.ncard_image_le (h.prod h)).trans ?_⟩
  rw [Set.ncard_prod, pow_two]; exact Nat.mul_le_mul c c

open Pole in
private lemma safe_of_fits {s : Set Ω} {p : Pole} (h : ∀ x ∈ s, p.Fits x) :
    Safe (X := (GS.Ga Ω).space) s := by
  have poly (f : Polynomial Ω) : ∃ q : Pole, ∀ x ∈ s, q.Fits (f.eval x) := by
    induction f using Polynomial.induction_on' with
    | add f g ih ih' =>
      obtain ⟨q, m⟩ := ih
      obtain ⟨r, l⟩ := ih'
      exact ⟨(q ⊔ r) + Real.log 2 • H, fun x hx => by
        rw [eval_add]
        exact ((m x hx).mono le_sup_left).add ((l x hx).mono le_sup_right)⟩
    | monomial n a =>
      exact ⟨_, fun x hx => by
        rw [eval_monomial]
        exact (Fits.self a).mul ((h x hx).pow n)⟩
  intro a
  let A := (GS.Ga Ω).space
  let ξ : A.pt (C : Ω →+* Polynomial Ω) := (X : Polynomial Ω)
  obtain ⟨q, m⟩ := poly (A.eval ξ a)
  refine ⟨q, fun (x : Ω) hx => ?_⟩
  have he : (evalRingHom x).comp C = .id Ω := by ext; simp
  have g : A.map _ he ξ = x := (eval_X (x := x))
  rw [←g, Sch.eval_map_apply]
  exact m _ hx

open Pole in
lemma grid_safe : Safe (X := (GS.Ga Ω).space) (⋃ n, grid b n) := by
  have f {n} {x} (hx : x ∈ pearls n) : Fits 0 x :=
    growth_eq_zero_of_pow_eq_one hx.1.ne' hx.2 ▸ Fits.self x
  refine safe_of_fits (p := growth b + (0 + Real.log 2 • H)) ?_
  simp only [Set.mem_iUnion, grid]
  rintro _ ⟨_, p, ⟨hx, hy⟩, rfl⟩
  exact (Fits.self b).mul ((f hx).add (f hy))

private lemma sum_units {z : ℂ} (hb : 0 < b) (h : ‖z‖ ≤ 2 * b) :
    ∃ x y : ℂ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (b:ℂ) * (x+y) = z := by
  obtain ⟨c, hc, e⟩ := z.exists_norm_mul_eq_self
  let a := Real.arccos (‖z‖ / (2 * b))
  have g : Real.cos a * (2 * b) = ‖z‖ := by
    rw [Real.cos_arccos (by exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity))
      ((div_le_one (by positivity)).mpr h), div_mul_cancel₀ _ (by positivity)]
  refine ⟨c * exp (a * I), c * exp ((↑(-a) : ℂ) * I), ?_, ?_, ?_⟩
  · rw [norm_mul, hc, norm_exp_ofReal_mul_I, one_mul]
  · rw [norm_mul, hc, norm_exp_ofReal_mul_I, one_mul]
  · rw [←e, ←g, ofReal_mul, ofReal_cos, ofReal_mul, ofReal_natCast, ofReal_neg, cos, ofReal_ofNat]
    ring

private lemma near_pearl (γ : ArchSector) (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ w ∈ pearls n, dist (em γ w) z ≤ Real.pi / n := by
  let a := (z^n).arg / n
  let u := exp (I * a)
  have hu : ‖u‖ = 1 := by rw [show u = exp (a * I) by rw [mul_comm], norm_exp_ofReal_mul_I]
  have e : u ^ n = z ^ n := by
    unfold u a
    rw [←exp_nat_mul, ofReal_div, ofReal_natCast, mul_comm I, ←mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
    simpa [norm_pow, hz] using norm_mul_exp_arg_mul_I (z^n)
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have h : (z/u)^n = 1 := by rw [div_pow, ←e, div_self (pow_ne_zero _ ne)]
  obtain ⟨w, hw⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot
    (monic_X_pow_sub_C (1:Ω) hn.ne').ne_zero (i := em γ) (x := z/u) (by simp [IsRoot, h])
  refine ⟨w, ⟨hn, (em γ).injective (by rw [map_pow, hw, h, map_one])⟩, ?_⟩
  rw [hw, dist_comm, dist_eq_norm, show z - z/u = z * (u-1)/u by field_simp,
    norm_div, norm_mul, hu, hz, one_mul, div_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  unfold a
  rw [norm_div, Real.norm_eq_abs, Real.norm_natCast]
  gcongr
  exact abs_arg_le_pi _

lemma grid_near (γ : ArchSector) (hn : 0 < n) {z : ℂ}
    (hb : 0 < b) (h : ‖z‖ ≤ 2 * b) :
    ∃ w ∈ grid b n, dist (em γ w) z ≤ (2 * b * Real.pi) / n := by
  obtain ⟨x, y, hx, hy, rfl⟩ := sum_units hb h
  obtain ⟨v, hv, dx⟩ := near_pearl γ hn hx
  obtain ⟨w, hw, dy⟩ := near_pearl γ hn hy
  refine ⟨b*(v+w), ⟨(v, w), ⟨hv, hw⟩, rfl⟩, ?_⟩
  rw [map_mul, map_add, map_natCast, dist_eq_norm, ←mul_sub, norm_mul, norm_natCast, ←dist_eq_norm]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((dist_add_add_le ..).trans (add_le_add dx dy)) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma chain_grid {r : ℝ} {c x y : ℂ} (hr : 0 < r)
    (hx : x ∈ closedBall c (r/2)) (hy : y ∈ closedBall c (r/2)) :
    ∃ b : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ γ : ArchSector,
      ∃ u : ℕ → ℂ, u 0 = x ∧ u n = y ∧
        (∀ i ≤ n, u i ∈ closedBall c r ∧
          (u i = x ∨ u i = y ∨ u i ∈ em γ '' grid b n)) ∧
        ∀ i < n, dist (u i) (u (i+1)) ≤ L / n := by
  obtain ⟨b, hb⟩ := exists_nat_gt (‖c‖ + r)
  have bpos : 0 < b := by exact_mod_cast (show (0:ℝ) < b from lt_trans (by positivity) hb)
  let K := 2 * b * Real.pi
  have hK : 0 < K := by unfold K; positivity
  refine ⟨b, K + dist x y + K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat K).eventually
    (gt_mem_nhds (half_pos hr))] with n hn hsmall γ
  let v (i : ℕ) := AffineMap.lineMap x y ((i:ℝ) / n)
  have hv (i) (hi : i ≤ n) : dist (v i) c ≤ r/2 :=
    (convex_closedBall ..).mapsTo_lineMap hx hy
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩
  have x0 : v 0 = x := by simp [v]
  have yn : v n = y := by simp [v, hn.ne']
  have pick (i : ℕ) (hi : i ≤ n) : ∃ z,
      dist z (v i) ≤ K / n ∧ (i = 0 → z = x) ∧ (i = n → z = y) ∧
      (z = x ∨ z = y ∨ z ∈ em γ '' grid b n) := by
    have d : dist (v i) (v i) ≤ K / n := by rw [dist_self]; positivity
    by_cases e : i = 0
    · subst i
      exact ⟨_, d, fun _ => x0, fun h => by omega, .inl x0⟩
    by_cases e' : i = n
    · subst i
      exact ⟨_, d, fun h => by omega, fun _ => yn, .inr (.inl yn)⟩
    obtain ⟨w, hw, d⟩ := grid_near γ hn (z := v i) bpos
      (by linarith [(norm_sub_norm_le (v i) c).trans (dist_eq_norm ..).ge, hv i hi])
    exact ⟨_, d, fun h => (e h).elim, fun h => (e' h).elim, .inr (.inr ⟨w, hw, rfl⟩)⟩
  choose! u d x' y' m using pick
  refine ⟨u, x' _ (Nat.zero_le _) rfl, y' _ le_rfl rfl, fun i hi => ⟨?_, m i hi⟩, fun i hi => ?_⟩
  · simpa [mem_closedBall] using
      (dist_triangle _ _ _).trans (add_le_add ((d i hi).trans hsmall.le) (hv i hi))
  · rw [add_div, add_div]
    refine (dist_triangle _ _ _).trans (add_le_add
      ((dist_triangle _ _ _).trans (add_le_add (d i hi.le) ?_))
      ((dist_comm ..).le.trans (d (i+1) hi)))
    unfold v
    rw [dist_lineMap_lineMap, dist_comm, Real.dist_eq, ← sub_div,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_of_pos (by positivity),
      one_div, mul_comm, div_eq_mul_inv]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding
