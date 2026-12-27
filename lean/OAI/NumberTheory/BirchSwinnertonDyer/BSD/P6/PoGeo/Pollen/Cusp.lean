module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Spikes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Tubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Series.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Plume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeOps

@[expose] public section

noncomputable section

/-!
## Cusp expansions with regular coefficients
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PoGeo.Pollen

open PowerSeries

variable {K : Type} [Field K] {d : ℕ}
variable (b : BaseLeaf d K)

namespace Cusp

def coord : Fin (d+1) → U.Reg b.g :=
  Fin.cons 1 (U.x b.g)

lemma pigment_coord (h : Specimen d K) :
    pigment h (algebraMap K _) (coord b) = U.eval b.g h.q.val := by
  rw [coord, pigment_affine]
  rfl

lemma normalized :
    (U.inv b.g)^2 * pigment b.square (algebraMap K _) (coord b) = 1 := by
  rw [pigment_coord, BaseLeaf.square_q, map_pow, ← mul_pow]
  change (U.inv b.g * U.den b.g)^2 = _
  rw [U.inv_den, one_pow]

def base (p : Blueprint d K) : Polynomial (U.Reg b.g) :=
  tintBase (algebraMap K _) (coord b) 0 ((U.inv b.g)^2) p

variable [CharZero K]
local instance (σ : Poly (Fin d) K) : Algebra ℚ (U.Reg σ) :=
  ((algebraMap K (U.Reg σ)).comp (algebraMap ℚ K)).toAlgebra

def shadeSeries (p : Blueprint d K) : PowerSeries (U.Reg b.g) :=
  shade (algebraMap K _) (coord b) 0 ((U.inv b.g)^2) p

variable {b} {p : Blueprint d K}

lemma shadeSeries_root (e : p.atZero = b.square) :
    IsRoot (base b p : PowerSeries (U.Reg b.g)) (shadeSeries b p) :=
  isRoot_shade (show _ * pigment p.atZero _ _ = _ by rw [e, normalized])

/-- Regular series to multiply the affine-coordinate volume `dx` by. -/
def ray (b : BaseLeaf d K) (p : Blueprint d K) : PowerSeries (U.Reg b.g) :=
  C (U.inv b.g) * shadeSeries b p

lemma coeff_ray (k : ℕ) :
    coeff k (ray b p) = U.inv b.g * coeff k (shadeSeries b p) := by
  simp [ray]

lemma ray_zero (e : p.atZero = b.square) :
    coeff 0 (ray b p) = U.inv b.g := by
  rw [coeff_ray, coeff_zero_eq_constantCoeff, (shadeSeries_root e).one, mul_one]

lemma ray_square (e : p.atZero = b.square) :
    (window p (algebraMap K _) (coord b) 0 : PowerSeries (U.Reg b.g)) *
      (ray b p)^2 = 1 := by
  have h := (shadeSeries_root e).square
  rw [base, tintBase, Polynomial.coe_mul, Polynomial.coe_C, map_pow] at h
  rw [ray, mul_pow, ← mul_assoc, mul_comm _ (C _ ^ 2)]
  exact h

lemma recurrence (e : p.atZero = b.square)
    (ℓ : U.Reg b.g →ₗ[K] K) (ann : ∀ i y, ℓ (U.diff b.g i y) = 0)
    (G : PowerSeries K) (hG : ∀ n, coeff n G = ℓ (coeff n (ray b p))) :
    ∃ n, ∃ c : Fin n → Fin n → K, c ≠ 0 ∧
      ∑ j, ∑ k, c j k • X^j.val * (derivative (R := K))^[k.val] G = 0 := by
  refine Root.Series.recurrence _ _ (U.diff_x _) ℓ ann ?_ (ray_square e) _ hG

  apply window_mem
  · intro i
    cases i using Fin.cases with
    | zero => simp [coord]
    | succ i => exact Algebra.subset_adjoin (Or.inr ⟨i, by simp [coord]⟩)
  · exact Algebra.subset_adjoin (Or.inl rfl)

lemma select {V : Type} [AddCommGroup V] [IsAddTorsionFree V]
    (b : BaseLeaf d K) (P : Blueprint d K → Prop) (hP : Allows P)
    (ℓ : U.Reg b.g →+ V)
    (potent : ∀ y, ∃ p : MvPolynomial (Fin d) K,
      p.totalDegree ≤ branchDegree d ∧ ℓ (U.eval b.g p * U.inv b.g ^ 3) = y)
    (v w : V) :
    ∃ p, P p ∧ p.atZero = b.square ∧
      ℓ (coeff 1 (ray b p)) = v ∧ ℓ (coeff 2 (ray b p)) = w := by
  let L : U.Reg b.g →+ V :=
    { toFun y := ℓ (U.inv b.g * y)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  have step (y) : ∃ h : Specimen d K,
      L (U.inv b.g ^ 2 * pigment h (algebraMap K _) (coord b)) = y := by
    obtain ⟨p, hp, e⟩ := potent y
    refine ⟨⟨Poly.of p, by simpa [Poly.degree]⟩, ?_⟩
    rw [pigment_coord]
    change ℓ (_ * (_ * U.eval _ (Poly.of p).val)) = y
    rw [Poly.val_of, ← mul_assoc, ← pow_succ', mul_comm, e]
  obtain ⟨p, hp, e, e1, e2⟩ := hP.color _ _ _ _ L v w (normalized b) step
  exact ⟨p, hp, e, by rw [coeff_ray]; exact e1, by rw [coeff_ray]; exact e2⟩

end Cusp
end BSD.P6.PoGeo.Pollen

/-!
## Good columns from tracking a cusp period

Given tracking via a semilinear period functional taking values in
a de Rham form, the analytic columns also enjoy arithmetic Gevrey bounds.
-/

namespace BSD.P6.PoGeo.Pollen.Cusp

open Ad.Door Plate Filter _root_.Topology Topology PowerSeries

variable {d : ℕ} {b : BaseLeaf d Qbar} {p : Blueprint d Qbar}
variable {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

local notation "emb" => qbarComplex.toRingHom

theorem column (e : p.atZero = b.square)
    (per : U.Reg b.g →ₛₗ[emb] W)
    (ann : ∀ i x, per (U.diff b.g i x) = 0)
    (ini : per (U.inv b.g) = 0)
    {y : ℂ → W} (h : Tracks high qexp y (fun n => per (coeff n (ray b p)))) :
    ∃ c dc : ℂ → W,
      c 0 = per (coeff 1 (ray b p)) ∧ dc 0 = per (coeff 2 (ray b p)) ∧
      (∀ L : W →ₗ[ℂ] ℂ, ∀ᶠ z in 𝓝 0, HasDerivAt (fun w => L (c w)) (L (dc z)) z) ∧
      (∀ L : W →ₗ[ℂ] ℂ, (∀ x, L (per x) ∈ alg) → Plume (fun z => L (c z))) ∧
      ∀ᶠ τ in high, y τ = qexp τ • c (qexp τ) := by
  have a0 : per (coeff 0 (ray b p)) = 0 := by rw [ray_zero e, ini]
  obtain ⟨c, dc, v, w, good, near⟩ := (h.shift a0 (.of_forall qexp_ne)).column
  refine ⟨c, dc, v, w, fun L => (good L).2.2, ?_, ?_⟩
  case refine_2 => exact near.mono fun τ hτ => by rw [← hτ, smul_inv_smul₀ (qexp_ne τ)]
  intro L hl
  obtain ⟨ha, hj, -⟩ := good L
  choose l eq using fun x => mem_alg_iff.mp (hl x)
  change ∀ x, emb (l x) = L (per x) at eq
  let ℓ : U.Reg b.g →ₗ[Qbar] Qbar :=
    { toFun := l
      map_add' x y := qbarComplex.injective (by rw [eq, map_add, map_add, map_add, eq, eq])
      map_smul' k x := qbarComplex.injective (by
        rw [eq, per.map_smulₛₗ, map_smul, smul_eq_mul, smul_eq_mul, map_mul, eq]
        rfl) }
  have kill i x : ℓ (U.diff b.g i x) = 0 := by
    change l _ = 0
    exact qbarComplex.injective (by rw [eq, ann, map_zero, map_zero])
  let G := PowerSeries.mk fun n => l (coeff n (ray b p))
  obtain ⟨n, A, hA, rel⟩ := recurrence e ℓ kill G (fun k => coeff_mk ..)
  apply Plume.of_mul_id ha
  refine ⟨analyticAt_id.mul ha, G, Vaned.of_ode G A hA rel, ?_⟩
  rw [series_fun_mul (by fun_prop) ha, series_id]
  ext k
  rw [coeff_map]
  change emb (coeff k (PowerSeries.mk _)) = _
  rw [coeff_mk, eq]
  cases k with
  | zero => rw [a0, map_zero, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
  | succ k => rw [coeff_succ_X_mul, hj]

end BSD.P6.PoGeo.Pollen.Cusp

/-!
## Calibration

* Coordinates and constant normalization for an auxiliary cone.
* Window evaluation matches actual branch polynomials.
* Compact-neighborhood tubes at both fibers.
-/

namespace BSD.P6.PoGeo.Pollen
open Common Plate Ad.Door Filter _root_.Topology Topology TopologicalSpace
open scoped Common.Analytic

local notation "Ω" => AlgebraicClosure ℚ
local notation "emb" => qbarComplex.toRingHom

variable {B : Latch} {d : ℕ}

lemma eval_window (F : Flower B d) (v : Ω)
    {R : Type} [CommRing R] (a : Ω →+* R) (x : Fin (d+1) → R)
    (g : R →+* ℂ) (h : g.comp a = emb)
    (z : ℂ) (t : B.U) (ht : t.val = qbarComplex v + z) :
    (window F.blue a x v).eval₂ g z =
      MvPolynomial.eval (g ∘ x) (F.spec t).Q := by
  change Polynomial.eval₂RingHom g z _ = _
  have e : (Polynomial.eval₂RingHom g z).comp Polynomial.C = g := by ext; simp
  rw [map_window, e, h]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rw [pigment_eq, F.spec_blue, Blueprint.spec, ht]
  congr 5
  exact DFunLike.congr_fun h v

namespace Aux

variable (p : Specimen d ℂ)

abbrev R := p.T.space.Func

local instance : p.T.space.Aff := ⟨inferInstance⟩

/-- Tuple of coordinate functions on the cone. -/
def coord : Fin (d+1) → R p := p.T.space.gpt.val

/-- Constant functions. -/
def const : Ω →+* R p := (algebraMap ℂ _).comp emb

@[instance_reducible] def ratAlg : Algebra ℚ (R p) :=
  ((algebraMap ℂ _).comp (algebraMap ℚ ℂ)).toAlgebra

lemma normalized (hp : p = fermat d ℂ) :
    pigment (fermat d Ω) (const p) (coord p) = 1 := by
  rw [const, ← pigment_bc, bc_fermat, ← hp]
  exact p.T.space.gpt.property

abbrev X := p.T.pt (.id ℂ)

lemma eval_coord (x : X p) :
    p.T.space.eval x ∘ coord p = x.val :=
  (congrArg Subtype.val (Sch.map_eval_gpt (X := p.T.space) (f := .id ℂ) x) :)

lemma eval_const (x : X p) :
    (p.T.space.eval x).comp (const p) = emb := by
  ext u
  exact p.T.space.eval_algebraMap x _

lemma eval (F : Flower B d) (x : X p) (z : ℂ) (t : B.U) (ht : t.val = 1+z) :
    (window F.blue (const p) (coord p) 1).eval₂ (p.T.space.eval x) z =
      MvPolynomial.eval x.val (F.spec t).Q := by
  rw [eval_window _ _ _ _ _ (eval_const p x) z t (by simpa), eval_coord]

/-- The launch tube condition at parameter t. -/
def InView (F : Flower B d) (t : B.U) (x : X p) : Prop :=
  ‖MvPolynomial.eval x.val (F.spec t).Q - 1‖ < 1/2

lemma open_view (F : Flower B d) :
    IsOpen {pair : X p × B.U | InView p F pair.2 pair.1} :=
  let s := Param.of B.minus.atPoint B.minus.continuous_atPoint_apply
  isOpen_lt
    ((F.work.continuous_Q_total s continuous_snd
      (p.rays_embed.continuous.comp continuous_fst)).sub continuous_const).norm continuous_const

variable (F : Flower B d)

lemma one_view (e : F.spec B.one = p) (x : X p) : InView p F B.one x := by
  rw [InView, e, p.value_one x]
  norm_num

lemma tube_near (e : F.spec B.one = p)
    {b : B.U} (a : TruncPath.Arc b B.one)
    {K : Set (X p)} (hk : IsCompact K) :
    ∃ U : Opens (X p), K ⊆ U ∧ ∀ᶠ z : ℂ in 𝓝 0,
      ∃ (t : B.U) (g : Path B.one t), t.val = 1+z ∧
        auxGerm a z = ⟨t, a.trans (.mk g)⟩ ∧
        ∀ s, ∀ x : U, InView p F (g s) x.val := by
  obtain ⟨U, V, ho, hv, sub, sv, vw⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := B.one)) (open_view p F) (by
      rintro ⟨x, t⟩ ⟨-, rfl : t = _⟩
      exact one_view p F e x)
  refine ⟨⟨U, ho⟩, sub, ?_⟩
  filter_upwards [auxGerm_near a (hv.mem_nhds (sv rfl))] with z hz
  obtain ⟨t, g, ht, hg, he⟩ := hz
  exact ⟨t, g, ht, he, fun s x => @vw (x.val, g s) ⟨x.prop, hg s⟩⟩

end Aux

namespace Cusp

variable (b : BaseLeaf d (AlgebraicClosure ℚ))

abbrev X := (U b.g).pt emb

lemma eval_coord (x : X b) :
    (U b.g).space.eval x ∘ coord b = Fin.cons 1 x.val := by
  funext i
  cases i using Fin.cases <;> simp [coord]

lemma eval (F : Flower B d) (x : X b) (t : B.U) :
    (base b F.blue).eval₂ ((U b.g).space.eval x) t.val =
      (F.spec t).q.eval x.val / (b.bc emb).g.eval x.val ^ 2 := by
  rw [base, tintBase, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    eval_window F 0 _ _ _ (Sch.eval_over (X := (U b.g).space) (f := emb) x) _ t (by simp),
    eval_coord, Specimen.eval_Q_cons,
    map_pow, U.eval_inv, Ring.inverse_eq_inv, inv_pow, mul_comm, div_eq_mul_inv]
  rfl

lemma tube_near {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] {f : Y → ℂ}
    (T : Bubble.Tube f A)
    {K : Set A} (hk : IsCompact K) :
    ∃ U : Opens A, K ⊆ U ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ↑U ⊆ T.domain z := by
  have op : IsOpen {x : A × ℂ | x.1 ∈ T.domain x.2} :=
    isOpen_lt continuous_snd.norm (T.continuous_radius.comp continuous_fst)
  obtain ⟨U, V, ho, hv, sub, sv, vw⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := (0:ℂ))) op (by
      rintro ⟨x, z⟩ ⟨-, rfl : z = 0⟩
      change ‖(0:ℂ)‖ < T.radius x
      rw [norm_zero]; exact T.radius_pos x)
  refine ⟨⟨U, ho⟩, sub, ?_⟩
  filter_upwards [hv.mem_nhds (sv rfl)] with z hz
  exact fun x hx => @vw (x, z) ⟨hx, hz⟩

end Cusp
end BSD.P6.PoGeo.Pollen

end OAI.NumberTheory.BirchSwinnertonDyer
