module

public import OAI.ArithmeticGeometry.Langlands.Lubin.Period
public import OAI.ArithmeticGeometry.Langlands.PClosure
public import OAI.NumberTheory.Langlands.RamificationIndices
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.ArithmeticGeometry.Langlands.CycloRes

/-!
# Crystalline frames with scalar filtration degrees
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

open NumberTheory.Langlands
open AbsGal Filter Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (h : (resChar K).val = p) (ρ : AbsGal K →* Matrix ι ι (QpBar p))
  (A : Matrix ι ι (QpBar p)) (w : Gp p → ℤ)

local notation "k" => QpBar p
local notation "S" => Cris p
local notation "M" => Matrix ι ι

/-- Invertible period matrix with specified transformation law under Galois and
Frobenius (`A` will be the inverse WD Frobenius matrix). `w` are the expected
labels, given as a function on evaluations. -/
structure Frame where
  Y : M S
  Z : M S
  mul : Y * Z = 1
  galois (g : AbsGal K) :
    (ρ g).map (algebraMap _ _) * Y.map (act (pGal K p h g)) = Y
  frob : Y.map (phi p ^ resDegree ℚ_[p] K) = Y * A.map (algebraMap _ _)
  fil (σ i j) : eval σ (Y i j) ∈ BdR.fil p (-w σ)
  fil_inv (σ i j) : eval σ (Z i j) ∈ BdR.fil p (w σ)

namespace Frame

variable {h ρ A w} (F : Frame h ρ A w) (σ : Gp p)

theorem isUnit : IsUnit F.Y := isUnit_iff_exists_inv.mpr ⟨_, F.mul⟩

variable [PeriodRingModel]

/-- Lead matrix. -/
def reduce : M (Cp p) := (F.Y.map (eval σ)).map (BdR.coeff p (-w σ))

omit [DecidableEq ι] in
private theorem coeff_mul {m n} (B C : M (BdR p))
    (hB : ∀ i j, B i j ∈ BdR.fil p m) (hC : ∀ i j, C i j ∈ BdR.fil p n) :
    B.map (BdR.coeff p m) * C.map (BdR.coeff p n) =
      (B * C).map (BdR.coeff p (m+n)) := by
  ext
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, BdR.coeff_mul (hB _ _) (hC _ _)]

theorem isUnit_reduce : IsUnit (F.reduce σ) := by
  refine isUnit_iff_exists_inv.mpr ⟨(F.Z.map (eval σ)).map (BdR.coeff p (w σ)), ?_⟩
  rw [reduce, coeff_mul (F.Y.map (eval σ)) (F.Z.map (eval σ)) (F.fil σ) (F.fil_inv σ),
    ← Matrix.map_mul, F.mul, neg_add_cancel]
  have h1 : BdR.coeff p 0 1 = 1 := by simpa using BdR.coeff_bar (1 : k)
  rw [Matrix.map_one, Matrix.map_one] <;> simp [h1]

theorem eventually_eval :
    ∀ᶠ g in 𝓝 1,
      ((ρ g).map (fun x => algebraMap _ (BdR p) (σ x))) *
        ((F.Y.map (eval σ)).map (pGal K p h g • ·)) =
      F.Y.map (eval σ) := by
  have he : Tendsto (pGal K p h) (𝓝 1) (𝓝 1) := by
    simpa using (pClosure K p h).galMap.continuous.tendsto 1
  have : ∀ᶠ g in 𝓝 1, ∀ i j,
      eval σ (act (pGal K p h g) (F.Y i j)) = pGal K p h g • eval σ (F.Y i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      he.eventually (eventually_eval_act σ _)
  filter_upwards [this] with g hg
  have e := congrArg (Matrix.map · (eval σ)) (F.galois g)
  rw [Matrix.map_mul] at e
  refine (congrArg₂ (· * ·) ?_ ?_).trans e
  · exact Matrix.ext fun _ _ => (eval_algebraMap ..).symm
  · exact Matrix.ext fun _ _ => (hg ..).symm

theorem eventually_reduce :
    ∀ᶠ g in 𝓝 1,
      ((ρ g).map (fun x => algebraMap _ (Cp p) (σ x))) *
        ((F.reduce σ).map (pGal K p h g • ·)) =
      (cycloQ K p g ^ w σ) • F.reduce σ := by
  filter_upwards [F.eventually_eval σ] with g hg
  let B := (ρ g).map (fun x => algebraMap _ (BdR p) (σ x))
  let C := (F.Y.map (eval σ)).map (pGal K p h g • ·)
  have hC : (F.reduce σ).map (pGal K p h g • ·) =
      (cycloQ K p g ^ w σ) • C.map (BdR.coeff p (-w σ)) := by
    have he : cycloQ _ p (pGal K p h g) = cycloQ K p g := cycloQ_galMap ..
    ext i j
    dsimp only [C, Matrix.smul_apply, Matrix.map_apply, reduce]
    rw [BdR.coeff_smul _ (F.fil σ _ _), he, zpow_neg,
      smul_inv_smul₀ (zpow_ne_zero _ (cycloQ_ne_zero p g))]
  have hB : (ρ g).map (fun x => algebraMap _ (Cp p) (σ x)) =
      B.map (BdR.coeff p 0) :=
    Matrix.ext fun _ _ => (BdR.coeff_bar _).symm
  change B*C = _ at hg
  rw [hC, mul_smul_comm, hB, coeff_mul, hg, zero_add]
  · rfl
  · exact fun _ _ => BdR.bar_mem_fil _
  · exact fun i j => BdR.smul_mem_fil _ (F.fil σ i j)

end Frame

private theorem of_lang_matrix (U : Lang.Model p)
    (X : M (TensorProduct ℚ_[p] k U.K)) (hx : IsUnit X)
    (hg : ∀ g, X.map (Lang.act ℚ_[p] k U.K (pGal K p h g)) =
      (ρ g⁻¹).map (algebraMap k _) * X)
    (hφ : X.map (Lang.act ℚ_[p] k U.K (aFrob ℚ_[p] ^ resDegree ℚ_[p] K)) =
      X * A.map (algebraMap k _)) :
    Nonempty (Frame h ρ A 0) := by
  let i := ofLang U
  obtain ⟨Z,hz⟩ := isUnit_iff_exists_inv.mp hx
  have mi (B : M k) : (B.map (algebraMap _ _)).map i = B.map (algebraMap _ _) :=
    Matrix.ext fun _ _ => i.commutes _
  refine ⟨{
    Y := X.map i
    Z := Z.map i
    mul := by rw [← Matrix.map_mul, hz, Matrix.map_one] <;> simp
    galois := fun g => ?_
    frob := ?_
    fil := ?_
    fil_inv := fun σ _ _ => eval_ofLang U σ _
  }⟩
  · have e : (X.map i).map (act (pGal K p h g)) =
        (X.map (Lang.act ℚ_[p] k U.K (pGal K p h g))).map i :=
      Matrix.ext fun _ _ => act_ofLang U ..
    rw [e, hg, Matrix.map_mul, mi, ← Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul,
      mul_inv_cancel, map_one, Matrix.map_one, one_mul] <;> simp only [map_zero, map_one]
  · rw [← mi, ← Matrix.map_mul, ← hφ]
    exact Matrix.ext fun _ _ => phi_pow_ofLang U ..
  · intro σ j l; simpa using eval_ofLang U σ (X j l)

theorem unramified_frame [Lang.HasModels]
    (hc : Continuous ρ) (hu : ∀ g ∈ inertia K, ρ g = 1) :
    Nonempty (Frame h ρ (ρ (aFrob K)⁻¹) 0) := by
  obtain ⟨U⟩ := Lang.HasModels.exists_model p
  have hic := (isometry_pClosure K p h).continuous
  have hfp := (pClosure K p h).base.local_resDegree_pos hic
  have he (g) : degree ℚ_[p] (pGal K p h g) = degree K g ^ resDegree ℚ_[p] K :=
    degree_galMap _ hic _
  obtain ⟨X,hx,hg,hφ⟩ := U.matrix (degree K).toMonoidHom (aFrob K)
    (Lang.dense_degree (degree K) _ (degree_aFrob K))
    (pGal K p h) (pClosure K p h).galMap.continuous
    (fun x y (e : degree K x = degree K y) => by rw [he, he, e])
    hfp.ne' (by rw [he, degree_aFrob, degree_aFrob]) ρ hc hu
  exact of_lang_matrix h ρ _ U X hx hg hφ

theorem character_frame [Unique ι] (x : S) (a : k) (hx : Perfect a w x)
    (hact : ∀ g, act (pGal K p h g) x = algebraMap _ _ (ρ g default default) * x)
    (hA : A default default = a⁻¹ ^ resDegree ℚ_[p] K) :
    Nonempty (Frame h ρ A w) := by
  obtain ⟨y,hy,e⟩ := hx.dual
  refine ⟨{
    Y := Matrix.of fun _ _ => y
    Z := Matrix.of fun _ _ => x
    mul := ?_
    galois := fun g => ?_
    frob := ?_
    fil := fun σ _ _ => hy.fil σ
    fil_inv := fun σ _ _ => hx.fil σ
  }⟩
  · ext i j
    rw [Subsingleton.elim i j]
    simp [Matrix.mul_apply, (mul_comm y x).trans e]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
      Finset.univ_unique, Finset.sum_singleton, Subsingleton.elim i default]
    refine left_inv_eq_right_inv ?_ e
    rw [mul_right_comm, ← hact, ← map_mul, e, map_one]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
      Finset.univ_unique, Finset.sum_singleton, Subsingleton.elim j default]
    rw [hy.phi_pow, hA, mul_comm]

end OAI.ArithmeticGeometry.Langlands.Lubin
