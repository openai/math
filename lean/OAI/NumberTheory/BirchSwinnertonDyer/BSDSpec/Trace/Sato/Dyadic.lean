module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Pow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Nonsplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fleet

/-!
# Dyadic descent via a cohomological cloak
-/

@[expose] public section
noncomputable section

/-! ## Local Tate vectors: rationality and Hodge symmetry -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD Plate ExtQ Rzn P6.Higher Filter TensorProduct
open scoped Topology

open _root_.Matrix Matrix
open scoped ComplexConjugate

variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]

/-- A cohomological system capturing a matrix representation, together
with its Hodge rotations. `post` and `read` encode a retract in Betti
coordinates. Only `post` needs to match Galois; only `read` needs to
match Hodge filtration (frequencies `≥ 2p-w` on `F p`). -/
structure Cloak (j : G →* GalAbs ℚ) (w : ℤ)
    (V : G →* GL n ℂ) (r : Rotor n) where
  real (z) : (r z).map conj = r z
  start : r 1 = 1
  A : Rzn.Obj
  eligible : A.X.Eligible
  post : n → A.V
  read : n → A.V →ₗ[ℚ] ℚ
  split (a b) : read a (post b) = if a = b then 1 else 0
  gal : ∀ᶠ g in 𝓝 1, ∀ a,
    A.X.rhoC (j g)⁻¹ (emb ℂ (post a)) = ∑ b, (V g) a b • emb ℂ (post b)
  fil (p : ℤ) (x : ℂ ⊗[ℚ] A.V) (h : x ∈ A.X.F p) (a : n) :
    Starts (2*p-w) (fun z => ∑ b, r z b a * BC.row (read b) x)

def TateLocal (j : G →* GalAbs ℚ) (V : G →* GL n ℂ) (p : ℤ) (x : n → ℂ) : Prop :=
  ∀ᶠ g in 𝓝 1, (V g).valᵀ *ᵥ x = (cycC (j g))^p • x

namespace Cloak

variable {j : G →* GalAbs ℚ} {w : ℤ} {V : G →* GL n ℂ} {r : Rotor n}
  (s : Cloak j w V r)

def load : (n → ℂ) →ₗ[ℂ] ℂ ⊗[ℚ] s.A.V where
  toFun x := ∑ i, x i • emb ℂ (s.post i)
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]

theorem load_apply (x) : s.load x = ∑ i, x i • emb ℂ (s.post i) := rfl

theorem read_load (a : n) (x) : BC.row (s.read a) (s.load x) = x a := by
  simp [load_apply, row_emb, s.split, apply_ite Rat.cast]

theorem tag : ∀ᶠ g in 𝓝 1, ∀ x,
    s.A.X.rhoC (j g)⁻¹ (s.load x) = s.load ((V g).valᵀ *ᵥ x) := by
  filter_upwards [s.gal] with g h x
  simp only [load_apply, map_sum, map_smul, h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [mulVec, dotProduct, Finset.sum_smul, mul_comm]

theorem injective_load : Function.Injective s.load :=
  fun x y h => funext fun i => by rw [← s.read_load i x, h, s.read_load]

theorem tate_iff (ej : Filter.map j (𝓝 1) = 𝓝 1) (p : ℤ) (x) :
    TateLocal j V p x ↔ ∀ᶠ g in 𝓝 1, (s.A.X.twist p).rhoC g (s.load x) = s.load x := by
  have e : Filter.map (fun g => (j g)⁻¹) (𝓝 1) = 𝓝 1 := by
    change Filter.map (Inv.inv ∘ j) _ = _
    rw [← Filter.map_map (m := j), ej]
    simpa using (nhds_inv (GalAbs ℚ) 1).symm
  rw [← e]
  refine eventually_congr ?_
  filter_upwards [s.tag] with g hg
  rw [rhoC_twist, LinearMap.smul_apply, hg]
  have he : cycC (j g)⁻¹ = (cycC (j g))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [he, inv_zpow, inv_smul_eq_iff₀ (zpow_ne_zero _ (cycC_ne_zero _)), ← map_smul s.load]
  exact s.injective_load.eq_iff.symm

/-- Local Tate vectors are cut out by a rational subspace; they load into
the Hodge filtration at the indicated step. -/
private theorem flag (ej : Filter.map j (𝓝 1) = 𝓝 1) (p : ℤ) :
    ∃ P : Submodule ℚ s.A.V,
      (∀ x, TateLocal j V p x ↔ s.load x ∈ P.baseChange ℂ) ∧
      P.baseChange ℂ ≤ s.A.X.F p := by
  obtain ⟨P, hP, h⟩ := fixed_rational (s.eligible.twist p)
  rw [twist_F, zero_add] at h
  exact ⟨P, fun x => by rw [hP, s.tate_iff ej], h⟩

include s

theorem rational (ej : Filter.map j (𝓝 1) = 𝓝 1)
    {p : ℤ} {x} (h : TateLocal j V p x) (L : ℂ →ₗ[ℚ] ℂ) :
    TateLocal j V p (L ∘ x) := by
  obtain ⟨P, hP, _⟩ := s.flag ej p
  have eq : s.load (L ∘ x) = L.rTensor _ (s.load x) := by
    simp only [load_apply, map_sum, Function.comp_apply, ← tmul_eq_smul_emb, LinearMap.rTensor_tmul]
  rw [hP, eq]
  rw [hP] at h
  generalize s.load x = y at h
  induction h using BC.bc_induction with
  | tmul a b hb =>
    rw [LinearMap.rTensor_tmul, tmul_eq_smul_emb]
    exact Submodule.smul_mem _ _ ((emb_mem _).mpr hb)
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k

/-- At the middle index, a conjugation-stable subspace has Hodge-fixed
readings: all positive frequencies vanish. -/
theorem noon (p : ℤ) (e : 2*p = w) {P : Submodule ℚ s.A.V}
    (le : P.baseChange ℂ ≤ s.A.X.F p)
    {y} (hy : y ∈ P.baseChange ℂ) (i z) :
    ∑ b, r z b i * BC.row (s.read b) y = BC.row (s.read i) y := by
  induction hy using BC.bc_induction with
  | add _ _ _ _ h k => simp [mul_add, Finset.sum_add_distrib, h, k]
  | tmul a v hv =>
    have hp := le ((emb_mem _).mpr hv)
    have aux := s.fil p _ hp i
    simp only [row_emb, e, sub_self] at aux
    have bar : Starts 0 (fun z => conj (∑ b, r z b i * s.read b v)) := by
      have c z a b : conj (r z a b) = _ := Matrix.ext_iff.mpr (s.real z) a b
      simpa [c] using aux
    have h := aux.constant bar z
    simp only [s.start, one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, _root_.ite_true] at h
    simp [tmul_eq_smul_emb, row_emb, mul_left_comm _ a, ← Finset.mul_sum, h]

/-- The Tate vector has Hodge type `(p, p)`. -/
theorem turn (ej : Filter.map j (𝓝 1) = 𝓝 1)
    {p : ℤ} (e : 2*p = w) {x} (h : TateLocal j V p x) (z : Circle) :
    (r z)ᵀ *ᵥ x = x := by
  obtain ⟨P, hP, le⟩ := s.flag ej p
  ext i
  simpa [mulVec, dotProduct, read_load] using s.noon p e le ((hP _).mp h) i z

end Cloak

end BSDSpec.Trace.Sato

/-! ## Tensoriality of the Hodge cloak -/

namespace BSDSpec.Trace.Sato
open BSD Plate ExtQ Rzn P6.Higher Filter TensorProduct
open scoped Topology

open _root_.Matrix Matrix
open scoped Kronecker

variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]
  {m : Type} [Fintype m] [DecidableEq m]

namespace Cloak

variable {j : G →* GalAbs ℚ} {w : ℤ} {V : G →* GL n ℂ} {r : Rotor n}
  (s : Cloak j w V r)
  {w' : ℤ} {V' : G →* GL m ℂ} {r' : Rotor m}
  (t : Cloak j w' V' r')

def read₂ (a : n × m) :=
  lift ((LinearMap.lsmul ℚ ℚ).compl₁₂ (s.read a.1) (t.read a.2))

def tensor : Cloak j (w+w') (kron V V') (fun z => r z ⊗ₖ r' z) where
  real z := by
    ext
    rw [map_apply, kroneckerMap_apply, map_mul]
    exact congrArg₂ _ (Matrix.ext_iff.mpr (s.real z) _ _) (Matrix.ext_iff.mpr (t.real z) _ _)
  start := by rw [s.start, t.start, one_kronecker_one]
  A := (s.A.X.tensor t.A.X).pack
  eligible := s.eligible.tensor t.eligible
  post a := s.post a.1 ⊗ₜ t.post a.2
  read := read₂ s t
  split := by
    intro a b
    by_cases h : a.2=b.2 <;> simp [h, read₂, s.split, t.split, Prod.ext_iff]
  gal := by
    filter_upwards [s.gal, t.gal] with g h k ab
    have e (a b) : pair ℂ (emb ℂ (s.post a)) (emb ℂ (t.post b)) =
        emb ℂ (s.post a ⊗ₜ t.post b) := by simp
    rw [←e, rhoC_pair, h, map_sum, LinearMap.sum_apply, k, Fintype.sum_prod_type]
    simp [LinearMap.smul_apply, smul_smul, val_kron, mul_comm]
  fil p x hx a := by
    have e (i : n) (l : m) (x y) :
        BC.row (read₂ s t (i, l)) (pair ℂ x y) =
          BC.row (s.read i) x * BC.row (t.read l) y :=
      bil_mul ..
    rw [tensor_F] at hx
    induction hx using Submodule.span_induction with
    | zero => simpa using (Starts.zero (k := 2*p-(w+w')))
    | add _ _ _ _ h k => simpa [mul_add, Finset.sum_add_distrib] using h.add k
    | smul b _ _ h => simpa [Finset.mul_sum, mul_left_comm] using h.scale b
    | mem x hx =>
      obtain ⟨p, q, rfl, x, hx, y, hy, rfl⟩ := hx
      rw [show 2*(p+q)-(w+w') = (2*p-w)+(2*q-w') by ring]
      convert (s.fil p x hx a.1).mul (t.fil q y hy a.2) using 1
      funext z
      simp only [Fintype.sum_prod_type, e, kroneckerMap_apply, Finset.sum_mul_sum]
      simp [mul_mul_mul_comm]

def flat (h : ∀ᶠ g in 𝓝 1, V g = 1) :
    Cloak j 0 V (fun _ => 1) where
  real z := by ext; simp [one_apply]
  start := rfl
  A := (Rzn.pi (fun _ : n => unit)).pack
  eligible := Eligible.pi fun _ => unit_eligible
  post a := Pi.single a 1
  read := LinearMap.proj
  split a b := Pi.single_apply ..
  gal := by
    filter_upwards [h] with g hg a
    rw [hg]
    simp only [Units.val_one, one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]
    apply BC.proj_ext
    intro i
    rw [eventually_top.mp (hom_proj _ i).galC]
    simp [rhoC]
  fil p x hx a := by
    simp only [one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, _root_.ite_true]
    by_cases h : p ≤ 0
    · simpa using Starts.atom 0 (BC.row (LinearMap.proj a) x)
        (show 2*p-0 ≤ 0 by omega)
    · have : x = 0 := by
        apply BC.proj_ext
        intro i
        simpa [unit_F, h] using (pi_F ..).mp hx i
      rw [this, map_zero]
      exact Starts.zero

def reindex (e : n ≃ m) :
    Cloak j w (relabel e V) (fun z => Matrix.reindex e e (r z)) where
  real z := by ext; exact Matrix.ext_iff.mpr (s.real z) _ _
  start := by simp [s.start, Matrix.reindex]
  A := s.A
  eligible := s.eligible
  post a := s.post (e.symm a)
  read a := s.read (e.symm a)
  split a b := by simp [s.split]
  gal := by
    filter_upwards [s.gal] with g hg a
    rw [hg, ← e.symm.sum_comp]; rfl
  fil p x hx a := by
    convert s.fil p x hx (e.symm a) using 1
    funext z; symm; rw [← e.symm.sum_comp]; rfl

def power (d : ℕ) :
    Cloak j (d*w) (tpow d V) (fun z => mpow d (r z)) := by
  induction d with
  | zero =>
    simp only [tpow_zero, mpow_zero_degree, Int.natCast_zero, zero_mul]
    exact flat (Eventually.of_forall fun _ => rfl)
  | succ d ih =>
    simp only [tpow_succ, mpow_succ, Int.natCast_succ]
    rw [add_comm (d : ℤ), add_mul, one_mul]
    exact (s.tensor ih).reindex _

end Cloak

end BSDSpec.Trace.Sato

/-! ## The paired tensor trick -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter P6.Higher
open scoped Kronecker Topology

variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]

def roll (x : Matrix n n ℂ) (p : n × n) : ℂ := x p.1 p.2

omit [DecidableEq n] in
theorem roll_mul (v x : Matrix n n ℂ) :
    (v ⊗ₖ v)ᵀ *ᵥ roll x = roll (vᵀ * x * v) := by
  rw [Matrix.mul_assoc]
  ext
  simp only [roll, mulVec, dotProduct, transpose_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem roll_simil (v p : Matrix n n ℂ) {u : ℂ}
    (hp : IsUnit p) (hv : IsUnit v) (h : vᵀ * p * v = u • p) (x : Matrix n n ℂ) :
    (v ⊗ₖ v)ᵀ *ᵥ roll (p*x) = u • roll (p*x) ↔ v * x = x * v := by
  have inj : Function.Injective (@roll n) := fun _ _ e => Matrix.ext fun i j =>
    congrFun e (i, j)
  rw [roll_mul, ←Matrix.mul_assoc, show u • roll (p*x) = roll (u • p * x) from by
    rw [Matrix.smul_mul];rfl, inj.eq_iff, ←h]
  rw [Matrix.mul_assoc (vᵀ * p), Matrix.mul_assoc (vᵀ * p)]
  exact ((IsUnit.mul ((isUnit_transpose v).mpr hv) hp).mul_right_inj).trans eq_comm

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
