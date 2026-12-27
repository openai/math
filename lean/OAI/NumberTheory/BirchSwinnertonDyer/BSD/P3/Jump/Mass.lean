module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.TriDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Valp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MvPolynomial
open scoped ENNReal

namespace BSD.P3.Jump
open BSD.Common.Hodge

section valuationLength

variable (p : Nat.Primes) {K : Type*} [NormedField K] [IsUltrametricDist K]
  {M : Type*} [AddCommGroup M] [Module (LocalInt K) M]

/-- Extended nonnegative valuation. -/
def vNN (x : LocalInt K) : ℝ≥0∞ :=
  (valp p x.val).recTopCoe ⊤ ENNReal.ofReal

/-- Valuation of the annihilator (of B modulo A). -/
def vHeight (A B : Submodule (LocalInt K) M) : ℝ≥0∞ :=
  ⨅ c : LocalInt K, ⨅ (_ : ∀ x ∈ B, c • x ∈ A), vNN p c

/-- Chains from A up to B, with total height. -/
inductive VChain :
    Submodule (LocalInt K) M → Submodule (LocalInt K) M → ℝ≥0∞ → Prop
| atom {A B} (h : A ≤ B) : VChain A B (vHeight p A B)
| trans {A B C s t} : VChain A B s → VChain B C t → VChain A C (s+t)

/-- Valuation length (of B modulo A), zero unless A ≤ B. -/
def vLength (A B : Submodule (LocalInt K) M) : ℝ≥0∞ :=
  ⨆ s, ⨆ (_ : VChain p A B s), s

end valuationLength

variable {ι : Type}

abbrev Mlat (p : Nat.Primes) (ι : Type) :=
  Submodule (LocalInt (Cp p)) (MvPolynomial ι (Cp p))

/-- Number of coefficients in a marker box at (literal) scale k. -/
def boxCount [Fintype ι] (a : ι → Marker.Ori) (k : ℕ) : ℕ :=
  ∏ i, (⌊(k : ℝ) * (a i).aperture⌋₊ + 1)

theorem boxCount_pos [Fintype ι] (a : ι → Marker.Ori) (k) : 0 < boxCount a k :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

def valModule (p : Nat.Primes) (K : Type*) [NormedField K] [IsUltrametricDist K]
    (r : ℝ) : Submodule (LocalInt K) K where
  carrier := {x | ↑r ≤ valp p x}
  zero_mem' := by simp
  add_mem' hx hy := (le_min hx hy).trans ((valp p).map_add _ _)
  smul_mem' c x hx := by
    change _ ≤ valp p (c.val * x)
    rw [AddValuation.map_mul]
    exact le_add_of_nonneg_of_le ((valp_nonneg p).mpr c.property) hx

section

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- Polynomials supported in a scaled box. -/
def boxSpan (a : ι → Marker.Ori) (k : ℕ) :
    Submodule K (MvPolynomial ι K) where
  carrier := {f | ∀ j ∈ f.support, ∀ i, (j i : ℝ) ≤ (k : ℝ) * (a i).aperture}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    classical
    intro j hj
    rcases Finset.mem_union.mp (support_add hj) with h|h
    · exact hf _ h
    · exact hg _ h
  smul_mem' c f hf := by
    intro j hj
    apply hf
    rw [mem_support_iff, coeff_smul, smul_eq_mul, mul_ne_zero_iff] at hj
    exact mem_support_iff.mpr hj.2

/-- Integral polynomials in a scaled box. -/
def boxCube (a : ι → Marker.Ori) (k : ℕ) :
    Submodule (LocalInt K) (MvPolynomial ι K) where
  carrier := {f | f ∈ boxSpan K a k ∧ ∀ j, ‖AddMonoidAlgebra.coeff f j‖ ≤ 1}
  zero_mem' := by simp
  add_mem' {f g} hf hg := ⟨(boxSpan K a k).add_mem hf.1 hg.1, fun j => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf.2 j) (hg.2 j))⟩
  smul_mem' c f hf := ⟨(boxSpan K a k).smul_mem c.val hf.1, fun j => by
    change ‖AddMonoidAlgebra.coeff (c.val • f) j‖ ≤ 1
    rw [coeff_smul, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.property).trans (hf.2 j)⟩

def coeffLattice (L : (ι →₀ ℕ) → Submodule (LocalInt K) K) :
    Submodule (LocalInt K) (MvPolynomial ι K) where
  carrier := {f | ∀ j, AddMonoidAlgebra.coeff f j ∈ L j}
  zero_mem' := by simp
  add_mem' hf hg j := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (L j).add_mem (hf j) (hg j)
  smul_mem' c _ hf j := by rw [coeff_smul]; exact (L j).smul_mem c (hf j)

end

section

variable (p : Nat.Primes) (a : ι → Marker.Ori)

def cube (k : ℕ) : Mlat p ι :=
  boxCube (Cp p) a k

theorem mem_cube {k} (f : MvPolynomial ι (Cp p)) :
    f ∈ cube p a k ↔
    ((∀ j ∈ f.support, ∀ i, (j i : ℝ) ≤ (k : ℝ) * (a i).aperture) ∧
      ∀ j, ‖AddMonoidAlgebra.coeff f j‖ ≤ 1) := Iff.rfl

def tailLat (d : ℝ) (k : ℕ) : Mlat p ι :=
  cube p a k ⊓ coeffLattice (Cp p) (fun _ => valModule p (Cp p) ((k : ℝ) * d))

theorem mem_tailLat {d k} (f : MvPolynomial ι (Cp p)) :
    f ∈ tailLat p a d k ↔
    f ∈ cube p a k ∧ ∀ j, ↑((k : ℝ) * d) ≤ valp p (AddMonoidAlgebra.coeff f j) := Iff.rfl

variable {p} [Fintype ι]

/-- Normalized length of image in the depth d quotient, after restriction to cube. -/
def mass (d : ℝ) (k : ℕ) (X : Mlat p ι) : ℝ :=
  (vLength p (tailLat p a d k) (tailLat p a d k ⊔ (cube p a k ⊓ X))).toReal /
    ((k : ℝ) * (boxCount a k : ℝ))

end

variable {p : Nat.Primes}

def limitMass [Fintype ι] (u : Ultrafilter ℕ) (a : ι → Marker.Ori) (d : ℝ)
    (X : ℕ → Mlat p ι) : ℝ :=
  limUnder (u : Filter ℕ) (fun k => mass a d k (X k))

/-- Rate valuation bound (region and threshold). -/
abbrev Challenge (p : Nat.Primes) (ι : Type) := Set (ι → Cp p) × ℝ

/-- All rate valuation bounds holding uniformly on a lattice family. -/
def tests (u : Ultrafilter ℕ) (a : ι → Marker.Ori) (X : ℕ → Mlat p ι) :
    Set (Challenge p ι) :=
  {q | ∀ b : ℝ, b < q.2 → ∀ᶠ k in (u : Filter ℕ),
    ∀ f ∈ cube p a k ⊓ X k, ∀ x ∈ q.1, ↑((k : ℝ) * b) ≤ valp p (eval x f)}

theorem tests_anti {u : Ultrafilter ℕ} {a : ι → Marker.Ori} {X Y : ℕ → Mlat p ι}
    (h : ∀ᶠ k in (u : Filter ℕ), cube p a k ⊓ X k ≤ Y k) :
    tests u a Y ⊆ tests u a X := by
  intro q hq b hb
  filter_upwards [h, hq b hb] with k hk hq
  exact fun f hf => hq f ⟨hf.1, hk hf⟩

/-- Inverse-image region under a triangular map, depth w times the fixed degrees. -/
def Tri.region (T : Tri ι (Cp p)) (w : ι → ℝ) : Set (ι → Cp p) :=
  {x | ∀ i, ↑(w i * (T.d i : ℝ)) ≤ valp p (eval x (T.F i))}

/-- Triangular region cut data. -/
structure TriTest (p : Nat.Primes) (ι : Type) where
  T : Tri ι (Cp p)
  w : ι → ℝ
  b : ℝ

def TriTest.q (c : TriTest p ι) : Challenge p ι := (c.T.region c.w, c.b)

variable [Fintype ι]

/-- Weighted coefficient lattice in a triangular basis. -/
def Tri.level (T : Tri ι (Cp p)) (w : ι → ℝ) (s : ℝ) : Mlat p ι where
  carrier := {f | ∀ j, T.basis.repr f j ∈ valModule p (Cp p) (s - Tri.weight w j)}
  zero_mem' := by simp
  add_mem' hf hg j := by
    rw [map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hf j) (hg j)
  smul_mem' c f hf j := by
    change T.basis.repr (c.val • f) j ∈ _
    rw [map_smul, Finsupp.smul_apply]
    exact Submodule.smul_mem _ c (hf j)

theorem Tri.mem_level (T : Tri ι (Cp p)) (w : ι → ℝ) (s : ℝ) (f) :
    f ∈ T.level w s ↔ ∀ j, ↑(s - Tri.weight w j) ≤ valp p (T.basis.repr f j) := Iff.rfl

def TriTest.level (c : TriTest p ι) (k : ℕ) : Mlat p ι :=
  c.T.level c.w ((k : ℝ) * c.b)

/-- Joint triangular levels, lattice family. -/
def levels {α : Type} (c : α → TriTest p ι) (k : ℕ) : Mlat p ι :=
  ⨅ i, (c i).level k

/--
Approximation by triangular regions from outside, in mass at every duration.
These families have images of precisely the right size in the synthetic world;
we can transfer binary splittings of them there.
-/
def Replica (u : Ultrafilter ℕ) (a : ι → Marker.Ori) (X : ℕ → Mlat p ι) : Prop :=
  ∀ (d : ℝ), 0 < d → ∀ ε : ℝ, 0 < ε →
    ∃ (α : Type) (_ : Finite α) (c : α → TriTest p ι),
      (∀ i, (c i).q ∈ tests u a X) ∧
      limitMass u a d (levels c) ≤ limitMass u a d X + ε

theorem Replica.of_approx {u : Ultrafilter ℕ} {a : ι → Marker.Ori} {X : ℕ → Mlat p ι}
    (h : ∀ (d : ℝ), 0 < d → ∀ ε : ℝ, 0 < ε →
      ∃ Y : ℕ → Mlat p ι, Replica u a Y ∧
        (∀ᶠ k in (u : Filter ℕ), cube p a k ⊓ X k ≤ Y k) ∧
        limitMass u a d Y ≤ limitMass u a d X + ε) :
    Replica u a X := by
  intro d hd ε hε
  obtain ⟨_, hY, hXY, hm⟩ := h d hd (ε/2) (half_pos hε)
  obtain ⟨α, ha, c, hq, hm'⟩ := hY d hd (ε/2) (half_pos hε)
  exact ⟨α, ha, c, fun i => tests_anti hXY (hq i), hm'.trans (by linarith)⟩

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
