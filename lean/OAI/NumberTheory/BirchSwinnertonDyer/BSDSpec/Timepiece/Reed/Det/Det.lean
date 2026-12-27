module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Length
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Determinant and valuation length

Without any finite generation hypothesis. The unit-cube colength is the
infimum of determinant valuations. We compare one chain step by Cramer's
rule; in the other direction we bring columns into the submodule one at a
time, charging each step's height.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Det

open BSD BSD.Common.Hodge BSD.P3.Jump
open scoped ENNReal Matrix

variable {p : Nat.Primes} {J : Type} [Fintype J] [DecidableEq J]
variable {X Y : Submodule (LocalInt (Cp p)) (J → Cp p)}

private def cube (J : Type) : Submodule (LocalInt (Cp p)) (J → Cp p) :=
  Submodule.pi Set.univ (fun _ => valModule p _ 0)

private def price (x : Cp p) : ℝ≥0∞ :=
  (valp p x).recTopCoe ⊤ ENNReal.ofReal

private def Floor (X : Submodule (LocalInt (Cp p)) (J → Cp p)) (q : ℝ≥0∞) : Prop :=
  ∀ A : Matrix J J (Cp p), (∀ j, A.col j ∈ X) → q ≤ price A.det

private theorem integral (A : Matrix J J (Cp p)) (h : ∀ j, A.col j ∈ cube J) :
    0 ≤ valp p A.det := by
  let B : Matrix J J (LocalInt (Cp p)) :=
    Matrix.of (fun i j => ⟨A i j, (valp_nonneg p).mp (h j i trivial)⟩)
  let f := (localSubring (Cp p)).subtype
  rw [show A.det = f B.det from (f.map_det B).symm]
  exact (valp_nonneg p).mpr B.det.property

private theorem numbered {q : ℝ} {x : Cp p} (hx : 0 ≤ valp p x)
    (h : ENNReal.ofReal q ≤ price x) :
    ↑q ≤ valp p x := by
  unfold price at h
  generalize valp p x = v at *
  cases v
  · exact le_top
  · exact WithTop.coe_le_coe.mpr
      ((ENNReal.ofReal_le_ofReal_iff (WithTop.coe_le_coe.mp hx)).mp h)

variable {A : Matrix J J (Cp p)} {q : ℝ≥0∞}

omit [Fintype J] in
private theorem newCol {x : J → Cp p} {i j}
    (h : x ∈ X) (h' : j ≠ i → A.col j ∈ X) : (A.updateCol i x).col j ∈ X := by
  by_cases e : j = i
  · rw [e, show (A.updateCol i x).col i = x by ext; simp]
    exact h
  rw [show (A.updateCol i x).col j = A.col j from funext fun _ => Matrix.updateCol_ne e]
  exact h' e

/-- One chain step. A determinant A available in X; with multiplier z of
valuation ≥−q, z det A kills Y mod X. -/
private theorem down (hx : X ≤ Y) (hy : Y ≤ cube J) (h : Floor Y q) :
    Floor X (vHeight p X Y + q) := by
  intro A hA
  unfold price
  cases hd : valp p A.det with
  | top => exact le_top
  | coe d =>
    have key := h A (fun j => hx (hA j))
    unfold price at key
    rw [hd] at key
    change q ≤ ENNReal.ofReal d at key
    have qf := (key.trans_lt ENNReal.ofReal_lt_top).ne
    have qd : q.toReal ≤ d :=
      (ENNReal.toReal_le_toReal qf ENNReal.ofReal_ne_top |>.mpr key).trans (by
        have := integral A (fun j => hy (hx (hA j)))
        rw [hd] at this
        exact (ENNReal.toReal_ofReal (WithTop.coe_le_coe.mp this)).le)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨z, r, hz, hr, hε⟩ := valp_between p (show -q.toReal < -q.toReal + (ε : ℝ)
      from lt_add_of_pos_right _ (by exact_mod_cast hε))
    have hzr : valp p (z * A.det) = ↑(r + d) := by rw [AddValuation.map_mul, hz, hd, WithTop.coe_add]
    have hn : 0 ≤ r + d := by linarith
    let c : LocalInt (Cp p) := ⟨z * A.det, (valp_nonneg p).mp (by
      rw [hzr]; exact WithTop.coe_le_coe.mpr hn)⟩
    have ann (x) (hxy : x ∈ Y) : c • x ∈ X := by
      change (z * A.det) • x ∈ X
      rw [mul_smul, ← A.mulVec_cramer, ← Matrix.mulVec_smul, Matrix.mulVec_eq_sum]
      refine X.sum_mem fun i _ => ?_
      have ok j := newCol (i := i) hxy fun _ => hx (hA j)
      have low : ↑q.toReal ≤ valp p (A.cramer x i) := by
        rw [Matrix.cramer_apply]
        apply numbered (integral _ (fun j => hy (ok j)))
        rw [ENNReal.ofReal_toReal qf]
        exact h _ ok
      have mem : 0 ≤ valp p (z * A.cramer x i) := by
        rw [AddValuation.map_mul, hz]
        refine le_trans ?_ (add_le_add le_rfl low)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr (by linarith)
      rw [op_smul_eq_smul]
      exact X.smul_mem ⟨_, (valp_nonneg p).mp mem⟩ (hA i)
    have : vNN p c = ENNReal.ofReal (r + d) := by
      unfold vNN
      rw [show (c : Cp p) = z * A.det from rfl, hzr]; rfl
    refine (add_le_add ((vHeight_le p ann).trans this.le) le_rfl).trans ?_
    change _ ≤ ENNReal.ofReal d + ε
    have eq : ENNReal.ofReal (r + d + q.toReal) = ENNReal.ofReal (r + d) + q := by
      rw [ENNReal.ofReal_add hn ENNReal.toReal_nonneg, ENNReal.ofReal_toReal qf]
    rw [← eq]
    calc
      _ ≤ ENNReal.ofReal (d + ε) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := by simpa using @ENNReal.ofReal_add_le d ε

private theorem downChain {s} (chain : VChain p X Y s) (hy : Y ≤ cube J)
    (h : Floor Y q) : Floor X (s + q) := by
  induction chain generalizing q with
  | atom le => exact down le hy h
  | trans _ g ih jh => rw [add_assoc]; exact ih (g.le.trans hy) (jh hy h)

/-- Converse step. s contains all columns not yet in X.
One height cost suffices to repair column i. -/
private theorem polish (hx : X ≤ Y) (hy : Y ≤ cube J) (h : Floor X q)
    (s : Finset J) (hA : ∀ j, A.col j ∈ Y) (good : ∀ j ∉ s, A.col j ∈ X) :
    q ≤ vLength p X Y + price A.det := by
  induction s using Finset.induction_on generalizing A Y with
  | empty => exact (h A (by simpa using good)).trans le_add_self
  | @insert i s _ ih =>
    let l : (J → Cp p) →ₗ[LocalInt (Cp p)] Cp p :=
      ((LinearMap.proj i).comp A.cramer).restrictScalars _
    let Z := X ⊔ (Y ⊓ l.ker)
    have zy : Z ≤ Y := sup_le hx inf_le_left
    rw [← vLength_add p le_sup_left zy]
    refine le_trans ?_ (add_le_add (add_le_add le_rfl (vHeight_le_length p zy)) le_rfl)
    simp only [vHeight, ENNReal.add_iInf, ENNReal.iInf_add]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨x, hx', y, hy', eq⟩ := Submodule.mem_sup.mp (hc _ (hA i))
    let B := A.updateCol i x
    have det : B.det = (c : Cp p) * A.det := by
      have orig : l (A.col i) = A.det :=
        (A.cramer_apply ..).trans (congrArg _ (A.updateCol_eq_self i))
      apply_fun l at eq
      rw [map_add, (show l y = 0 from hy'.2), add_zero, map_smul, orig] at eq
      exact (A.cramer_apply ..).symm.trans eq
    have nn := integral A fun j => hy (hA j)
    have vp : price B.det = vNN p c + price A.det := by
      rw [det]
      exact vNN_mul p c ⟨_, (valp_nonneg p).mp nn⟩
    rw [add_assoc, ← vp]
    refine ih le_sup_left (zy.trans hy) ?_ ?_
    · intro j
      refine newCol (Submodule.mem_sup_left hx') fun ne => Submodule.mem_sup_right ⟨hA j, ?_⟩
      exact show l (A.col j) = 0 from (A.cramer_apply ..).trans
        (Matrix.det_updateCol_eq_zero ne)
    · intro j hj
      exact newCol hx' fun ne => good j (by simp [ne, hj])

private theorem floor_le (hx : X ≤ cube J) (h : Floor X q) : q ≤ vLength p X (cube J) := by
  have unit (j) : (1 : Matrix J J (Cp p)).col j ∈ cube J := by
    intro i _
    by_cases e : i = j <;> simp [mem_valModule, e]
  have zero : price (1 : Cp p) = 0 := vNN_one (K := Cp p) p
  simpa [zero] using polish hx le_rfl h Finset.univ unit (by simp)

/-- Finite cube colength is the infimum of determinant valuations
(in particular some nonsingular matrix has columns there). -/
theorem glb
    (hx : X ≤ Submodule.pi Set.univ (fun _ => valModule p (Cp p) 0))
    (fin : vLength p X (Submodule.pi Set.univ (fun _ => valModule p (Cp p) 0)) ≠ ⊤) :
    IsGLB {r : ℝ | ∃ A : Matrix J J (Cp p), (∀ j, A.col j ∈ X) ∧ valp p A.det = ↑r}
      (vLength p X (Submodule.pi Set.univ (fun _ => valModule p (Cp p) 0))).toReal := by
  constructor
  · rintro r ⟨A, hA, hv⟩
    have h : vLength p X (cube J) ≤ price A.det := by
      refine vLength_le fun s hs => ?_
      simpa using downChain hs le_rfl (q := 0) (fun _ _ => bot_le) A hA
    unfold price at h
    rw [hv] at h
    change _ ≤ ENNReal.ofReal r at h
    have nn := integral A fun j => hx (hA j)
    rw [hv] at nn
    exact ((ENNReal.toReal_le_toReal fin ENNReal.ofReal_ne_top).mpr h).trans
      (ENNReal.toReal_ofReal (WithTop.coe_le_coe.mp nn)).le
  · intro r hr
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal fin]
    refine floor_le hx ?_
    intro A hA
    unfold price
    cases hv : valp p A.det
    · exact le_top
    exact ENNReal.ofReal_le_ofReal (hr ⟨A, hA, hv⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Det
