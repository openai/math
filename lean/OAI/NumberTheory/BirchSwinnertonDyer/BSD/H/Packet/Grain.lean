module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase

@[expose] public section
noncomputable section

/-!
Size bounds in house and integral coordinates, and conditioning of the integral basis.
For the height-sensitive packet markets we'll arrange `Grain b R` with `R` linear in
generator-height and polynomial in degree.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {K : Type} [Field K] [NumberField K] {b : Basis K}
  {x y : 𝓞 K} {B C R : ℝ}

lemma one_le_deg (K : Type) [Field K] [NumberField K] : 1 ≤ (Module.finrank ℚ K : ℝ) :=
  Nat.one_le_cast.mpr Module.finrank_pos

lemma card_coord : Fintype.card (Coord K) = Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis (RingOfIntegers.basis K)]

/-- House bound. -/
def House (x : 𝓞 K) (B : ℝ) : Prop :=
  ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B

/-- Coordinate box (centered). -/
def Box (b : Basis K) (x : 𝓞 K) (B : ℝ) : Prop :=
  ∀ i, |(b.repr x i : ℝ)| ≤ B

namespace House

lemma nonneg (h : House x B) : 0 ≤ B :=
  (norm_nonneg _).trans (h IsAlgClosed.lift)

lemma mono (h : House x B) (le : B ≤ C) : House x C :=
  fun σ => (h σ).trans le

lemma zero : House (0 : 𝓞 K) 0 := by intro; simp

lemma one : House (1 : 𝓞 K) 1 := by intro; simp

lemma int (n : ℤ) : House (n : 𝓞 K) |(n : ℝ)| := by intro; simp

lemma nat (n : ℕ) : House (n : 𝓞 K) n := by intro; simp

lemma of_int {n : ℤ} (h : House (n : 𝓞 K) B) : |(n : ℝ)| ≤ B := by
  simpa using h IsAlgClosed.lift

lemma neg (h : House x B) : House (-x) B := by intro σ; simpa using h σ

lemma add (h : House x B) (k : House y C) : House (x+y) (B+C) := by
  intro σ
  simpa using norm_add_le_of_le (h σ) (k σ)

lemma sub (h : House x B) (k : House y C) : House (x-y) (B+C) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : House x B) (k : House y C) : House (x*y) (B*C) := by
  intro σ
  simp
  exact mul_le_mul (h σ) (k σ) (norm_nonneg _) h.nonneg

lemma pow (h : House x B) (n : ℕ) : House (x^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma sum {ι : Type*} {s : Finset ι} {x : ι → 𝓞 K} {M : ι → ℝ}
    (h : ∀ i ∈ s, House (x i) (M i)) :
    House (∑ i ∈ s, x i) (∑ i ∈ s, M i) := by
  intro σ
  simp
  exact norm_sum_le_of_le _ fun i hi => h i hi σ

end House

namespace Box

lemma nonneg (h : Box b x B) : 0 ≤ B :=
  (abs_nonneg _).trans (h (Classical.arbitrary _))

lemma mono (h : Box b x B) (le : B ≤ C) : Box b x C :=
  fun i => (h i).trans le

lemma zero : Box b 0 0 := by intro; simp

lemma basis (b : Basis K) (j : Coord K) : Box b (b j) 1 := by
  classical
  intro i
  rw [Module.Basis.repr_self_apply]
  split <;> norm_num

lemma cube {n : ℕ} (h : InCube b n x) : Box b x n := by
  intro i
  exact_mod_cast (show |b.repr x i| ≤ n from (abs_of_nonneg (h i).1).trans_le (h i).2.le)

lemma neg (h : Box b x B) : Box b (-x) B := by intro i; simpa using h i

lemma add (h : Box b x B) (k : Box b y C) : Box b (x+y) (B+C) := by
  intro i
  simp
  exact (abs_add_le ..).trans (add_le_add (h i) (k i))

lemma sub (h : Box b x B) (k : Box b y C) : Box b (x-y) (B+C) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end Box

/-- Log-prices for switching norms. -/
structure Grain (b : Basis K) (R : ℝ) : Prop where
  deg_le : (Module.finrank ℚ K : ℝ) ≤ R
  house {x : 𝓞 K} {B : ℝ} : Box b x B → House x (B * Real.exp R)
  box {x : 𝓞 K} {B : ℝ} : House x B → Box b x (B * Real.exp R)

namespace Grain

lemma one_le (g : Grain b R) : 1 ≤ R := (one_le_deg K).trans g.deg_le

lemma pos (g : Grain b R) : 0 < R := zero_lt_one.trans_le g.one_le

lemma mono (g : Grain b R) {S} (le : R ≤ S) : Grain b S where
  deg_le := g.deg_le.trans le
  house h := (g.house h).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) h.nonneg)
  box h := (g.box h).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) h.nonneg)

lemma basis (g : Grain b R) (i) : House (b i) (Real.exp R) := by
  simpa using g.house (Box.basis b i)

lemma cube (g : Grain b R) {n : ℕ} (h : InCube b n x) :
    House x ((n : ℝ) * Real.exp R) := g.house (Box.cube h)

/-- Peeling off a coarse leading digit with factor-of-two savings.
Uniform place value `n` so this applies to whole wires. -/
lemma digit (g : Grain b R) (hB : 6 * Real.exp R ≤ B) :
    ∃ n : ℕ, (n : ℝ) ≤ B ∧
      ∀ x : 𝓞 K, House x B → ∃ y z, x = (n : 𝓞 K)*y + z ∧
        House y (6 * Real.exp R) ∧ House z (B/2) := by
  let E := Real.exp R
  change 6 * E ≤ B at hB
  have hE : 1 ≤ E := Real.one_le_exp g.pos.le
  let n := ⌊B / (2*E)⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ (by linarith)).mpr (by linarith))
  have hv : (n : ℝ) * E ≤ B/2 := by
    have : (n : ℝ) ≤ B / (2*E) := Nat.floor_le (div_nonneg (by linarith) (by linarith))
    linarith [(le_div_iff₀ (by linarith)).mp this]
  refine ⟨n,by nlinarith [Nat.cast_nonneg (α := ℝ) n],fun x hx => ?_⟩
  obtain ⟨z,hzc,y,he⟩ := InCube.exists_mod b n hn x
  have hz := (g.cube hzc).mono hv
  refine ⟨y,z,sub_eq_iff_eq_add.mp he,?_,hz⟩
  intro σ
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn)
  have h := (hx.sub hz) σ
  rw [he] at h
  simp at h
  apply h.trans
  change _ ≤ _ * (6 * E)
  have t : B / (2*E) < n + 1 := Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ (by linarith)).mp t]

end Grain

/-- A centered box fits inside a cube up to translation. -/
lemma Box.shift (b : Basis K) (n : ℕ) :
    ∃ w : 𝓞 K, ∀ x : 𝓞 K, Box b x n → InCube b (2*n+1) (x+w) := by
  refine ⟨b.equivFun.symm (fun _ => n),fun x hx i => ?_⟩
  change b.equivFun _ i ∈ _
  rw [map_add,b.equivFun.apply_symm_apply,Pi.add_apply]
  have : |b.equivFun x i| ≤ n := by exact_mod_cast hx i
  rw [abs_le] at this
  constructor <;> omega

lemma Box.finite (b : Basis K) (B : ℝ) : {x : 𝓞 K | Box b x B}.Finite := by
  obtain ⟨w,hw⟩ := Box.shift b ⌈B⌉₊
  refine ((InCube.finite b (2*⌈B⌉₊+1)).image (fun x => x-w)).subset ?_
  exact fun x hx => ⟨x+w,hw _ (Box.mono hx (Nat.le_ceil _)),add_sub_cancel_right ..⟩

lemma Grain.finite (g : Grain b R) (B : ℝ) : {x : 𝓞 K | House x B}.Finite :=
  (Box.finite b _).subset fun _ h => g.box h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
