module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.ClockCore


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Depth.ClockFace

def low {n : ℕ} (s : Fin (n+2) → Bool) : Bool × Bool :=
  (s (Fin.last n).castSucc, s (Fin.last (n+1)))

def val (a : Bool × Bool) : ℤ :=
  2 * a.1.toNat + a.2.toNat

lemma low_mod {n : ℕ} (s : Fin (n+2) → Bool) :
    (index s : ℤ) % 4 = val (low s) % 4 := by
  rw [index_succ,index_succ]
  simp only [low,val]
  omega

/-- Absolute mesh after size + k + 2 bits. -/
def tiny (k : ℕ) : ℝ := (2^(k+2))⁻¹

lemma tiny_pos (k : ℕ) : 0 < tiny k := by unfold tiny; positivity

lemma step_tiny (X : ClockFace) (k : ℕ) :
    X.step (X.size + k + 2) = tiny k := by
  rw [add_assoc, step_resolution]
  rfl

def carry (d : ℝ) (a b c : Bool × Bool) : ℤ :=
  (2 + ⌊d⌋ + val a - val b + val c) % 4 - 2

/-- Signed mesh error reconstructed from two low bits per word
and the real offset `d` in mesh units. -/
def residue (d : ℝ) (a b c : Bool × Bool) : ℝ :=
  carry d a b c + Int.fract d

lemma abs_residue_le (d : ℝ) (a b c : Bool × Bool) :
    |residue d a b c| ≤ 2 := by
  have lo : (-2:ℝ) ≤ carry d a b c := by
    exact_mod_cast show -2 ≤ carry d a b c from by unfold carry; omega
  have hi : (carry d a b c : ℝ) ≤ 1 := by
    exact_mod_cast show carry d a b c ≤ 1 from by unfold carry; omega
  unfold residue
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg d, Int.fract_lt_one d]

lemma eq_residue {m n p : ℕ} (s : Fin (m+2) → Bool) (t : Fin (n+2) → Bool)
    (u : Fin (p+2) → Bool) (d : ℝ)
    (h : d + index s - index t + index u ∈ Set.Icc (-2:ℝ) 1) :
    d + index s - index t + index u = residue d (low s) (low t) (low u) := by
  have hlo : (-3:ℤ) < ⌊d⌋ + index s - index t + index u := by
    exact_mod_cast show (-3:ℝ) < (⌊d⌋:ℝ) + index s - index t + index u from by
      linarith [h.1, Int.lt_floor_add_one d]
  have hhi : ⌊d⌋ + index s - index t + index u ≤ 1 := by
    exact_mod_cast show (⌊d⌋:ℝ) + index s - index t + index u ≤ 1 from by
      linarith [h.2, Int.floor_le d]
  have hcarry : carry d (low s) (low t) (low u) = ⌊d⌋ + index s - index t + index u := by
    have hs := low_mod s; have ht := low_mod t; have hu := low_mod u
    unfold carry
    omega
  rw [residue,hcarry]
  push_cast
  linarith [Int.floor_add_fract d]

/-- Error in the affine relation on left endpoints if it holds
at some triple of points in the closed cells. -/
lemma error {X Y Z : ClockFace} {k : ℕ}
    {s : Fin (X.size + k + 2) → Bool}
    {t : Fin (Y.size + k + 2) → Bool}
    {u : Fin (Z.size + k + 2) → Bool}
    {x y z c : ℝ}
    (hx : x ∈ X.box s) (hy : y ∈ Y.box t) (hz : z ∈ Z.box u)
    (h : x - y + z = c) :
    X.lower s - Y.lower t + Z.lower u - c =
      tiny k * residue ((X.lo - Y.lo + Z.lo - c) / tiny k) (low s) (low t) (low u) := by
  let d := (X.lo - Y.lo + Z.lo - c) / tiny k
  have hscale : tiny k * (d + index s - index t + index u) =
      X.lower s - Y.lower t + Z.lower u - c := by
    have hd : tiny k * d = X.lo - Y.lo + Z.lo - c := mul_div_cancel₀ _ (tiny_pos k).ne'
    simp only [lower,step_tiny]
    linarith
  rw [← hscale, eq_residue s t u d]
  obtain ⟨xl,xh⟩ := hx; obtain ⟨yl,yh⟩ := hy; obtain ⟨zl,zh⟩ := hz
  simp only [upper,step_tiny] at xh yh zh
  constructor <;> rw [← mul_le_mul_iff_right₀ (tiny_pos k), hscale] <;> linarith

end BSD.Depth.ClockFace

open CategoryTheory
namespace BSD.Depth.Clock

/-! ### Finite-sum bookkeeping -/

section
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] {X Y : C}
  (f : X ⟶ Y)
  {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
  (x : S → (X ⟶ X)) (y : T → (Y ⟶ Y)) (z : U → (Y ⟶ Y))

def total (g : S → T → U → ℝ) : X ⟶ Y :=
  ∑ s, ∑ t, ∑ u, g s t u • (x s ≫ f ≫ y t ≫ z u)

lemma total_congr {g g' : S → T → U → ℝ}
    (h : ∀ s t u, x s ≫ f ≫ y t ≫ z u ≠ 0 → g s t u = g' s t u) :
    total f x y z g = total f x y z g' := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : x s ≫ f ≫ y t ≫ z u = 0
  · simp only [hu, smul_zero]
  · rw [h _ _ _ hu]

omit [Linear ℝ C] in
lemma spread :
    (∑ s, x s) ≫ f ≫ (∑ t, y t) ≫ (∑ u, z u) =
      ∑ s, ∑ t, ∑ u, x s ≫ f ≫ y t ≫ z u := by
  simp only [Preadditive.sum_comp]
  simp only [Preadditive.comp_sum]

lemma total_affine (hx : ∑ s, x s = 𝟙 _) (hy : ∑ t, y t = 𝟙 _) (hz : ∑ u, z u = 𝟙 _)
    (α : S → ℝ) (β : T → ℝ) (γ : U → ℝ) (c : ℝ) :
    total f x y z (fun s t u => α s - β t + γ u - c) =
      (∑ s, α s • x s) ≫ f - f ≫ (∑ t, β t • y t) + f ≫ (∑ u, γ u • z u) - c • f := by
  calc
    _ = (∑ s, α s • x s) ≫ f ≫ (∑ t, y t) ≫ (∑ u, z u)
        - (∑ s, x s) ≫ f ≫ (∑ t, β t • y t) ≫ (∑ u, z u)
        + (∑ s, x s) ≫ f ≫ (∑ t, y t) ≫ (∑ u, γ u • z u)
        - c • ((∑ s, x s) ≫ f ≫ (∑ t, y t) ≫ (∑ u, z u)) := by
      simp only [spread, total, add_smul, sub_smul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.smul_sum, Linear.smul_comp, Linear.comp_smul]
    _ = _ := by simp [hx, hy, hz]

lemma triple {A : Type*} [AddCommMonoid A] (g : S → T → U → A) :
    (∑ s, ∑ t, ∑ u, g s t u) = ∑ p : S × T × U, g p.1 p.2.1 p.2.2 := by
  simp only [Fintype.sum_prod_type]

lemma coarsen {D : Type} [Fintype D] [DecidableEq D]
    (a : S → D) (b : T → D) (c : U → D)
    (x' : D → (X ⟶ X)) (y' z' : D → (Y ⟶ Y))
    (hx : ∀ i, x' i = ∑ s, if i = a s then x s else 0)
    (hy : ∀ i, y' i = ∑ t, if i = b t then y t else 0)
    (hz : ∀ i, z' i = ∑ u, if i = c u then z u else 0)
    (g : D → D → D → ℝ) :
    total f x y z (fun s t u => g (a s) (b t) (c u)) = total f x' y' z' g := by
  symm
  rw [total,triple]
  simp only [hx,hy,hz,spread,Finset.smul_sum]
  rw [total]
  conv_rhs => rw [triple]
  conv_lhs =>
    arg 2; ext p
    rw [triple]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  rintro ⟨s,t,u⟩ -
  rw [Finset.sum_eq_single_of_mem (a s, b t, c u) (Finset.mem_univ _)]
  · simp
  · rintro ⟨i,j,k⟩ - h
    dsimp only
    by_cases hi : i = a s
    · by_cases hj : j = b t
      · have hk : k ≠ c u := fun hk => h (by rw [hi,hj,hk])
        rw [_root_.ite_eq_right hk, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero, smul_zero]
      · rw [_root_.ite_eq_right hj, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, smul_zero]
    · rw [_root_.ite_eq_right hi, Limits.zero_comp, smul_zero]

end

open ClockFace BSD.P3.Vol BSD.Bound

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X Y : PropCat C} (x : Clock X)

/-- Box hypothesis for affine clock transport.
No commutation condition: linear transport holds even if the two
target clocks don't commute. -/
@[expose] public def Carries (f : X ⟶ Y) (y z : Clock Y) (c : ℝ) : Prop :=
  ∀ ⦃m n p : ℕ⦄ (s : Fin m → Bool) (t : Fin n → Bool) (u : Fin p → Bool),
    x.cell s ≫ f ≫ y.cell t ≫ z.cell u ≠ 0 →
    ∃ a ∈ x.face.box s, ∃ b ∈ y.face.box t, ∃ d ∈ z.face.box u, a - b + d = c

/-! ### Coarsening to two low bits -/

lemma sum_cell (n : ℕ) : ∑ s : Fin n → Bool, x.cell s = 𝟙 X :=
  x.bits.sum_cell n

def suffix (n : ℕ) (a : Bool × Bool) : End X :=
  x.bits.digit (n+1) a.2 * x.bits.digit n a.1

lemma suffix_cell {n : ℕ} (s : Fin (n+2) → Bool) (a : Bool × Bool) :
    x.suffix n a * x.bits.cell s = if a = low s then x.bits.cell s else 0 := by
  have h₁ := x.bits.digit_mul_cell s (Fin.last n).castSucc a.1
  have h₂ := x.bits.digit_mul_cell s (Fin.last (n+1)) a.2
  simp only [Fin.val_castSucc,Fin.val_last] at h₁ h₂
  rw [suffix,mul_assoc,h₁,mul_ite,h₂,mul_zero]
  simp only [Prod.ext_iff, low, ite_and]

lemma suffix_sum (n : ℕ) (a : Bool × Bool) :
    (x.suffix n a).asHom =
      ∑ s : Fin (n+2) → Bool, if a = low s then x.cell s else 0 := by
  rw [← Category.id_comp (x.suffix n a).asHom, ← x.sum_cell (n+2), Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun s _ => x.suffix_cell s a

variable [Linear ℝ C] [CostLinear ℝ C]

lemma sum_lower (n : ℕ) :
    (∑ s : Fin n → Bool, x.face.lower s • x.cell s) = (x.pref n).asHom := by
  rw [← Category.id_comp (x.pref n).asHom, ← x.sum_cell n, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun s _ => (x.pref_mul_cell s).symm

def approx (k : ℕ) : X ⟶ X :=
  (x.pref (x.face.size + k + 2)).asHom

def tailCell (k : ℕ) (a : Bool × Bool) : X ⟶ X :=
  (x.suffix (x.face.size + k) a).asHom

/-- Two-bit carry identity. -/
lemma Carries.error {x : Clock X} {f : X ⟶ Y} {y z : Clock Y} {c : ℝ}
    (h : x.Carries f y z c) (k : ℕ) :
    x.approx k ≫ f - f ≫ y.approx k + f ≫ z.approx k - c • f =
      total f (x.tailCell k) (y.tailCell k) (z.tailCell k) (fun i j l =>
        tiny k * residue ((x.face.lo - y.face.lo + z.face.lo - c)/tiny k) i j l) := by
  unfold approx
  rw [← sum_lower, ← sum_lower, ← sum_lower,
    ← total_affine f _ _ _ (x.sum_cell _) (y.sum_cell _) (z.sum_cell _)]
  refine Eq.trans ?_ (coarsen f _ _ _ _ _ _ _ _ _ (x.suffix_sum _)
    (y.suffix_sum _) (z.suffix_sum _) _)
  apply total_congr
  intro s t u hstu
  obtain ⟨_,ha,_,hb,_,hd,he⟩ := h s t u hstu
  exact ClockFace.error ha hb hd he

/-! ### Estimating the error -/

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma wt_digit (m : ℕ) (b : Bool) :
    PWt (fun k : ℕ => ell k) (fun _ => x.label) (fun k => ε * k)
      (fun k => (x.bits.digit (m+k) b).asHom.mat) := by
  have ht : PWt (fun k : ℕ => ell k) (fun _ => x.label) (fun k => ε * k)
      (fun k => (x.bits.bit (m+k)).asHom.mat) := by
    simpa only [Bit.bit_shift, abs_zero, zero_add] using
      ((x.propagation.shift (k := fun _ => m) (.const ..)).bit.reindex (fun k => ((),k)))
  cases b with
  | true => exact ht
  | false =>
    have hi := (x.propagation.id.pbound ()).pconst (fun k : ℕ => ell k)
    exact (hi.of_le (fun k => mul_nonneg ε_pos.le (Nat.cast_nonneg k))).sub ht

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma wt_tailCell (a : Bool × Bool) :
    PWt (fun k : ℕ => ell k) (fun _ => x.label * x.label) (fun k => ε*k + ε*k)
      (fun k => (x.tailCell k a).mat) := by
  have h := x.wt_digit (x.face.size+1) a.2
  simp only [show ∀ k, x.face.size+1+k = x.face.size+k+1 from fun _ => by omega] at h
  exact (x.wt_digit _ a.1).comp h

open Filter Topology

lemma tendsto_tailCell (f : X ⟶ Y) (y z : Clock Y) (d : ℕ → ℝ)
    (i j l : Bool × Bool) :
    Tendsto (fun k =>
      ((tiny k * residue (d k) i j l) •
        (x.tailCell k i ≫ f ≫ y.tailCell k j ≫ z.tailCell k l)).mat)
      atTop (𝓝 0) := by
  obtain ⟨_,hf⟩ := f.pbound
  have h := (x.wt_tailCell i).comp
    ((hf.pconst _).comp ((y.wt_tailCell j).comp (z.wt_tailCell l)))
  have hr (k : ℕ) : ‖tiny k * residue (d k) i j l‖ ≤ Real.exp (-(Real.log 2 * k)) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (tiny_pos k), ← Bit.mesh_exp]
    have ht : tiny k * 4 = Bit.mesh k := by
      unfold tiny Bit.mesh
      rw [pow_add]
      field_simp
      ring
    rw [← ht]
    exact mul_le_mul_of_nonneg_left ((abs_residue_le ..).trans (by norm_num)) (tiny_pos k).le
  have hc : 0 < Real.log 2 - 6*ε := by
    unfold ε
    linarith [Real.log_pos (show (1:ℝ)<2 from by norm_num)]
  exact ((h.smul hr).of_le (w' := fun k : ℕ => -((Real.log 2 - 6*ε)*k))
    (fun _ => le_of_eq (by ring))).tendsto_zero hc

lemma tendsto_zero_sum {ι : Type} [Fintype ι] {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {f : ι → ℕ → M}
    (h : ∀ i, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i, f i k) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h i)

lemma Carries.tendsto {x : Clock X} {f : X ⟶ Y} {y z : Clock Y} {c : ℝ}
    (h : x.Carries f y z c) :
    Tendsto (fun k =>
      (x.approx k ≫ f - f ≫ y.approx k + f ≫ z.approx k - c • f).mat)
      atTop (𝓝 0) := by
  simp only [h.error,total,MatSystem.mat_sum]
  refine tendsto_zero_sum fun i => tendsto_zero_sum fun j => tendsto_zero_sum fun l => ?_
  exact x.tendsto_tailCell f y z (fun k => (x.face.lo-y.face.lo+z.face.lo-c)/tiny k) i j l

/-! ### Transport -/

/-- Affine clock transport. The two-bit carry computation combined
with propagation estimates lets us pass from dyadic approximations
to the exact identity. -/
public theorem Carries.time {x : Clock X} {f : X ⟶ Y} {y z : Clock Y} {c : ℝ}
    (h : x.Carries f y z c) :
    x.time.asHom ≫ f + f ≫ z.time.asHom = f ≫ y.time.asHom + c • f := by
  rw [← sub_eq_zero, sub_add_eq_sub_sub, add_sub_right_comm]
  have ht (m : ℕ) : Tendsto (fun k => m+k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ m+k+2 from by omega) tendsto_id
  apply MatSystem.hom_ext
  refine tendsto_nhds_unique ?_ h.tendsto
  exact ((((x.tendsto_pref_right f).comp (ht x.face.size)).sub
    ((y.tendsto_pref_left f).comp (ht y.face.size))).add
    ((z.tendsto_pref_left f).comp (ht z.face.size))).sub
    (tendsto_const_nhds (x := (c • f).mat))

/-- Two clocks match along an arrow (box condition). -/
@[expose] public def Tracks (f : X ⟶ Y) (y : Clock Y) : Prop :=
  ∀ ⦃m n : ℕ⦄ (s : Fin m → Bool) (t : Fin n → Bool),
    x.cell s ≫ f ≫ y.cell t ≠ 0 → ∃ a ∈ x.face.box s, a ∈ y.face.box t

public lemma Tracks.time {x : Clock X} {f : X ⟶ Y} {y : Clock Y} (h : x.Tracks f y) :
    x.time.asHom ≫ f = f ≫ y.time.asHom := by
  have hc : x.Carries f y (const Y 0) 0 := by
    intro m n p s t u hu
    obtain ⟨a,hs,ht⟩ := h s t (fun he => hu (by
      rw [← Category.assoc f, ← Category.assoc,he,Limits.zero_comp]))
    exact ⟨a,hs,a,ht,0,const_cell (fun he => hu (by rw [he]; simp)), by simp⟩
  have hz : (const Y 0).time.asHom = 0 := by rw [time_const, zero_smul]
  have ht := hc.time
  rw [hz,Limits.comp_zero,zero_smul ℝ f,add_zero,add_zero] at ht
  exact ht

public lemma Touch.time {x : Clock X} {r : ℝ} (h : x.Touch r r) :
    x.time = r • 1 := by
  have ht : x.Tracks (𝟙 X) (const X r) := by
    intro m n s t he
    obtain ⟨a,hs,h₁,h₂⟩ := h s (fun hz => he (by rw [hz,Limits.zero_comp]))
    obtain rfl := h₁.antisymm h₂
    exact ⟨_,hs,const_cell fun hz => he (by rw [hz]; simp)⟩
  have he := ht.time
  rw [Category.id_comp,Category.comp_id,time_const] at he
  exact he

end BSD.Depth.Clock

end OAI.NumberTheory.BirchSwinnertonDyer
