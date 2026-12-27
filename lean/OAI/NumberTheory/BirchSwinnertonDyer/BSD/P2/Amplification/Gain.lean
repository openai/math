module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Restrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Smooth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

open Set

theorem positive_independent (ι : Type) [Countable ι] :
    ∃ x : ι → ℝ, LinearIndependent ℚ x ∧ ∀ i, 0 < x i := by
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let b := Module.Free.chooseBasis ℚ ℝ
  have : Infinite I := by
    by_cases h : Finite I
    · have : Countable ℝ := b.equivFun.injective.countable
      exact (not_countable this).elim
    exact not_finite_iff_infinite.mp h
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let e := Infinite.natEmbedding I
  let v := b ∘ (e ∘ f)
  have hv : LinearIndependent ℚ v := b.linearIndependent.comp _ (e.injective.comp hf)
  let w (i) : ℚˣ := if v i < 0 then -1 else 1
  refine ⟨_,hv.units_smul w, fun i ↦ ?_⟩
  change 0 < (w i : ℚ) • v i
  rcases lt_or_gt_of_ne (hv.ne_zero i) with h|h
  · simp [w,h]
  · simpa [w,not_lt.mpr h.le]

def row (n : ℕ) : Finset ℤ := Finset.Icc (-(n:ℤ)) n

theorem row_card (n) : Fintype.card (row n) = 2*n+1 := by
  rw [Fintype.card_coe, row, Int.card_Icc]
  omega

instance (n) : Nonempty (row n) :=
  Fintype.card_pos_iff.mp (by rw [row_card]; omega)

abbrev Car (F : Level) (n : ℕ) := (row n) × F.G
abbrev Word (F : Level) (n : ℕ) := Car F n × Car F n × Car F n

variable {n : ℕ}

def Center (w : Word F n) : Prop :=
  w.1.2 = 1 ∧ w.2.1.2 = 1 ∧ w.2.2.2 = 1 ∧
    (w.1.1:ℤ) + w.2.1.1 + w.2.2.1 = 0

/-! ### Independent slopes -/

abbrev Labels (F : Level) := Bool × Option (Fin 3 × F.G)

structure Pace (F : Level) where
  x : Labels F → ℝ
  ind : LinearIndependent ℚ x
  pos : ∀ i, 0 < x i

instance (F : Level) : Nonempty (Pace F) := by
  obtain ⟨x,h,h'⟩ := positive_independent (Labels F)
  exact ⟨⟨x,h,h'⟩⟩

namespace Pace

variable (v : Pace F) (b : Bool) (i : Fin 3)

open scoped Classical in
def offset (g : F.G) :=
  if g = 1 then 0 else v.x (b,some (i,g))

def speed (j : Car F n) : ℝ :=
  (j.1:ℤ) • v.x (b,none) + v.offset b i j.2

def stride (w : Word F n) : ℝ :=
  v.speed b 0 w.1 + v.speed b 1 w.2.1 + v.speed b 2 w.2.2

def span (s : Set (Labels F)) := Submodule.span ℚ (v.x '' s)
def side := v.span {l | l.1 = b}
def rest := v.span {(b,none)}ᶜ

lemma disjoint : Disjoint (v.side false) (v.side true) :=
  v.ind.disjoint_span_image (by simp [Set.disjoint_left])

lemma span_mem {s l} (hl : l ∈ s) : v.x l ∈ v.span s :=
  Submodule.subset_span (mem_image_of_mem v.x hl)

lemma offset_mem (g : F.G) {s} (hs : (b,some (i,g)) ∈ s) :
    v.offset b i g ∈ v.span s := by
  unfold offset
  split
  · exact (v.span s).zero_mem
  · exact v.span_mem hs

lemma speed_mem (j : Car F n) : v.speed b i j ∈ v.side b := by
  apply (v.side b).add_mem
  · exact zsmul_mem (show v.x (b,none) ∈ v.side b from v.span_mem rfl) _
  · exact v.offset_mem b i j.2 rfl

lemma stride_mem (w : Word F n) : v.stride b w ∈ v.side b :=
  (v.side b).add_mem ((v.side b).add_mem (v.speed_mem b _ _) (v.speed_mem b _ _)) (v.speed_mem b _ _)

open scoped Classical in
lemma offset_nonneg (g) : 0 ≤ v.offset b i g :=
  ite_nonneg le_rfl (v.pos _).le

lemma offset_zero (g) : v.offset b i g = 0 ↔ g = 1 := by
  simp [offset, (v.pos _).ne']

lemma offset_rest (g) : v.offset b i g ∈ v.rest b :=
  v.offset_mem b i g (by simp)

lemma offset_inj : Function.Injective (v.offset b i) := by
  intro g h he
  unfold offset at he
  split_ifs at he with hg hh hh
  · exact hg.trans hh.symm
  · exact False.elim ((v.pos _).ne' he.symm)
  · exact False.elim ((v.pos _).ne' he)
  · simpa using v.ind.injective he

lemma split_zero {y : ℝ} (hy : y ∈ v.rest b) (m : ℤ) :
    m • v.x (b,none) + y = 0 ↔ m = 0 ∧ y = 0 := by
  by_cases h : m = 0
  · simp [h]
  simp only [h, false_and, iff_false]
  intro he
  have hx : v.x (b,none) ∉ v.rest b := v.ind.notMem_span _
  apply hx
  rw [← (v.rest b).smul_mem_iff (show (m:ℚ) ≠ 0 by exact_mod_cast h),
    Int.cast_smul_eq_zsmul, eq_neg_of_add_eq_zero_left he]
  exact (v.rest b).neg_mem hy

lemma speed_inj : Function.Injective (v.speed (n := n) b i) := by
  intro j k he
  rw [← sub_eq_zero, speed, speed, add_sub_add_comm, ← sub_smul] at he
  obtain ⟨h₁,h₂⟩ := (v.split_zero b
    ((v.rest b).sub_mem (v.offset_rest b i j.2) (v.offset_rest b i k.2)) _).mp he
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp h₁)) (v.offset_inj b i (sub_eq_zero.mp h₂))

lemma stride_zero (w : Word F n) : v.stride b w = 0 ↔ Center w := by
  unfold stride speed
  rw [add_add_add_comm (_ • _) (v.offset b 0 _), add_add_add_comm,
    ← add_smul, ← add_smul, v.split_zero, add_eq_zero_iff_of_nonneg
      (add_nonneg (v.offset_nonneg ..) (v.offset_nonneg ..)) (v.offset_nonneg ..),
    add_eq_zero_iff_of_nonneg (v.offset_nonneg ..) (v.offset_nonneg ..),
    v.offset_zero,v.offset_zero,v.offset_zero,Center]
  · tauto
  exact (v.rest b).add_mem ((v.rest b).add_mem (v.offset_rest b 0 _)
    (v.offset_rest b 1 _)) (v.offset_rest b 2 _)

end Pace

/-! ### Counting -/

def slice (n : ℕ) (x : ℤ) :=
  Finset.Icc (max (-(n:ℤ)) (-(n:ℤ)-x)) (min (n:ℤ) ((n:ℤ)-x))

lemma mem_slice (x y : ℤ) : y ∈ slice n x ↔ y ∈ row n ∧ -x-y ∈ row n := by
  simp only [slice,row,Finset.mem_Icc]
  omega

lemma slice_card {x} (hx : x ∈ row n) :
    (Fintype.card (slice n x) : ℤ) = 2*n+1-|x| := by
  rw [Fintype.card_coe,slice,Int.card_Icc]
  rw [row,Finset.mem_Icc] at hx
  rw [abs_eq_max_neg]
  omega

def hexagon (F : Level) (n : ℕ) :
    ((x : row n) × (slice n x)) ≃ {w : Word F n // Center w} where
  toFun
  | ⟨x,y⟩ =>
    let h := (mem_slice ..).mp y.2
    ⟨((x,1),(⟨y,h.1⟩,1),(⟨_,h.2⟩,1)),rfl,rfl,rfl,by dsimp; omega⟩
  invFun
  | ⟨((x,_),(y,_),(z,_)),_,_,_,h⟩ =>
    ⟨x,⟨y,(mem_slice ..).mpr ⟨y.2,by
      rw [show -(x:ℤ)-y = z by dsimp at h; omega]
      exact z.2⟩⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨x,g⟩,⟨y,h⟩,⟨z,k⟩⟩,hg,hh,hk,e⟩
    refine Subtype.ext (Prod.ext (Prod.ext rfl hg.symm) (Prod.ext (Prod.ext rfl hh.symm)
      (Prod.ext (Subtype.ext ?_) hk.symm)))
    dsimp at e ⊢
    omega

lemma sum_abs (n : ℕ) :
    ∑ x ∈ row n, |x| = (n:ℤ)*(n+1) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    let k : ℤ := n+1
    have hk : 0 ≤ k := by omega
    have h : row (n+1) = insert k (insert (-k) (row n)) := by
      ext; simp only [row, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert, Finset.sum_insert, ih, abs_neg, abs_of_nonneg hk]
    · dsimp only [k]; push_cast; ring
    · simp only [row, Finset.mem_Icc]; omega
    · simp only [row, Finset.mem_insert, Finset.mem_Icc]; omega

open scoped Classical in
theorem count_center (F : Level) (n : ℕ) :
    Fintype.card {w : Word F n // Center w} = 3*n*(n+1)+1 := by
  rw [← Fintype.card_congr (hexagon F n), Fintype.card_sigma]
  apply_fun (Nat.cast : ℕ → ℤ)
  push_cast
  simp only [fun x : row n ↦ slice_card x.2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, row_card, nsmul_eq_mul,
    Finset.sum_coe_sort (row n) (fun x ↦ |x|), sum_abs]
  push_cast
  ring
  exact Nat.cast_injective

end BSD.P2.Amplification


namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

/-! ### Trains and convolution -/

variable {ι κ : Type*}

lemma sum_convolve (s : Finset ι) (f : ι → Profile) (q : Profile) :
    (∑ i ∈ s, f i).convolve q = ∑ i ∈ s, (f i).convolve q := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [convolve_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, add_convolve, ih, Finset.sum_insert hi]

lemma convolve_sum (p : Profile) (s : Finset ι) (f : ι → Profile) :
    p.convolve (∑ i ∈ s, f i) = ∑ i ∈ s, p.convolve (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [convolve_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, convolve_add, ih, Finset.sum_insert hi]

lemma convolve_train [Fintype ι] [Fintype κ] (f : ι → Profile) (g : κ → Profile)
    (a : ι → ℝ) (b : κ → ℝ) (t) :
    (train f a t).convolve (train g b t) =
      train (fun i : ι × κ ↦ (f i.1).convolve (g i.2)) (fun i ↦ a i.1 + b i.2) t := by
  rw [train, train, train, sum_convolve, Fintype.sum_prod_type]
  simp only [convolve_sum, shift_convolve]
  simp only [convolve_shift, shift_shift, add_mul]

/-! ### Construction -/

variable (f : Fin 3 → Profile)

def base := ((f 0).convolve (f 1)).convolve (f 2)

def coeff (n : ℕ) : ℝ := 3 * n * (n+1)+1

lemma coeff_nonneg (n) : 0 ≤ coeff n := by unfold coeff; positivity

variable (v : Pace F) (n : ℕ) (b : Bool)

def Y (t : ℝ) (i : Fin 3) : Profile :=
  train (fun j : Car F n ↦ color F (f i) j.2) (v.speed b i) t

def W (t : ℝ) := base (Y f v n b t)

def J := coeff n • base f

def part (w : Word F n) :=
  ((color F (f 0) w.1.2).convolve (color F (f 1) w.2.1.2)).convolve (color F (f 2) w.2.2.2)

lemma W_eq (t) :
    W f v n b t = train (part (F := F) f n) (v.stride b) t := by
  unfold W base Y
  rw [convolve_train, convolve_train, train, train]
  exact Fintype.sum_equiv (Equiv.prodAssoc (Car F n) (Car F n) (Car F n)) _ _ (fun _ ↦ rfl)

open scoped Classical

abbrev Wing (F : Level) (n : ℕ) := {w : Word F n // ¬ Center w}

lemma W_split (t) :
    W f v n b t = J f n +
      train (fun w : Wing F n ↦ part f n w.1) (fun w ↦ v.stride b w.1) t := by
  have hc (w : {w : Word F n // Center w}) :
      shift (v.stride b w.1 * t) (part f n w.1) = base f := by
    rw [(v.stride_zero b _).mpr w.2, zero_mul, zero_shift, part,
      w.2.1, w.2.2.1, w.2.2.2.1, color_one, color_one, color_one, base]
  rw [W_eq, train, ← Fintype.sum_subtype_add_sum_subtype Center]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [Finset.sum_congr rfl (fun w _ ↦ hc w), Finset.sum_const, Finset.card_univ,
    count_center, ← Nat.cast_smul_eq_nsmul ℝ, J, coeff]
  push_cast
  rfl

lemma wing_slopes (w : Wing F n) : v.stride b w.1 ∈ v.side b ∧ v.stride b w.1 ≠ 0 :=
  ⟨v.stride_mem b _, (v.stride_zero b _).not.mpr w.2⟩

lemma base_good (hf : ∀ i, Good F (f i)) : Good F (base f) :=
  ((hf 0).convolve (hf 1)).convolve (hf 2)

/-! ### Estimates -/

namespace Bounds

lemma cube (h : Bounds F P E) (hf : ∀ i, Good F (f i)) {B}
    (hb : ∀ i, E (f i) ≤ B) : E (base f) ≤ B^3 := by
  have hB := (h.nonneg (hf 0)).trans (hb 0)
  have h₂ := h.convolve_le (hf 0) (hf 1)
  rw [pow_succ, sq]
  exact (h.convolve_le ((hf 0).convolve (hf 1)) (hf 2)).trans
    (mul_le_mul (h₂.trans (mul_le_mul (hb 0) (hb 1) (h.nonneg (hf 1)) hB)) (hb 2)
      (h.nonneg (hf 2)) (mul_nonneg hB hB))

lemma cubic_bound (h : Bounds F P E) (hf : ∀ i, Good F (f i)) :
    ∃ C > (0 : ℝ), ∀ n, coeff n ^ 2 * D E (base f) ≤ 2 * (((2*n+1 : ℝ)*C)^3) := by
  obtain ⟨v⟩ : Nonempty (Pace F) := inferInstance
  obtain ⟨C,hC,hY⟩ := h.budget (fun j : Bool × Fin 3 ↦ f j.2) (fun j ↦ hf j.2)
  refine ⟨C,hC,fun n ↦ ?_⟩
  let B := (2*n+1 : ℝ)*C
  have hw : ∃ᶠ t in atTop, ∀ b, E (W f v n b t) ≤ B^3 := by
    specialize hY (row n) (fun j ↦ v.speed j.1 j.2) (fun j ↦ v.speed_inj j.1 j.2)
    rw [row_card] at hY
    push_cast at hY
    refine hY.mono fun t ht b ↦ h.cube (Y f v n b t) ?_ (fun i ↦ ht (b,i))
    intro i
    unfold Y
    apply good_train; intro j; exact good_color (hf i) j.2
  have hpart (w : Wing F n) : Good F (part f n w.1) := by
    unfold part
    apply Phase.convolve
    · exact (good_color (hf 0) w.1.1.2).convolve (good_color (hf 1) w.1.2.1.2)
    · exact good_color (hf 2) _
  have hJ : Good F (J f n) := (base_good f hf).smul (coeff_nonneg n)
  rw [← h.D_scale (base_good f hf) (coeff_nonneg n)]
  refine h.isolate hJ hpart hpart v.disjoint (wing_slopes v n false) (wing_slopes v n true) ?_
  refine hw.mono fun t ht ↦ ?_
  rw [← W_split, ← W_split, two_mul]
  exact add_le_add (ht false) (ht true)

theorem base_exact (h : Bounds F P E) (hf : ∀ i, Good F (f i)) : D E (base f) = 0 := by
  have hd := h.D_nonneg (base_good f hf)
  obtain ⟨C,hC,hb⟩ := h.cubic_bound f hf
  refine le_antisymm (ge_of_tendsto
    (tendsto_const_div_atTop_nhds_zero_nat (2*(3*C)^3)) ?_) hd
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  rw [le_div_iff₀' hn', ← mul_le_mul_iff_right₀ (pow_pos hn' 3)]
  calc
    _ = ((n:ℝ)^2)^2 * D E (base f) := by ring
    _ ≤ coeff n ^ 2 * D E (base f) := by
      gcongr
      unfold coeff
      nlinarith
    _ ≤ 2 * (((2*n+1 : ℝ)*C)^3) := hb n
    _ ≤ 2 * (((3*n : ℝ)*C)^3) := by gcongr; linarith
    _ = _ := by ring

theorem triple (h : Bounds F P E) (hp : Good F p) (hq : Good F q) (hr : Good F r) :
    E ((p.convolve q).convolve r) = ((p.convolve q).convolve r).energy := by
  rw [← sub_eq_zero]
  refine h.base_exact ![p,q,r] ?_
  intro i
  fin_cases i
  · exact hp
  · exact hq
  · exact hr

end Bounds

/-- Analytic amplification: spectral identification. -/
theorem final (h : Bounds F P E) (hp : Good F p) : E p = p.energy :=
  le_antisymm
    (upper_via_smooth h (fun ha _ hb _ hc _ ↦ h.triple ha hb hc) hp)
    (sub_nonneg.mp (h.D_nonneg hp))

end BSD.P2.Amplification

end OAI.NumberTheory.BirchSwinnertonDyer
