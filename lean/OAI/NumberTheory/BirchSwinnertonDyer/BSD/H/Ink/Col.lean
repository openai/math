module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Worth

/-!
# Exactness formulas for Ink valuation length
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink

open Font
open scoped ENNReal

variable {p : Nat.Primes}
  {M : Type*} [AddCommGroup M] [Module (Ink p) M]
  {N : Type*} [AddCommGroup N] [Module (Ink p) N]

variable {U V W : Submodule (Ink p) M}
  {ι : Type*}

section Map
variable (f : M →ₗ[Ink p] N)

lemma col_map_le (U V : Submodule (Ink p) M) :
    col (U.map f) (V.map f) ≤ col U V := by
  rw [col_map, Submodule.comap_map_eq]
  exact col_mono le_rfl le_sup_left

lemma col_comap_le (U V : Submodule (Ink p) N) :
    col (U.comap f) (V.comap f) ≤ col U V := by
  rw [← col_map, Submodule.map_comap_eq]
  exact col_mono inf_le_right le_rfl

lemma col_range (V : Submodule (Ink p) N) :
    col f.range V = col ⊤ (V.comap f) := by
  rw [LinearMap.range_eq_map, col_map]

lemma col_top_comap_le (V : Submodule (Ink p) N) :
    col ⊤ (V.comap f) ≤ col ⊤ V := by
  rw [← col_range]; exact col_mono le_top le_rfl

variable {f}

lemma col_map_inj (hf : Function.Injective f) (U V : Submodule (Ink p) M) :
    col (U.map f) (V.map f) = col U V := by
  rw [col_map, Submodule.comap_map_eq, LinearMap.ker_eq_bot.mpr hf, sup_bot_eq]

lemma col_comap_surj (hf : Function.Surjective f) (U V : Submodule (Ink p) N) :
    col (U.comap f) (V.comap f) = col U V := by
  rw [← col_map, Submodule.map_comap_eq, LinearMap.range_eq_top.mpr hf, top_inf_eq]

lemma col_top_comap_surj (hf : Function.Surjective f) (V : Submodule (Ink p) N) :
    col ⊤ (V.comap f) = col ⊤ V := by
  rw [← col_range, LinearMap.range_eq_top.mpr hf]

lemma col_top_map_equiv (e : M ≃ₗ[Ink p] N) (V : Submodule (Ink p) M) :
    col ⊤ (V.map (e : M →ₗ[Ink p] N)) = col ⊤ V := by
  simpa using col_map_inj (f := (e : M →ₗ[Ink p] N)) e.injective ⊤ V

lemma col_top_comap_equiv (e : M ≃ₗ[Ink p] N) (V : Submodule (Ink p) N) :
    col ⊤ (V.comap (e : M →ₗ[Ink p] N)) = col ⊤ V :=
  col_top_comap_surj (f := (e : M →ₗ[Ink p] N)) e.surjective _

/-- Exactness under a single linear map. -/
lemma col_top_exact (f : M →ₗ[Ink p] N) (V : Submodule (Ink p) N) :
    col ⊤ (f.range ⊔ V) + col ⊤ (V.comap f) = col ⊤ V := by
  rw [← col_range, col_sup_add, top_sup_eq]

end Map

lemma col_top_add (h : V ≤ W) : col ⊤ W + col W V = col ⊤ V :=
  col_add h le_top

lemma col_top_inf (V W : Submodule (Ink p) M) :
    col ⊤ (V ⊓ W) = col ⊤ V + col V W := by rw [← col_inf_add, top_inf_eq]

lemma col_swap (V W : Submodule (Ink p) M) :
    col ⊤ V + col V W = col ⊤ W + col W V := by
  rw [← col_top_inf, ← col_top_inf, inf_comm]

lemma col_sup_inf (V W : Submodule (Ink p) M) :
    col ⊤ (V ⊔ W) + col ⊤ (V ⊓ W) = col ⊤ V + col ⊤ W := by
  rw [col_top_inf, add_left_comm, col_sup_add, top_sup_eq]

lemma col_inf_le (U V W : Submodule (Ink p) M) :
    col U (V ⊓ W) ≤ col U V + col U W := by
  rw [← col_inf_add]
  exact add_le_add_right (col_mono inf_le_left le_rfl) _

lemma col_inf_inf_le (U U' V V' : Submodule (Ink p) M) :
    col (U ⊓ U') (V ⊓ V') ≤ col U V + col U' V' :=
  (col_inf_le ..).trans
    (add_le_add (col_mono inf_le_left le_rfl) (col_mono inf_le_right le_rfl))

lemma col_iInf_finset_le (U : Submodule (Ink p) M) (V : ι → Submodule (Ink p) M)
    (s : Finset ι) :
    col U (⨅ i ∈ s, V i) ≤ ∑ i ∈ s, col U (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.iInf_insert]
    exact (col_inf_le ..).trans (add_le_add_right ih _)

lemma col_iInf_le [Fintype ι] (U : Submodule (Ink p) M) (V : ι → Submodule (Ink p) M) :
    col U (⨅ i, V i) ≤ ∑ i, col U (V i) := by
  simpa using col_iInf_finset_le U V Finset.univ

lemma col_iInf_iInf_le [Fintype ι] (U V : ι → Submodule (Ink p) M) :
    col (⨅ i, U i) (⨅ i, V i) ≤ ∑ i, col (U i) (V i) :=
  (col_iInf_le ..).trans (Finset.sum_le_sum fun i _ => col_mono (iInf_le _ i) le_rfl)

lemma col_prod (UM VM : Submodule (Ink p) M) (UN VN : Submodule (Ink p) N) :
    col (UM.prod UN) (VM.prod VN) = col UM VM + col UN VN := by
  let f := LinearMap.fst (Ink p) M N
  let g := LinearMap.snd (Ink p) M N
  have hf : (UM.prod UN).map f = UM :=
    le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.1)
      (fun y hy => ⟨(y,0),⟨hy,zero_mem _⟩,rfl⟩)
  have hg : ((UM.prod UN) ⊓ VM.comap f).map g = UN :=
    le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.1.2)
      (fun y hy => ⟨(0,y),⟨⟨zero_mem _,hy⟩,VM.zero_mem⟩,rfl⟩)
  have h : VM.prod VN = VM.comap f ⊓ VN.comap g := by ext; rfl
  rw [h, ← col_inf_add, ← col_map, ← col_map, hf, hg]

lemma col_top_prod (VM : Submodule (Ink p) M) (VN : Submodule (Ink p) N) :
    col ⊤ (VM.prod VN) = col ⊤ VM + col ⊤ VN := by
  simpa using col_prod ⊤ VM ⊤ VN

section Pi
variable {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module (Ink p) (E i)]

lemma col_pi_finset (U V : ∀ i, Submodule (Ink p) (E i)) (s : Finset ι) :
    col (Submodule.pi Set.univ U) (Submodule.pi (↑s) V) = ∑ i ∈ s, col (U i) (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let f : (∀ i, E i) →ₗ[Ink p] E i := LinearMap.proj i
    have hf : ((Submodule.pi Set.univ U) ⊓ Submodule.pi (↑s) V).map f = U i := by
      refine le_antisymm (by
        rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_pi.mp hx.1) i trivial) ?_
      intro y hy
      refine ⟨Pi.single i y, ⟨Submodule.mem_pi.mpr ?_,Submodule.mem_pi.mpr ?_⟩,
        by simp [f]⟩
      · intro j _
        obtain rfl|hn := eq_or_ne j i
        · simpa
        · simp [hn]
      · intro j hj
        have : j ≠ i := by rintro rfl; exact hi hj
        simp [this]
    have h : Submodule.pi ↑(insert i s) V =
        Submodule.pi (↑s) V ⊓ (V i).comap f := by
      ext; simp [Submodule.mem_pi, f, and_comm]
    rw [Finset.sum_insert hi, h, ← col_inf_add, ih, ← col_map, hf, add_comm]

lemma col_pi [Fintype ι] (U V : ∀ i, Submodule (Ink p) (E i)) :
    col (Submodule.pi Set.univ U) (Submodule.pi Set.univ V) = ∑ i, col (U i) (V i) := by
  simpa using col_pi_finset U V Finset.univ

lemma col_top_pi [Fintype ι] (V : ∀ i, Submodule (Ink p) (E i)) :
    col ⊤ (Submodule.pi Set.univ V) = ∑ i, col ⊤ (V i) := by
  simpa using col_pi (fun _ => ⊤) V
end Pi

lemma col_slide {b : ℝ} (h : IsSMulRegular M (shade p b))
    (U V : Submodule (Ink p) M) :
    col (slide b U) (slide b V) = col U V := by
  unfold slide
  exact col_map_inj (by exact h) _ _

lemma col_top_slide {b : ℝ} (h : IsSMulRegular M (shade p b))
    (V : Submodule (Ink p) M) :
    col ⊤ (slide b V) = col ⊤ (slide b (⊤ : Submodule (Ink p) M)) + col ⊤ V := by
  rw [← col_slide h ⊤ V, col_top_add (slide_mono _ le_top)]

section Pair
variable {R : Type*} [CommRing R]
variable (p) [Algebra (Ink p) R]

/-- Two-generator ideal viewed over Ink. -/
def pair (a b : R) : Submodule (Ink p) R :=
  (Ideal.span {a} ⊔ Ideal.span {b} : Ideal R).restrictScalars (Ink p)

lemma pair_comm (a b : R) : pair p a b = pair p b a := by
  unfold pair; rw [sup_comm]

@[simp] lemma pair_one (b : R) : pair p 1 b = ⊤ := by simp [pair]

variable {p} {a b c x : R}

lemma mem_pair : x ∈ pair p a b ↔ ∃ y, b ∣ x - a*y := by
  rw [pair, Submodule.restrictScalars_mem, Submodule.mem_sup]
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,z,h,rfl⟩
    exact ⟨y,by simpa⟩
  · exact fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,_,h,by abel⟩

lemma pair_le {a' b' : R} (ha : a ∈ pair p a' b') (hb : b ∈ pair p a' b') :
    pair p a b ≤ pair p a' b' :=
  Submodule.restrictScalars_mono _ (sup_le
    ((Ideal.span_singleton_le_iff_mem ..).mpr ha)
    ((Ideal.span_singleton_le_iff_mem ..).mpr hb))

lemma left_mem_pair (h : a ∣ x) : x ∈ pair p a b := by
  obtain ⟨y,rfl⟩ := h; exact mem_pair.mpr ⟨y,by simp⟩

lemma right_mem_pair (h : b ∣ x) : x ∈ pair p a b := by
  rw [pair_comm]; exact left_mem_pair h

lemma pair_mul (hx : x ∈ pair p a b) (y : R) : y*x ∈ pair p a b :=
  show _ ∈ (Ideal.span {a} ⊔ Ideal.span {b} : Ideal R) from Ideal.mul_mem_left _ _ hx

lemma mul_mem_pair_iff (h : ∀ x, c ∣ a*x → c ∣ x) :
    a*x ∈ pair p (a*b) c ↔ x ∈ pair p b c := by
  simp only [mem_pair, mul_assoc, ← mul_sub]
  exact exists_congr fun _ => ⟨h _, fun h' => dvd_mul_of_dvd_right h' _⟩

variable (p)

lemma col_pair_mul (a b c : R) (h : ∀ x, c ∣ a*x → c ∣ x) :
    col ⊤ (pair p (a*b) c) = col ⊤ (pair p a c) + col ⊤ (pair p b c) := by
  let f := LinearMap.mulLeft (Ink p) a
  have hf : f.range ⊔ pair p (a*b) c = pair p a c := by
    apply le_antisymm
    · exact sup_le (by rintro _ ⟨x,rfl⟩; exact left_mem_pair ⟨x,rfl⟩)
        (pair_le (left_mem_pair (dvd_mul_right ..)) (right_mem_pair dvd_rfl))
    · intro x hx
      obtain ⟨y,hy⟩ := mem_pair.mp hx
      exact Submodule.mem_sup.mpr ⟨a*y,⟨y,rfl⟩,_,right_mem_pair hy,by abel⟩
  have hk : (pair p (a*b) c).comap f = pair p b c :=
    Submodule.ext fun _ => mul_mem_pair_iff h
  rw [← col_top_exact f, hf, hk]

lemma col_pair_pow (a b : R) (h : ∀ x, b ∣ a*x → b ∣ x) (k : ℕ) :
    col ⊤ (pair p (a^k) b) = k * col ⊤ (pair p a b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', col_pair_mul p _ _ _ h, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

end Pair

lemma panel_pair (p : Nat.Primes) (k : ℕ) (b : ℝ) :
    panel p k b = pair p ((p : Ink p)^k) (shade p b) := by
  rw [pair_comm]; rfl

lemma shade_dvd_iff (b : ℝ) (x : Ink p) :
    shade p b ∣ x ↔ ∀ k, Depth k b x := by
  rw [Depth.all_count]
  exact exists_congr fun _ => eq_comm

lemma shade_dvd_of_p {b : ℝ} (x : Ink p) (h : shade p b ∣ (p : Ink p) * x) :
    shade p b ∣ x := by
  rw [shade_dvd_iff] at h ⊢
  exact fun _ => Depth.p_mul.mp (h _)

lemma col_panel (p : Nat.Primes) (k : ℕ) (b : ℝ) :
    col ⊤ (panel p k b) = k * ENNReal.ofReal b := by
  have h := panel_pair p 1 b
  rw [pow_one] at h
  rw [panel_pair, col_pair_pow p _ _ shade_dvd_of_p, ← h, col_panel_one]

end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
