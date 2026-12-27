module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
public import Mathlib.Analysis.Real.Sqrt

/-!
# Maxwell via minimax

Abstract CAT argument constructing Maxwell states. For each
arity n, compare the nth power of a single state to the orbit on n
copies. Normalize squared distances by n and minimize their supremum.
`Family` captures the spaces of states on n copies, `raise` tensor power,
`row` and `col` tensor powers into a common replication.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell


open BSD.CAT Set _root_.Filter Filter Topology

/-- Algebraic (not closed) geodesic convex hull. -/
inductive Hull {X : Type*} [MetricSpace X] [Busemann X] (s : Set X) : X → Prop where
  | of {x} : x ∈ s → Hull s x
  | blend (t : ℝ) {x y} : Hull s x → Hull s y → Hull s (mix t x y)

/-- Spaces Y indexed by arity (e.g. finite nonempty copy sets). -/
structure Family (X : Type*) {ι : Type*} (Y : ι → Type*)
    [MetricSpace X] [∀ i, MetricSpace (Y i)] where
  n : ι → ℝ
  pos : ∀ i, 0 < n i
  pair : ι → ι → ι
  n_pair : ∀ i j, n (pair i j) = n i * n j
  raise : ∀ i, X → Y i
  row {i} (j) : Y i → Y (pair i j)
  col (i) {j} : Y j → Y (pair i j)
  raise_sq : ∀ i x y, dist (raise i x) (raise i y)^2 = n i * dist x y^2
  row_sq {i} (j) (x y : Y i) : dist (row j x) (row j y)^2 = n j * dist x y^2
  col_sq (i) {j} (x y : Y j) : dist (col i x) (col i y)^2 = n i * dist x y^2
  row_raise : ∀ i j x, row j (raise i x) = raise (pair i j) x
  col_raise : ∀ i j x, col i (raise j x) = raise (pair i j) x

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {f : X → Y} {r : ℝ}

lemma similarity (hr : 0 ≤ r) (h : ∀ x y, dist (f x) (f y)^2 = r * dist x y^2)
    (x y : X) : dist (f x) (f y) = √r * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg),
    h, mul_pow, Real.sq_sqrt hr]

lemma similarity_cts (hr : 0 ≤ r) (h : ∀ x y, dist (f x) (f y)^2 = r * dist x y^2) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp_rw [similarity hr h]
  simpa using ((tendsto_id (x := 𝓝 x)).dist (tendsto_const_nhds (x := x))).const_mul √r

variable [Busemann X] [Busemann Y]

lemma similarity_mix (hr : 0 ≤ r) (h : ∀ x y, dist (f x) (f y)^2 = r * dist x y^2)
    (t : ℝ) (x y : X) : f (mix t x y) = mix t (f x) (f y) := by
  rw [← mix_clip t, ← mix_clip t]
  refine IsMix.eq_mix ⟨?_,?_⟩ (clip_mem t)
  · rw [similarity hr h, similarity hr h, dist_mix_left (clip_mem t),mul_left_comm]
  · rw [similarity hr h, similarity hr h, dist_mix_right (clip_mem t),mul_left_comm]

lemma Hull.map {s : Set X} {t : Set Y} {x : X} (hx : Hull s x) (hf : MapsTo f s t)
    (hm : ∀ u x y, f (mix u x y) = mix u (f x) (f y)) : Hull t (f x) := by
  induction hx with
  | of hx => exact .of (hf hx)
  | blend u _ _ ih jh => rw [hm]; exact .blend u ih jh

end

namespace Family

variable {X ι : Type*} {Y : ι → Type*} [MetricSpace X] [∀ i, MetricSpace (Y i)]
variable (F : Family X Y) {i j : ι}

/-- Normalized squared distance. -/
def gap (x y : Y i) := dist x y ^ 2 / F.n i

lemma gap_nonneg (x y : Y i) : 0 ≤ F.gap x y := div_nonneg (sq_nonneg _) (F.pos i).le

lemma gap_comm (x y : Y i) : F.gap x y = F.gap y x := by simp [gap,dist_comm]

lemma eq_of_gap {x y : Y i} (h : F.gap x y ≤ 0) : x = y := by
  simpa [gap,(F.pos i).ne'] using h.antisymm (F.gap_nonneg x y)

lemma gap_raise (i) (x y) : F.gap (F.raise i x) (F.raise i y) = dist x y^2 := by
  rw [gap,F.raise_sq,mul_div_cancel_left₀ _ (F.pos i).ne']

lemma gap_row (j) (x y : Y i) : F.gap (F.row j x) (F.row j y) = F.gap x y := by
  rw [gap,F.row_sq,F.n_pair,mul_comm (F.n i),mul_div_mul_left _ _ (F.pos j).ne']
  rfl

lemma gap_col (i) (x y : Y j) : F.gap (F.col i x) (F.col i y) = F.gap x y := by
  rw [gap,F.col_sq,F.n_pair,mul_div_mul_left _ _ (F.pos i).ne']
  rfl

lemma raise_cts (i) : Continuous (F.raise i) := similarity_cts (F.pos i).le (F.raise_sq i)

/-- Can compress to one copy with distortion only favorable for cross-distance. -/
def Compress (i) :=
  ∀ z : Y i, ∃ x : X, ∀ j (y : Y j), F.gap (F.raise j x) y ≤ F.gap (F.row j z) (F.col i y)

lemma compress_base (h : Function.Surjective (F.raise i)) : F.Compress i := by
  intro z
  obtain ⟨x,rfl⟩ := h z
  exact ⟨x,fun j y ↦ by rw [F.row_raise, ← F.col_raise, F.gap_col]⟩

def Bound (s : ∀ i, Set (Y i)) (x : X) (R : ℝ) :=
  ∀ i, ∀ y ∈ s i, F.gap (F.raise i x) y ≤ R

structure Minimax (s : ∀ i, Set (Y i)) (x : X) (R : ℝ) : Prop where
  bound : F.Bound s x R
  optimal {x' R'} : F.Bound s x' R' → R ≤ R'

variable [∀ i, CAT0 (Y i)] {t A B : ℝ}

lemma row_mix (j) (t) (x y : Y i) :
    F.row j (mix t x y) = mix t (F.row j x) (F.row j y) :=
  similarity_mix (F.pos j).le (F.row_sq j) t x y

lemma gap_cn (ht : t ∈ Icc 0 1) (z x y : Y i) :
    F.gap z (mix t x y) ≤
      (1-t)*F.gap z x + t*F.gap z y - t*(1-t)*F.gap x y := by
  unfold gap
  simp only [← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (dist_mix_sq_le ht z x y) (F.pos i).le

lemma mix_bound (ht : t ∈ Icc 0 1) {x y z : Y i}
    (hx : F.gap x z ≤ A) (hy : F.gap y z ≤ B) :
    F.gap (mix t x y) z ≤ (1-t)*A + t*B - t*(1-t)*F.gap x y := by
  rw [F.gap_comm] at hx hy ⊢
  exact (F.gap_cn ht ..).trans (sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)) le_rfl)

variable {s : ∀ i, Set (Y i)}

section
variable [Busemann X]

lemma raise_mix (i) (t) (x y) :
    F.raise i (mix t x y) = mix t (F.raise i x) (F.raise i y) :=
  similarity_mix (F.pos i).le (F.raise_sq i) t x y

lemma compress_split {l r} (hn : F.n i = F.n l + F.n r)
    (hl : F.Compress l) (hr : F.Compress r)
    (hs : ∀ z : Y i, ∃ a : Y l, ∃ b : Y r, ∀ j (y : Y j),
      dist (F.row j a) (F.col l y) ^ 2 + dist (F.row j b) (F.col r y) ^ 2 ≤
        dist (F.row j z) (F.col i y) ^ 2) :
    F.Compress i := by
  intro z
  obtain ⟨a,b,hab⟩ := hs z
  obtain ⟨x,hx⟩ := hl a
  obtain ⟨w,hw⟩ := hr b
  have pi := F.pos i
  have pl := F.pos l
  have pr := F.pos r
  let t := F.n r / F.n i
  have ht' : 1-t = F.n l / F.n i := by rw [sub_eq_iff_eq_add, ← add_div, ← hn, div_self pi.ne']
  have ht : t ∈ Icc 0 1 :=
    ⟨(div_pos pr pi).le, sub_nonneg.mp (ht' ▸ (div_pos pl pi).le)⟩
  refine ⟨mix t x w, fun j y ↦ ?_⟩
  rw [F.raise_mix]
  apply (F.mix_bound ht (hx j y) (hw j y)).trans
  apply (sub_le_self _ (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (F.gap_nonneg _ _))).trans
  rw [ht']
  refine le_trans ?_ (div_le_div_of_nonneg_right (hab j y) (F.pos _).le)
  apply le_of_eq
  have pj := F.pos j
  simp only [t,gap,F.n_pair]
  field_simp

lemma bound_mix {x y} (ht : t ∈ Icc 0 1)
    (hx : F.Bound s x A) (hy : F.Bound s y B) :
    F.Bound s (mix t x y) ((1-t)*A + t*B - t*(1-t)*dist x y ^ 2) := by
  intro i z hz
  rw [F.raise_mix, ← F.gap_raise i]
  exact F.mix_bound ht (hx i z hz) (hy i z hz)

theorem exists_minimax [CompleteSpace X] (hn : ∃ i, (s i).Nonempty)
    (hb : ∃ x R, F.Bound s x R) :
    ∃ x R, F.Minimax s x R := by
  let E := {p : X × ℝ // F.Bound s p.1 p.2}
  have : Nonempty E := by
    obtain ⟨x,R,h⟩ := hb
    exact ⟨⟨(x,R),h⟩⟩
  let g : E → X := fun p ↦ p.val.1
  let f : E → ℝ := fun p ↦ p.val.2
  have h0 : BddBelow (range f) := by
    use 0
    rintro _ ⟨p,rfl⟩
    obtain ⟨i,y,hy⟩ := hn
    exact (F.gap_nonneg ..).trans (p.property i y hy)
  obtain ⟨x,⟨u,hx,hf⟩,h⟩ := exists_center g f h0 (fun p r t ht ↦
    ⟨⟨(_,_), F.bound_mix ht p.property r.property⟩,le_rfl⟩)
  refine ⟨x,⨅ p, f p, ?_, ?_⟩
  · intro i y hy
    have hc := ((F.raise_cts i).tendsto x).comp hx
    exact le_of_tendsto_of_tendsto' (((hc.dist tendsto_const_nhds).pow 2).div_const _) hf
      (fun n ↦ (u n).property i y hy)
  · exact fun hx ↦ ciInf_le h0 ⟨(_,_),hx⟩

end

namespace Minimax

variable {F} {x : X} {R : ℝ}

omit [∀ i, CAT0 (Y i)] in
lemma lower (h : F.Minimax s x R) (hc : F.Compress i) (z : Y i) {r : ℝ}
    (hz : ∀ j, ∀ y ∈ s j, F.gap (F.row j z) (F.col i y) ≤ r) : R ≤ r := by
  obtain ⟨w,hw⟩ := hc z
  exact h.optimal (x' := w) (fun j y hy ↦ (hw j y).trans (hz j y hy))

/-- Rigidity; use for rotational invariance. -/
theorem rigid (h : F.Minimax s x R) (hc : F.Compress i) (z : Y i)
    (hz : ∀ j, ∀ y ∈ s j, F.gap (F.row j z) (F.col i y) ≤ R) :
    z = F.raise i x := by
  have hz' (j) (y) (hy : y ∈ s j) :
      F.gap (F.row j (F.raise i x)) (F.col i y) ≤ R := by
    rw [F.row_raise, ← F.col_raise,F.gap_col]
    exact h.bound j y hy
  let t : ℝ := 1/2
  have H : R ≤ (1-t)*R+t*R - t*(1-t)*F.gap z (F.raise i x) := by
    refine h.lower hc (mix t z (F.raise i x)) (fun j y hy ↦ ?_)
    rw [F.row_mix, ← F.gap_row j z]
    exact F.mix_bound (by norm_num [t]) (hz j y hy) (hz' j y hy)
  apply F.eq_of_gap
  dsimp only [t] at H
  linarith only [H]

/-- Approximation on some power by finite convex combinations from the target sets. -/
theorem approx_convex (h : F.Minimax s x R) (hc : ∀ i, F.Compress i)
    (hr : ∀ i j, MapsTo (F.row j) (s i) (s (F.pair i j)))
    (hc' : ∀ i j, MapsTo (F.col i) (s j) (s (F.pair i j)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ i z, Hull (s i) z ∧ dist (F.raise i x) z ≤ ε * √(F.n i) := by
  let L : Set ℝ := {r | ∃ i z, Hull (s i) z ∧ F.gap (F.raise i x) z = r}
  let δ := sInf L
  have hn : L.Nonempty := by
    by_contra hn
    apply (show ¬ R ≤ R-1 by linarith)
    exact h.optimal (x' := x) (fun i z hz ↦ (hn ⟨_,i,z,.of hz,rfl⟩).elim)
  have hb : BddBelow L := by
    use 0
    rintro _ ⟨i,z,_,rfl⟩
    exact F.gap_nonneg _ _
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) : δ ≤ t*R := by
    have hp := sub_pos.mpr ht.2
    have hp' := mul_pos ht.1 hp
    have hd : (δ-t^2*R)/(1-t) ≤ δ := by
      apply le_csInf hn
      rintro _ ⟨i,z,hz,rfl⟩
      have H : R ≤ ((1-t)*F.gap (F.raise i x) z + t*R - δ)/(t*(1-t)) := by
        apply h.lower (hc i) z
        intro j y hy
        rw [le_div_iff₀' hp', le_sub_comm]
        have lo : δ ≤ F.gap (F.raise _ x) (mix t (F.row j z) (F.col i y)) :=
          csInf_le hb ⟨_,_,.blend t (hz.map (hr i j) (F.row_mix j)) (.of (hc' i j hy)),rfl⟩
        rw [F.gap_comm] at lo
        apply lo.trans
        apply F.mix_bound (Ioo_subset_Icc_self ht)
        · rw [F.gap_comm, ← F.row_raise,F.gap_row]
        · rw [F.gap_comm]
          exact h.bound _ _ (hc' i j hy)
      rw [le_div_iff₀' hp'] at H
      rw [div_le_iff₀' hp]
      linarith only [H]
    rw [div_le_iff₀' hp] at hd
    apply le_of_mul_le_mul_left _ ht.1
    linarith only [hd]
  have hd0 : δ ≤ 0 := by
    have H : Tendsto (fun t ↦ t*R) (𝓝[>] 0) (𝓝 0) := by
      have h' : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h'.mul_const R
    exact ge_of_tendsto H (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one) |>.mono hd)
  obtain ⟨_,⟨i,z,hz,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (hd0.trans_lt (sq_pos_of_pos he))
  refine ⟨i,z,hz,?_⟩
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (F.pos i).le]
  exact (div_le_iff₀ (F.pos i)).mp h.le

end Minimax
end Family
end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
