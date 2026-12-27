module
public import OAI.NumberTheory.BirchSwinnertonDyer.Bus

/-! # Tangent pseudo-distance and flow facts

For tangent short steps in Ad G and recentering in Ad H.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology

namespace BSD.CAT

section Tx
variable {X : Type*} [MetricSpace X] [Busemann X]

/-- Tangent pseudo-distance at o. -/
def tx (o x y : X) : ℝ :=
  sInf <| (fun t => dist (mix t o x) (mix t o y) / t) '' Ioc (0:ℝ) 1

theorem tx_nonneg (o x y : X) : 0 ≤ tx o x y := by
  refine le_csInf ((nonempty_Ioc.mpr zero_lt_one).image _) ?_
  rintro _ ⟨_,⟨ht,-⟩,rfl⟩
  exact div_nonneg dist_nonneg ht.le

theorem tx_mul_le {t : ℝ} (ht : t ∈ Icc 0 1) (o x y : X) :
    tx o x y * t ≤ dist (mix t o x) (mix t o y) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t; simp
  apply (le_div_iff₀ h).mp
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ ⟨h, ht.2⟩)
  rintro _ ⟨_,⟨ht,-⟩,rfl⟩
  exact div_nonneg dist_nonneg ht.le

theorem tendsto_tx (o x y : X) :
    Tendsto (fun t => dist (mix t o x) (mix t o y) / t) (𝓝[>] 0) (𝓝 (tx o x y)) := by
  refine tendsto_order.mpr ⟨fun _ h => ?_, fun _ h => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact h.trans_le ((le_div_iff₀ ht.1).mpr <| tx_mul_le ⟨ht.1.le, ht.2⟩ o x y)
  · obtain ⟨_,⟨t,ht,rfl⟩,h⟩ := exists_lt_of_csInf_lt ((nonempty_Ioc.mpr zero_lt_one).image _) h
    filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
    apply lt_of_le_of_lt _ h
    have hbound := dist_mix_right_le (in_div hs.1.le hs.2) o (mix t o x) (mix t o y)
    have ht' : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2⟩
    rw [mix_comp (in_div hs.1.le hs.2) ht', mix_comp (in_div hs.1.le hs.2) ht',
      div_mul_cancel₀ _ ht.1.ne'] at hbound
    exact (div_le_div_of_nonneg_right hbound hs.1.le).trans_eq (by field_simp [hs.1.ne'])

theorem tx_le_dist (o x y : X) : tx o x y ≤ dist x y := by
  simpa using tx_mul_le (t:=1) (by simp) o x y

@[simp] theorem tx_self (o x : X) : tx o x x = 0 :=
  le_antisymm (by simpa using tx_le_dist o x x) (tx_nonneg ..)

theorem tx_comm (o x y : X) : tx o x y = tx o y x := by
  simp [tx, dist_comm]

@[simp] theorem tx_left (o y : X) : tx o o y = dist o y := by
  apply tendsto_nhds_unique (tendsto_tx ..)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [mix_self, dist_mix_left ⟨ht.1.le, ht.2⟩]
  field_simp [ht.1.ne']

@[simp] theorem tx_right (o x : X) : tx o x o = dist x o := by
  rw [tx_comm, tx_left, dist_comm]

theorem tx_triangle (o x y z : X) : tx o x z ≤ tx o x y + tx o y z := by
  refine le_of_tendsto_of_tendsto (tendsto_tx ..) ((tendsto_tx ..).add (tendsto_tx ..)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with _ h
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) h.1.le

theorem tx_le (o x y z w : X) :
    tx o x y ≤ tx o z w + dist x z + dist y w := by
  rw [dist_comm y]
  linarith [tx_triangle o x z y, tx_triangle o z w y,
    tx_le_dist o x z, tx_le_dist o w y]

theorem abs_tx_sub_le (o x y z w : X) :
    |tx o x y - tx o z w| ≤ dist x z + dist y w := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [dist_comm x, dist_comm y]
    linarith [tx_le o z w x y]
  · linarith [tx_le o x y z w]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.catTx {ι : Type*} {l : Filter ι} {x y : X} {f g : ι → X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) (o : X) :
    Tendsto (fun i => tx o (f i) (g i)) l (𝓝 (tx o x y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun i => dist (f i) x + dist (g i) y) l (𝓝 0) := by
    simpa using (hf.dist (tendsto_const_nhds (x:=x))).add (hg.dist (tendsto_const_nhds (x:=y)))
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_tx_sub_le ..) h

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.catTx {ι : Type*} [TopologicalSpace ι] {f g : ι → X}
    (hf : Continuous f) (hg : Continuous g) (o : X) :
    Continuous fun i => tx o (f i) (g i) :=
  continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).catTx (hg.tendsto i) o

variable {Y : Type*} [MetricSpace Y] [Busemann Y]
variable {Z : Type*} [MetricSpace Z] [Busemann Z]

/-- Isometries and uniform rescalings. -/
theorem tx_scale (f : X → Y) (c : ℝ)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y)
    (o x y : X) : tx (f o) (f x) (f y) = c * tx o x y := by
  apply tendsto_nhds_unique (tendsto_tx ..)
  refine ((tendsto_tx ..).const_mul c).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have ht' : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2⟩
  have hm (z : X) : f (mix t o z) = mix t (f o) (f z) := by
    refine IsMix.eq_mix ⟨?_,?_⟩ ht'
    · rw [hf, hf, dist_mix_left ht']; exact le_of_eq (by ring)
    · rw [hf, hf, dist_mix_right ht']; exact le_of_eq (by ring)
  rw [← hm, ← hm, hf, mul_div_assoc]

theorem tx_preserve (f : X → Y) (hf : ∀ x y, dist (f x) (f y) = dist x y)
    (o x y : X) : tx (f o) (f x) (f y) = tx o x y := by
  simpa using tx_scale f 1 (by simpa) o x y

private theorem mix_pair (p : X → Y → Z)
    (hp : ∀ x y x' y', dist (p x y) (p x' y')^2 = dist x x'^2 + dist y y'^2)
    (a : X) (b : Y) (x : X) (y : Y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    mix t (p a b) (p x y) = p (mix t a x) (mix t b y) := by
  refine Eq.symm <| IsMix.eq_mix ⟨?_,?_⟩ ht
  · apply le_of_sq_le_sq _ (mul_nonneg ht.1 dist_nonneg)
    rw [hp, mul_pow, hp, dist_mix_left ht, dist_mix_left ht]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)
    rw [hp, mul_pow, hp, dist_mix_right ht, dist_mix_right ht]
    exact le_of_eq (by ring)

theorem tx_pair_sq (p : X → Y → Z)
    (hp : ∀ x y x' y', dist (p x y) (p x' y')^2 = dist x x'^2 + dist y y'^2)
    (a : X) (b : Y) (x : X) (y : Y) (x' : X) (y' : Y) :
    tx (p a b) (p x y) (p x' y') ^ 2 = tx a x x' ^ 2 + tx b y y' ^ 2 := by
  apply tendsto_nhds_unique ((tendsto_tx ..).pow 2)
  refine (((tendsto_tx ..).pow 2).add ((tendsto_tx ..).pow 2)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hm := fun x y => mix_pair p hp a b x y (t:=t) ⟨ht.1.le,ht.2⟩
  rw [hm, hm, div_pow, div_pow, div_pow, hp, add_div]

end Tx

namespace Direction
variable {X : Type*} [MetricSpace X] [CAT0 X]
variable (D : Direction X)

/-- Saturation of decrease along a horosphere test identifies the ray step. -/
theorem saturate_sq (o x y : X) {s : ℝ} (hs : 0 ≤ s)
    (h : D.bus o y ≤ D.bus o x - s * D.speed^2)
    (hd : dist x y ^ 2 ≤ s ^ 2 * D.speed^2) :
    D.flow x s = y := by
  have hb : D.bus x y ≤ -(s * D.speed^2) := by rw [← D.bus_sub o]; linarith
  have hg := mul_le_mul_of_nonneg_left hb hs
  rw [dist_comm] at hd
  have hz : dist y (D.flow x s) ^ 2 ≤ 0 := by
    linarith only [D.prox x y hs, hd, hg]
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp <| le_antisymm hz (sq_nonneg _))).symm

private theorem horo_diag (o x y : X)
    (h : ∀ t ∈ Icc 0 1, D.bus o (mix t x y) = D.bus o x)
    {s : ℝ} (hs : 0 ≤ s) :
    dist x y ^ 2 + s^2 * D.speed^2 ≤ dist (D.flow x s) y ^ 2 := by
  let f (t : ℝ) := (1-t)*dist x y ^ 2 + s^2 * D.speed^2
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f from by unfold f; fun_prop).continuousAt.continuousWithinAt
  have he : dist x y ^ 2 + s^2 * D.speed^2 = f 0 := by simp [f]
  rw [he]
  apply le_of_tendsto hf
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have ht' : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2⟩
  have hp : 0 ≤ D.speed := (D.ray x).nonneg
  have hb : s * D.speed ≤ dist (D.flow x s) (mix t x y) := by
    rcases hp.eq_or_lt with hp|hp
    · rw [← hp, mul_zero]; exact dist_nonneg
    apply le_of_mul_le_mul_left _ hp
    have h0 := (abs_le.mp <| D.bus_lipschitz o (D.flow x s) (mix t x y)).1
    rw [D.bus_flow _ _ hs, h t ht'] at h0
    linarith only [h0]
  have hg := (pow_le_pow_left₀ (mul_nonneg hs hp) hb 2).trans (dist_mix_sq_le ht' ..)
  rw [dist_comm (D.flow x s) x, D.dist_flow _ hs] at hg
  apply le_of_mul_le_mul_left _ ht.1
  unfold f
  linarith only [hg]

/-- Flow on a horospherical segment preserves its length. -/
theorem dist_flow_horo (o x y : X)
    (h : ∀ t ∈ Icc 0 1, D.bus o (mix t x y) = D.bus o x)
    {s : ℝ} (hs : 0 ≤ s) :
    dist (D.flow x s) (D.flow y s) = dist x y := by
  refine le_antisymm (D.short ..) (le_of_sq_le_sq ?_ dist_nonneg)
  have h₁ := horo_diag D o x y h hs
  have h₂ := horo_diag D o y x (fun _ ht => by
    rw [← mix_flip, h _ (in_flip ht)]
    simpa using (h 1 (by simp)).symm) hs
  have h₃ := quad_strong (D.flow x s) (D.flow y s) y x
  rw [dist_comm y x] at h₂ h₃
  rw [dist_comm (D.flow y s) y, D.dist_flow _ hs, D.dist_flow _ hs] at h₃
  linarith only [h₁,h₂,h₃,
    sq_nonneg (dist (mid (D.flow x s) y) (mid (D.flow y s) x))]

theorem bus_nonneg_of_sq (o x : X) {s : ℝ} (hs : 0 < s)
    (h : dist x o ^ 2 + s ^ 2 * D.speed^2 ≤ dist x (D.flow o s) ^ 2) :
    0 ≤ D.bus o x := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [D.prox o x hs.le, h]

omit [CAT0 X] in
theorem bus_of_sq (o x : X) (a b : ℝ)
    (h : ∀ᶠ s in atTop, dist x (D.flow o s)^2 = a + 2*s*b + s^2*D.speed^2) :
    D.bus o x = b := by
  apply tendsto_nhds_unique (D.q_lim o x)
  have hg : Tendsto (fun s => b + a / 2 / s) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x:=b)).add
      (tendsto_const_nhds.div_atTop (a:=a/2) tendsto_id)
  apply hg.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), h] with s hs hs'
  simp only [q, hs']
  field_simp
  ring

variable {Y : Type*} [MetricSpace Y] [CAT0 Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z]

/-- A binary operation carrying two spaces with marked rays isometrically (with ℓ²
metric) into a third, matching reference points along those rays. -/
structure Pairing (E : Direction Y) (G : Direction Z)
    (o : X) (p : Y) (q : Z) (f : X → Y → Z) : Prop where
  dist_sq (x x' y y') : dist (f x y) (f x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  ray (t : ℝ) : 0 ≤ t → f (D.flow o t) (E.flow p t) = G.flow q t

namespace Pairing
variable {D} {E : Direction Y} {G : Direction Z} {o : X} {p : Y} {q : Z} {f : X → Y → Z}

omit [CAT0 X] [CAT0 Y] [CAT0 Z] in
theorem speed_sq (h : D.Pairing E G o p q f) :
    G.speed ^ 2 = D.speed ^ 2 + E.speed ^ 2 := by
  have hd := h.dist_sq (D.flow o 0) (D.flow o 1) (E.flow p 0) (E.flow p 1)
  rw [h.ray _ le_rfl, h.ray _ zero_le_one] at hd
  simpa using hd

omit [CAT0 X] [CAT0 Y] [CAT0 Z] in
theorem bus (h : D.Pairing E G o p q f) (x y) :
    G.bus q (f x y) = D.bus o x + E.bus p y := by
  apply tendsto_nhds_unique (G.q_lim ..)
  refine ((D.q_lim ..).add (E.q_lim ..)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Direction.q]
  rw [← h.ray _ ht, h.dist_sq, h.speed_sq]
  ring

theorem flow (h : D.Pairing E G o p q f) (x y) {s : ℝ} (hs : 0 ≤ s) :
    G.flow (f x y) s = f (D.flow x s) (E.flow y s) := by
  apply G.saturate_sq q _ _ hs
  · rw [h.bus, h.bus, D.bus_flow _ _ hs, E.bus_flow _ _ hs, h.speed_sq]
    exact le_of_eq (by ring)
  · rw [h.dist_sq, D.dist_flow _ hs, E.dist_flow _ hs, h.speed_sq]
    exact le_of_eq (by ring)

end Pairing

/-- An isometric embedding matching reference rays. -/
structure Matches (E : Direction Y) (o : X) (p : Y) (f : X → Y) : Prop where
  dist_eq (x x') : dist (f x) (f x') = dist x x'
  ray (t : ℝ) : 0 ≤ t → f (D.flow o t) = E.flow p t

namespace Matches
variable {D} {E : Direction Y} {o : X} {p : Y} {f : X → Y}

omit [CAT0 X] [CAT0 Y] in
theorem speed_eq (h : D.Matches E o p f) : E.speed = D.speed := by
  have hd := h.dist_eq (D.flow o 0) (D.flow o 1)
  rw [h.ray _ le_rfl, h.ray _ zero_le_one] at hd
  simpa using hd

omit [CAT0 X] [CAT0 Y] in
theorem bus (h : D.Matches E o p f) (x) : E.bus p (f x) = D.bus o x := by
  apply tendsto_nhds_unique (E.q_lim ..)
  refine (D.q_lim ..).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Direction.q]
  rw [← h.ray _ ht, h.dist_eq, h.speed_eq]

theorem flow (h : D.Matches E o p f) (x) {s : ℝ} (hs : 0 ≤ s) :
    E.flow (f x) s = f (D.flow x s) := by
  apply E.saturate_sq p _ _ hs
  · rw [h.bus, h.bus, D.bus_flow _ _ hs, h.speed_eq]
  · rw [h.dist_eq, D.dist_flow _ hs, h.speed_eq, mul_pow]

end Matches

end Direction
end BSD.CAT

end OAI.NumberTheory.BirchSwinnertonDyer
