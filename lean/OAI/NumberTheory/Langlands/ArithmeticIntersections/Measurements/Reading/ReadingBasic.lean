module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
# Basic reading lemmas

Real slices, baseline cancellation, validity under maps and for digits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading

open ArithmeticGeometry.Langlands

open Filter Function
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p

section
variable (p)

lemma exists_depth_btwn {a b : ℝ} (h : a < b) :
    ∃ r : ℚ, a < r * Real.log p ∧ (r : ℝ) * Real.log p < b := by
  simp_rw [← div_lt_iff₀ (boxLog_pos p), ← lt_div_iff₀ (boxLog_pos p)]
  exact exists_rat_btwn ((div_lt_div_iff_of_pos_right (boxLog_pos p)).mpr h)

lemma exists_depth_approach (a : ℝ) : ∃ r : ℕ → ℚ,
    Tendsto (fun n => (r n : ℝ) * Real.log p) atTop (𝓝 a) ∧ ∀ n, (r n : ℝ) * Real.log p < a := by
  obtain ⟨u, -, h, hu⟩ := exists_seq_strictMono_tendsto a
  choose r h₁ h₂ using fun n => exists_depth_btwn p (h n)
  exact ⟨r, tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds
    (fun n => (h₁ n).le) (fun n => (h₂ n).le), h₂⟩

lemma depth_nonneg {r : ℚ} : 0 ≤ r * Real.log p ↔ 0 ≤ r := by
  rw [mul_nonneg_iff_of_pos_right (boxLog_pos p), Rat.cast_nonneg]

variable {T : Type} [CommRing T] [Algebra (AinfC p) T] (x : T)
variable {d e : ℝ} {r s : ℚ}

theorem slice_anti (h : d ≤ e) : slice p x e ≤ slice p x d := by
  rw [slice_def, slice_def]
  exact iSup₂_le fun i k => le_iSup₂ (f := fun j (_ : d ≤ (j : ℚ) * Real.log p) => boxSlice p x j)
    i (h.trans k)

theorem boxSlice_anti (h : r ≤ s) : boxSlice p x s ≤ boxSlice p x r :=
  boxPair_mono dvd_rfl (map_dvd _ (boxBracket_dvd _ h))

theorem slice_rat (r : ℚ) : slice p x (r * Real.log p) = boxSlice p x r := by
  rw [slice_def]
  refine le_antisymm (iSup₂_le fun i hi => boxSlice_anti _ _ ?_) (le_iSup₂_of_le r le_rfl le_rfl)
  exact Rat.cast_le.mp ((mul_le_mul_iff_left₀ (boxLog_pos p)).mp hi)

theorem slice_top (h : d ≤ 0) : slice p x d = ⊤ := by
  have hh := slice_anti p x (h.trans_eq (by simp : (0 : ℝ) = ↑(0 : ℚ) * Real.log p))
  rw [slice_rat, boxSlice, boxScale, boxBracket_zero, map_one, boxPair_comm, boxPair_one_left] at hh
  exact top_unique hh

theorem mem_slice {a : T} : a ∈ slice p x d ↔
    ∃ r : ℚ, d ≤ r * Real.log p ∧ a ∈ boxSlice p x r := by
  let R := {r : ℚ | d ≤ r * Real.log p}
  have : Nonempty ↥R := by
    obtain ⟨r, h, -⟩ := exists_depth_btwn p (lt_add_one d)
    exact ⟨⟨r,h.le⟩⟩
  have : slice p x d = ⨆ r : R, boxSlice p x r := by rw [slice_def, iSup_subtype]; rfl
  rw [this, Submodule.mem_iSup_of_directed]
  · simp [R]
  intro i j
  rcases le_total i.val j.val with h|h
  · exact ⟨i, le_rfl, boxSlice_anti _ _ h⟩
  exact ⟨j, boxSlice_anti _ _ h, le_rfl⟩

lemma mem_slice_self (d) : x ∈ slice p x d := by
  obtain ⟨r, h, -⟩ := exists_depth_btwn p (lt_add_one d)
  exact (mem_slice _ _).mpr ⟨r,h.le,boxPair_left _ _⟩

theorem slice_digit (k : ℕ) (r : ℚ) :
    slice p ((p : A)^k) (r * Real.log p) = boxRect p k r := by
  rw [slice_rat]; rfl

def SliceSize (w : ℝ) : Prop := ∀ r : ℚ,
  boxOut p ⊤ ((boxSlice p x r).restrictScalars (AinfC p)) =
  ENNReal.ofReal w * ENNReal.ofReal (r * Real.log p)

variable {p x} {w : ℝ}
lemma SliceSize.real (h : SliceSize p x w) (d : ℝ) :
    boxOut p ⊤ ((slice p x d).restrictScalars (AinfC p)) =
    ENNReal.ofReal w * ENNReal.ofReal d := by
  unfold SliceSize at h
  have c : Continuous fun a => ENNReal.ofReal w * ENNReal.ofReal a :=
    continuous_const.ennreal_mul ENNReal.continuous_ofReal
      (fun _ => .inr ENNReal.ofReal_ne_top) (fun _ => .inr ENNReal.ofReal_ne_top)
  apply le_antisymm
  · obtain ⟨r, hlim, hr⟩ := exists_depth_approach p (-d)
    have l : Tendsto (fun n => ↑(-r n) * Real.log p) atTop (𝓝 d) := by
      simpa [Function.comp_def] using hlim.neg
    refine ge_of_tendsto (c.continuousAt.tendsto.comp l) ?_
    simp only [Function.comp_def, ← h, ← slice_rat]
    exact .of_forall fun n => boxOut_mono le_rfl (slice_anti p x
      (by rw [Rat.cast_neg, neg_mul]; simpa using neg_le_neg (hr n).le))
  obtain ⟨r, hlim, hr⟩ := exists_depth_approach p d
  refine le_of_tendsto (c.continuousAt.tendsto.comp hlim) ?_
  simp only [Function.comp_def, ← h, ← slice_rat]
  exact .of_forall fun n => boxOut_mono le_rfl (slice_anti p x (hr n).le)

lemma SliceSize.out (h : SliceSize p x w) (d e : ℝ) :
    boxOut p ((slice p x d).restrictScalars A) ((slice p x e).restrictScalars A) =
    ENNReal.ofReal w * (ENNReal.ofReal e - ENNReal.ofReal d) := by
  rcases le_total d e with hd | hd
  · rw [ENNReal.mul_sub (by simp), ← h.real, ← h.real]
    have hn : boxOut p ⊤ ((slice p x d).restrictScalars A) ≠ ∞ := by
      rw [h.real]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [← boxOut_add (show (slice p x d).restrictScalars A ≤ ⊤ from le_top)
      (show (slice p x e).restrictScalars A ≤ _ from slice_anti p x hd),
      ENNReal.add_sub_cancel_left hn]
  rw [boxOut_zero (slice_anti p x hd), tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hd), mul_zero]

lemma sliceSize_digit (p : ℕ) [Fact p.Prime] (k : ℕ) :
    SliceSize p ((p : AinfC p)^k) k := by
  intro r; rw [ENNReal.ofReal_natCast]; exact boxOut_rect p k r

end

variable {X Y Z : Type} [Finite X] [Finite Y] {k : ℕ} {y : X → AinfC p}
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]

@[simp]
lemma combine_single [DecidableEq X] (y : X → M) (x : X) (a : A) :
    combine p y (Pi.single x a) = a • y x := by
  let _ := Fintype.ofFinite X
  simp [combine_apply, finsum_eq_sum_of_fintype, Pi.single_apply]

lemma combine_of_linear [DecidableEq X] (f : (X → A) →ₗ[A] M) :
    combine p (fun x => f (Pi.single x 1)) = f := by
  let _ := Fintype.ofFinite X
  apply LinearMap.ext
  intro z
  rw [combine_apply, finsum_eq_sum_of_fintype]
  simp_rw [← f.map_smul, ← map_sum]
  congr 1
  ext
  simp [Finset.sum_apply, Pi.single_apply]

lemma linear_ext [DecidableEq X] {f g : (X → A) →ₗ[A] M}
    (h : ∀ x, f (Pi.single x 1) = g (Pi.single x 1)) :
    f = g := by
  rw [← combine_of_linear f, funext h, combine_of_linear g]

omit [Finite Y] in
@[simp]
lemma gather_single [DecidableEq X] [DecidableEq Y] (f : X → Y) (x) (a : A) :
    gather p f (Pi.single x a) = Pi.single (f x) a := by
  rw [gather, combine_single]; ext; simp [Pi.single_apply]

lemma combine_gather (y : Y → M) (f : X → Y) :
    (combine p y).comp (gather p f) = combine p (y ∘ f) := by
  classical
  apply linear_ext; intro; simp

lemma gather_gather (g : Y → Z) (f : X → Y) :
    (gather p g).comp (gather p f) = gather p (g ∘ f) :=
  combine_gather ..

@[simp]
lemma gather_id : gather p (id : X → X) = LinearMap.id := by
  classical
  apply linear_ext; intro; simp

omit [Finite X] [Finite Y] in
lemma comap_ball (r : Reading p Y) (f : (X → A) →ₗ[A] (Y → A)) (d) :
    (r.comap f).ball d = (r.ball d).comap f := rfl

omit [Finite Y] in
lemma pull_ball (r : Reading p Y) (f : X → Y) (d) :
    (r.pull f).ball d = (r.ball d).comap (gather p f) := rfl

lemma pull_pull (r : Reading p Z) (g : Y → Z) (f : X → Y) :
    (r.pull g).pull f = r.pull (g ∘ f) := by
  apply Reading.ext
  · funext
    rw [pull_ball, pull_ball, pull_ball, ← Submodule.comap_comp, gather_gather]
  rfl

@[simp]
lemma pull_id (r : Reading p X) : r.pull id = r := by
  apply Reading.ext
  · funext; rw [pull_ball, gather_id, Submodule.comap_id]
  rfl

lemma pull_digit (k : ℕ) (y : Y → A) (f : X → Y) :
    (digit k y).pull f = digit k (y ∘ f) := by
  unfold digit; apply Reading.ext
  · funext; simp only [pull_ball, ← Submodule.comap_comp, combine_gather]
  rfl

lemma pull_physical (y : Y → unitBall (Cp p)) (f : X → Y) :
    (physical y).pull f = physical (y ∘ f) := by
  unfold physical; apply Reading.ext
  · funext; simp only [pull_ball, ← Submodule.comap_comp, combine_gather, comp_assoc]
  rfl

lemma pull_branch {K : Type} [Field K] (σ : K →+* Cp p) (m)
    (y : Y → AinfOrder p K) (f : X → Y) :
    (branch σ m y).pull f = branch σ m (y ∘ f) := by
  unfold branch; apply Reading.ext
  · funext; simp only [pull_ball, ← Submodule.comap_comp, combine_gather]
  rfl

lemma comap_digit [DecidableEq X] (f : (X → A) →ₗ[A] (Y → A)) (k) (y : Y → A) :
    (digit k y).comap f =
    digit k (fun x => ((combine p y).comp f) (Pi.single x 1)) := by
  unfold digit; apply Reading.ext
  · funext; simp only [comap_ball, ← Submodule.comap_comp, combine_of_linear]
  rfl

lemma valid_digit (k : ℕ) (y : X → A) : (digit k y).Valid where
  model _ := ⟨[⟨k,y⟩], by simp [DigitRow.reading]⟩
  weight_nonneg := Nat.cast_nonneg _
  bound d e := (boxOut_comap_le (combine p y) _ _).trans_eq ((sliceSize_digit p k).out d e)

lemma iInf_mem_map {I J T : Type*} [CompleteLattice T] (L : List I) (f : I → J) (g : J → T) :
    (⨅ j ∈ L.map f, g j) = ⨅ i ∈ L, g (f i) := by
  classical
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons]
    simp only [List.mem_cons, iInf_or, iInf_inf_eq]
    rw [ih]
    simp

lemma Valid.comap {r : Reading p Y} (h : r.Valid) (f : (X → A) →ₗ[A] (Y → A)) :
    (r.comap f).Valid where
  model cap := by
    classical
    obtain ⟨rs, hrs⟩ := h.model cap
    use rs.map fun w => ⟨w.k, fun x => ((combine p w.y).comp f) (Pi.single x 1)⟩
    intro d hd
    rw [comap_ball, hrs d hd]
    rw [iInf_mem_map]
    simp_rw [Submodule.comap_iInf]
    simp only [DigitRow.reading, ← comap_digit, comap_ball]
  weight_nonneg := h.weight_nonneg
  bound d e := (boxOut_comap_le f _ _).trans (h.bound d e)

lemma Valid.pull {r : Reading p Y} (h : r.Valid) (f : X → Y) : (r.pull f).Valid :=
  h.comap _

variable {d e : ℝ} {z : X → AinfC p} {r : Reading p X}

lemma mem_digit : z ∈ (digit k y).ball d ↔ combine p y z ∈ slice p ((p : A)^k) d := Iff.rfl

lemma mem_digit_rat (a : ℚ) : z ∈ (digit k y).ball (a * Real.log p) ↔
    combine p y z ∈ boxRect p k a := by rw [mem_digit, slice_digit]

lemma Valid.anti (h : r.Valid) : Antitone r.ball := by
  intro d e hd
  obtain ⟨_, hr⟩ := h.model e
  rw [hr d hd, hr e le_rfl]
  exact iInf_mono fun _ => iInf_mono fun _ => Submodule.comap_mono (slice_anti _ _ hd)

lemma Valid.ball_top (h : r.Valid) (hd : d ≤ 0) : r.ball d = ⊤ := by
  obtain ⟨_, hr⟩ := h.model d
  rw [hr d le_rfl]
  simp [DigitRow.reading, digit, slice_top p _ hd]

lemma Valid.ball_posPart (h : r.Valid) (d) : r.ball d⁺ = r.ball d := by
  rcases le_total d 0 with hd|hd
  · rw [posPart_eq_zero.mpr hd, h.ball_top le_rfl, h.ball_top hd]
  rw [posPart_eq_self.mpr hd]

lemma digit_bracket {a : ℚ} (ha : 0 ≤ a) :
    boxBracket p a • z ∈ (digit k y).ball d ↔ z ∈ (digit k y).ball (d - a * Real.log p) := by
  rw [mem_digit, mem_digit, map_smul, smul_eq_mul]
  rcases le_total d (a * Real.log p) with h|h
  · rw [slice_top p _ (sub_nonpos.mpr h)]
    refine iff_of_true (slice_anti _ _ h ?_) Submodule.mem_top
    rw [slice_digit]
    exact Ideal.mul_mem_right _ _ (boxRect_bracket p k a)
  rw [mem_slice, mem_slice]
  change (∃ b : ℚ, _ ∧ _ ∈ boxRect p k b) ↔ (∃ b : ℚ, _ ∧ _ ∈ boxRect p k b)
  constructor
  · rintro ⟨b,hb,hz⟩
    have hb' : a ≤ b := Rat.cast_le.mp ((mul_le_mul_iff_left₀ (boxLog_pos p)).mp (h.trans hb))
    refine ⟨b - a, by rw [Rat.cast_sub, sub_mul]; exact sub_le_sub_right hb _,
      (boxRect_mul_bracket_mem p k ha (sub_nonneg.mpr hb') _).mp ?_⟩
    rwa [add_sub_cancel]
  rintro ⟨b,hb,hz⟩
  have hb' : 0 ≤ b := (depth_nonneg p).mp ((sub_nonneg.mpr h).trans hb)
  refine ⟨a+b, ?_, (boxRect_mul_bracket_mem p k ha hb' _).mpr hz⟩
  rw [Rat.cast_add, add_mul]
  exact sub_le_iff_le_add'.mp hb

lemma Valid.bracket (h : r.Valid) {a : ℚ} (ha : 0 ≤ a) :
    boxBracket p a • z ∈ r.ball d ↔ z ∈ r.ball (d - a * Real.log p) := by
  obtain ⟨_, hr⟩ := h.model d
  rw [hr d le_rfl, hr _ (sub_le_self _ ((depth_nonneg p).mpr ha))]
  simp [Submodule.mem_iInf, DigitRow.reading, digit_bracket ha]

def Torsion (p : ℕ) [Fact p.Prime] {T : Type*} [AddCommGroup T] [Module (AinfC p) T]
    (U : Submodule (AinfC p) T) : Prop :=
  ∃ k : ℕ, ∀ z, ((p : AinfC p) ^ k) • z ∈ U

theorem Torsion.inf {T : Type*} [AddCommGroup T] [Module (AinfC p) T]
    {U V : Submodule A T} (hu : Torsion p U) (hv : Torsion p V) :
    Torsion p (U ⊓ V) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  refine ⟨k+l, fun z => ⟨?_,?_⟩⟩
  · rw [pow_add, mul_smul]; exact hk _
  rw [add_comm, pow_add, mul_smul]; exact hl _

theorem torsion_iInf {T : Type*} [AddCommGroup T] [Module (AinfC p) T]
    {ι : Type*} [Finite ι] {U : ι → Submodule A T} (h : ∀ i, Torsion p (U i)) :
    Torsion p (⨅ i, U i) := by
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Torsion p (s.inf U) by
    simpa [Finset.inf_eq_iInf] using this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact ⟨0, by simp⟩
  | insert i s hi ih => rw [Finset.inf_insert]; exact (h i).inf ih

lemma Valid.model' (h : r.Valid) (cap) :
    ∃ (ι : Type) (_ : Finite ι) (k : ι → ℕ) (y : ι → X → A),
      ∀ d ≤ cap, r.ball d = ⨅ i, (digit (k i) (y i)).ball d := by
  obtain ⟨ws,hr⟩ := h.model cap
  classical
  refine ⟨{w // w ∈ ws.toFinset}, ws.toFinset.finite_toSet, fun w => w.val.k, fun w => w.val.y, fun d hd => ?_⟩
  rw [hr d hd, iInf_subtype]
  simp [DigitRow.reading]

lemma Valid.torsion (h : r.Valid) (d) : Torsion p (r.ball d) := by
  obtain ⟨_, _, k, y, hr⟩ := h.model' d
  rw [hr d le_rfl]
  refine torsion_iInf fun i => ⟨k i, fun z => ?_⟩
  rw [mem_digit, map_smul, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (mem_slice_self _ _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading
