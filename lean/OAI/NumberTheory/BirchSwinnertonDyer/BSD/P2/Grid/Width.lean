module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Teich

/-!
# Rational marker widths, valid integral sections and tilts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open SharedCat Ops

variable {K : Type} {pens : K → Pencil}

/-! ## Rational widths -/

section
variable {a : K → ℚ}

lemma Wide.smul {r : ℚ} (ha : Wide a) (hr : 0 < r) : Wide (r • a) :=
  fun k ↦ mul_pos hr (ha k)

variable [DecidableEq K]

def mark (k : K) (d : ℚ) : K → ℚ := Pi.single k d

@[simp] lemma mark_self (k : K) (d) : mark k d k = d := Pi.single_eq_same ..

@[simp] lemma mark_ne {j k : K} (h : j ≠ k) (d) : mark k d j = 0 :=
  Pi.single_eq_of_ne h _

@[simp] lemma mark_zero (k : K) : mark k 0 = 0 := Pi.single_zero _

lemma mark_smul (k : K) (r d : ℚ) : mark k (r*d) = r • mark k d := by
  funext j; by_cases h : j = k <;> simp [h]

lemma mark_add (k : K) (d e) : mark k (d+e) = mark k d + mark k e := Pi.single_add ..

lemma mark_sub (k : K) (d e) : mark k (d-e) = mark k d - mark k e := Pi.single_sub ..

lemma mark_mono (k : K) : Monotone (mark k) := by
  intro d e h j; by_cases g : j = k <;> simp [g,h]

lemma mark_nonneg (k : K) {d : ℚ} (hd : 0 ≤ d) : 0 ≤ mark k d :=
  (mark_zero k).symm.trans_le (mark_mono k hd)

lemma mark_le {k : K} {d} (ha : 0 ≤ a) (hd : d ≤ a k) : mark k d ≤ a := by
  intro j; by_cases h : j = k <;> simp [h,hd]
  exact ha j

lemma sub_mark_nonneg {k : K} {d} (ha : 0 ≤ a) (hd : d ≤ a k) :
    0 ≤ a - mark k d := sub_nonneg.mpr (mark_le ha hd)

variable [Fintype K]

def cross (k : K) (a : K → ℚ) : ℝ :=
  ∏ j ∈ Finset.univ.erase k, max (side a j) 0

lemma cross_nonneg (k : K) (a : K → ℚ) : 0 ≤ cross k a :=
  Finset.prod_nonneg fun _ _ ↦ le_max_right _ _

@[simp] lemma cross_sub (k : K) (d) : cross k (a - mark k d) = cross k a :=
  Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

lemma area_cross (k : K) (ha : 0 ≤ a k) : area a = cross k a * a k := by
  unfold area cross
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), side_apply,
    max_eq_left (Rat.cast_nonneg.mpr ha)]

lemma area_sub {k : K} {d} (hd : d ≤ a k) :
    area (a - mark k d) = cross k a * (a k - (d : ℝ)) := by
  rw [area_cross k (by simp [hd]),cross_sub]
  simp

lemma sum_mark (a : K → ℚ) : ∑ k, mark k (a k) = a := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · exact fun k _ h ↦ mark_ne h.symm _
  · simp

end

def breadth (pens : K → Pencil) (n : K → ℕ) : K → ℚ :=
  fun k ↦ n k * (pens k).deg

section
variable (pens)

@[simp] lemma breadth_zero : breadth pens 0 = 0 := by ext; simp [breadth]

lemma breadth_nonneg (n) : 0 ≤ breadth pens n :=
  fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[simp] lemma breadth_add (m n) :
    breadth pens (m+n) = breadth pens m + breadth pens n := by
  ext; simp [breadth,add_mul]

lemma breadth_injective : Function.Injective (breadth pens) := by
  intro m n h
  ext k
  have : (m k : ℚ) = n k :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (pens k).deg_pos.ne') (congrFun h k)
  exact_mod_cast this

@[simp] lemma breadth_single [DecidableEq K] (k n) :
    breadth pens (Pi.single k n) = mark k (n * (pens k).deg) := by
  ext j; by_cases e : j = k <;> simp [breadth,e]

lemma widths_eq (σ : TSec pens) (r) :
    σ.widths r = side (r • breadth pens σ.weight) := by
  ext; simp [breadth,TSec.widths,TSec.width]

end

/-! ## Valid section arguments (integral and pure of specified breadth) -/

structure Valid (a : K → ℚ) (s : Sec pens) : Prop where
  nonneg : 0 ≤ a
  lift : s ≠ 0 → ∃ σ : TSec pens, breadth pens σ.weight = a ∧ σ.s = s

namespace Valid

variable {a b : K → ℚ} {s t : Sec pens}

lemma zero (ha : 0 ≤ a) : Valid a (0 : Sec pens) :=
  ⟨ha, fun h ↦ (h rfl).elim⟩

lemma of {n} (hp : s.Pure n) (he : s.Entire) : Valid (breadth pens n) s :=
  ⟨breadth_nonneg pens n, fun ne ↦ ⟨⟨s,n,hp,he,ne⟩,rfl,rfl⟩⟩

lemma ofSec (σ : TSec pens) : Valid (breadth pens σ.weight) σ.s :=
  of σ.pure σ.entire

lemma add (hs : Valid a s) (ht : Valid a t) : Valid a (s+t) := by
  obtain rfl|h := eq_or_ne s 0
  · simpa
  obtain rfl|h' := eq_or_ne t 0
  · simpa
  obtain ⟨σ,rfl,rfl⟩ := hs.lift h
  obtain ⟨τ,e,rfl⟩ := ht.lift h'
  exact of (σ.pure.add (breadth_injective pens e ▸ τ.pure)) (σ.entire.add τ.entire)

lemma neg (hs : Valid a s) : Valid a (-s) := by
  obtain rfl|h := eq_or_ne s 0
  · simpa
  obtain ⟨σ,rfl,rfl⟩ := hs.lift h
  exact ofSec (-σ)

lemma sub (hs : Valid a s) (ht : Valid a t) : Valid a (s-t) :=
  sub_eq_add_neg s t ▸ hs.add ht.neg

lemma sum {ι : Type*} {u : Finset ι} {f : ι → Sec pens} (ha : 0 ≤ a)
    (h : ∀ i ∈ u, Valid a (f i)) : Valid a (∑ i ∈ u, f i) :=
  Finset.sum_induction f _ (fun _ _ ↦ add) (zero ha) h

lemma one : Valid 0 (1 : Sec pens) := by
  simpa using ofSec (1 : TSec pens)

lemma X [DecidableEq K] (pens : K → Pencil) (k) :
    Valid (mark k (pens k).deg) (Sec.X pens k) := by
  simpa [TSec.weight_X] using ofSec (TSec.X pens k)

lemma Y [DecidableEq K] (pens : K → Pencil) (k) :
    Valid (mark k (pens k).deg) (Sec.Y pens k) := by
  simpa [TSec.weight_Y] using ofSec (TSec.Y pens k)

variable [Finite K]

lemma scalar (pens : K → Pencil) {x : Qbar} (hx : IsIntegral ℤ x) :
    Valid 0 (algebraMap Qbar (Sec pens) x) := by
  simpa using of (Sec.pure_algebraMap pens x) (Sec.entire_algebraMap pens hx)

lemma mul (hs : Valid a s) (ht : Valid b t) : Valid (a+b) (s*t) := by
  refine ⟨add_nonneg hs.nonneg ht.nonneg, fun h ↦ ?_⟩
  obtain ⟨σ,rfl,rfl⟩ := hs.lift (left_ne_zero_of_mul h)
  obtain ⟨τ,rfl,rfl⟩ := ht.lift (right_ne_zero_of_mul h)
  exact ⟨σ*τ,by simp,rfl⟩

lemma pow (hs : Valid a s) (n : ℕ) : Valid ((n : ℚ) • a) (s^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul,pow_succ]
    exact ih.mul hs

lemma prod {ι : Type*} {u : Finset ι} {f : ι → Sec pens} {a : ι → K → ℚ}
    (h : ∀ i ∈ u, Valid (a i) (f i)) :
    Valid (∑ i ∈ u, a i) (∏ i ∈ u, f i) := by
  classical induction u using Finset.induction_on with
  | empty => simpa using one
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj ↦ h j (by simp [hj])))

end Valid

/-! ## Tilts -/

abbrev Weight := Set.Ioo (0:ℝ) 1

def Tilt (K : Type) := {β : K → ℝ // 0 ≤ β}

namespace Tilt

variable {K : Type}

instance : CoeFun (Tilt K) (fun _ ↦ K → ℝ) := ⟨Subtype.val⟩

lemma nonneg (β : Tilt K) (k) : 0 ≤ β k := β.2 k

variable [Fintype K] (β : Tilt K) {a b : K → ℚ}

def cap (a : K → ℚ) : ℝ := ∑ k, β k * a k

@[simp] lemma cap_zero : β.cap 0 = 0 := by simp [cap]

lemma cap_add (a b) : β.cap (a+b) = β.cap a + β.cap b := by
  simp [cap,mul_add,Finset.sum_add_distrib]

lemma cap_sub (a b) : β.cap (a-b) = β.cap a - β.cap b := by
  simp [cap,mul_sub,Finset.sum_sub_distrib]

lemma cap_smul (r : ℚ) (a) : β.cap (r • a) = r * β.cap a := by
  simp [cap,Finset.mul_sum,mul_left_comm]

lemma cap_mono (h : a ≤ b) : β.cap a ≤ β.cap b :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (h k)) (β.nonneg k)

lemma cap_nonneg (ha : 0 ≤ a) : 0 ≤ β.cap a := β.cap_zero ▸ β.cap_mono ha

lemma cap_le {β γ : Tilt K} (h : ∀ k, β k ≤ γ k) (ha : 0 ≤ a) : β.cap a ≤ γ.cap a :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h k) (Rat.cast_nonneg.mpr (ha k))

lemma cap_diff {β γ : Tilt K} (h : ∀ k, β k ≤ γ k) (hle : a ≤ b) :
    γ.cap a - β.cap a ≤ γ.cap b - β.cap b := by
  have e := cap_le h (sub_nonneg.mpr hle)
  rw [cap_sub,cap_sub] at e; linarith

variable [DecidableEq K]

@[simp] lemma cap_mark (k : K) (d) : β.cap (mark k d) = β k * d := by
  rw [cap,Finset.sum_eq_single k] <;> simp +contextual

section Single
omit [Fintype K]

def single (k : K) (w : Set.Ioo (0:ℝ) 1) : Tilt K :=
  ⟨Pi.single k w.val,fun j ↦ by
    by_cases h : j = k
    · simpa [h] using w.property.1.le
    · simp [h]⟩

@[simp] lemma single_self (k : K) (w) : single k w k = w.val :=
  Pi.single_eq_same ..

@[simp] lemma single_ne {k j : K} (h : j ≠ k) (w) : single k w j = 0 :=
  Pi.single_eq_of_ne h _

end Single

@[simp] lemma single_cap (k : K) (w) (a) : (single k w).cap a = w.val * a k := by
  rw [cap,Finset.sum_eq_single k] <;> simp +contextual

end Tilt

namespace Tilt

instance : Zero (Tilt K) := ⟨⟨0,le_rfl⟩⟩

@[simp] lemma zero_apply (k : K) : (0 : Tilt K) k = 0 := rfl

def Small (β : Tilt K) := ∀ k, β k < 1

def Positive (β : Tilt K) := ∀ k, 0 < β k

lemma small_zero : (0 : Tilt K).Small := fun _ ↦ zero_lt_one

lemma small_single [DecidableEq K] (k : K) (w) : (single k w).Small := by
  intro j; by_cases e : j = k
  · simpa [e] using w.property.2
  · simp [e]

variable [Fintype K] (β : Tilt K)

@[simp] lemma zero_cap (a : K → ℚ) : (0 : Tilt K).cap a = 0 := by simp [cap]

def dot (α : K → ℕ) := ∑ k, β k * α k

@[simp] lemma dot_zero : β.dot 0 = 0 := by simp [dot]

@[simp] lemma zero_dot (α : K → ℕ) : (0 : Tilt K).dot α = 0 := by simp [dot]

@[simp] lemma dot_add (α α') : β.dot (α+α') = β.dot α + β.dot α' := by
  simp [dot,mul_add,Finset.sum_add_distrib]

lemma dot_nonneg (α) : 0 ≤ β.dot α :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (β.nonneg k) (Nat.cast_nonneg _)

lemma dot_le {β γ : Tilt K} (h : ∀ k, β k ≤ γ k) (α) :
    β.dot α ≤ γ.dot α :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h k) (Nat.cast_nonneg _)

@[simp] lemma single_dot [DecidableEq K] (k : K) (w α) :
    (single k w).dot α = w.val * α k := by
  rw [dot,Finset.sum_eq_single k] <;> simp +contextual

@[simp] lemma dot_single [DecidableEq K] (k : K) (n) :
    β.dot (Pi.single k n) = β k * n := by
  rw [dot,Finset.sum_eq_single k] <;> simp +contextual

@[simp] lemma dot_nsmul (n : ℕ) (α) : β.dot (n • α) = n * β.dot α := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, dot_add, ih, Nat.cast_succ, add_mul, one_mul]

open Filter Topology

lemma perturb {β : Tilt K} (hb : β.Small) (α : K → ℕ) {x z : ℝ}
    (h : ∀ γ : Tilt K, γ.Positive → γ.Small → (∀ k, β k ≤ γ k) →
      x ≤ Real.exp (γ.dot α - z)) :
    x ≤ Real.exp (β.dot α - z) := by
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, t < 1 - β k :=
    eventually_all.mpr fun k ↦ eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr (hb k)))
  let f (t : ℝ) := Real.exp ((∑ k, (β k + t) * α k) - z)
  suffices x ≤ f 0 from by simpa [f,dot]
  refine ge_of_tendsto ((show Continuous f by fun_prop).continuousWithinAt
    (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [ev, self_mem_nhdsWithin] with t ht ht'
  exact h ⟨_, fun k ↦ add_nonneg (β.nonneg k) ht'.le⟩
    (fun k ↦ add_pos_of_nonneg_of_pos (β.nonneg k) ht')
    (fun k ↦ (lt_sub_iff_add_lt').mp (ht k))
    (fun _ ↦ le_add_of_nonneg_right ht'.le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Tilt
