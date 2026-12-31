module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Normal forms in the localized Weyl algebra

Basic data for Cf3.1. The first of the three tape coordinates (index 0) is
longitudinal; negative powers of the corresponding derivative are allowed.
Use total degree (absolute value on integer exponents) rather than max degree
for the finite boxes. `gain` is **minus** the rate index ν.

A word operator `WOp m n` records a finite family of constant real
matrix coefficients (output `m`, input `n`) in this normal basis. Use
coefficient sup norm; work mainly in fixed boxes where all linear maps
are continuous. Later files develop the action and multiplication.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false
@[expose] public section
noncomputable section

@[ext] structure Mono where
  p : Fin 3 → ℕ
  d : Fin 3 → ℤ
  valid (i : Fin 3) : i ≠ 0 → 0 ≤ d i
deriving DecidableEq

namespace Mono

instance : Zero Mono := ⟨⟨0, 0, fun _ _ => le_rfl⟩⟩
instance : Add Mono := ⟨fun r s => ⟨r.p + s.p, r.d + s.d,
  fun i h => add_nonneg (r.valid i h) (s.valid i h)⟩⟩

@[simp] theorem p_zero : (0 : Mono).p = 0 := rfl
@[simp] theorem d_zero : (0 : Mono).d = 0 := rfl
@[simp] theorem p_add (r s : Mono) : (r + s).p = r.p + s.p := rfl
@[simp] theorem d_add (r s : Mono) : (r + s).d = r.d + s.d := rfl

instance : Inhabited Mono := ⟨0⟩
instance : SMul ℕ Mono := ⟨fun n r => ⟨n • r.p, n • r.d,
  fun i h => nsmul_nonneg (r.valid i h) n⟩⟩

theorem injPD : Function.Injective (fun r : Mono => (r.p, r.d)) :=
  fun _ _ h => Mono.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

instance : AddCancelCommMonoid Mono :=
  injPD.addCancelCommMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

def poly (u : Fin 3 → ℕ) : Mono := ⟨u, 0, fun _ _ => le_rfl⟩

def X (i : Fin 3) : Mono := poly (Pi.single i 1)

def D (i : Fin 3) : Mono :=
  ⟨0, Pi.single i 1, by simp [Pi.single_apply]; intros; split <;> simp⟩

/-- Pure longitudinal derivative (negative: primitive). -/
def long (z : ℤ) : Mono :=
  ⟨0, Pi.single 0 z, fun i h => by simp [h]⟩

@[simp] theorem p_poly (u) : (poly u).p = u := rfl
@[simp] theorem d_poly (u) : (poly u).d = 0 := rfl
@[simp] theorem p_X (i) : (X i).p = Pi.single i 1 := rfl
@[simp] theorem d_X (i) : (X i).d = 0 := rfl
@[simp] theorem p_D (i) : (D i).p = 0 := rfl
@[simp] theorem d_D (i) : (D i).d = Pi.single i 1 := rfl
@[simp] theorem p_long (z) : (long z).p = 0 := rfl
@[simp] theorem d_long (z) : (long z).d = Pi.single 0 z := rfl

@[simp] theorem long_zero : long 0 = 0 := by ext <;> simp
theorem long_add (z z' : ℤ) : long (z + z') = long z + long z' := by
  apply Mono.ext <;> simp [Pi.single_add]
theorem long_one : long 1 = D 0 := rfl

def depth (r : Mono) : ℕ := (∑ i, r.p i) + ∑ i, (r.d i).natAbs

theorem p_le (r : Mono) (i) : r.p i ≤ r.depth :=
  (Finset.single_le_sum (f := r.p) (by intros; omega) (Finset.mem_univ i)).trans (Nat.le_add_right ..)

theorem d_le (r : Mono) (i) : (r.d i).natAbs ≤ r.depth :=
  (Finset.single_le_sum (f := fun i => (r.d i).natAbs) (by intros; omega)
    (Finset.mem_univ i)).trans (Nat.le_add_left ..)

@[simp] theorem depth_zero : depth 0 = 0 := by simp [depth]

theorem depth_zero_iff (r : Mono) : r.depth = 0 ↔ r = 0 := by
  refine ⟨fun h => Mono.ext (funext fun i => ?_) (funext fun i => ?_), by rintro rfl; exact depth_zero⟩
  · simpa [h] using r.p_le i
  · simpa [h] using r.d_le i

theorem depth_add_le (r s : Mono) : (r + s).depth ≤ r.depth + s.depth := by
  unfold depth
  rw [add_add_add_comm (∑ i, r.p i)]
  apply add_le_add
  · rw [← Finset.sum_add_distrib]; exact le_rfl
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    exact fun i _ => Int.natAbs_add_le (r.d i) (s.d i)

theorem depth_add_X (r : Mono) (i) : (r + X i).depth = r.depth + 1 := by
  simp [depth, Finset.sum_add_distrib, Pi.single_apply]
  omega

@[simp] theorem depth_X (i) : (X i).depth = 1 := by simpa using depth_add_X 0 i
@[simp] theorem depth_D (i) : (D i).depth = 1 := by
  simp [depth, Pi.single_apply, apply_ite Int.natAbs]
@[simp] theorem depth_long (z) : (long z).depth = z.natAbs := by
  simp [depth, Pi.single_apply, apply_ite Int.natAbs]

theorem finite_box (N : ℕ) : Set.Finite {r : Mono | r.depth ≤ N} := by
  have hp := Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc 0 N)
  have hd := Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-(N : ℤ)) N)
  refine ((hp.prod hd).preimage injPD.injOn).subset fun r h =>
    ⟨fun i => ⟨Nat.zero_le _, (r.p_le i).trans h⟩, fun i => ?_⟩
  have := (r.d_le i).trans h
  change -(N : ℤ) ≤ r.d i ∧ r.d i ≤ N
  omega

def box (N : ℕ) : Finset Mono := (finite_box N).toFinset

@[simp] theorem mem_box {N : ℕ} {r : Mono} : r ∈ box N ↔ r.depth ≤ N := by simp [box]

def order (r : Mono) : ℤ := ∑ i, r.d i

@[simp] theorem order_add (r s : Mono) : (r + s).order = r.order + s.order := by
  simp [order, Finset.sum_add_distrib]

def gain (a : V 3) (r : Mono) : ℝ := ∑ i, (r.p i - (r.d i : ℝ)) * a i

@[simp] theorem gain_zero (a) : gain a 0 = 0 := by simp [gain]
@[simp] theorem gain_X (a i) : gain a (X i) = a i := by
  simp [gain, Pi.single_apply]

@[simp] theorem gain_D (a i) : gain a (D i) = -a i := by
  simp [gain, Pi.single_apply]
@[simp] theorem gain_long (a z) : gain a (long z) = -(z : ℝ) * a 0 := by
  simp [gain, Pi.single_apply]
@[simp] theorem gain_add (a) (r s : Mono) : gain a (r + s) = r.gain a + s.gain a := by
  simp [gain, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intros; ring
@[simp] theorem zero_gain (r : Mono) : r.gain 0 = 0 := by simp [gain]
@[simp] theorem add_gain (r : Mono) (a b : V 3) : r.gain (a + b) = r.gain a + r.gain b := by
  simp [gain, mul_add, Finset.sum_add_distrib]
@[simp] theorem neg_gain (r : Mono) (a : V 3) : r.gain (-a) = -r.gain a := by
  simp [gain, Finset.sum_neg_distrib]
@[simp] theorem smul_gain (r : Mono) (c : ℝ) (a : V 3) : r.gain (c • a) = c * r.gain a := by
  simp [gain, mul_left_comm _ c, Finset.mul_sum]

end Mono

def WOp (m n : Type) := Mono →₀ Matrix m n ℝ

namespace WOp
variable {l m n : Type} {ι : Type*}

instance : AddCommGroup (WOp m n) := inferInstanceAs (AddCommGroup (Mono →₀ Matrix m n ℝ))
instance : Module ℝ (WOp m n) := inferInstanceAs (Module ℝ (Mono →₀ Matrix m n ℝ))

def finsupp (W : WOp m n) : Mono →₀ Matrix m n ℝ := W
def coeff (W : WOp m n) : Mono → Matrix m n ℝ := W.finsupp

@[ext] theorem ext {W U : WOp m n} (h : ∀ r, W.coeff r = U.coeff r) : W = U :=
  Finsupp.ext h

variable (W U : WOp m n) (r : Mono)

@[simp] theorem coeff_zero : (0 : WOp m n).coeff r = 0 := rfl
@[simp] theorem coeff_add : (W + U).coeff r = W.coeff r + U.coeff r := rfl
@[simp] theorem coeff_neg : (-W).coeff r = -W.coeff r := rfl
@[simp] theorem coeff_sub : (W - U).coeff r = W.coeff r - U.coeff r := rfl
@[simp] theorem coeff_smul (c : ℝ) : (c • W).coeff r = c • W.coeff r := rfl

def coeffₗ : WOp m n →ₗ[ℝ] Matrix m n ℝ where
  toFun W := W.coeff r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeffₗ_apply : coeffₗ r W = W.coeff r := rfl

@[simp] theorem coeff_sum (s : Finset ι) (f : ι → WOp m n) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r :=
  map_sum (coeffₗ r) f s

def support : Finset Mono := W.finsupp.support

variable {W U r}

@[simp] theorem mem_support : r ∈ W.support ↔ W.coeff r ≠ 0 := Finsupp.mem_support_iff

def single (r : Mono) (A : Matrix m n ℝ) : WOp m n := Finsupp.single r A

@[simp] theorem coeff_single (r s : Mono) (A : Matrix m n ℝ) :
    (single s A).coeff r = if s = r then A else 0 :=
  Finsupp.single_apply

def singleₗ (r : Mono) : Matrix m n ℝ →ₗ[ℝ] WOp m n := Finsupp.lsingle r
@[simp] theorem singleₗ_apply (r : Mono) (A : Matrix m n ℝ) : singleₗ r A = single r A := rfl

@[simp] theorem single_zero (r : Mono) : single r 0 = (0 : WOp m n) :=
  map_zero (singleₗ r)

theorem sum_single (W : WOp m n) (s : Finset Mono) (h : W.support ⊆ s) :
    ∑ r ∈ s, single r (W.coeff r) = W := by
  ext r : 1
  simp only [coeff_sum, coeff_single, Finset.sum_ite_eq']
  split
  · rfl
  · exact (not_not.mp (mt (fun hn => h (mem_support.mpr hn)) ‹_›)).symm

theorem sum_support (W : WOp m n) :
    ∑ r ∈ W.support, single r (W.coeff r) = W := W.sum_single _ (fun _ => id)

section
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

def lsum (f : Mono → Matrix m n ℝ →ₗ[ℝ] E) : WOp m n →ₗ[ℝ] E := Finsupp.lsum ℝ f

@[simp] theorem lsum_single (f : Mono → Matrix m n ℝ →ₗ[ℝ] E) (r : Mono) (A) :
    lsum f (single r A) = f r A := Finsupp.lsum_single ℝ f r A
end

@[elab_as_elim] theorem induction {P : WOp m n → Prop} (W : WOp m n)
    (zero : P 0) (add : ∀ W U, P W → P U → P (W + U))
    (single : ∀ r A, P (single r A)) : P W :=
  Finsupp.induction_linear (motive := P) W zero add single

/-! ### Support restrictions -/

def On (P : Mono → Prop) (W : WOp m n) := ∀ r, W.coeff r ≠ 0 → P r

variable {P Q : Mono → Prop}

theorem on_iff : W.On P ↔ ∀ r, ¬ P r → W.coeff r = 0 :=
  forall_congr' fun _ => not_imp_comm

theorem On.eq_zero (h : W.On P) (hr : ¬ P r) : W.coeff r = 0 := on_iff.mp h r hr

theorem On.mono (h : W.On P) (hp : ∀ r, P r → Q r) : W.On Q :=
  fun r hr => hp r (h r hr)

theorem On.and (h : W.On P) (g : W.On Q) : W.On (fun r => P r ∧ Q r) :=
  fun r hr => ⟨h r hr, g r hr⟩

@[simp] theorem on_zero : (0 : WOp m n).On P := on_iff.mpr fun _ _ => rfl

theorem On.add (h : W.On P) (g : U.On P) : (W + U).On P :=
  on_iff.mpr fun _ hr => by rw [coeff_add, h.eq_zero hr, g.eq_zero hr, add_zero]

theorem On.smul (h : W.On P) (c : ℝ) : (c • W).On P :=
  on_iff.mpr fun _ hr => by rw [coeff_smul, h.eq_zero hr, smul_zero]

def space (m n) (P : Mono → Prop) : Submodule ℝ (WOp m n) where
  carrier := {W | W.On P}
  zero_mem' := on_zero
  add_mem' := On.add
  smul_mem' c _ h := On.smul h c

@[simp] theorem mem_space : W ∈ space m n P ↔ W.On P := Iff.rfl

theorem On.neg (h : W.On P) : (-W).On P := (space m n P).neg_mem h

theorem On.sub (h : W.On P) (g : U.On P) : (W - U).On P := (space m n P).sub_mem h g

theorem on_sum {s : Finset ι} {f : ι → WOp m n} (h : ∀ i ∈ s, (f i).On P) :
    (∑ i ∈ s, f i).On P := (space m n P).sum_mem h

theorem on_single {A : Matrix m n ℝ} (hr : P r) : (single r A).On P :=
  on_iff.mpr fun s hs => by
    have h : r ≠ s := by rintro rfl; exact hs hr
    rw [coeff_single, ite_eq_right h]

def depth (W : WOp m n) : ℕ := W.support.sup Mono.depth

variable {N : ℕ}

theorem depth_le : W.depth ≤ N ↔ W.On (fun r => r.depth ≤ N) := by
  simp [depth, On, Finset.sup_le_iff]

theorem le_depth (hr : W.coeff r ≠ 0) : r.depth ≤ W.depth :=
  depth_le.mp le_rfl r hr

@[simp] theorem depth_zero : (0 : WOp m n).depth = 0 := Nat.eq_zero_of_le_zero (depth_le.mpr on_zero)

theorem depth_add_le (h : W.depth ≤ N) (g : U.depth ≤ N) : (W + U).depth ≤ N :=
  depth_le.mpr ((depth_le.mp h).add (depth_le.mp g))

theorem depth_sub_le (h : W.depth ≤ N) (g : U.depth ≤ N) : (W - U).depth ≤ N :=
  depth_le.mpr ((depth_le.mp h).sub (depth_le.mp g))

@[simp] theorem depth_neg (W : WOp m n) : (-W).depth = W.depth := by
  have h (U : WOp m n) : (-U).depth ≤ U.depth := depth_le.mpr (depth_le.mp le_rfl).neg
  exact (h W).antisymm (by simpa using h (-W))

theorem depth_smul (W : WOp m n) (c : ℝ) : (c • W).depth ≤ W.depth :=
  depth_le.mpr ((depth_le.mp le_rfl).smul c)

theorem depth_sum_le {s : Finset ι} {f : ι → WOp m n} (h : ∀ i ∈ s, (f i).depth ≤ N) :
    (∑ i ∈ s, f i).depth ≤ N :=
  depth_le.mpr <| on_sum fun i hi => depth_le.mp (h i hi)

theorem depth_single (r) (A : Matrix m n ℝ) : (single r A).depth ≤ r.depth :=
  depth_le.mpr <| on_single le_rfl

theorem sum_box (h : W.depth ≤ N) :
    ∑ r ∈ Mono.box N, single r (W.coeff r) = W :=
  W.sum_single _ fun _ hr => Mono.mem_box.mpr ((le_depth (mem_support.mp hr)).trans h)

/-- Linear induction inside any prescribed support. -/
theorem On.induction (h : W.On P) {M : WOp m n → Prop}
    (zero : M 0)
    (add : ∀ A B : WOp m n, A.On P → B.On P → M A → M B → M (A + B))
    (single : ∀ r, P r → ∀ a, M (single r a)) : M W := by
  rw [← W.sum_support]
  refine (Finset.sum_induction _ (fun A => A.On P ∧ M A)
    (fun A B ha hb => ⟨ha.1.add hb.1, add A B ha.1 hb.1 ha.2 hb.2⟩)
    ⟨on_zero, zero⟩ ?_).2
  intro r hr
  have hp := h r (mem_support.mp hr)
  exact ⟨on_single hp, single r hp _⟩

section map
variable {k : Type}
variable (f : Mono → Matrix m n ℝ →ₗ[ℝ] Matrix k l ℝ)

def map : WOp m n →ₗ[ℝ] WOp k l := lsum fun r => (singleₗ r).comp (f r)

@[simp] theorem map_single (r A) : map f (single r A) = single r (f r A) := by simp [map]

@[simp] theorem coeff_map (W : WOp m n) (r) :
    (map f W).coeff r = f r (W.coeff r) := by
  induction W using WOp.induction with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single s A =>
    obtain rfl | h := eq_or_ne s r
    · simp
    · simp [h]

theorem On.map (h : W.On P) : (map f W).On P :=
  on_iff.mpr fun _ hr => by rw [coeff_map, h.eq_zero hr, map_zero]

theorem depth_map (W : WOp m n) : (map f W).depth ≤ W.depth :=
  depth_le.mpr ((depth_le.mp le_rfl).map f)

end map

open Classical in
def cut (P : Mono → Prop) : WOp m n →ₗ[ℝ] WOp m n :=
  map fun r => if P r then LinearMap.id else 0

@[simp] theorem coeff_cut (P : Mono → Prop) (W : WOp m n) (r) [Decidable (P r)] :
    (cut P W).coeff r = if P r then W.coeff r else 0 := by
  by_cases h : P r <;> simp [cut, h]

theorem on_cut (P : Mono → Prop) (W : WOp m n) : (cut P W).On P := by
  classical
  exact on_iff.mpr fun r hr => by rw [coeff_cut, ite_eq_right hr]

theorem On.cut_eq (h : W.On P) : cut P W = W := by
  classical
  ext r : 1
  rw [coeff_cut]
  split
  · rfl
  · exact (h.eq_zero ‹_›).symm

theorem On.cut (Q : Mono → Prop) (h : W.On P) : (cut Q W).On P := h.map _

theorem depth_cut (P : Mono → Prop) (W : WOp m n) : (cut P W).depth ≤ W.depth :=
  depth_map _ W

def box (m n) (N : ℕ) : Submodule ℝ (WOp m n) := space m n fun r => r.depth ≤ N

@[simp] theorem mem_box : W ∈ box m n N ↔ W.depth ≤ N := depth_le.symm

theorem finite_space [Finite m] [Finite n] (h : Set.Finite {r | P r}) :
    FiniteDimensional ℝ (space m n P) := by
  have : Finite {r | P r} := h
  let f : space m n P →ₗ[ℝ] ({r | P r} → Matrix m n ℝ) :=
    .pi fun r => (coeffₗ r).comp (space m n P).subtype
  apply FiniteDimensional.of_injective f
  intro A B he
  apply Subtype.ext
  apply WOp.ext
  intro r
  by_cases hp : P r
  · exact congrFun he ⟨r, hp⟩
  · rw [(mem_space.mp A.2).eq_zero hp, (mem_space.mp B.2).eq_zero hp]

instance [Finite m] [Finite n] : FiniteDimensional ℝ (box m n N) :=
  finite_space (Mono.finite_box N)

/-! ### Sup norm -/

open scoped Matrix.Norms.Elementwise

section norm
variable [Fintype m] [Fintype n]

theorem le_iSup_coeff (W : WOp m n) (r : Mono) :
    ‖W.coeff r‖ ≤ ⨆ s, ‖W.coeff s‖ := by
  apply le_ciSup (f := fun s => ‖W.coeff s‖) _ r
  refine ((W.support.finite_toSet.image (fun s => ‖W.coeff s‖)).insert 0).bddAbove.mono ?_
  rintro _ ⟨s, rfl⟩
  by_cases h : W.coeff s = 0
  · left; simp [h]
  · right; exact ⟨s, mem_support.mpr h, rfl⟩

def coeffNorm : AddGroupNorm (WOp m n) where
  toFun W := ⨆ r, ‖W.coeff r‖
  map_zero' := by simp
  add_le' W U := ciSup_le fun r => by
    rw [coeff_add]
    exact (norm_add_le ..).trans <| add_le_add (le_iSup_coeff _ _) (le_iSup_coeff _ _)
  neg' W := by simp
  eq_zero_of_map_eq_zero' W h := WOp.ext fun r =>
    norm_le_zero_iff.mp ((W.le_iSup_coeff r).trans h.le)

instance : NormedAddCommGroup (WOp m n) := coeffNorm.toNormedAddCommGroup

theorem norm_coeff_le (W : WOp m n) (r) : ‖W.coeff r‖ ≤ ‖W‖ := W.le_iSup_coeff r

theorem norm_le {c} : ‖W‖ ≤ c ↔ ∀ r, ‖W.coeff r‖ ≤ c :=
  ⟨fun h r => (W.norm_coeff_le r).trans h, fun h => ciSup_le h⟩

@[simp] theorem norm_single (r) (A : Matrix m n ℝ) : ‖single r A‖ = ‖A‖ := by
  refine le_antisymm (norm_le.mpr fun s => ?_) (by simpa using (single r A).norm_coeff_le r)
  rw [coeff_single]
  split <;> simp

instance : NormedSpace ℝ (WOp m n) where
  norm_smul_le c W := norm_le.mpr fun r => by
    rw [coeff_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (W.norm_coeff_le r) (norm_nonneg _)

theorem norm_cut (P : Mono → Prop) (W : WOp m n) : ‖cut P W‖ ≤ ‖W‖ := by
  classical
  refine norm_le.mpr fun r => ?_
  rw [coeff_cut]
  split
  · exact W.norm_coeff_le r
  · simp

def coeffL (r : Mono) : WOp m n →L[ℝ] Matrix m n ℝ :=
  (coeffₗ r).mkContinuous 1 (fun W => by rw [one_mul]; exact W.norm_coeff_le r)

def singleL (r : Mono) : Matrix m n ℝ →L[ℝ] WOp m n :=
  (singleₗ r).mkContinuous 1 (by simp)

def cutL (P : Mono → Prop) : WOp m n →L[ℝ] WOp m n :=
  (cut P).mkContinuous 1 (fun W => by rw [one_mul]; exact norm_cut P W)

@[simp] theorem coeffL_apply (r) (W : WOp m n) : coeffL r W = W.coeff r := rfl
@[simp] theorem singleL_apply (r) (A : Matrix m n ℝ) : singleL r A = single r A := rfl
@[simp] theorem cutL_apply (P : Mono → Prop) (W : WOp m n) : cutL P W = cut P W := rfl

theorem closed_on (P : Mono → Prop) : IsClosed {W : WOp m n | W.On P} := by
  have he : {W : WOp m n | cutL P W = id W} = {W | W.On P} := by
    refine Set.ext fun W => ?_
    change cut P W = W ↔ W.On P
    exact ⟨fun h => by rw [← h]; exact on_cut P W, On.cut_eq⟩
  rw [← he]
  exact isClosed_eq (cutL P).continuous continuous_id

def boxProj (N) : WOp m n →L[ℝ] box m n N :=
  (cutL (fun r => r.depth ≤ N)).codRestrict _ (on_cut _)

theorem boxProj_eq (h : W.depth ≤ N) : (boxProj N W : WOp m n) = W :=
  (depth_le.mp h).cut_eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous representative on a fixed box. -/
def boxL (N : ℕ) : (WOp m n →ₗ[ℝ] E) →ₗ[ℝ] (WOp m n →L[ℝ] E) where
  toFun f :=
    (LinearMap.toContinuousLinearMap (f.comp (box m n N).subtype)).comp (boxProj N)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boxL_eq (f : WOp m n →ₗ[ℝ] E) (h : W.depth ≤ N) :
    boxL N f W = f W := congrArg f (boxProj_eq h)

end norm

end WOp

/-! ### Further multi-index bookkeeping -/

abbrev Multi := Fin 3 → ℕ

namespace Multi

def size (u : Multi) : ℕ := ∑ i, u i

@[simp] theorem size_zero : size 0 = 0 := by simp [size]
@[simp] theorem size_add (u v : Multi) : size (u + v) = size u + size v := by
  simp [size, Finset.sum_add_distrib]
@[simp] theorem size_single (i : Fin 3) (n : ℕ) : size (Pi.single i n) = n := by
  simp [size, Pi.single_apply]

@[elab_as_elim] theorem induction {P : Multi → Prop} (u : Multi)
    (zero : P 0) (step : ∀ (v : Multi) (i : Fin 3), P v → P (v + Pi.single i 1)) : P u := by
  induction u using (measure size).wf.induction with
  | h u ih =>
    by_cases he : ∀ i, u i = 0
    · rw [show u = 0 from funext he]
      exact zero
    push Not at he
    obtain ⟨i, hi⟩ := he
    let v : Multi := u - Pi.single i 1
    have hv : v + Pi.single i 1 = u := by
      funext j
      obtain rfl | hne := eq_or_ne j i
      · simp [v]; omega
      · simp [v, hne]
    have hlt : size v < size u := by rw [← hv]; simp
    rw [← hv]
    exact step v i (ih v hlt)

end Multi

namespace Mono

def deriv (v : Multi) : Mono := ⟨0, fun i => v i, fun _ _ => Int.natCast_nonneg ..⟩
@[simp] theorem p_deriv (v) : (deriv v).p = 0 := rfl
@[simp] theorem d_deriv (v i) : (deriv v).d i = v i := rfl

@[simp] theorem depth_poly (u : Multi) : (poly u).depth = u.size := by simp [depth, Multi.size]
@[simp] theorem depth_deriv (v : Multi) : (deriv v).depth = v.size := by simp [depth, Multi.size]

variable {r s t u : Mono} {N M : ℕ}

/-- Support rule for normal composition: contractions remove a power and a
derivative in the same variable. All powers removed come from the right factor. -/
def Compose (r s u : Mono) :=
  ∀ i, r.p i ≤ u.p i ∧ u.p i ≤ r.p i + s.p i ∧
    u.p i - u.d i = r.p i - r.d i + (s.p i - s.d i)

theorem compose_add (r s : Mono) : r.Compose s (r + s) := by
  simp [Compose]
  intros; omega

theorem Compose.depth_le (h : r.Compose s u) : u.depth ≤ r.depth + s.depth := by
  simp only [depth, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  specialize h i
  omega

theorem Compose.gain_eq (h : r.Compose s u) (a) :
    u.gain a = r.gain a + s.gain a := by
  rw [gain, gain, gain, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul]
  congr 1
  exact_mod_cast (h i).2.2

theorem Compose.order_le (h : r.Compose s u) : u.order ≤ r.order + s.order := by
  rw [order, order, order, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  specialize h i; omega

theorem Compose.trans {v : Mono} (h : r.Compose s u) (g : u.Compose t v) :
    r.Compose (t + s) v := by
  intro i
  specialize h i; specialize g i
  simp only [p_add, d_add, Pi.add_apply]
  omega

/-- Lower one derivative exponent, if possible (angular zero stays zero). -/
def lower (r : Mono) (i : Fin 3) : Mono where
  p := r.p
  d := if i ≠ 0 ∧ r.d i = 0 then r.d else r.d - Pi.single i 1
  valid j hj := by
    have := r.valid j hj
    split
    · exact this
    · obtain rfl | hne := eq_or_ne j i
      · simp; omega
      · simpa [hne] using this

@[simp] theorem p_lower (r i) : (lower r i).p = r.p := rfl

theorem d_lower {i} (h : i = 0 ∨ r.d i ≠ 0) : (r.lower i).d = r.d - Pi.single i 1 :=
  ite_eq_right (fun ⟨h₁, h₂⟩ => (h.resolve_left h₁) h₂)

theorem compose_lower {i} (h : i = 0 ∨ r.d i ≠ 0) :
    r.Compose (X i) (r.lower i) := by
  simp [Compose, d_lower h, Pi.single_apply]
  intros; omega

/-- Minimum number of moments needed to interpret this monomial. -/
def need (r : Mono) : ℕ := (-r.d 0).toNat

def shift (r : Mono) (N : ℕ) : Multi :=
  fun i => (r.d i + if i = 0 then (N : ℤ) else 0).toNat

theorem need_le : r.need ≤ N ↔ -r.d 0 ≤ N := by unfold need; omega

theorem need_size_le (r : Mono) : r.need + Multi.size r.p ≤ r.depth := by
  rw [add_comm]
  apply Nat.add_le_add_left
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (r.d i).natAbs)
    (by intros; omega) (Finset.mem_univ 0))
  unfold need; omega

theorem need_depth (r : Mono) : r.need ≤ r.depth :=
  (Nat.le_add_right ..).trans r.need_size_le

theorem shift_cast (h : r.need ≤ N) (i) :
    (r.shift N i : ℤ) = r.d i + if i = 0 then (N : ℤ) else 0 := by
  apply Int.toNat_of_nonneg
  split
  · subst i
    rw [need_le] at h
    omega
  · rw [add_zero]; exact r.valid i ‹_›

theorem shift_more (h : r.need ≤ N) (M : ℕ) :
    r.shift (N + M) = r.shift N + Pi.single 0 M := by
  funext i
  apply Int.ofNat_inj.mp
  have h' := h.trans (Nat.le_add_right N M)
  rw [Pi.add_apply, Nat.cast_add, shift_cast h, shift_cast h', Pi.single_apply]
  split <;> omega

theorem need_add (r s : Mono) : (r + s).need ≤ r.need + s.need := by
  simp only [need, d_add, Pi.add_apply]
  omega

theorem shift_add (hr : r.need ≤ N) (hs : s.need ≤ M) :
    (r + s).shift (N + M) = r.shift N + s.shift M := by
  funext i
  apply Int.ofNat_inj.mp
  rw [Pi.add_apply, Nat.cast_add, shift_cast hr, shift_cast hs,
    shift_cast ((r.need_add s).trans (Nat.add_le_add hr hs)), d_add, Pi.add_apply]
  split <;> omega

end Mono

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
