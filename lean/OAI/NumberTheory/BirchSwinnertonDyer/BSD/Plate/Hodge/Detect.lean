module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.Interval

/-!
# Detecting filteredness using a pair of operators

We give criteria using a single injective multiplier function; `signal`
is an explicit such function compatible with multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

theorem signal_add (n p m q : ℤ) :
    signal (n+m) (p+q) = signal n p * signal m q := by
  unfold signal
  rw [show n+m-(p+q) = n-p+(m-q) by omega, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
  exact mul_mul_mul_comm _ _ _ _

theorem signal_ne_zero (n p) : signal n p ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))

theorem signal_injective : Injective (uncurry signal) := by
  rintro ⟨n,p⟩ ⟨m,q⟩ e
  change (2:ℂ)^p * 3^(n-p) = 2^q * 3^(m-q) at e
  have eq : (2:ℚ)^p * 3^(n-p) = 2^q * 3^(m-q) :=
    Rat.cast_injective (α := ℂ) (by push_cast; exact e)
  have val (p j : ℤ) : padicValRat 2 (2^p * 3^j) = p := by
    have v2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (by decide : 1 < 2)
    have v3 : padicValRat 2 3 = 0 := by
      simpa [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)] using
        padicValRat.of_nat (p := 2) (n := 3)
    rw [padicValRat.mul (zpow_ne_zero _ (by decide)) (zpow_ne_zero _ (by decide)),
      padicValRat.zpow, padicValRat.zpow, v2, v3, mul_one, mul_zero, add_zero]
  obtain rfl : p = q := (val p (n-p)).symm.trans ((congrArg _ eq).trans (val _ _))
  have eq' : n-p = m-p :=
    (zpow_right_strictMono₀ (by decide : (1:ℚ) < 3)).injective
      (mul_left_cancel₀ (zpow_ne_zero _ (by decide)) eq)
  congr 1
  omega

theorem Good.signal_bijective (h : H.Good) : Bijective (H.op signal) :=
  h.op_bijective signal_ne_zero

variable {a : ℤ → ℤ → ℂ}

/-- Deligne pieces are the eigenspaces. -/
theorem Good.mem_piece_iff (h : H.Good) (ha : Injective (uncurry a)) {n p x} :
    x ∈ H.I n p ↔ H.op a x = a n p • x := by
  refine ⟨h.on_piece a, fun e ↦ ?_⟩
  let P (m q) := m = n ∧ q = p
  let b (m q) := (a m q - a n p)⁻¹
  have idn : ∀ y, H.op b (H.op a y - a n p • y) = y - H.proj P y := by
    refine h.induction ?_ ?_
    · intro m q y hy
      rw [h.on_piece _ hy, ← sub_smul]
      by_cases me : P m q
      · rw [h.proj_pos hy me, me.1, me.2, sub_self, zero_smul, map_zero, sub_self]
      · have ne : a m q - a n p ≠ 0 :=
          sub_ne_zero.mpr fun he ↦ me (Prod.mk.inj (ha (a₁ := (m,q)) (a₂ := (n,p)) he))
        rw [h.proj_neg hy me, sub_zero, map_smul, h.on_piece _ hy, ← mul_smul,
          show b m q = (a m q - a n p)⁻¹ from rfl, mul_inv_cancel₀ ne, one_smul]
    · intro y z hy hz
      rw [map_add, smul_add, add_sub_add_comm, map_add, hy, hz, map_add, add_sub_add_comm y z]
  have ex : x = H.proj P x := sub_eq_zero.mp (by rw [← idn, e, sub_self, map_zero])
  rw [ex]
  exact h.proj_pure n p x

theorem into_iff_piece (hH : H.Good) (hK : K.Good) {u : V → X}
    (add : ∀ x y, u (x+y) = u x + u y) :
    H.Into K u ↔
    (∀ n p, ∀ x ∈ H.I n p, u x ∈ K.I n p) ∧
    (∀ n p, ∀ x ∈ H.swap.I n p, u x ∈ K.swap.I n p) := by
  refine ⟨fun h ↦ ⟨fun _ _ _ hx ↦ h.pure add hx, fun _ _ _ hx ↦ h.swap.pure add hx⟩, ?_⟩
  rintro ⟨hf,hg⟩
  have plus (s : Submodule ℂ X) : ∀ x y, u x ∈ s → u y ∈ s → u (x+y) ∈ s := by
    intro x y hx hy; rw [add]; exact s.add_mem hx hy
  constructor
  · intro i x hx
    exact hH.induction_w (P := fun x ↦ u x ∈ K.W i)
      (fun _ _ e _ hx ↦ hK.w_mono e (hf _ _ _ hx).1) (plus _) x hx
  · intro i x hx
    exact hH.induction_f (P := fun x ↦ u x ∈ K.F i)
      (fun _ _ e _ hx ↦ hK.f_anti e (hf _ _ _ hx).2.1) (plus _) x hx
  · intro i x hx
    exact hH.swap.induction_f (P := fun x ↦ u x ∈ K.G i)
      (fun _ _ e _ hx ↦ hK.g_anti e (hg _ _ _ hx).2.1) (plus _) x hx

theorem filtered_iff_op (hH : H.Good) (hK : K.Good) (ha : Injective (uncurry a))
    {f : V →ₗ[ℂ] X} :
    H.Filtered K f ↔
    (∀ x, K.op a (f x) = f (H.op a x)) ∧
    (∀ x, K.swap.op a (f x) = f (H.swap.op a x)) := by
  refine ⟨fun h ↦ ⟨h.op hH hK a, h.swap.op hH.swap hK.swap a⟩, ?_⟩
  rintro ⟨hf,hg⟩
  refine (into_iff_piece hH hK (map_add f)).mpr ⟨?_,?_⟩
  · intro _ _ _ hx
    rw [hK.mem_piece_iff ha, hf, hH.on_piece _ hx, map_smul]
  · intro _ _ _ hx
    rw [hK.swap.mem_piece_iff ha, hg, hH.swap.on_piece _ hx, map_smul]

theorem filtered_iff_signal (hH : H.Good) (hK : K.Good) {f : V →ₗ[ℂ] X} :
    H.Filtered K f ↔
    (∀ x, K.op signal (f x) = f (H.op signal x)) ∧
    (∀ x, K.swap.op signal (f x) = f (H.swap.op signal x)) :=
  filtered_iff_op hH hK signal_injective

/-! ## Interpolation and invariant subspaces -/

theorem Good.finite_support (h : H.Good) :
    {z : ℤ × ℤ | H.I z.1 z.2 ≠ ⊥}.Finite := by
  obtain ⟨b,hb⟩ := h.w_bot
  obtain ⟨t,ht⟩ := h.w_top
  obtain ⟨l,hl⟩ := h.f_top
  obtain ⟨r,hr⟩ := h.f_bot
  apply ((Set.finite_Icc b t).prod (Set.finite_Icc l r)).subset
  rintro ⟨n,p⟩ hnp
  change H.I n p ≠ ⊥ at hnp
  obtain ⟨x,hx,x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · by_contra! e
    have hw := h.w_mono e.le hx.1
    rw [hb, Submodule.mem_bot] at hw
    exact x0 hw
  · by_contra e
    have hw := h.proj_w_eq t x (by simp [ht])
    rw [h.proj_neg hx e] at hw
    exact x0 hw.symm
  · by_contra e
    have hf := h.proj_f_eq l x (by simp [hl])
    rw [h.proj_neg hx e] at hf
    exact x0 hf.symm
  · by_contra! e
    have hf := h.f_anti e.le hx.2.1
    rw [hr, Submodule.mem_bot] at hf
    exact x0 hf

/-- Every Deligne operator is a polynomial in the one for any injective
multiplier system, in induction form. -/
theorem Good.op_induction (h : H.Good) (ha : Injective (uncurry a))
    (P : Module.End ℂ V → Prop) (scalar : ∀ c : ℂ, P (c • LinearMap.id))
    (add : ∀ D E, P D → P E → P (D+E)) (mul : ∀ D E, P D → P E → P (D.comp E))
    (atom : P (H.op a)) (b) : P (H.op b) := by
  suffices interp : ∀ s : Finset (ℤ × ℤ), ∀ g : ℤ → ℤ → ℂ,
      ∃ g', P (H.op g') ∧ ∀ i j, (i,j) ∈ s → g i j = g' i j by
    obtain ⟨b',hb,e⟩ := interp h.finite_support.toFinset b
    rw [h.op_congr (fun i j hij ↦ e i j (h.finite_support.mem_toFinset.mpr hij))]
    exact hb
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro
    exact ⟨fun _ _ ↦ 0, by rw [h.op_const]; exact scalar 0, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨i,j⟩ := k
    intro g
    obtain ⟨t,ht,e⟩ := ih (fun m n ↦ (g m n - g i j) / (a m n - a i j))
    refine ⟨fun m n ↦ t m n * (a m n + -a i j) + g i j, ?_, ?_⟩
    · rw [h.op_add, h.op_mul, h.op_add, h.op_const, h.op_const]
      exact add _ _ (mul _ _ ht (add _ _ atom (scalar _))) (scalar _)
    · intro m n hmn
      rcases Finset.mem_insert.mp hmn with eq|mem
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp
      · have ne : a m n - a i j ≠ 0 := by
          refine sub_ne_zero.mpr (fun he ↦ hk ?_)
          rwa [← ha (a₁ := (m,n)) (a₂ := (i,j)) he]
        dsimp only
        rw [← e m n mem, ← sub_eq_add_neg, div_mul_cancel₀ _ ne, sub_add_cancel]

variable {s : Submodule ℂ V}

theorem Good.invariant (h : H.Good) (ha : Injective (uncurry a))
    (hs : ∀ x ∈ s, H.op a x ∈ s) (b) : ∀ x ∈ s, H.op b x ∈ s :=
  h.op_induction ha (fun D ↦ ∀ x ∈ s, D x ∈ s)
    (fun c _ hx ↦ s.smul_mem c hx)
    (fun _ _ hD hE x hx ↦ s.add_mem (hD x hx) (hE x hx))
    (fun _ _ hD hE x hx ↦ hD _ (hE x hx)) hs b

theorem Good.stable_iff_op (h : H.Good) (ha : Injective (uncurry a)) :
    H.Stable s ↔ (∀ x ∈ s, H.op a x ∈ s) ∧ (∀ x ∈ s, H.swap.op a x ∈ s) :=
  ⟨fun hs ↦ ⟨fun _ hx ↦ hs.op a hx, fun _ hx ↦ hs.swap_op a hx⟩,
    fun hs ↦ ⟨fun b x ↦ h.invariant ha hs.1 b x, fun b x ↦ h.swap.invariant ha hs.2 b x⟩⟩

theorem Good.stable_iff_signal (h : H.Good) :
    H.Stable s ↔ (∀ x ∈ s, H.op signal x ∈ s) ∧ (∀ x ∈ s, H.swap.op signal x ∈ s) :=
  h.stable_iff_op signal_injective

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
