module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project

/-!
# Shifts and pure Hodge structures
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

theorem shift_shift (H : Hodge V) (p q r s : ℤ) :
    (H.shift p q).shift r s = H.shift (p+r) (q+s) := by
  refine Hodge.ext (funext fun i => ?_) (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp [shift] <;> congr 1 <;> omega

@[simp] theorem shift_zero (H : Hodge V) : H.shift 0 0 = H := by
  ext <;> simp [shift]

theorem twist_eq (H : Hodge V) (t : ℤ) : H.twist t = H.shift (-t) (-t) := by
  ext <;> simp [twist, shift, two_mul, sub_eq_add_neg]

theorem twist_twist (H : Hodge V) (t s : ℤ) :
    (H.twist t).twist s = H.twist (t+s) := by
  rw [twist_eq, twist_eq, twist_eq, shift_shift]
  congr 1 <;> omega

@[simp] theorem twist_zero (H : Hodge V) : H.twist 0 = H := by simp [twist_eq]

theorem Into.shift {u} (h : H.Into K u) (p q) :
    (H.shift p q).Into (K.shift p q) u :=
  ⟨fun _ ↦ h.w _, fun _ ↦ h.f _, fun _ ↦ h.g _⟩

theorem Filtered.shift {u} (h : H.Filtered K u) (p q) :
    (H.shift p q).Filtered (K.shift p q) u :=
  h.into.shift p q

theorem Cup.shift {u} (h : H.Cup K L u) (p q r s) :
    (H.shift p q).Cup (K.shift r s) (L.shift (p+r) (q+s)) u where
  w := by
    dsimp [Hodge.shift]
    intro i j x hx y hy
    convert h.w _ _ x hx y hy using 2
    omega
  f := by
    dsimp [Hodge.shift]
    intro i j x hx y hy
    convert h.f _ _ x hx y hy using 2
    omega
  g := by
    dsimp [Hodge.shift]
    intro i j x hx y hy
    convert h.g _ _ x hx y hy using 2
    omega

theorem Product.shift {u} (h : H.Product K L u) (p q r s) :
    (H.shift p q).Product (K.shift r s) (L.shift (p+r) (q+s)) u :=
  h.cup.shift ..

theorem Regular.shift (h : H.Regular) (p q) : (H.shift p q).Regular where
  w_mono _ _ l := h.w_mono (by omega)
  f_anti _ _ l := h.f_anti (by omega)
  g_anti _ _ l := h.g_anti (by omega)

private theorem translate (p : ℤ) {s : ℤ → Submodule ℂ V} {t} (h : ∃ i, s i = t) :
    ∃ i, s (i-p) = t := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i+p, by simpa⟩

theorem Bounded.shift (h : H.Bounded) (p q) : (H.shift p q).Bounded where
  toRegular := h.toRegular.shift ..
  w_bot := translate _ h.w_bot
  w_top := translate _ h.w_top
  f_bot := translate _ h.f_bot
  f_top := translate _ h.f_top
  g_bot := translate _ h.g_bot
  g_top := translate _ h.g_top

theorem Opp.shift (h : H.Opp) (p q) : (H.shift p q).Opp := by
  intro n r
  dsimp [Hodge.shift]
  rw [show n+1-r-q=n-(p+q)+1-(r-p) by omega, show n-1-(p+q)=n-(p+q)-1 by omega]
  exact h ..

theorem Sep.shift (h : H.Sep) (p q) : (H.shift p q).Sep := by
  intro n r
  dsimp [Hodge.shift]
  rw [show n+1-r-q=n-(p+q)+1-(r-p) by omega, show n-1-(p+q)=n-(p+q)-1 by omega]
  exact h ..
theorem Half.shift (h : H.Half) (p q) : (H.shift p q).Half :=
  ⟨h.toBounded.shift .., h.opp.shift p q⟩

theorem Good.shift (h : H.Good) (p q) : (H.shift p q).Good :=
  ⟨h.toHalf.shift .., h.sep.shift p q⟩

theorem Good.twist (h : H.Good) (t) : (H.twist t).Good := by
  rw [twist_eq]; exact h.shift ..

theorem side_shift (H : Hodge V) (p q n r) :
    (H.shift p q).side n r = H.side (n-(p+q)) (r-p) := by
  refine le_antisymm (side_le ?_) (side_le ?_)
  · rintro k j a x ⟨w,g⟩
    exact mem_side (k := k-(p+q)) (q := j-q) (by unfold Allowed at *; omega) w g
  · rintro k j a x ⟨w,g⟩
    exact mem_side (k := k+(p+q)) (q := j+q) (by unfold Allowed at *; omega)
      (by simpa [shift]) (by simpa [shift])

theorem I_shift (H : Hodge V) (p q n r) :
    (H.shift p q).I n r = H.I (n-(p+q)) (r-p) := by
  rw [I, side_shift]
  rfl

theorem Good.op_shift (h : H.Good) (p q a) :
    (H.shift p q).op a = H.op (fun n r => a (n+(p+q)) (r+p)) := by
  apply h.ext_piece; intro n r x hx
  have hy : x ∈ (H.shift p q).I (n+(p+q)) (r+p) := by simpa [I_shift]
  rw [(h.shift p q).on_piece _ hy, h.on_piece _ hx]

theorem swap_shift (H : Hodge V) (p q) :
    (H.shift p q).swap = H.swap.shift q p := by
  ext <;> simp [shift, add_comm p q]

theorem Stable.shift (hH : H.Good) {s} (hs : H.Stable s) (p q) :
    (H.shift p q).Stable s where
  op a := by rw [hH.op_shift]; exact hs.op _
  swap_op a := by rw [swap_shift, hH.swap.op_shift]; exact hs.swap_op _

theorem IsPure.shift {n} (h : H.IsPure n) (p q) :
    (H.shift p q).IsPure (n+(p+q)) := by
  intro i
  simp [Hodge.shift, h _, le_sub_iff_add_le]

theorem IsPure.side {n} (h : H.IsPure n) (r : H.Regular) (p) :
    H.side n p = H.G (n-p) := by
  refine le_antisymm (side_le ?_) ?_
  · intro k q a
    rw [h k]
    split
    · exact le_trans inf_le_right (r.g_anti (by unfold Allowed at a; omega))
    · exact le_trans inf_le_left bot_le
  · intro x hx
    exact mem_side (k:=n) ⟨le_rfl, le_rfl, by omega⟩ (by simp [h _]) hx

theorem IsPure.piece {n} (h : H.IsPure n) (r : H.Regular) (p) :
    H.I n p = H.F p ⊓ H.G (n-p) := by
  simp [I, h.side r, h n]

theorem IsPure.opp_iff {n} (h : H.IsPure n) :
    H.Opp ↔ ∀ p, H.F p ⊔ H.G (n+1-p) = ⊤ := by
  constructor
  · intro a p
    simpa [h n,h (n-1)] using a n p
  · intro a i p
    rcases lt_trichotomy i n with l | rfl | l
    · simp [h i, not_le.mpr l]
    · simp [h _, a p]
    · simp [h (i-1), show n ≤ i-1 by omega]

theorem IsPure.sep_iff {n} (h : H.IsPure n) :
    H.Sep ↔ ∀ p, H.F p ⊓ H.G (n+1-p) = ⊥ := by
  constructor
  · intro a p
    simpa [h n,h (n-1)] using a n p
  · intro a i p
    rcases lt_trichotomy i n with l | rfl | l
    · simp [h i, not_le.mpr l]
    · simp [h _, a p]
    · simp [h (i-1), show n ≤ i-1 by omega]

theorem Good.I_weight (h : H.Good) {n} (e : H.W n ≤ H.W (n-1)) (p) :
    H.I n p = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  have h₁ := h.proj_w_eq (n-1) x (e hx.1)
  rw [h.proj_neg hx (by simp)] at h₁
  simpa using h₁.symm

theorem IsPure.off {n} (h : H.IsPure n) (g : H.Good) {m} (hm : m ≠ n) (p) :
    H.I m p = ⊥ := by
  apply g.I_weight
  rw [h _, h _]
  split_ifs <;> first | exact le_rfl | omega

variable (V)

theorem isPure_spot (p q) : (spot V p q).IsPure (p+q) :=
  fun _ ↦ rfl

theorem good_spot (p q) : (spot V p q).Good where
  w_mono _ _ h := by dsimp [spot]; split_ifs <;> first | omega | simp
  f_anti _ _ h := by dsimp [spot]; split_ifs <;> first | omega | simp
  g_anti _ _ h := by dsimp [spot]; split_ifs <;> first | omega | simp
  w_top := ⟨p+q, by simp [spot]⟩
  w_bot := ⟨p+q-1, by simp [spot]⟩
  f_top := ⟨p, by simp [spot]⟩
  f_bot := ⟨p+1, by simp [spot]⟩
  g_top := ⟨q, by simp [spot]⟩
  g_bot := ⟨q+1, by simp [spot]⟩
  opp := (isPure_spot V p q).opp_iff.mpr fun i => by
    dsimp [spot]; split_ifs <;> first | omega | simp
  sep := (isPure_spot V p q).sep_iff.mpr fun i => by
    dsimp [spot]; split_ifs <;> first | omega | simp

theorem I_spot (p q) : (spot V p q).I (p+q) p = ⊤ := by
  rw [(isPure_spot V p q).piece (good_spot ..).toRegular]
  simp [spot]

theorem op_spot (p q a) : (spot V p q).op a = a (p+q) p • LinearMap.id := by
  ext x
  exact (good_spot V p q).on_piece a (by simp [I_spot])

theorem swap_spot (p q) : (spot V p q).swap = spot V q p := by
  ext <;> simp [spot, add_comm p q]

theorem shift_spot (p q r s) : (spot V p q).shift r s = spot V (p+r) (q+s) := by
  ext <;> dsimp [shift, spot] <;> split_ifs <;> first | rfl | omega

theorem good_tate (t) : (tate V t).Good := good_spot ..

variable {V}

theorem filtered_spot (p q) (u : V →ₗ[ℂ] X) :
    (spot V p q).Filtered (spot X p q) u := by
  constructor <;> dsimp [spot] <;> intro i <;> split <;> simp

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
