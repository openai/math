module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam
public import Mathlib.Tactic.Linarith

/-!
# Light: swap, widths, small lattice operations

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Beam

variable {P D C L : Type} [AddCommGroup P] [AddCommGroup C]
  {l : Beam P D C L} {d : C} {F : D}

section
variable (l : Beam P D C L)

@[simp] theorem x_swap : l.swap.x = l.y := rfl
@[simp] theorem y_swap : l.swap.y = l.x := rfl
@[simp] theorem u_swap : l.swap.u = l.v := rfl
@[simp] theorem v_swap : l.swap.v = l.u := rfl
@[simp] theorem μ_swap : l.swap.μ = l.ν := rfl
@[simp] theorem ν_swap : l.swap.ν = l.μ := rfl
@[simp] theorem mass_swap : l.swap.mass = l.mass := rfl
@[simp] theorem f_swap : l.swap.f = l.f := rfl
@[simp] theorem energy_swap : l.swap.energy = l.energy := rfl
@[simp] theorem Good_swap : l.swap.Good = l.Good := rfl
@[simp] theorem Rated_swap : l.swap.Rated = l.Rated := rfl
@[simp] theorem w_swap : l.swap.w = l.w := rfl
@[simp] theorem z_swap : l.swap.z = l.z := rfl
@[simp] theorem Small_swap : l.swap.Small = l.Small := rfl
@[simp] theorem len_swap : l.swap.len = l.len := rfl
@[simp] theorem swap_swap : l.swap.swap = l := rfl

end

theorem High.swap (h : l.High F d) : l.swap.High F d :=
  let ⟨r,i,j,k⟩ := h
  ⟨r,i,k,j⟩

theorem High.mono {e} (h : l.High F d) (i : l.u d ≤ l.u e) (j : l.v d ≤ l.v e) :
    l.High F e :=
  let ⟨r,k,m,n⟩ := h
  ⟨r,k,m.trans_le i,n.trans_le j⟩

theorem High.nonneg (h : l.High F d) : 0 ≤ l.u d ∧ 0 ≤ l.v d :=
  let ⟨_,_,m,n⟩ := h
  ⟨(le_max_left ..).trans m.le,(le_max_left ..).trans n.le⟩

namespace Valid

variable [Lattice P] [CompleteLattice L] (hl : l.Valid) {A B : P}
include hl

theorem swap : l.swap.Valid where
  toSide := hl.right
  right := hl.toSide
  mass_nonneg := hl.mass_nonneg
  f_nonneg := hl.f_nonneg
  fresh := hl.fresh
  rated := hl.rated
  small_bot := hl.small_bot
  small_sup := hl.small_sup
  small_inf := hl.small_inf
  len_bot := hl.len_bot
  len_strict := hl.len_strict
  valuation := hl.valuation
  small_w := hl.small_w
  small_z := hl.small_z
  meet_xy ha hb d := by rw [inf_comm, sub_right_comm]; exact hl.meet_xy hb ha d
  len_w d := by rw [mul_comm (max ..)]; exact hl.len_w d
  len_z g h := by rw [mul_comm (_ - l.swap.μ _)]; exact hl.len_z g h.swap

theorem u_y (d) (A) : l.u (d - l.y A) = l.u d := hl.right.v_x ..
theorem v_y (d) (A) : l.v (d - l.y A) = l.v d - l.mass A := hl.right.u_x ..
theorem f_y (d) (A) : l.f (d - l.y A) = l.f d := hl.right.f_x ..

theorem high_x (ha : 0 ≤ A) (h : l.High F (d - l.x A)) : l.High F d :=
  h.mono (by rw [hl.u_x]; exact sub_le_self _ (hl.mass_nonneg ha)) (hl.v_x d A).le

theorem high_y (ha : 0 ≤ A) (h : l.High F (d - l.y A)) : l.High F d :=
  (hl.swap.high_x ha h.swap).swap

theorem above_high (g : l.Good F) : l.Above (l.High F) :=
  let ⟨_,i⟩ := hl.rated g
  ⟨_,fun _ m n => ⟨_,i,m,n⟩⟩

theorem z_le (g : l.Good F) (d) : l.z F d ≤ l.w d :=
  inf_eq_right.mp (by simpa using hl.pull g le_rfl d)

theorem z_down (g : l.Good F) (ha : 0 ≤ A) (d) : l.z F (d - l.x A) ≤ l.z F d :=
  (hl.pull g ha d).ge.trans inf_le_right

theorem len_w' {d} (hn : 0 ≤ l.u d) (hm : 0 ≤ l.v d) :
    l.len (l.w d) = l.u d * l.v d * l.f d := by rw [hl.len_w,max_eq_left hn,max_eq_left hm]

variable {a b : L}

theorem len_mono (ha : l.Small a) (hb : l.Small b) (h : a ≤ b) : l.len a ≤ l.len b := by
  rcases h.eq_or_lt with rfl|h
  · rfl
  · exact (hl.len_strict ha hb h).le

theorem eq (ha : l.Small a) (hb : l.Small b) (h : a ≤ b) (k : l.len b ≤ l.len a) : a=b :=
  h.eq_or_lt.resolve_right (fun i => k.not_gt (hl.len_strict ha hb i))

theorem cost_eq (ha : l.Small a) (hb : l.Small b) (k : l.len (a⊔b) ≤ l.len b) : a ≤ b :=
  sup_eq_right.mp (hl.eq hb (hl.small_sup ha hb) le_sup_right k).symm

end Valid

lemma posL {P : Type*} [SemilatticeInf P] [Zero P] {A B : P} (h : A ⊓ B = 0) : 0 ≤ A :=
  h ▸ (inf_le_left (b:=B))

lemma posR {P : Type*} [SemilatticeInf P] [Zero P] {A B : P} (h : A ⊓ B = 0) : 0 ≤ B :=
  h ▸ (inf_le_right (a:=A))

end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
