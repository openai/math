module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialCoords
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.PlaneChart
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Orbit

/-!
# Fixed solutions indexed over a residue field
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
open _root_.CategoryTheory AG Space

open LatticeModifications Diag

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

open Function Plane

abbrev root (y : d.Hub) := d.axes y (cycleSet.base θ d.σ)
abbrev height := minimalPeriod θ d.σ

lemma root_period (y : d.Hub) :
    base (pfrobPow k p d.height) (d.root y) = d.root y := by
  let e := cycleSet.base θ d.σ
  have h (m : ℕ) : d.axes y ((d.next ^ m) e) =
      base (pfrobPow k p m) (d.root y) := by
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero, pfrobPow_zero, base_id]; rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, d.axes_next, ih, Nat.cast_succ,
        add_comm, pfrobPow_add, base_comp, pfrobPow_one]
  have t : (d.next ^ d.height) e = e := Subtype.ext
    ((cycleSet.pow_step_val ..).trans (isPeriodicPt_minimalPeriod ..))
  rw [← h, t]

variable [Finite E]

lemma root_injective : Function.Injective d.root := by
  intro y z h
  refine d.axes_injective (funext (cycleSet.propagate θ d.σ h (fun e ih _ => ?_)))
  rw [show cycleSet.step θ d.σ = d.next from rfl, d.axes_next, d.axes_next, ih]

lemma root_exists (x : d.Sheet k) (hx : base (pfrobPow k p d.height) x = x) :
    ∃ y, d.root y = x := by
  choose i hi h using fun e : d.RingSet => exists_index θ e.property
  let f (e : d.RingSet) := base (pfrobPow k p (i e)) x
  have idx (m : ℕ) (hm : m < d.height) (e : d.RingSet) (he : (θ ^ m) d.σ = e) :
      i e = m :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (hi e) hm).mp ((h e).trans he.symm)
  have root (e : d.RingSet) (he : d.σ = e) : f e = x := by
    unfold f
    rw [idx 0 (period_pos ..) e (by rw [pow_zero]; exact he), Nat.cast_zero,
      pfrobPow_zero, base_id]
  have shift (e) : f (d.next e) = base (pfrob k p) (f e) := by
    suffices f (d.next e) = base (pfrobPow k p (i e + 1 : ℕ)) x by
      rw [this, Nat.cast_succ, add_comm, pfrobPow_add, base_comp, pfrobPow_one]
    have he : (θ ^ (i e + 1)) d.σ = (d.next e).val := by
      rw [pow_succ', Equiv.Perm.mul_apply, h]
      rfl
    rcases (Nat.succ_le_of_lt (hi e)).lt_or_eq with w|w
    · unfold f; rw [idx _ w _ he]
    · change i e + 1 = d.height at w
      rw [w] at he
      rw [w, hx]
      exact root _ ((isPeriodicPt_minimalPeriod ..).symm.trans he)
  obtain ⟨y,hy⟩ := d.axes_exists f shift
  exact ⟨y,(congrFun hy _).trans (root _ rfl)⟩

theorem roots {K : Type} [Field K] (f : K →+* k)
    (h : Set.range f = {x | x ^ (p ^ d.height) = x}) :
    ∃ g : d.Sheet K ≃ d.Hub, ∀ x, d.root (g x) = base f x := by
  have pw (x : k) (m : ℕ) : pfrobPow k p m x = x ^ (p ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, pfrobPow_succ, ih, pfrob_apply, pow_succ, pow_mul]
  have fix : (pfrobPow k p d.height).comp f = f :=
    RingHom.ext fun x => (pw ..).trans
      (show f x ∈ {x | x ^ (p ^ d.height) = x} from by rw [← h]; exact ⟨x,rfl⟩)
  choose g hg using fun x : d.Sheet K => d.root_exists (base f x) (by rw [← base_comp, fix])
  have inj : Injective g := fun _ _ hy =>
    base_injective f ((hg _).symm.trans ((congrArg _ hy).trans (hg _)))
  have sur : Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := descends f _ (fun z hz => by rw [h]; exact (pw ..).symm.trans hz)
      (d.root_period y)
    exact ⟨x,d.root_injective ((hg x).trans hx)⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,hg⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
