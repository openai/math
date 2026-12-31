module

public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Valley

/-!
# AV Peel: length sweep across the packed triangle

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped unitInterval
open Studio.RR


/-- A cost bound quadratic in interval length vanishes by subdivision. -/
private lemma sweat {f : I → ℝ} {c : I} (D : ℝ)
    (h : ∀ a b : I, a ≤ b → b ≤ c → f a - f b ≤ D * ((b:ℝ) - a)^2) :
    f 0 ≤ f c := by
  have s (n : ℕ) (a b : I) (ab : a ≤ b) (bc : b ≤ c) :
      2^n * (f a - f b) ≤ D * ((b:ℝ) - a)^2 := by
    induction n generalizing a b with
    | zero => simpa using h a b ab bc
    | succ n ih =>
      change a.val ≤ b.val at ab
      let m : I := ⟨((a:ℝ) + b)/2, by constructor <;> linarith [a.2.1,b.2.2]⟩
      have am : a ≤ m := by change a.val ≤ (_ + b.val)/2; linarith
      have mb : m ≤ b := by change (a.val + _)/2 ≤ b.val; linarith
      have l := ih a m am (mb.trans bc)
      have r := ih m b mb bc
      simp only [m] at l r
      rw [pow_succ]
      linarith only [l,r]
  by_contra! a
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D * ((c:ℝ) - 0)^2 / (f 0 - f c)) one_lt_two
  exact not_lt_of_ge (s n 0 c bot_le le_rfl) ((div_lt_iff₀ (sub_pos.mpr a)).mp hn)

variable {L : Type*} [ConditionallyCompleteLattice L] [OrderBot L] [Ranked L]

variable (L) in
/-- Complete pair of rectangular tests; x for subrectangles, j kernels.
Triangle uses first-coordinate flag specially.
-/
structure Biview where
  x : I → I → L
  j : I → I → L
  r : ℝ
  zero : rk (⊥ : L) = 0
  mx {a b c d} : a ≤ b → c ≤ d → x a c ≤ x b d
  mj {a b c d} : a ≤ b → c ≤ d → j b d ≤ j a c
  small (a b) : x a b ⊓ j a b = ⊥
  span (a b) : x a b ⊔ j a b = x 1 1
  len (a b) : rk (x a b) = r * a * b
  sep (a b) : x 1 b ≤ x a b ⊔ j a 1
  cut (a b) : j a b ≤ j a 1 ⊔ j 1 b

namespace Biview

variable (s : Biview L)

def left := ⨅ a, s.x a 1 ⊔ s.x 1 (σ a)
def right := ⨅ a, s.j a (σ a)

lemma side (a) : s.left ≤ s.x a 1 ⊔ s.x 1 (σ a) := meet_le _ a

lemma test (a) : s.right ≤ s.j a (σ a) := meet_le _ a

lemma lef : s.left ≤ s.x 1 1 :=
  (s.side 0).trans (sup_le (s.mx bot_le le_rfl) (s.mx le_rfl le_top))

lemma rig : s.right ≤ s.x 1 1 :=
  (s.test 0).trans (le_sup_right.trans (s.span ..).le)

lemma corner (a) : s.x a (σ a) ≤ s.left := by
  refine le_ciInf fun b => ?_
  rcases le_total a b with h|h
  · exact le_sup_of_le_left (s.mx h le_top)
  · exact le_sup_of_le_right (s.mx le_top (unitInterval.symm_le_symm.mpr h))

lemma tooth (a) : s.j a 1 ⊓ s.j 1 (σ a) ≤ s.right := by
  refine le_ciInf fun b => ?_
  rcases le_total b a with h|h
  · exact inf_le_left.trans (s.mj h le_top)
  · exact inf_le_right.trans (s.mj le_top (unitInterval.symm_le_symm.mpr h))

lemma rank_all : rk (s.x 1 1) = s.r := by simp [s.len]

lemma rank_j (a b) : rk (s.j a b) = s.r - s.r * a * b := by
  have h := rk_sup_add_rk_inf (s.x a b) (s.j a b)
  rw [s.span, s.rank_all, s.small, s.zero, s.len] at h
  linarith only [h]

lemma start : s.j 0 1 = s.x 1 1 :=
  eq_of_le_of_rk_ge (le_sup_right.trans (s.span ..).le) (by simp [s.rank_all,s.rank_j])

lemma finish : s.j 1 1 = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by simp [s.rank_j,s.zero])).symm


def tail (p : L) (a : I) := rk (p ⊓ s.j a 1)

variable {a b c : I}

lemma tick (ab : a ≤ b) (p : L) :
    s.tail p a - s.tail p b = gap (p ⊓ s.j a 1) (s.j b 1) := by
  rw [tail,tail,gap,inf_assoc, inf_eq_right.mpr (s.mj ab le_rfl)]

lemma tail_x (ab : a ≤ b) (c) :
    s.tail (s.x b c) a = s.r * ((b:ℝ) - a) * c := by
  have cache :=
    calc gap (s.x b c) (s.j a 1)
      _ = gap (s.x a c) (s.j a 1) := by
        rw [gap_eq,gap_eq]
        have h : s.x b c ⊔ s.j a 1 = s.x a c ⊔ s.j a 1 :=
          le_antisymm (sup_le ((s.mx le_top le_rfl).trans (s.sep a c)) le_sup_right)
            (sup_le_sup (s.mx ab le_rfl) le_rfl)
        rw [h]
      _ = s.r * a * c := by
        have h : s.x a c ⊓ s.j a 1 = ⊥ := bot_unique ((inf_le_inf le_rfl (s.mj le_rfl le_top)).trans
          (s.small a c).le)
        rw [gap,h,s.zero,sub_zero,s.len]
  rw [gap,s.len] at cache
  unfold tail
  linarith only [cache]

lemma tail_j (a c) :
    s.tail (s.j 1 c) a = s.r * (1-a) * (1-c) := by
  have e := rk_sup_add_rk_inf (s.j 1 c) (s.j a 1)
  have h := le_antisymm (s.cut a c) (sup_le (s.mj le_rfl le_top) (s.mj le_top le_rfl))
  rw [sup_comm, ← h,s.rank_j,s.rank_j,s.rank_j] at e
  unfold tail
  push_cast at e
  linarith only [e]

lemma tick_mono (ab : a ≤ b) {p q : L} (h : p ⊓ s.j a 1 ≤ q) :
    s.tail p a - s.tail p b ≤ s.tail q a - s.tail q b := by
  rw [s.tick ab, s.tick ab]
  exact gap_mono_left (le_inf h inf_le_right) _

lemma length_sum : s.r ≤ rk s.left + rk s.right := by
  have h : (s.r * (1 - ((0:I):ℝ)) - s.tail s.left 0 - s.tail s.right 0)
      ≤ s.r * (1 - ((1:I):ℝ)) - s.tail s.left 1 - s.tail s.right 1 := by
    refine sweat (f := fun a => s.r * (1 - a) - s.tail s.left a - s.tail s.right a) s.r ?_
    intro a b ab _
    have l := s.tick_mono ab (inf_le_left.trans (s.corner b))
    have r := s.tick_mono ab ((inf_comm ..).le.trans (s.tooth a))
    rw [s.tail_x ab, s.tail_x le_rfl, unitInterval.coe_symm_eq] at l
    rw [s.tail_j, s.tail_j, unitInterval.coe_symm_eq] at r
    linarith only [l,r]
  simp [tail, s.start, s.finish, s.zero, inf_eq_left.mpr s.lef, inf_eq_left.mpr s.rig] at h
  linarith only [h]


lemma thin (a) : s.left ⊓ s.j a 1 ≤ s.x 1 (σ a) := by
  let X := s.x 1 (σ a)
  let C := s.j a 1
  have e : X ≤ s.x a 1 ⊔ C ⊓ X := by
    have i := s.sep a (σ a)
    suffices X ≤ s.x a (σ a) ⊔ C ⊓ X from
      this.trans (sup_le_sup (s.mx le_rfl le_top) le_rfl)
    rw [← sup_inf_assoc_of_le _ (show s.x a (σ a) ≤ X from s.mx le_top le_rfl)]
    exact le_inf i le_rfl
  have f : s.left ≤ s.x a 1 ⊔ C ⊓ X := (s.side a).trans (sup_le le_sup_left e)
  rw [inf_comm]
  calc C ⊓ s.left
    _ ≤ C ⊓ (s.x a 1 ⊔ C ⊓ X) := inf_le_inf le_rfl f
    _ ≤ C ⊓ s.x a 1 ⊔ C ⊓ X := inf_sup_le_assoc_of_le _ inf_le_left
    _ ≤ X := sup_le ((inf_comm ..).le.trans ((s.small ..).le.trans bot_le)) inf_le_right

/-- No width in the overlap, even when testing only prefixes. -/
theorem thin_prefix {p : L} (l : p ≤ s.left)
    (k : ∀ a ≤ c, p ≤ s.j a (σ a)) : p ≤ s.j c 1 := by
  have start : s.tail p 0 = rk p := by rw [tail, s.start, inf_eq_left.mpr (l.trans s.lef)]
  apply inf_eq_left.mp
  apply eq_of_le_of_rk_ge inf_le_left
  rw [← start]
  refine sweat (f := s.tail p) s.r ?_
  intro a b ab bc
  rw [s.tick ab]
  let X := s.x 1 (σ a)
  let Q := X ⊓ s.j a 1

  let U := s.j b (σ b)
  have t := (inf_le_inf l le_rfl).trans (s.thin a)
  have sub : p ⊓ s.j a 1 ≤ Q ⊓ U :=
    le_inf (le_inf t inf_le_right) (inf_le_left.trans (k b bc))
  refine (gap_mono_left sub _).trans ?_
  have diff : gap (Q ⊓ U) (s.j b 1) = s.tail X a - s.tail X b - gap Q U := by
    rw [s.tick ab]
    change _ = gap Q _ - _
    rw [gap,gap,gap, inf_assoc Q U, inf_eq_right.mpr (show s.j b 1 ≤ U from s.mj le_rfl le_top)]
    ring
  have inner : s.tail (s.x b (σ b)) a ≤ gap Q U := by
    have h : s.x b (σ b) ⊓ s.j a 1 ≤ Q :=
      inf_le_inf (s.mx le_top (unitInterval.symm_le_symm.mpr ab)) le_rfl
    apply le_trans _ (gap_mono_left h U)
    have eq : s.x b (σ b) ⊓ s.j a 1 ⊓ U = ⊥ :=
      bot_unique ((inf_le_inf inf_le_left le_rfl).trans (s.small ..).le)
    rw [tail,gap,eq,s.zero,sub_zero]
  rw [s.tail_x ab, unitInterval.coe_symm_eq] at inner
  rw [diff]
  dsimp only [X]
  rw [s.tail_x unitInterval.le_one',s.tail_x unitInterval.le_one',unitInterval.coe_symm_eq]
  linarith only [inner]

theorem span_diag : s.left ⊔ s.right = s.x 1 1 := by
  have i : s.left ⊓ s.right = ⊥ := by
    apply bot_unique
    rw [← s.finish]
    exact s.thin_prefix inf_le_left (fun a _ => inf_le_right.trans (s.test a))

  apply eq_of_le_of_rk_ge (sup_le s.lef s.rig)
  have h := rk_sup_add_rk_inf s.left s.right
  rw [i,s.zero,add_zero] at h
  rw [h,s.rank_all]
  exact s.length_sum

/-- Membership-friendly version. -/
theorem thin_tests (c) :
    s.left ⊓ (⨅ a : Set.Iic c, s.j a (σ a)) ≤ s.j c 1 :=
  s.thin_prefix inf_le_left fun a ha =>
    inf_le_right.trans (meet_le (fun a : Set.Iic c => s.j a (σ a)) ⟨a,ha⟩)

end Biview

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
