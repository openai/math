module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Algebra.Ring.Real

/-! Absolute-cost calculus at marker rates. `Cheap` expresses limsup ≤0
(no lower bound needed). `Match` compares unrestricted signed costs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks

open Filter
open scoped Topology

structure Bill {I : Type} (U : UFrame I) where
  factor : I → ℝ
  unit : I → ℝ
  pos (i) : 0 < factor i
  works (i) : 0 < unit i

namespace Bill

variable {I : Type} {U : UFrame I} (b : Bill U)
variable {x y z : I → ℝ}

abbrev fee (i) (c : ℝ) := b.factor i * c / b.unit i

def Cheap (x : I → ℝ) :=
  ∀ ε > 0, ∀ᶠ i in U.f, b.fee i (x i) ≤ ε

lemma cheap (h : Tendsto (fun i => b.fee i (x i)) U.f (𝓝 0)) : b.Cheap x :=
  fun _ e => h.eventually (ge_mem_nhds e)

lemma zero : b.Cheap (fun _ => 0) :=
  b.cheap (by simp [fee])

variable {b}

namespace Cheap

lemma tendsto (h : b.Cheap x) (e : ∀ i, 0 ≤ x i) :
    Tendsto (fun i => b.fee i (x i)) U.f (𝓝 0) :=
  tendsto_order.mpr ⟨
    fun _ h => .of_forall fun i => h.trans_le
      (div_nonneg (mul_nonneg (b.pos i).le (e i)) (b.works i).le),
    fun _ d => (h _ (half_pos d)).mono fun _ g => g.trans_lt (half_lt_self d)⟩

lemma mono (h : b.Cheap y) (e : ∀ᶠ i in U.f, x i ≤ y i) : b.Cheap x := by
  intro ε p
  filter_upwards [e, h _ p] with i e g
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (b.pos i).le) (b.works i).le) g

lemma down (h : b.Cheap y) (e : ∀ i, x i ≤ y i) : b.Cheap x := h.mono (.of_forall e)

lemma add (h : b.Cheap x) (g : b.Cheap y) : b.Cheap (fun i => x i + y i) := by
  intro ε p
  filter_upwards [h _ (half_pos p), g _ (half_pos p)] with i e f
  unfold fee
  rw [mul_add, add_div]
  exact (add_le_add e f).trans (add_halves ε).le

lemma times (h : b.Cheap x) (n : ℕ) : b.Cheap (fun i => (n : ℝ) * x i) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact b.zero
  | succ n ih => simp only [Nat.cast_succ, add_mul, one_mul]; exact ih.add h

end Cheap

structure Match (b : Bill U) (x y : I → ℝ) : Prop where
  sub : b.Cheap (fun i => x i - y i)
  rev : b.Cheap (fun i => y i - x i)

lemma same (b : Bill U) (x) : b.Match x x :=
  have : b.Cheap (fun i => x i - x i) := b.zero.down fun _ => (sub_self _).le
  ⟨this, this⟩

lemma Match.symm (h : b.Match x y) : b.Match y x := ⟨h.rev, h.sub⟩
lemma Match.trans (h : b.Match x y) (g : b.Match y z) : b.Match x z :=
  ⟨(h.sub.add g.sub).down fun _ => (sub_add_sub_cancel ..).ge,
   (g.rev.add h.rev).down fun _ => (sub_add_sub_cancel ..).ge⟩

lemma Match.diff {x' y'} (h : b.Match x y) (g : b.Match x' y') :
    b.Match (fun i => x i - x' i) (fun i => y i - y' i) := by
  constructor
  · exact (h.sub.add g.rev).down fun _ => le_of_eq (by ring)
  · exact (h.rev.add g.sub).down fun _ => le_of_eq (by ring)

variable {J : I → Type} {V : ∀ i, UFrame (J i)} {d : Bill (U.bind V)}

/-- Factors and units agree on the finer tests. -/
def Echo (b : Bill U) (d : Bill (U.bind V)) :=
  ∀ᶠ v in (U.bind V).f, d.factor v = b.factor v.1 ∧ d.unit v = b.unit v.1

lemma Echo.cheap (e : b.Echo d) {f}
    (t : ∀ i, Tendsto (fun j => f ⟨i,j⟩) (V i).f (𝓝 (x i))) :
    d.Cheap f ↔ b.Cheap x := by
  have a := U.eventually_bind.mp e
  constructor
  · intro h ε p
    filter_upwards [a,U.eventually_bind.mp (h _ p)] with i e g
    apply le_of_tendsto ((tendsto_const_nhds.mul (t i)).div_const (b.unit i))
    filter_upwards [e,g] with j ⟨e,r⟩ g
    rwa [fee,e,r] at g
  · intro h ε p
    apply U.eventually_bind.mpr
    filter_upwards [a,h _ (half_pos p)] with i e g
    have z := ((tendsto_const_nhds.mul (t i)).div_const (b.unit i)).eventually
      (ge_mem_nhds (g.trans_lt (half_lt_self p)))
    filter_upwards [e,z] with j ⟨e,r⟩ z
    rwa [fee,e,r]

lemma Echo.compare (e : b.Echo d) {f g}
    (t : ∀ i, Tendsto (fun j => f ⟨i,j⟩) (V i).f (𝓝 (x i)))
    (v : ∀ i, Tendsto (fun j => g ⟨i,j⟩) (V i).f (𝓝 (y i))) :
    d.Match f g ↔ b.Match x y :=
  let a := e.cheap (f := fun j => f j - g j) (x := fun i => x i - y i)
    fun i => (t i).sub (v i)
  let r := e.cheap (f := fun j => g j - f j) (x := fun i => y i - x i)
    fun i => (v i).sub (t i)
  ⟨fun h => ⟨a.mp h.sub, r.mp h.rev⟩, fun h => ⟨a.mpr h.sub, r.mpr h.rev⟩⟩

end Bill
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks
