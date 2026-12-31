module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Paper.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CaseData
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlotPeriod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script

/-!
# Panning a box to a branch
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open First Digit Real Filter Paper

structure Pan (o : OrdFrame) (p : Nat.Primes) where
  c : Case o
  ι : c.F →+* Cp p
  H : ℝ
  pos : 0 < H
  gauge : o.Width
  pure : gauge.Pure p
  ample : c.b.precision p H < gauge.w

namespace Pan

open ArithmeticGeometry.Langlands

variable {o : OrdFrame} {p : Nat.Primes} (r : Pan o p)

abbrev l (n : ℕ) := r.gauge.L n
abbrev D (n : ℕ) := vec r.c.F r.c.m r.gauge n

lemma power (n) : PPower p (r.D n) := r.pure.vec ..

abbrev color := readColor r.ι r.c.b.g
abbrev lattice := slot r.ι r.c.m r.gauge r.c.b.profile r.H
abbrev b := exp (-r.c.b.x)
def extra := (r.gauge.w - r.c.b.precision p r.H) / r.b / 2
lemma extra_pos : 0 < r.extra := div_pos (div_pos (sub_pos.mpr r.ample) (exp_pos _)) (by norm_num)
def cap (n : ℕ) := n.factorial * (r.H + r.extra) * r.b

open Story
abbrev cube := CaseData.cube r.c
lemma blank (n) : (r.cube n).Valid ∅ := CaseData.valid _ (by simp [Boxable]) _

def core (n : ℕ) : Sweep p :=
  ⟨(r.cube n).a,r.b,n.factorial * r.H,(r.blank n).a_pos,(r.blank n).lt,
    (r.blank n).b_small.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast p.prop.two_le) (r.blank n).a_pos.le),
    mul_nonneg (by positivity) r.pos.le⟩

lemma cap_ok (n) : (r.core n).b * (r.core n).h ≤ r.cap n := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right r.extra_pos.le) (Nat.cast_nonneg _)) (exp_pos _).le

abbrev lists (n) := List (Row p (r.D n))
abbrev good (n) (rs : r.lists n) :=
  Prism (r.c.m.ι n) (r.l n) r.color (r.c.b.q n) (r.cap n) rs

def rails (n) : r.lists n := Classical.epsilon (r.good n)

lemma fee :
    r.c.b.precision p (r.H+r.extra) < r.gauge.w := by
  have : r.extra * exp (-r.c.b.x) = (r.gauge.w - r.c.b.precision p r.H) / 2 := by
    unfold extra b; field_simp
  have h := r.ample
  unfold Bin.precision at *
  linarith

lemma exposed [BoxBranchAPI] [Measurements.ProfileAPI] :
    ∀ᶠ n in o.U.f, r.good n (r.rails n) := by
  filter_upwards [r.c.b.eventually_mem_boxSlice r.ι r.pure r.fee] with n hn
  obtain ⟨a,ha,h⟩ := hn
  obtain ⟨k,hk⟩ := r.pure n
  obtain ⟨rs,H⟩ := prism (r.c.m.ι n) (r.l n) r.color (r.c.b.q n) (a := a) hk (by
    rwa [Paper.slit,Measurements.Reading.slice_rat])
  exact Classical.epsilon_spec (p := r.good n)
    ⟨rs,fun x t ht => H x t (ht.trans ha)⟩

def surface (n : ℕ) := (r.core n).target (r.rails n)

end Pan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
