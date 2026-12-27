module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide

/-!
### Numerical estimate at short edge

For the normalized lengths of short-edge slots at two free axes,
a motion derivative. The change on endpoints may be:

* small width change (increases by pins);
* transfer of a moderate mean from one end to the other;
* movement in the seam by a low-energy pad (no condition on
  background seam here).

Importantly we only bound *change*, uniformly in the endpoint widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2

/-- Two-axis determinant. -/
def area (p : Seam) (x y : ℝ) :=
  x*y - p.energy

/-- Two-axis determinant difference under the short-edge seam subtraction. -/
def strip (s p : Seam) (x y : ℝ) :=
  area p x y - area (p-s) (x - mass s) (y - mass (rev s))

lemma strip_eq (s p : Seam) (x y : ℝ) :
    strip s p x y =
      mass s * y + mass (rev s) * x - mass s * mass (rev s) + s.energy - p.cross s := by
  unfold strip area
  rw [Seam.toProfile_sub, p.bv.energy_sub s.bv]
  ring

lemma strip_delta (s p p' : Seam) (x y x' y' : ℝ) :
    strip s p' x' y' - strip s p x y ≤
      mass s * ((x'-x)+(y'-y)) +
      |mass s - mass (rev s)| * |x'-x| +
      s.energy + (p'-p).energy := by
  have hw : (mass (rev s) - mass s) * (x'-x) ≤
      |mass s - mass (rev s)| * |x'-x| := by
    rw [abs_sub_comm, ← abs_mul]
    exact le_abs_self _
  have h := ((p'-p).toProfile + s.toProfile).energy_nonneg
  rw [Profile.energy_add] at h
  have hc : p'.cross s = p.cross s + (p'-p).cross s := by
    rw [← p.bv.cross_add_left (p'-p).bv s.bv, Seam.toProfile_sub]
    congr 1
    abel
  rw [strip_eq, strip_eq, hc]
  linarith

structure Flash (s : Seam) (w ε : ℝ) : Prop where
  nonneg : 0 ≤ s
  small : mass s ≤ w
  ε_nonneg : 0 ≤ ε
  discrepancy : |mass s - mass (rev s)| ≤ 2*ε*w
  energy : s.energy ≤ ε*w

theorem Edge.flash {α : Type} {u : α → ℝ} (E : Edge u) (i : α) :
    Flash (E.s i) (E.w i) (E.ε i) :=
  ⟨E.nonneg i, E.left.mass_le E.w_nonneg E.ε_nonneg i,
    E.ε_nonneg i, E.discrepancy i, E.energy i⟩

namespace Flash
variable {s p p' : Seam} {x y x' y' w ε M : ℝ}

theorem w_nonneg (h : Flash s w ε) : 0 ≤ w :=
  (map_nonneg mass h.nonneg).trans h.small

theorem strip (h : Flash s w ε)
    (hx : |x'-x| ≤ M) (ht : (x'-x)+(y'-y) ≤ M*ε)
    (hp : (p'-p).energy ≤ ε*w) :
    strip s p' x' y' - strip s p x y ≤ ε*w * (3*M+2) := by
  have hm := (abs_nonneg _).trans hx
  have hu := h.ε_nonneg
  have hw := h.w_nonneg
  have h₁ := (mul_le_mul_of_nonneg_left ht (map_nonneg mass h.nonneg)).trans
    (mul_le_mul_of_nonneg_right h.small (by positivity))
  have h₂ := mul_le_mul h.discrepancy hx (abs_nonneg _) (by positivity)
  exact (strip_delta ..).trans (by linarith only [h₁,h₂,h.energy,hp])

end Flash

variable {I P : Type*} [AddCommGroup P] [PartialOrder P] [Mass P ℝ]

/-- Euler length parameters for a word over the ordinary twist group.
At this layer we use only mean shifts and high costs.
The coefficient can include normalizations depending on the sensor. -/
structure Charge (I : Type*) where
  c : ℝ
  mean : I → ℝ
  hi : I → ℝ
  nonneg : 0 ≤ c

namespace Charge
variable (A : Charge I) (D : Twist I P Seam)

/-- Weighted width. -/
def wd (i : I) := D.width i + A.mean i

variable [Finite I]

theorem wd_add (F : Twist I P Seam) (i : I) :
    A.wd (D+F) i = A.wd D i + F.width i := by simp [wd]; ring

theorem wd_sub (F : Twist I P Seam) (i : I) :
    A.wd (D-F) i = A.wd D i - F.width i := by simp [wd]; ring

end Charge

open Charge

/-- Small-mass movement fee (unary at either endpoint or pad). -/
structure Fee (w ε : ℝ) (x y : I) (F : Twist I P Seam) : Prop where
  nonneg : 0 ≤ F
  left : F.width x ≤ 10*ε
  right : F.width y ≤ 10*ε
  width (i : I) : i ∉ ({x,y} : Set I) → F.width i = 0
  seam (i : I) : i ∉ ({x,y} : Set I) → ∀ j, F.seam i j = 0
  energy : (F.seam x y).energy ≤ ε*w

/-- Mean transfer (with high costs unaffected on spectators). -/
structure Transfer (x y : I) (A B : Charge I) : Prop where
  coeff : A.c = B.c
  outside (i : I) : i ∉ ({x,y} : Set I) → A.hi i = B.hi i
  trade : A.mean x + A.mean y = B.mean x + B.mean y

variable {w ε : ℝ} {x y : I} {F : Twist I P Seam} {A B : Charge I}

theorem Transfer.refl (x y : I) (A : Charge I) : Transfer x y A A :=
  ⟨rfl, fun _ _ => rfl, rfl⟩

theorem Transfer.change [Finite I] (h : Transfer x y A B) (hF : Fee w ε x y F)
    {s} (flash : Flash s w ε) (hε' : ε ≤ 1) (D : Twist I P Seam) :
    strip s ((D+F).seam x y) (B.wd (D+F) x) (B.wd (D+F) y) -
      strip s (D.seam x y) (A.wd D x) (A.wd D y) ≤
    ε*w * (3*(20 + |B.mean x - A.mean x|) + 2) := by
  have hε := flash.ε_nonneg
  apply flash.strip
  · rw [wd_add, wd, wd, show D.width x + B.mean x + F.width x - (D.width x + A.mean x)
        = F.width x + (B.mean x - A.mean x) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (Twist.width_nonneg hF.nonneg x)]
    linarith [hF.left]
  · rw [wd_add, wd_add]
    unfold wd
    linarith only [hF.left, hF.right, h.trade,
      mul_nonneg (abs_nonneg (B.mean x - A.mean x)) hε]
  · simpa using hF.energy

namespace Fee

theorem unary (hε : 0 ≤ ε) (hw : 0 ≤ w) {i : I} (hi : i ∈ ({x,y} : Set I))
    {p : P} (hp : 0 ≤ p) (hm : mass p ≤ 10*ε) :
    Fee w ε x y (Twist.unary i p) := by
  classical
  have bound (j : I) :
      (Twist.unary (S := Seam) i p).width j ≤ 10*ε := by
    rw [Twist.width_unary]; split
    · exact hm
    · positivity
  refine ⟨Twist.unary_nonneg _ hp, bound x, bound y, fun j hj => ?_, by simp, ?_⟩
  · exact Twist.width_unary_ne (by rintro rfl; contradiction) p
  · simpa using mul_nonneg hε hw

theorem pair (ne : x ≠ y) {p : Seam} (hp : 0 ≤ p)
    (hx : mass p ≤ 10*ε) (hy : mass (rev p) ≤ 10*ε) (h : p.energy ≤ ε*w) :
    Fee w ε x y (Twist.pair (P:=P) x y p) := by
  classical
  refine ⟨Twist.pair_nonneg _ _ hp, by simpa [ne], by simpa [ne],
    fun i hi => ?_, fun i hi j => ?_, by simpa [ne]⟩
  · have : i ≠ x ∧ i ≠ y := by simpa using hi
    simp [this]
  · have : i ≠ x ∧ i ≠ y := by simpa using hi
    simp [SeamTuple.pair_apply, this]

end Fee

theorem Edge.Pad.fee {α : Type} {u : α → ℝ} {E : Edge u} {δ}
    (Z : E.Pad δ) (i : α) (ne : x ≠ y) :
    Fee (E.w i) (E.ε i) x y (Twist.pair (P:=P) x y (Z.z i)) := by
  have he := le_mul_of_one_le_left (E.ε_nonneg i) (show (1:ℝ) ≤ 10 by norm_num)
  exact Fee.pair ne (Z.nonneg i) ((Z.left i).trans he) ((Z.right i).trans he) (Z.energy i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
