module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Plot
public import Mathlib.Order.Filter.Germ.Basic

/-!
# The tube: algebraic ultrapower

Three charts, common axial bands, axial marks.
Working also on pieces far from the sector, even with negative frequencies,
for full kernel identities.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false


structure Tube extends Plot where
  ul : Ultrafilter ℕ
  free : (ul : Filter ℕ) ≤ atTop

variable (D : Tube)

abbrev Tube.f := (D.ul : Filter ℕ)

def Air (D : Tube) : Type 1 := Germ D.f D.R

namespace Air

instance : CommRing (Air D) := by unfold Air; infer_instance

variable {D}

def feed (a : ℕ → D.R) : Air D := (a : Germ D.f _)

@[elab_as_elim] theorem hence {p : Air D → Prop}
    (h : ∀ a, p (feed a)) (x) : p x := Germ.inductionOn x h

lemma same {a b : ℕ → D.R} (h : ∀ᶠ n in D.ul, a n = b n) :
    feed a = feed b := Germ.coe_eq.mpr h

variable (D)

def const : D.R →+* Air D where
  toFun x := feed fun _ => x
  map_zero' := rfl
  map_add' := by intros; rfl
  map_one' := rfl
  map_mul' := by intros; rfl

def cut (i : Chart) (c : ℕ → Cell Plane) : Air D →+ Air D where
  toFun := Germ.map' (fun a n => (D.cuts i).proj (c n) (a n))
    fun _ _ h => h.mono fun _ => congrArg _
  map_zero' := same (.of_forall fun _ => map_zero _)
  map_add' := hence fun _ => hence fun _ => same (.of_forall fun _ => map_add ..)

lemma cuts (i : Chart) (c e : ℕ → Cell Plane) (x) :
    cut D i c (cut D i e x) = cut D i e (cut D i c x) := by
  induction x using hence
  exact same (.of_forall fun _ => CellCuts.proj_comm ..)


variable {D}

def Under (i : Chart) (v : Plane) (b : ℝ) (x : Air D) :=
  Germ.LiftPred (Margin (D.cuts i) v b) x

def Bound (i : Chart) (v : Plane) (b : ℝ) (x : Air D) :=
  ∀ c, b < c → Under i v c x

variable {i j : Chart} {v w : Plane} {a b : ℝ} {x y : Air D}

namespace Under

lemma iff {f : ℕ → D.R} : Under i v b (feed f) ↔
    ∀ᶠ n in D.ul, Margin (D.cuts i) v b (f n) := Germ.liftPred_coe

lemma const' {x : D.R} :
    Under i v b (const D x) ↔ Margin (D.cuts i) v b x :=
  iff.trans eventually_const

lemma zero : Under i v b (0 : Air D) := const'.mpr Margin.zero

lemma one : Under i v 0 (1 : Air D) := const'.mpr Margin.one

lemma add : Under i v b x → Under i v b y → Under i v b (x+y) := by
  induction x using hence; induction y using hence
  exact fun h k => iff.mpr (((iff.mp h).and (iff.mp k)).mono fun _ p => p.1.add p.2)

lemma neg : Under i v b x → Under i v b (-x) := by
  induction x using hence
  exact fun h => iff.mpr ((iff.mp h).mono fun _ => Margin.neg)


lemma mono (hx : Under i v a x) (h : a ≤ b) : Under i v b x := by
  induction x using hence
  exact iff.mpr ((iff.mp hx).mono fun _ p => p.mono h)

lemma sum (hx : Under i v a x) (k : Under i w b x) :
    Under i (v+w) (a+b) x := by
  induction x using hence
  exact iff.mpr (((iff.mp hx).and (iff.mp k)).mono fun _ p => p.1.sum p.2)

lemma smul (hx : Under i v a x) (h : 0 ≤ b) : Under i (b • v) (b*a) x := by
  induction x using hence
  exact iff.mpr ((iff.mp hx).mono fun _ p => p.smul h)

lemma mul (hx : Under i v a x) (hy : Under i v b y) : Under i v (a+b) (x*y) := by
  induction x using hence; induction y using hence
  exact iff.mpr (((iff.mp hx).and (iff.mp hy)).mono fun _ p => p.1.mul p.2)

lemma cut (hx : Under i v a x) (c) : Under i v a (cut D i c x) := by
  induction x using hence
  exact iff.mpr ((iff.mp hx).mono fun _ p => p.proj _)

lemma eq_zero (hx : Under i 0 a x) (h : a < 0) : x = 0 := by
  induction x using hence
  exact same ((iff.mp hx).mono fun _ p => p.eq_zero h)

lemma shared (hv : v = D.v ∨ v = -D.v) : Under i v a x ↔ Under j v a x := by
  induction x using hence
  rw [iff,iff]
  rcases hv with rfl|rfl
  · simp_rw [D.same i, D.same j]
  · simp_rw [D.same_neg i, D.same_neg j]

lemma bound (hx : Under i v a x) : Bound i v a x := fun _ h => hx.mono h.le

end Under


namespace Bound

lemma add (hx : Bound i v a x) (hy : Bound i v a y) : Bound i v a (x+y) :=
  fun _ h => (hx _ h).add (hy _ h)

lemma neg (hx : Bound i v a x) : Bound i v a (-x) := fun _ h => (hx _ h).neg

lemma mono (hx : Bound i v a x) (h : a ≤ b) : Bound i v b x :=
  fun _ k => hx _ (h.trans_lt k)

lemma sum (hx : Bound i v a x) (hy : Bound i w b x) :
    Bound i (v+w) (a+b) x := by
  intro c hc
  exact ((hx ((a-b+c)/2) (by linarith)).sum (hy ((b-a+c)/2) (by linarith))).mono
    (by linarith)

lemma mul (hx : Bound i v a x) (hy : Bound i v b y) : Bound i v (a+b) (x*y) := by
  intro c hc
  exact ((hx ((a-b+c)/2) (by linarith)).mul (hy ((b-a+c)/2) (by linarith))).mono
    (by linarith)

lemma smul (hx : Bound i v a x) (h : 0 ≤ b) : Bound i (b • v) (b*a) x := by
  intro c hc
  rcases h.eq_or_lt with e|p
  · exact ((hx (a+1) (by linarith)).smul h).mono (by subst b; simpa using hc.le)
  exact ((hx (c/b) ((lt_div_iff₀' p).mpr hc)).smul h).mono (by rw [mul_div_cancel₀ _ p.ne'])

lemma eq_zero (hx : Bound i v a x) (hy : Bound i (-v) b x) (h : a+b < 0) :
    x = 0 := by
  obtain ⟨r,l,u⟩ := exists_between h
  have := hx.sum hy r l
  rw [add_neg_cancel] at this
  exact this.eq_zero u


lemma shared (hx : Bound i v a x) (j) (hv : v = D.v ∨ v = -D.v) :
    Bound j v a x := fun _ h => (Under.shared hv).mp (hx _ h)

lemma axial_cut (hx : Bound i v a x) (hv : v = D.v ∨ v = -D.v) (j c) :
    Bound i v a (cut D j c x) :=
  fun _ h => (Under.shared hv).mp ((hx.shared _ hv _ h).cut _)

end Bound

/-- Homogeneous of axial mark a. -/
structure Pure (a : ℝ) (x : Air D) : Prop where
  up : Bound .ab D.v a x
  lo : Bound .ab (-D.v) (-a) x

lemma Pure.same (h : Pure a x) (k : Pure b x) (ne : x ≠ 0) : a = b := by
  rcases lt_trichotomy a b with l|e|l
  · exact (ne (h.up.eq_zero k.lo (by linarith))).elim
  · exact e
  · exact (ne (k.up.eq_zero h.lo (by linarith))).elim

lemma Pure.axis (h : Pure a x) (i : Chart) (r : ℝ) : Bound i (r • D.v) (r*a) x := by
  rcases le_total 0 r with hr | hr
  · exact (h.up.shared i (.inl rfl)).smul hr
  · simpa using (h.lo.shared i (.inr rfl)).smul (neg_nonneg.mpr hr)

lemma Pure.cut (h : Pure a x) (i c) : Pure a (cut D i c x) :=
  ⟨h.up.axial_cut (.inl rfl) i c, h.lo.axial_cut (.inr rfl) i c⟩

lemma Pure.mul (h : Pure a x) (k : Pure b y) : Pure (a+b) (x*y) :=
  ⟨h.up.mul k.up, by rw [neg_add]; exact h.lo.mul k.lo⟩


lemma Pure.one : Pure 0 (1 : Air D) := ⟨Under.one.bound, by rw [neg_zero]; exact Under.one.bound⟩

end Air


end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
