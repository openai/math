module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Nib
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading

/-!
The MS coarse reading predicate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']

variable {D : Stage p N κ} {w v : World D}
variable {x : Book N} {X Y Z : Raw p Ls} {b d : ℝ} {q : ℚ≥0}

def One (w : World D) (x : Book N) (X : Raw p Ls) (b : ℝ) (q : ℚ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in D.U,
    PriceTag (D.c n) (D.bg n) (w.k n) x (q*b) (power (D.c n).frame q (X n)) ε

/-- Each finite-exponent token is free. -/
structure Coarse (w : World D) (x : Book N) (X : Raw p Ls) (b : ℝ) : Prop where
  openX : w.Open X
  all : ∀ q, One w x X b q

/-- Simultaneous finite-list request. -/
def menu (c : LocalScene p N) (X : Signal p L) (b : ℝ) {I : Type} [Finite I] (m : I → ℚ≥0) :
    Tray c.s p L where
  I := I
  score i := m i * b
  val i := power c.frame (m i) X

def FreeMenu (w : World D) (x : Book N) (X : Raw p Ls) (b : ℝ) {I : Type} [Finite I]
    (m : I → ℚ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in D.U,
    Nib (D.c n) (D.bg n) (w.k n) x (menu (D.c n) (X n) b m) ε

namespace Coarse

variable [Process] [Helpers]

lemma simultaneous (h : Coarse w x X b) {I : Type} [Finite I] (m : I → ℚ≥0) :
    FreeMenu w x X b m := by
  intro ε e
  cases nonempty_fintype I
  let a := ε / (Fintype.card I + 1)
  have p : (0 : ℝ) < Fintype.card I + 1 := by positivity
  have g : 0 < a := div_pos e p
  filter_upwards [w.good,eventually_all.mpr fun i => h.all (m i) a g] with n k l
  obtain ⟨A,t,_,s⟩ := Nib.collect (S := Finset.univ) k (fun i _ => l i)
  refine (t.make (fun i => (l i).proper) (fun i =>
    (Tray.covers_of_eq (fun j => s j (Finset.mem_univ (j : I)))).makes i)).mono ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have y : a * (Fintype.card I + 1) = ε := div_mul_cancel₀ _ p.ne'
  linarith

theorem iff_menus (k : w.Open X) : Coarse w x X b ↔
    ∀ {I : Type} [Finite I] (m : I → ℚ≥0), (∃ i, m i = 0) → FreeMenu w x X b m := by
  refine ⟨fun h _ _ m _ => h.simultaneous m, fun h => ⟨k,fun q ε e => ?_⟩⟩
  let m (j : Bool) := if j then q else 0
  filter_upwards [h m ⟨false,rfl⟩ ε e] with n l
  refine l.make (Tray.legal_option.mpr (l.legal true)) (Tray.Covers.makes
    (Tray.covers_of_eq ?_))
  rintro (_|_)
  · exact ⟨false, by simp [menu,m];rfl⟩
  · exact ⟨true,le_rfl,rfl⟩


omit [Process] [Helpers] in
lemma extend (h : Coarse w x X b) (hv : w ≤ v) : Coarse v x X b := by
  refine ⟨h.openX.extend hv,fun q ε e => ?_⟩
  filter_upwards [h.all q ε e,World.sub hv,v.good] with _ h s g using h.extend s g

lemma reflect (l : w.Open X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v, w.Cost v ε ∧ Coarse v x X b) : Coarse w x X b := by
  refine ⟨l,fun q ε e => ?_⟩
  obtain ⟨_,k,g⟩ := h (ε/4) (by positivity)
  filter_upwards [k (ε/2) (by linarith),g.all q _ (half_pos e),l] with _ k g l
  exact (g.reflect (Tray.legal_option.mpr (l.power _ _)) k).mono (by linarith)

lemma of_free (h : Coarse v x X b) (k : w.Free v) (l : w.Open X) : Coarse w x X b :=
  reflect l (fun _ e => ⟨_,k.mono e.le,h⟩)

lemma mono (h : Coarse w x X b) (e : d ≤ b) : Coarse w x X d :=
  ⟨h.openX,fun q _ p => (h.all q _ p).mono fun _ h =>
    h.cheaper (mul_le_mul_of_nonneg_left e (by positivity))⟩

end Coarse


lemma one_of_step (h : w.Has (D.step x X b q)) : One w x X b q :=
  fun _ e => (h _ e).mono fun _ k => Nib.tag k

variable [Process] [Helpers]
open Topology

lemma one_of_lt (h : ∀ d < b, One w x X d q) : One w x X b q := by
  intro ε e
  have t : ContinuousAt (fun d : ℝ => (q:ℝ)*d) b := by fun_prop
  obtain ⟨d,hd,g⟩ := (eventually_mem_nhdsWithin.and
    ((t.eventually (lt_mem_nhds (sub_lt_self _ (half_pos e)))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio b)))).exists
  exact (h d hd _ (half_pos e)).mono fun _ l => (l.upgrade (half_pos e).le g.le).mono (by linarith)

lemma coarse_of_lt (h : ∀ d < b, Coarse w x X d) : Coarse w x X b :=
  let ⟨_,e⟩ := exists_lt b
  ⟨(h _ e).openX,fun q => one_of_lt (fun _ e => (h _ e).all q)⟩

lemma coarse_read (l : w.Open X) (h : w.Read x X b) : Coarse w x X b :=
  ⟨l,fun q => one_of_lt (fun _ e => one_of_step (h _ e q))⟩


lemma Coarse.mul (h : Coarse w x X b) (g : Coarse w x Y d) (l : w.Open (X*Y)) :
    Coarse w x (X*Y) (b+d) := by
  refine ⟨l,fun q ε e => ?_⟩
  filter_upwards [h.all q _ (half_pos e),g.all q _ (half_pos e)]
    with _ a k
  rw [Pi.mul_apply,mul_add,power_mul]
  exact (a.mul k).mono (by linarith)

lemma Coarse.neg (h : Coarse w x X b) : Coarse w x (-X) b := by
  have s : Coarse w x (-1) 0 := coarse_read
    (World.liveAt_one (t := 0)).isOpen.neg World.read_one.neg
  simpa using h.mul s (by simpa using h.openX.neg)

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
