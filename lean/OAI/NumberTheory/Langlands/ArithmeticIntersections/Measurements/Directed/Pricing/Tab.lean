module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.World

/-!
# Call budget calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

structure Tab (w : World I C H) (A B : Rack I C H)
    (f : Arr A.obj B.obj) (x r : ℝ) : Prop where
  safe : w.Safe A B f
  le : w.b.call A B f x ≤ r

abbrev Shut (w : World I C H) (A B : Rack I C H) (f : Arr A.obj B.obj) (x : ℝ) :=
  Tab w A B f x 0

variable {w : World I C H} {A B D : Rack I C H} {f : Arr A.obj B.obj} {x y r s : ℝ}

lemma tab (h : w.Safe A B f) (x) : Tab w A B f x (w.b.call A B f x) :=
  ⟨h,le_rfl⟩

namespace Tab

lemma mono (h : Tab w A B f x r) (a : x ≤ y) (b : r ≤ s) : Tab w A B f y s :=
  ⟨h.safe,(w.law.anti h.safe a).trans (h.le.trans b)⟩

lemma nonneg (h : Tab w A B f x r) : 0 ≤ r :=
  (w.law.nonneg h.safe x).trans h.le

lemma eq {g} (h : Tab w A B f x r) (e : ∀ᶠ i in w.t.fl, f i = g i) :
    Tab w A B g x r :=
  ⟨h.safe.congr e,by rw [← w.law.cong h.safe (h.safe.congr e) e]; exact h.le⟩

lemma seq {g} (h : Tab w A B f x r) (k : Tab w B D g y s) :
    Tab w A D (fun i => f i ≫ₐ g i) (x+y) (r+s) :=
  ⟨h.safe.seq k.safe,(w.law.seq h.safe k.safe x y).trans (add_le_add h.le k.le)⟩

lemma pre (h : Tab w A B f x r) (e : Link w D A) :
    Tab w D B (fun i => e.map i ≫ₐ f i) x r :=
  ⟨e.safe.seq h.safe,(e.call_pre_le h.safe _).trans h.le⟩

lemma post (h : Tab w A B f x r) (e : Link w B D) :
    Tab w A D (fun i => f i ≫ₐ e.map i) x r :=
  ⟨h.safe.seq e.safe,(e.call_post_le h.safe _).trans h.le⟩

lemma wr (h : Tab w A B f x r) (d : w.Valid D) :
    Tab w (A.pair D) (B.pair D) (fun i => f i ▷ₐ D.obj i) x (w.mass D * r) :=
  ⟨h.safe.tensor (safe_id d),
    (w.law.spectator h.safe d x).le.trans (mul_le_mul_of_nonneg_left h.le d.mass_pos.le)⟩

lemma wl (h : Tab w A B f x r) (d : w.Valid D) :
    Tab w (D.pair A) (D.pair B) (fun i => D.obj i ◁ₐ f i) x (w.mass D * r) :=
  ⟨(safe_id d).tensor h.safe,
    (w.spectator_left d h.safe x).le.trans (mul_le_mul_of_nonneg_left h.le d.mass_pos.le)⟩

lemma add {g} (h : Tab w A B f x r) (k : Tab w A B g x s) :
    Tab w A B (f+g) x (r+s) :=
  ⟨h.safe.add k.safe,(w.law.add h.safe k.safe x).trans (add_le_add h.le k.le)⟩

lemma neg (h : Tab w A B f x r) : Tab w A B (-f) x r :=
  ⟨h.safe.neg,by rw [w.law.neg h.safe]; exact h.le⟩

end Tab

namespace Shut

lemma van (h : Shut w A B f x) : w.b.call A B f x = 0 :=
  le_antisymm h.le (w.law.nonneg h.safe x)

lemma zero (h : w.Safe A B 0) (x) : Shut w A B 0 x :=
  ⟨h,(w.law.zero h x).le⟩

lemma seq {g} (h : Shut w A B f x) (k : Shut w B D g y) :
    Shut w A D (fun i => f i ≫ₐ g i) (x+y) :=
  (Tab.seq h k).mono le_rfl (zero_add _).le

lemma wr (h : Shut w A B f x) (d : w.Valid D) :
    Shut w (A.pair D) (B.pair D) (fun i => f i ▷ₐ D.obj i) x :=
  (Tab.wr h d).mono le_rfl (mul_zero _).le

lemma wl (h : Shut w A B f x) (d : w.Valid D) :
    Shut w (D.pair A) (D.pair B) (fun i => D.obj i ◁ₐ f i) x :=
  (Tab.wl h d).mono le_rfl (mul_zero _).le

lemma add {g} (h : Shut w A B f x) (k : Shut w A B g x) :
    Shut w A B (f+g) x :=
  (Tab.add h k).mono le_rfl (zero_add _).le

lemma finsum {J : Type} [Finite J] {f : J → Arr A.obj B.obj}
    (z : w.Safe A B 0) (h : ∀ j, Shut w A B (f j) x) :
    Shut w A B (fun i => ∑ᶠ j, f j i) x := by
  classical
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype]
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero z x
  | insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end Shut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
