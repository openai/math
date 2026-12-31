module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Mesh

/-!
# Slope gates

`cap` cuts inside the positive frequencies (above an infinitesimal threshold),
exactly at a line through zero. `fin` adds an arbitrarily split remainder on the
rest (still cutting correctly in standard parts).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

def sg : Bool → ℝ
 | true => 1
 | false => -1

@[simp] lemma sg_not (s) : sg (!s) = -sg s := by cases s <;> simp [sg]

@[simp] lemma abs_sg (s) : |sg s| = 1 := by cases s <;> simp [sg]

namespace Air

variable (D : Tube)


lemma low_high (i : Chart) (v : Plane) (t : ℕ → Bar) (x) :
    cut D i (fun n => low v (t n)) x + cut D i (fun n => high v (t n)) x = x := by
  induction x using hence
  exact same (.of_forall fun _ => split ..)

lemma under_cut {i v c b} (h : ∀ᶠ n in D.f, ∀ q ∈ c n, ⟪v,q⟫ ≤ b)
    (x) : Under i v b (cut D i c x) := by
  induction x using hence
  exact Under.iff.mpr (h.mono fun _ hc => Margin.of_on (CellCuts.on_proj ..) hc)

lemma low_bound (i v) (t : ℕ → Bar) {a : ℝ}
    (h : Tendsto (fun n => (t n : ℝ)) D.f (𝓝 a)) (x) :
    Bound i v a (cut D i (fun n => low v (t n)) x) := by
  intro b hb
  exact under_cut D ((h.eventually (gt_mem_nhds hb)).mono fun _ l _ hq =>
    ((mem_low.mp hq).trans l).le) x

lemma high_bound (i v) (t : ℕ → Bar) {a : ℝ}
    (h : Tendsto (fun n => (t n : ℝ)) D.f (𝓝 a)) (x) :
    Bound i (-v) (-a) (cut D i (fun n => high v (t n)) x) :=
  low_bound D i _ (fun n => -(t n)) h.neg x

lemma under_kill {i v b} {x : Air D} (hx : Under i v b x)
    {c} (hc : ∀ n q, q ∈ c n → b < ⟪v,q⟫) : cut D i c x = 0 := by
  induction x using hence
  exact same ((Under.iff.mp hx).mono fun n hn => hn.tight (D.tight _) _ (hc n))


def ray (t : ℝ) (s : Bool) := -sg s • D.tilt t

@[simp] lemma ray_not (t s) : ray D t (!s) = -ray D t s := by simp [ray]

def tiny (n : ℕ) : Bar := ⟨1/(n+1), by positivity⟩

lemma tiny_pos (n) : 0 < (tiny n : ℝ) := by unfold tiny; dsimp; positivity

lemma tiny_limit : Tendsto (fun n => (tiny n : ℝ)) D.f (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left D.free

def pos (n) := high D.v (tiny n)
def veil (n) := low D.v (tiny n)

def front := cut D .ab (pos D)
def back := cut D .ab (veil D)

lemma front_in (i) : front D = cut D i (pos D) := by
  ext x
  induction x using hence
  exact same (.of_forall fun _ => by dsimp [pos]; rw [D.shared_high i])

lemma back_in (i) : back D = cut D i (veil D) := by
  ext x
  induction x using hence
  exact same (.of_forall fun _ => by dsimp [veil]; rw [D.shared i])

lemma back_front (x) : back D x + front D x = x := low_high ..

lemma back_bound (x) : Bound .ab D.v 0 (back D x) := low_bound D _ _ tiny (tiny_limit D) x

lemma back_pure {a x} (ha : 0 < a) (hx : Pure a x) : back D x = 0 :=
  (back_bound D x).eq_zero (hx.cut ..).lo (by linarith)

lemma front_pure {a x} (ha : 0 < a) (hx : Pure a x) : front D x = x := by
  simpa [back_pure D ha hx] using back_front D x

lemma front_cap_cut (t s n) : (pos D n).CanCut (ray D t s) 0 := by

  have h : ray D t s ≠ 0 := smul_ne_zero (by cases s <;> simp [sg]) (D.apart t)
  exact .inr ⟨h,fun k => (tiny_pos n).not_gt (by simpa using mem_high.mp k)⟩

def ear (t s n) := (pos D n).cut _ _ (front_cap_cut D t s n)
def cap (i t s) := cut D i (ear D t s)

lemma ear_not (t s n) :
    ear D t (!s) n = (pos D n).cut _ _ (front_cap_cut D t s n).neg := by
  ext; simp [ear]

lemma caps (i t s x) : cap D i t s x + cap D i t (!s) x = front D x := by
  rw [front_in D i]
  induction x using hence with | _ f =>
  refine same (.of_forall fun n => ?_)
  dsimp; rw [ear_not]
  simpa [ear] using (D.cuts i).sum_proj (Cell.subdivision_cut (front_cap_cut D t s n)) (f n)

lemma front_cap (i t s x) : front D (cap D i t s x) = cap D i t s x := by
  rw [front_in D i]
  induction x using hence
  exact same (.of_forall fun n => (CellCuts.on_proj ..).mono (Cell.cut_le _))

lemma cap_front (i t s x) : cap D i t s (front D x) = cap D i t s x := by
  unfold cap; rw [front_in D i,cuts,← front_in]
  exact front_cap ..

lemma under_cap (i t s x) : Under i (ray D t s) 0 (cap D i t s x) :=
  under_cut D (.of_forall fun _ _ h => (Cell.mem_cut.mp h).2.le) x


lemma cap_zero {i t s x} (h : Under i (ray D t (!s)) 0 x) : cap D i t s x = 0 :=
  under_kill D h (fun _ _ h => by
    rw [ray_not,inner_neg_left]
    exact neg_pos.mpr (Cell.mem_cut.mp h).2)

lemma cap_full {i t s x} (h : Under i (ray D t s) 0 x) :
    cap D i t s x = front D x := by
  have h' : cap D i t (!s) x = 0 := cap_zero D (by simpa)
  simpa [h'] using caps D i t s x

def flap (i : Chart) (t : ℝ) (s : Bool) : Air D →+ Air D :=
  if s then cut D i (fun n => low (ray D t true) (tiny n))
  else cut D i (fun n => high (ray D t true) (tiny n))

/-- Full split, chosen arbitrarily near axial zero. -/
def fin (i t s) := cap D i t s + (flap D i t s).comp (back D)

lemma fin_eq (i t s x) : fin D i t s x =
    cap D i t s x + flap D i t s (back D x) := rfl

lemma fins (i t x) : fin D i t true x + fin D i t false x = x := by
  rw [fin_eq,fin_eq,add_add_add_comm,show false = !true from rfl,caps]
  rw [show flap D i t true (back D x) + flap D i t (!true) (back D x) = back D x from low_high ..]
  rw [add_comm, back_front]

lemma fin_pure {a x} (ha : 0 < a) (hx : Pure a x) (i t s) :
    fin D i t s x = cap D i t s x := by
  rw [fin_eq,back_pure D ha hx,map_zero,add_zero]


lemma fin_bound (i t s x) : Bound i (ray D t s) 0 (fin D i t s x) := by
  refine (under_cap D i t s x).bound.add ?_
  cases s
  · rw [show false = !true from rfl,ray_not]
    simpa [flap] using high_bound D i (ray D t true) _ (tiny_limit D) (back D x)
  · exact low_bound D i _ _ (tiny_limit D) (back D x)

/-! ## Exact facets -/

def Rises (x : Air D) := Under .ab (-D.v) 0 x

def Palm (i t s) (x : Air D) := Rises D x ∧ Under i (ray D t s) 0 x

def Box (i a b) (x : Air D) := Palm D i a true x ∧ Palm D i b false x

variable {D}
variable {x y : Air D} {i : Chart} {t u : ℝ} {s : Bool}

lemma Rises.at' (h : Rises D x) (j) : Under j (-D.v) 0 x :=
  (Under.shared (.inr rfl)).mp h

lemma Rises.cut (h : Rises D x) (j c) : Rises D (cut D j c x) :=
  (Under.shared (.inr rfl)).mp ((h.at' j).cut c)

lemma front_rises (x : Air D) : Rises D (front D x) :=
  under_cut D (.of_forall fun n _ h => by
    rw [inner_neg_left]; exact neg_nonpos.mpr ((tiny_pos n).trans (mem_high.mp h)).le) x


lemma cap_palm (i t s) (x : Air D) : Palm D i t s (cap D i t s x) :=
  ⟨by rw [← front_cap]; exact front_rises _, under_cap ..⟩

lemma Rises.neg (h : Rises D x) : Rises D (-x) := Under.neg h

lemma Rises.add (h : Rises D x) (k : Rises D y) : Rises D (x+y) := Under.add h k

lemma Rises.mul (h : Rises D x) (k : Rises D y) : Rises D (x*y) :=
  (Under.mul h k).mono (by simp)

namespace Palm

lemma zero : Palm D i t s 0 := ⟨Under.zero,Under.zero⟩
lemma one : Palm D i t s 1 := ⟨Under.one,Under.one⟩

lemma neg (h : Palm D i t s x) : Palm D i t s (-x) := ⟨h.1.neg,h.2.neg⟩

lemma add (h : Palm D i t s x) (k : Palm D i t s y) : Palm D i t s (x+y) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

lemma sub (h : Palm D i t s x) (k : Palm D i t s y) : Palm D i t s (x-y) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Palm D i t s x) (k : Palm D i t s y) : Palm D i t s (x*y) :=
  ⟨h.1.mul k.1,(h.2.mul k.2).mono (by simp)⟩

lemma cut (h : Palm D i t s x) (c) : Palm D i t s (cut D i c x) :=
  ⟨h.1.cut _ _,h.2.cut _⟩


lemma above (h : Palm D i t true x) (l : u ≤ t) : Palm D i u true x := by
  refine ⟨h.1,?_⟩
  rw [show ray D u true = ray D t true + (t-u) • (-D.v) by simp [ray,sg,Plot.tilt,sub_smul]]
  exact (h.2.sum ((h.1.at' i).smul (sub_nonneg.mpr l))).mono (by simp)

lemma below (h : Palm D i t false x) (l : t ≤ u) : Palm D i u false x := by
  refine ⟨h.1,?_⟩
  rw [show ray D u false = ray D t false + (u-t) • (-D.v) by
    simp [ray,sg,Plot.tilt,sub_smul]]
  exact (h.2.sum ((h.1.at' i).smul (sub_nonneg.mpr l))).mono (by simp)

end Palm

variable (D)

/-- Window by differencing upper caps. -/
def slot (i a b) := cap D i a true - cap D i b true

lemma slot_eq (i a b x) :
    slot D i a b x = cap D i a true x - cap D i b true x := rfl

lemma slot_box (i) {a b} (h : a ≤ b) (x) : Box D i a b (slot D i a b x) := by
  refine ⟨(cap_palm ..).sub ((cap_palm ..).above h), ?_⟩
  have : slot D i a b x = cap D i b (!true) x - cap D i a (!true) x := by
    rw [slot_eq, sub_eq_sub_iff_add_eq_add, caps, add_comm, caps]
  rw [this]
  exact (cap_palm ..).sub ((cap_palm ..).below h)


/-! ## Fraction gate at a spot -/

open Mesh

def post (a : ℝ) (n) (k : Partn n) : Bar :=
  ⟨max (tiny n : ℝ) (a * mid D n k),
    ((tiny_pos n).trans_le (le_max_left ..)).ne'⟩

def gate (w : Shard) (a : ℝ) := cut D .ab (fun n => high D.v (post D a n (w n)))

lemma gate_decide (w) {a : ℝ} (ha : 0 < a) {v : ℝ} (hv : 0 < v)
    (h : stamp D w = v) {f} {x : Air D} (hx : Pure (f*v) x) :
    (a < f → gate D w a x = x) ∧ (f < a → gate D w a x = 0) := by
  let t n := post D a n (w n)
  have ht : Tendsto (fun n => (t n : ℝ)) D.f (𝓝 (a*v)) := by
    have hm : Tendsto (samp D w) D.f (𝓝 v) := EReal.tendsto_coe.mp (h ▸ tendsto_samp D w)
    exact (max_eq_right (mul_pos ha hv).le) ▸ (tiny_limit D).max (hm.const_mul a)
  constructor
  · intro l
    have m := (low_bound D .ab D.v t ht x).eq_zero (hx.cut _ _).lo
      (by linarith [mul_lt_mul_of_pos_right l hv])
    simpa [m] using! low_high D .ab D.v t x
  · intro l
    exact (hx.cut .ab _).up.eq_zero (high_bound D .ab D.v t ht x)
      (by linarith [mul_lt_mul_of_pos_right l hv])

end Air

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
