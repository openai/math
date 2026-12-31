module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Near
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Clip

/-! Charge: mean footprint plus excess integrals on any covered call windows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


open intervalIntegral

lemma Berth.call_cont {g : Gap F} {p : Nat.Primes} {x : F} {Y : ℝ → F} {s r e}
    (h : Berth g p x Y s r e) : Continuous (buoy g p x Y s) := by
  refine LipschitzWith.continuous (K := ⟨r,h.film.nonneg⟩) (lipschitzWith_iff_dist_le_mul.mpr ?_)
  intro a b
  wlog le : b ≤ a generalizing a b
  · rw [dist_comm,dist_comm a]
    exact this b a (le_of_not_ge le)
  rw [Real.dist_eq,Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h.call_monotone le)),
    abs_of_nonneg (sub_nonneg.mpr le)]
  exact h.lips le

private lemma half (f : ℝ → ℝ) (c : Continuous f) (pos : 0 ≤ f) (a : ℝ)
    (h : ∀ t, a*(t-1) ≤ f t) : a/2 ≤ ∫ t in (0:ℝ)..2, f t := by
  suffices a/2 ≤ ∫ t in (1:ℝ)..2, f t from this.trans (integral_mono_interval
    zero_le_one (by norm_num) le_rfl (Eventually.of_forall pos) (c.intervalIntegrable ..))
  have cg : Continuous fun t => f (3-t) := by fun_prop
  have : (∫ _ in (1:ℝ)..2, a) ≤ ∫ t in (1:ℝ)..2, f t + f (3-t) :=
    integral_mono_on (by norm_num) intervalIntegrable_const
      ((c.add cg).intervalIntegrable ..) (fun t _ => by linarith only [h t,h (3-t)])
  rw [intervalIntegral.integral_add (c.intervalIntegrable ..) (cg.intervalIntegrable ..),
    integral_comp_sub_left, intervalIntegral.integral_const] at this
  norm_num at this
  linarith

private lemma charge (f v : ℝ → ℝ) (cf : Continuous f)
    (cv : Continuous v) (hv : 0 ≤ v) (sub : v ≤ f)
    {r p q e : ℝ} (pos : 0 < q)
    (center : r*p-e = r*q) (low : ∀ a, r*a+e ≤ f a - v a)
    {w : ℝ} (hw : 0 ≤ w) (lo : w ≤ p) (hi : w ≤ 2*q-p) :
    r*q/2 + (∫ a in -w..w, v a)/q ≤ ∫ t in (0:ℝ)..2, f (t*q-p) := by
  have c : Continuous fun t => f (t*q-p) := by fun_prop
  have d : Continuous fun t => v (t*q-p) := by fun_prop
  rw [← sub_add_cancel (∫ t in (0:ℝ)..2, f (t*q-p)) (∫ t in (0:ℝ)..2, v (t*q-p))]
  apply add_le_add
  · rw [← intervalIntegral.integral_sub (c.intervalIntegrable ..) (d.intervalIntegrable ..)]
    exact half _ (c.sub d) (fun _ => sub_nonneg.mpr (sub _)) _ fun t =>
      le_trans (by linarith only [center]) (low (t*q-p))
  · simp_rw [fun t => mul_comm t q, sub_eq_add_neg]
    rw [integral_comp_mul_add _ pos.ne', mul_zero, zero_add, mul_comm q 2, smul_eq_mul,
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (integral_mono_interval (neg_le_neg lo) (by linarith)
      (by simpa [sub_eq_add_neg] using hi) (Eventually.of_forall hv) (cv.intervalIntegrable ..))
      pos.le

namespace Shadow

variable (o : Shadow F) (Y : m.Index → ℝ → F) (C : FlagChain F.Generic n)

def slope (i : Fin n) :=
  o.profile Y (C.hi i) - o.profile Y (C.lo i)

def chunk (w : ℝ) (i : Fin n) (s : m.Index) :=
  ∫ a in -w..w, o.excess s.val (Y s) C i a

def surcharge (w : ℝ) (i : Fin n) (Q : Curve m) :=
  ∑ s : m.Index, Q.curv s / Q.eval s.val * o.chunk Y C w i s

@[simp] lemma profile_eval (x) (s : m.Index) : (o.profile Y x).eval s.val = o.depth s.val (Y s) x := by
  simp [profile]

lemma slope_eval (i) (s : m.Index) :
    (o.slope Y C i).eval s.val = o.step s.val (Y s) C i := by simp [slope,step]

structure Room (w : ℝ) (P Q : Curve m) : Prop where
  concave : 0 ≤ Q.curv
  pos (s : m.Index) : 0 < Q.eval s.val
  lo (s : m.Index) : w ≤ P.eval s.val
  hi (s : m.Index) : w ≤ 2*Q.eval s.val-P.eval s.val

variable [F.Sound] [AxisAPI] [BasicAPI] {o Y C}

lemma Clean.excess_properties {s : ℝ} (hs : 0 < s) {T : ℝ → F} {e} (c : o.Clean C)
    (h : o.Floats s T e) (i) :
    Continuous (o.excess s T C i) ∧ 0 ≤ o.excess s T C i :=
  ⟨(c.berth h hs i).call_cont.sub (by fun_prop), fun _ => sub_nonneg.mpr ((c.berth h hs i).floor _)⟩

variable {P Q total : Curve m} {Z : m.Index → ℝ → F} {w : ℝ} {k : F}

lemma Clean.surcharge_le (c : o.Clean C) (h : ∀ s, o.Floats s.val (Y s) (total.eval s.val))
    (near : o.Near Y Z) (rolls : ∀ s, F.Rolls o.p s.val (Z s)) (i)
    (reach : Reaches o.g k (fun s => o.fragmentAt (Z s) C i) P)
    (sub : k ≤ o.space C i) (fin : o.g (o.space C i) k ≠ ⊤)
    (hw : 0 ≤ w) (room : Room w P Q)
    (cent : C.mass i • P - o.slope Y C i = C.mass i • Q) :
    C.mass i * ‖Q‖^2/2 + o.surcharge Y C w i Q ≤ (o.g (o.space C i) k).toReal := by
  have b s := near.berth c s i (h s) (rolls s)
  refine le_trans ?_ (clipped (c.frames i) (fun s => by rw [slope_eval]; exact (b s).1)
    reach sub room.concave room.pos cent fin)
  rw [← Curve.pair_self, Curve.pair, surcharge, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have cost := c.excess_properties s.pos (h s) i
  have eq := congrArg (fun R : Curve m => R.eval s.val) cent
  simp [slope_eval] at eq
  have pay := mul_le_mul_of_nonneg_left (charge (o.call s.val (Y s) C i) _
    (c.berth (h s) s.pos i).call_cont cost.1 cost.2
    (fun _ => sub_le_self _ (le_max_left ..)) (room.pos s) eq
    (fun _ => by rw [excess, sub_sub_cancel]; exact le_max_right ..)
    hw (room.lo s) (room.hi s)) (room.concave s)
  rw [(b s).2] at pay
  exact le_trans (le_of_eq (by unfold chunk; ring)) pay
