module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Tilt

/-!
# Finite oblique estimate for arrows of systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

namespace WSys

open Subobject Quad

variable {C : Type*} [Category* C]

structure Shot (V W : WSys C) where
  app (R : Quad) : V.obj R ⟶ W.obj R
  natural {R S : Quad} (h : S ≤ R) : V.arr h ≫ app S = app R ≫ W.arr h

namespace Shot

variable [Abelian C] {V W : WSys C} {R S : Quad}

lemma push_image_le (f : V.Shot W) (h : S ≤ R) :
    (imageSubobject (f.app R)).push (W.arr h) ≤ imageSubobject (f.app S) := by
  rw [← image_comp, ← f.natural h, image_comp]
  exact push_le_image _ _

lemma push_image (f : V.Shot W) (h : S ≤ R) [Epi (V.arr h)] :
    (imageSubobject (f.app R)).push (W.arr h) = imageSubobject (f.app S) := by
  rw [← image_comp, ← f.natural h, image_comp, image_eq_top_iff.mpr inferInstance, push_top]

lemma pull_kernel (f : V.Shot W) (h : S ≤ R) [Mono (W.arr h)] :
    (kernelSubobject (f.app S)).pull (V.arr h) = kernelSubobject (f.app R) := by
  rw [← kernel_comp, f.natural h, kernel_comp, kernel_eq_bot_iff.mpr inferInstance, pull_bot]

variable [Length C]

/-- Stable costs in a range of vertical thickness. k slope, b lag, c cost rate.
**Balanced** when c=b. -/
structure Meter (f : V.Shot W) (d k b c : ℝ) (R : Quad) : Prop where
  src : V.Normal d R
  tgt : W.Normal d R
  slope : 0 < k
  lag : 0 ≤ b
  rate' {S : Quad} : S.In R → k * S.x.w + b < S.y.w →
    cost (imageSubobject (f.app S)) = d * S.x.w * c

namespace Meter

variable {f : V.Shot W} {d k b c t : ℝ}

lemma rate (m : f.Meter d k b c R) (h : k * R.x.w + b < R.y.w) :
    cost (imageSubobject (f.app R)) = d * R.x.w * c :=
  m.rate' (.refl _) h

lemma nullity (m : f.Meter d k b c R) (h : k * R.x.w + b < R.y.w) :
    size (kernelSubobject (f.app R)) = d * R.x.w * c := by
  rw [← m.rate h, cost, dirDist_top_left, size_top, size_imageSubobject,
    ← m.src.length.trans m.tgt.length.symm, eq_sub_iff_add_eq, size_kernel_add_rk]

lemma mono (m : f.Meter d k b c R) (i : S.In R) : f.Meter d k b c S :=
  ⟨m.src.mono i, m.tgt.mono i, m.slope, m.lag, fun j => m.rate' (j.trans i)⟩

variable {X Y A : Seg}

lemma stable_pre (m : f.Meter d k b c ⟨X, Y⟩) (p : A.Pre Y) (h : k * X.w + b < A.w) :
    kernelSubobject (W.arr (preY X p).le) ≤ imageSubobject (f.app ⟨X, Y⟩) := by
  have i := preY X p
  have := m.tgt.pre i
  have := m.src.pre i
  rw [← cost_push_eq_iff, f.push_image, m.rate' i.inside h, m.rate (h.trans_le p.inside.w_le)]

lemma stable_suf (m : f.Meter d k b c ⟨X, Y⟩) (p : A.Suf Y) (h : k * X.w + b < A.w) :
    kernelSubobject (f.app ⟨X, Y⟩) ≤ imageSubobject (V.arr (sufY X p).le) := by
  have i := sufY X p
  have := m.tgt.suf i
  have := m.src.suf i
  rw [← inf_eq_right, ← push_pull, f.pull_kernel]
  apply eq_of_le_of_size_le
  · rw [push_le_iff_le_pull, f.pull_kernel]
  · rw [size_push_of_mono, (m.mono i.inside).nullity h, m.nullity (h.trans_le p.inside.w_le)]

variable [Length.Complete C]

/-- When the line at t clears the bottom, every corner above t+b is covered:
pass to the horizontal suffix starting at that corner, using stability on
the prefix ending at the corner's vertical position. -/
lemma cover (m : f.Meter d k b c R) (h : k * R.x.hi + R.y.lo ≤ t) :
    W.tilt R k (t + b) ≤ imageSubobject (f.app R) := by
  refine tilt_le fun S i high => ?_
  obtain ⟨Z, z⟩ := i.2.chop
  have j : (Quad.mk S.x R.y).Suf R := sufX _ i.1
  have u := m.mono j.inside
  rw [← W.arr_comp (sufY S.x i.2).le j.le, image_comp, u.tgt.chopY z]
  refine (push_mono _ (u.stable_pre z.pre ?_)).trans (f.push_image_le _)
  rw [Seg.w, Seg.w, i.1.2, z.pre.1, z.mid]
  linarith

private lemma preimageY (m : f.Meter d k b c ⟨X, Y⟩) (p : A.Pre Y)
    (low : k * X.hi + A.hi ≤ t) (h : t + b < k * X.lo + Y.hi) :
    (W.tilt ⟨X, Y⟩ k (t + b)).pull (f.app ⟨X, Y⟩) ≤ kernelSubobject (V.arr (preY X p).le) := by
  obtain ⟨D, z⟩ := p.chop
  have j := sufY X z.suf
  have tail : W.tilt ⟨X, Y⟩ k (t + b) ≤ imageSubobject (W.arr j.le) := by
    rw [m.tgt.chopY z, m.tgt.tilt_eq_wall m.slope]
    exact W.wall_le_kernel (preY X p) (low.trans (le_add_of_nonneg_right m.lag))
  have coverD := (m.mono j.inside).cover (t := t) (z.mid ▸ low)
  have covered :
      W.tilt ⟨X, Y⟩ k (t + b) ≤
      (imageSubobject (V.arr j.le)).push (f.app ⟨X, Y⟩) := by
    rw [← image_comp, f.natural, image_comp, ← push_pull_of_le tail, m.tgt.suf_tilt j m.slope]
    exact push_mono _ coverD
  rw [← m.src.chopY z]
  refine (pull_mono _ covered).trans (pull_push_of_le (m.stable_suf z.suf ?_)).le
  rw [Seg.w, Seg.w, z.suf.2, ← z.mid]
  linarith

/-- When the line at t+b clears the top, inverse images must lie above t:
test a low prefix; on its horizontal window, the tail of the target flag is
covered even from the upper vertical suffix; that suffix also supports the kernel. -/
lemma back (m : f.Meter d k b c R) (h : t + b < k * R.x.lo + R.y.hi) :
    (W.tilt R k (t + b)).pull (f.app R) ≤ V.tilt R k t := by
  rw [m.src.tilt_eq_wall m.slope]
  refine le_wall fun S i low => ?_
  have j : (Quad.mk S.x R.y).Pre R := preX _ i.1
  rw [← V.arr_comp j.le (preY S.x i.2).le, kernel_comp, ← push_le_iff_le_pull]
  refine (push_pull_le_pull_push (f.natural j.le).symm _).trans ?_
  rw [m.tgt.pre_tilt j m.slope]
  exact (m.mono j.inside).preimageY i.2 low (by rw [i.1.1]; exact h)

lemma balanced (m : f.Meter d k b b R)
    (lo : k * R.x.hi + R.y.lo ≤ t) (hi : t + b < k * R.x.lo + R.y.hi) :
    (W.tilt R k (t + b)).pull (f.app R) = V.tilt R k t := by
  refine eq_of_cost_le (m.back hi) (le_of_eq ?_)
  have tall : k * R.x.w + b < R.y.w := by unfold Seg.w; linarith
  rw [← add_right_inj (cost (imageSubobject (f.app R))),
      ← sup_eq_left.mpr (m.cover lo), cost_add_pull, sup_eq_left.mpr (m.cover lo),
      m.rate tall, m.src.cost_tilt m.slope, m.tgt.cost_tilt m.slope]
  have step : t ≤ t + b := le_add_of_nonneg_right m.lag
  rw [area_center m.slope (lo.trans step) hi.le, area_center m.slope lo (step.trans hi.le)]
  ring

lemma forward_suf (m : f.Meter d k b b R)
    (lo : k * R.x.hi + R.y.lo ≤ t) (hi : t + b < k * R.x.lo + R.y.hi) (i : S.Suf R) :
    (V.tilt S k t).push (f.app S) ≤ W.tilt S k (t + b) := by
  rw [← m.tgt.suf_tilt i m.slope, ← m.src.suf_tilt i m.slope,
      push_le_iff_le_pull, ← pull_comp, ← f.natural, pull_comp, m.balanced lo hi]

/-- Balanced arrows shift tilted flags forward on subwindows of a large box. -/
lemma forward (m : f.Meter d k b b R)
    (lo : k * R.x.hi + R.y.lo ≤ t) (hi : t + b < k * R.x.lo + R.y.hi) (i : S.In R) :
    (V.tilt S k t).push (f.app S) ≤ W.tilt S k (t + b) := by
  let T : Quad :=
    ⟨⟨S.x.lo, R.x.hi, S.x.le.trans i.1.2⟩, ⟨S.y.lo, R.y.hi, S.y.le.trans i.2.2⟩⟩
  have p : S.Pre T := ⟨⟨rfl, i.1.2⟩, ⟨rfl, i.2.2⟩⟩
  have j : T.Suf R := ⟨⟨i.1.1, rfl⟩, ⟨i.2.1, rfl⟩⟩
  have u := m.mono j.inside
  rw [← u.src.pre_tilt p m.slope, ← u.tgt.pre_tilt p m.slope, ← push_comp, f.natural, push_comp]
  exact push_mono _ (m.forward_suf lo hi j)

end Meter

lemma exists_center (X Y : Seg) (k b t : ℝ) :
    ∃ A, Y.In A ∧ k * X.hi + A.lo ≤ t ∧ t + b < k * X.lo + A.hi := by
  let l := min Y.lo (t - k * X.hi)
  let h := max Y.hi (t + b - k * X.lo + 1)
  have lo : l ≤ Y.lo := min_le_left ..
  have hi : Y.hi ≤ h := le_max_left ..
  refine ⟨⟨l, h, lo.trans (Y.le.trans hi)⟩, ⟨lo, hi⟩, ?_, ?_⟩
  · rw [add_comm, ← le_sub_iff_add_le]
    exact min_le_right ..
  · rw [add_comm (k * _), ← sub_lt_iff_lt_add]
    exact (lt_add_one _).trans_le (le_max_right ..)

/-! ### Global single-arrow estimates -/

def ink (f : V.Shot W) : W.Ink := fun R => imageSubobject (f.app R)

variable {f : V.Shot W} {d r t : ℝ}

lemma billed (m : ∀ R, f.Meter d 1 r r R) : W.Billed d f.ink r where
  nonneg := by
    let A : Seg := ⟨0, 0, le_rfl⟩
    exact (m ⟨A, A⟩).lag
  push_le i := f.push_image_le i
  pre {R S} i := by
    have := (m R).src.pre i
    exact f.push_image i.le
  tall {R} t := (m R).rate (by rw [one_mul]; exact t)

variable [Length.Complete C]

lemma forward (m : ∀ R, f.Meter d 1 r r R) (R : Quad) (t : ℝ) :
    (V.F R t).push (f.app R) ≤ W.F R (t + r) := by
  obtain ⟨A, i, lo, hi⟩ := exists_center R.x R.y 1 r t
  rw [← tilt_one, ← tilt_one]
  exact (m ⟨R.x, A⟩).forward lo hi (inY R.x i)

lemma back (m : ∀ R, f.Meter d 1 r r R) (h : t < R.x.lo + R.y.hi) :
    (W.F R t).pull (f.app R) = V.F R (t - r) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + r := ⟨t - r, (sub_add_cancel _ _).symm⟩
  rw [add_sub_cancel_right]
  refine le_antisymm ?_ (push_le_iff_le_pull.mp (forward m R u))
  rw [← tilt_one, ← tilt_one]
  exact (m R).back (by rw [one_mul]; exact h)

lemma radial_short (m : ∀ R, f.Meter d 1 r r R) {Z : Seg} (p : Z.Pre R.y) (w : Z.w = r)
    (h : t < R.x.lo + R.y.hi) :
    cost (f.ink R ⊔ W.F R t) = cost (W.F ⟨R.x, Z⟩ t) := by
  have a := cost_add_pull (f.app R) (W.F R t)
  rw [back m h, (m R).src.cost_F, (m R).tgt.cost_F] at a
  rw [(m _).tgt.cost_F, ← area_shift zero_lt_one p (by rw [one_mul]; exact h.le), w, mul_sub]
  exact eq_sub_iff_add_eq.mpr a

lemma deep (m : ∀ R, f.Meter d 1 r r R) : W.Deep d f.ink r where
  toBilled := billed m
  cost_radial {R Z} tall p w t := by
    let u := R.x.hi + Z.hi
    have lo : u < R.x.lo + R.y.hi := by
      unfold Tall Seg.w at tall
      rw [Seg.w, p.1] at w
      unfold u
      linarith
    rcases le_total t u with h | h
    · exact radial_short m p w (h.trans_lt lo)
    have high (v : ℝ) (k : u ≤ v) : cost (W.F ⟨R.x, Z⟩ v) = cost (f.ink R) := by
      rw [(billed m).tall tall, (m _).tgt.cost_F, area_high zero_lt_one (by rwa [one_mul]),
        mul_assoc, ← w]
    rw [high _ h]
    refine le_antisymm (cost_anti le_sup_left) ?_
    rw [← high u le_rfl, ← radial_short m p w lo]
    exact cost_anti (sup_le_sup le_rfl (W.F_anti R h))

end Shot
end WSys

namespace Room

open WSys Subobject Quad

variable {C : Type*} [Category* C] {P : Type*} [PartialOrder P]
variable {U : Room P C} {a t : P}

def swap (U : Room P C) : Room P C where
  atTwist t := (U.atTwist t).swap
  grow h R := U.grow h R.swap
  grow_id t R := U.grow_id t R.swap
  grow_comp h k R := U.grow_comp h k R.swap
  natural {_ _} h {_ _} k := U.natural h (swap_le_swap k)

def shot (U : Room P C) (h : a ≤ t) : (U.atTwist a).Shot (U.atTwist t) :=
  ⟨U.grow h, U.natural h⟩

variable [Abelian C] [AddCommGroup P] [IsOrderedAddMonoid P] {p q : P}

lemma swap_ink (U : Room P C) (t p : P) :
    U.swap.ink t p = (U.atTwist t).swapInk (U.ink t p) := by
  unfold ink
  split <;> rfl

lemma shot_ink (U : Room P C) (t : P) (hp : 0 ≤ p) :
    (U.shot (sub_le_self t hp)).ink = U.ink t p :=
  funext fun R => (U.ink_eq t hp R).symm

lemma image_grow (U : Room P C) (h : a ≤ t) (R : Quad) (k : t - a = p) :
    imageSubobject (U.grow h R) = U.ink t p R := by
  have hp : 0 ≤ p := k ▸ sub_nonneg.mpr h
  obtain rfl : a = t - p := by rw [← k, sub_sub_cancel]
  exact (U.ink_eq _ hp _).symm

lemma grow_ink (U : Room P C) (h : a ≤ t) (hp : 0 ≤ p) (R : Quad) :
    (U.ink a p R).push (U.grow h R) = U.ink t (p + (t - a)) R := by
  rw [U.ink_eq _ hp, ← image_comp, U.grow_comp]
  exact U.image_grow _ _ (by abel)

lemma grow_ink_add (U : Room P C) (t : P) (hq : 0 ≤ q) (hp : 0 ≤ p) (R : Quad) :
    (U.ink (t - q) p R).push (U.grow (sub_le_self t hq) R) = U.ink t (p + q) R := by
  rw [U.grow_ink _ hp, sub_sub_cancel]

lemma ink_anti (U : Room P C) (t : P) (hp : 0 ≤ p) (h : p ≤ q) : U.ink t q ≤ U.ink t p := by
  intro R
  rw [U.ink_eq _ (hp.trans h), U.ink_eq _ hp,
    ← U.grow_comp (sub_le_sub_left h t) (sub_le_self t hp), image_comp]
  exact push_le_image ..

namespace Fair

variable [Length C] [Module ℝ P] {d : ℝ} {m : Market P}

lemma swap (h : U.Fair d m) : U.swap.Fair d m where
  exact t := (h.exact t).swap
  mass_nonneg := h.mass_nonneg
  mass_smul := h.mass_smul
  tall hp t R b := by rw [swap_ink]; exact h.tall_swap hp t R.swap b
  tall_swap hp t R b := by rw [swap_ink]; exact h.tall hp t R.swap b
  wide hp hq hM touch a ha t R b := by
    rw [swap_ink, swap_ink]
    exact h.wide hp hq hM touch a ha t R.swap b.swap

lemma meter (h : U.Fair d m) (k : a ≤ t) (R : Quad) :
    (U.shot k).Meter d 1 (m.mass (t - a)) (m.mass (t - a)) R where
  src := (h.exact a).normal R
  tgt := (h.exact t).normal R
  slope := zero_lt_one
  lag := h.mass_nonneg (sub_nonneg.mpr k)
  rate' {S} _ tall := by
    change cost (imageSubobject (U.grow k S)) = _
    rw [one_mul] at tall
    rw [U.image_grow k S rfl]
    exact h.tall (sub_nonneg.mpr k) t S tall

variable [Length.Complete C]

lemma forward (h : U.Fair d m) (k : a ≤ t) (R : Quad) (s : ℝ) :
    ((U.atTwist a).F R s).push (U.grow k R) ≤ (U.atTwist t).F R (s + m.mass (t - a)) :=
  Shot.forward (h.meter k) R s

lemma deep (h : U.Fair d m) (t : P) (hp : 0 ≤ p) :
    (U.atTwist t).Deep d (U.ink t p) (m.mass p) := by
  have g := Shot.deep (h.meter (sub_le_self t hp))
  rwa [sub_sub_cancel, U.shot_ink t hp] at g

lemma strong (h : U.Fair d m) (t : P) (hp : 0 ≤ p) :
    (U.atTwist t).Strong d (U.ink t p) (m.mass p) :=
  ⟨h.deep t hp, by rw [← swap_ink]; exact h.swap.deep t hp⟩

end Fair
end Room

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
