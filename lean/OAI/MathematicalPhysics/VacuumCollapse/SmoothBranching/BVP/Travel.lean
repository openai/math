module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Cabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Jacobian

/-!
# Kicked paths across many periods

Interface: `Strip` is a time interval spanning assigned seams. For the
kicked estimates (`Train`) we need gaps no longer than a period or the
contributions at the two ends; we specify a (limited) length. `Ride`
adds matching points at the seams.

Includes the basic spell laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick
open Bichar
section
open scoped RealArith

variable [Span]
variable {i j : Hy ℤ} {k : Hy ℕ}

def Grid (i j : Hy ℤ) := Ev (i + n = j)

lemma Grid.indices (h : Grid i j) (hk : Ix k) : Ev (i + k ∈ Icc i j) := by
  unfold Grid at h
  filter_upwards [h,hk.ev] with _ h g
  constructor <;> omega

omit [Span] in
lemma grid_of_long (h : Huge YY ((j:ℝ)-i)) : ∃ _ : Span, Grid i j := by
  let d : Hy ℕ := (j-i).toNat
  have e : Ev (i + d = j) :=
    h.pos.mono fun g => by
      have t : 0 < j - i := by exact_mod_cast g
      unfold d
      omega
  have w : Huge YY d := by
    have a : Ev ((d:ℝ) = (j:ℝ)-i) := e.mono fun e => by rw [← e]; push_cast; ring
    intro x hx; exact filter_all _ => lt_of_lt_of_eq ¡(h x hx) (¡a).symm
  exact ⟨⟨d,w⟩,e⟩

variable [Scale] [Rig]

def slot : Hy (ℤ → ℕ → ℝ) := fun i k => r.seam (i+k)

structure Stop (i : Hy ℤ) (k : Hy ℕ) (s : Hy ℝ) : Prop where
  ix : Ix k
  time : Ev (slot i k = s)

lemma Ix.stop (hk : Ix k) : Stop i k (slot i k) := ⟨hk,.of_forall rfl⟩
lemma first_stop : Stop i 0 (r.seam i) := ⟨.zero,.of_forall (by simp [slot])⟩
lemma Grid.last (h : Grid i j) : Stop i n (r.seam j) :=
  ⟨.last, Ev.mono h (congrArg r.seam)⟩

omit [Span] in
lemma slot_next : Ev (r.P + slot i k = slot i (k+1)) :=
  .of_forall (by intro; unfold slot Reel.seam; push_cast; ring)

omit [Scale] [Rig] in
lemma Grid.eq (h : Grid i j) : Ev (i + n = j) := h

omit [Scale] [Rig] in
lemma Grid.count (h : Grid i j) : Ev ((j:ℝ)-i = (n:ℝ)) :=
  h.eq.mono fun e => by rw [← e]; push_cast; ring

lemma Grid.duration (h : Grid i j) : Ev (r.seam j - r.seam i = n * r.P) :=
  h.count.mono fun e => by unfold Reel.seam; rw [← sub_mul,e]

lemma Grid.fade (h : Grid i j) : Ev (r.fade i j = fade) :=
  h.duration.mono fun e => by unfold Reel.fade BVP.fade pulse; rw [e]; congr 1; ring

structure Strip (i : Hy ℤ) (l r : Hy ℝ) : Prop where
  lo : Ev (l ≤ slot i 0)
  hi : Ev (slot i n ≤ r)
  front : Short l (slot i 0)
  back : Short (slot i n) r

def extent : Hy (ℤ → ℝ → ℝ → ℝ) :=
  fun i l t => r.P + (slot i 0 - l) + (t - slot i n)

def adjacent [UIdx] (i : ℤ) (l t s v : ℝ) : Prop :=
  s ∈ Icc l t ∧ v ∈ Icc l t ∧ |v-s| ≤ extent i l t

variable {l t s v a : Hy ℝ}

lemma Grid.strip (h : Grid i j) (lo : Ev (l ≤ r.seam i)) (hi : Ev (r.seam j ≤ t))
    (u : Short l (r.seam i)) (w : Short (r.seam j) t) : Strip i l t where
  lo := filter_all _ => le_of_le_of_eq ¡lo (¡first_stop.time).symm
  hi := filter_all _ => le_of_eq_of_le ¡h.last.time ¡hi
  front := u.trans (Gap.eq first_stop.time).short
  back := (Gap.eq h.last.time).short.symm.trans w

namespace Strip

variable (h : Strip i l t)
include h

lemma mem (hk : Stop i k s) : Ev (s ∈ Icc l t) := by
  filter_upwards [hk.time,hk.ix.ev,h.lo,h.hi,raw.pos] with _ e k lo hi p
  rw [← e]
  refine ⟨lo.trans ?_, le_trans ?_ hi⟩ <;> unfold slot Reel.seam <;> push_cast <;> gcongr
  positivity

lemma le : Ev (l ≤ t) := (h.mem first_stop).mono fun g => g.1.trans g.2
lemma left : Ev (l ∈ Icc l t) := h.le.mono left_mem_Icc.mpr
lemma right : Ev (t ∈ Icc l t) := h.le.mono right_mem_Icc.mpr

lemma short (g : Ev (adjacent i l t s v)) : Short s v := by
  have lo := h.front
  have hi := h.back
  have w : Ev (|v-s| ≤ _) := g.mono fun e => e.2.2
  unfold extent at w
  unfold Short at *
  ugrow [w,lo,hi,period.unit]

lemma first (hs : Stop i 0 s) : Ev (adjacent i l t s l) :=
  filter_all _ => ⟨¡(h.mem hs), ¡h.left,
    abs_le.mpr (by unfold extent; constructor <;> rarith [¡hs.time,¡h.lo,¡h.hi,¡raw.pos])⟩

lemma last (hs : Stop i n s) : Ev (adjacent i l t s t) :=
  filter_all _ => ⟨¡(h.mem hs), ¡h.right,
    abs_le.mpr (by unfold extent; constructor <;> rarith [¡hs.time,¡h.lo,¡h.hi,¡raw.pos])⟩

lemma step (hk : Pre k) : Ev (adjacent i l t (slot i k) (slot i (k+1))) :=
  filter_all _ => ⟨¡(h.mem hk.here.stop), ¡(h.mem hk.next.stop),
    abs_le.mpr (by
      rw [← ¡slot_next]
      unfold extent; constructor <;> rarith [¡h.lo,¡h.hi,¡raw.pos])⟩

lemma reach (hs : Ev (s ∈ Icc l t)) :
    ∃ k : Hy ℕ, Ix k ∧ Ev (adjacent i l t (slot i k) s) := by
  by_contra! miss
  have bad {k : Hy ℕ} (hk : Ix k) : Ev (extent i l t < |s - slot i k|) := by
    filter_upwards [ev_not.mpr (miss k hk), h.mem hk.stop, hs] with _ e m g
    exact lt_of_not_ge fun x => e ⟨m,g,x⟩
  have b : Ev (slot i n + extent i l t < s) := by
    refine Ix.last.induct (fun k => slot i k + extent i l t < s) ?_ ?_
    · filter_upwards [bad .zero,hs,h.hi,raw.pos] with _ e m hi p
      rcases lt_abs.mp e with q|q <;> unfold extent at * <;> rarith [q,m.1,hi,p]
    · intro k hk ih
      filter_upwards [ih,bad hk.next,h.lo,h.hi,raw.pos,slot_next (i := i) (k := k)]
        with _ ih e lo hi p step
      rcases lt_abs.mp e with q|q <;> unfold extent at * <;> rarith [q,ih,lo,hi,p,step]
  have no : Ev False := filter_all _ => by
    have g := ¡b
    unfold extent at g
    rarith [g,(¡hs).2,¡raw.pos,¡h.lo]
  exact (ev_not.mp (show Ev (¬ False) from .of_forall id)) no
end Strip

/-! ### Kicks

A train has kicks of size `a` modulo polynomial losses, itself
smaller than any inverse polynomial. For slow travelers, the exact
size will not matter; we can still represent the kicks this way by
finding an envelope or just specializing to a few kicks at a time.
-/

omit [Span] [Scale] [Rig] in
lemma twice {α : Type} (p : α → Prop) (f : α → ℝ) (h : ∃ x, p x)
    (b : ∀ x, p x → |f x| ≤ 1) :
    ∃ x, p x ∧ ∀ y, p y → |f y| ≤ 2 * |f x| := by
  let S := (fun x => |f x|) '' {x | p x}
  have ne : S.Nonempty := Set.Nonempty.image _ h
  have bd : BddAbove S := ⟨1,by rintro _ ⟨x,h,rfl⟩; exact b x h⟩
  suffices ∃ x, p x ∧ sSup S ≤ 2 * |f x| by
    obtain ⟨x,h,g⟩ := this
    exact ⟨x,h,fun y hy => (le_csSup bd ⟨y,hy,rfl⟩).trans g⟩
  by_cases a : 0 < sSup S
  · obtain ⟨_,⟨x,h,rfl⟩,g⟩ := exists_lt_of_lt_csSup ne (half_lt_self a)
    exact ⟨x,h,by rarith [g]⟩
  · exact h.imp fun _ h => ⟨h,(not_lt.mp a).trans (by positivity)⟩

variable {w w' : Hy Track}

def rolls [UIdx] (i : ℤ) (l t a : ℝ) (w : Track) : Prop :=
  ∀ s v, adjacent i l t s v → |w.err r.clamp s v| ≤ |a|

structure Train (i : Hy ℤ) (l t a : Hy ℝ) (w : Hy Track) : Prop where
  strip : Strip i l t
  follows : Follows l t w
  tiny : a ≺[poly] 1
  cost : Ev (rolls i l t a w)

lemma Strip.collect (h : Strip i l t) (ok : Follows l t w)
    (small : ∀ s v : Hy ℝ, Ev (adjacent i l t s v) → w.err r.clamp s v ≺[poly] 1) :
    ∃ (s v a : Hy ℝ), Train i l t a w ∧ Ev (adjacent i l t s v) ∧ a ≲[Y] w.err r.clamp s v := by
  have bd : Ev (∀ z : ℝ × ℝ, adjacent i l t z.1 z.2 → |w.err r.clamp z.1 z.2| ≤ 1) :=
    ev_forall.mpr fun z => ev_imp.mpr fun g => by ugrow [small _ _ g]
  obtain ⟨z,e⟩ := ev_exists.mp (filter_all _ =>
    twice (fun z : ℝ × ℝ => adjacent i l t z.1 z.2) (fun z => w.err r.clamp z.1 z.2)
      ⟨(_, _), ¡(h.first first_stop)⟩ ¡bd)
  have g := ev_and.mp e |>.1
  refine ⟨z.1,z.2,2 * |w.err r.clamp z.1 z.2|,⟨h,ok,?_,?_⟩,g,by ugrow []⟩
  · ugrow [small _ _ g]
  · exact filter_all _ => fun s v a => ((¡e).2 (s,v) a).trans (le_abs_self _)

lemma Strip.collect_sub (h : Strip i l t) (time : Timed) (ok : Follows l t w) (e : a ≺[sub] 1)
    (b : ∀ s v : Hy ℝ, Ev (adjacent i l t s v) → w.err r.clamp s v ≲[sub] a) :
    ∃ d : Hy ℝ, Train i l t d w ∧ d ≲[sub] a := by
  obtain ⟨_,_,_,k,g,z⟩ := h.collect ok fun _ _ g m => e ((m.mono time.pay).trans (b _ _ g))
  exact ⟨_,k,(z.mono (pay.trans time.pay)).trans (b _ _ g)⟩

lemma Strip.fast (h : Strip i l t) (time : Timed) (ok : Follows l t w)
    (ha : Std YY a) (p : Ev (0 < a)) (fast : FastBeat r.clamp a l t w) :
    ∃ d : Hy ℝ, Train i l t d w ∧ d ≲[sub] hh ^ a :=
  h.collect_sub time ok (raw.ok.strict_rpow ha p) fun _ _ g =>
    fast (g.mono fun e => e.1) (g.mono fun e => e.2.1) (h.short g)

lemma Strip.slow (h : Strip i l t) (time : Timed) (ok : Travels r.clamp l t w) :
    ∃ d : Hy ℝ, Train i l t d w :=
  let ⟨_,_,_,k,_⟩ := h.collect ok.follows fun _ _ g m =>
    ok.slow (g.mono fun e => e.1) (g.mono fun e => e.2.1) (h.short g) (m.mono time.log)
  ⟨_,k⟩

namespace Train

lemma ne (h : Train i l t a w) (hs : Ev (s ∈ Icc l t)) : Ev ((w s).2 ≠ 0) :=
  (h.follows.ok hs).mono fun g => g.1

lemma beat (h : Train i l t a w) (g : Ev (adjacent i l t s v)) :
    Beat (loss a) s v w := by
  have b : w.err r.clamp s v ≲[poly] a := by
    ugrow [show Ev (|w.err r.clamp s v| ≤ |a|) from filter_all _ => (¡h.cost) _ _ ¡g]
  exact ⟨h.strip.short g,h.ne g.left,h.ne g.right.left,(fun e => h.tiny ((e.mono pay).trans b)),b⟩
end Train

omit [Scale] [Rig] in
lemma Gap.fog {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (g : Gap (loss a) x y) (e : a ≺[poly] 1) : Gap fog x y :=
  fun h => e (h.trans g.bound)

variable [Room]
variable {x y : Hy (ℕ → BP)}

structure Deck (i : Hy ℤ) (w : Hy Track) (x : Hy (ℕ → BP)) : Prop where
  size {k : Hy ℕ} : Ix k → In 1 (x k)
  sample {k : Hy ℕ} : Ix k → Ev (w.dir (slot i k) = Dn (x k))

lemma Deck.seat (h : Deck i w x) (g : Stop i k s) :
    Ev (w.dir s = Dn (x k)) :=
  filter_all _ => by rw [← ¡g.time]; exact ¡(h.sample g.ix)

def samples : Hy (ℤ → Track → ℕ → BP) := fun i w k => r.sample w (i+k)

omit [Room] [Span] in
lemma first_sample : Ev (samples i w 0 = r.sample w i) := .of_forall (by simp [samples])
omit [Room] in
lemma Grid.last_sample (h : Grid i j) : Ev (samples i w n = r.sample w j) :=
  h.eq.mono (congrArg (r.sample w))

structure Ride (i : Hy ℤ) (l t a : Hy ℝ) (w : Hy Track) (x : Hy (ℕ → BP)) :
    Prop extends Train i l t a w, Deck i w x

variable [CellAPI] [Cabin]

namespace Ride

variable (h : Ride i l t a w x)
include h

lemma step (hk : Pre k) : Gap (loss a) (x (k+1)) (F (x k)) :=
  (h.beat (h.strip.step hk)).step slot_next (h.sample hk.here) ((h.size hk.here).widen _)
    (h.sample hk.next) ((h.size hk.next).widen _)

lemma stay : Stay x := ⟨h.size, fun hk => (h.step hk).fog h.tiny⟩

open Finset

lemma mass :
    Mass logn (fun k => ℓ (w (slot i (k+1))) - ℓ (w (slot i k))) := by
  let inc : Hy (ℕ → ℝ) := fun k => ℓ (w (slot i (k+1))) - ℓ (w (slot i k))
  let pred : Hy (ℕ → ℝ) := fun k => ℓ (fly (r.P,x k))
  have err : Mass 1 (fun k => inc k - pred k) :=
    Mass.of_tiny fun k hk => by
      have g : Gap fog (inc k) (pred k) :=
        ((h.beat (h.strip.step hk)).perched (h.sample hk.here)
          (perch ((h.size hk.here).widen _)) slot_next).2.fog h.tiny
      ugrow [g.tiny]
  have md : Mass 1 (fun _ => r.D^2) :=
    h.stay.drift.square.smaller fun _ _ => by ugrow []
  have m : Mass logn pred :=
    h.stay.mass.smaller₂ md.log fun k hk => by
      unfold pred
      ugrow [gain ((h.size hk.here).widen _)]
  change Mass logn inc
  exact m.smaller₂ err.log fun _ _ => by ugrow []

lemma variation (hs : Ev (s ∈ Icc l t)) : ℓ (w s) - ℓ (w l) ≲[Y] logn := by
  obtain ⟨k,hk,g⟩ := h.strip.reach hs
  let c := fee (b := Y) le_rfl logn
  have small {s v : Hy ℝ} (j : Ev (adjacent i l t s v)) :
      Gap c (ℓ (w v)) (ℓ (w s)) :=
    (h.beat j).change_lim.bound.trans (by ugrow [logn_huge])
  have m : Gap c (ℓ (w (slot i k))) (ℓ (w (slot i 0))) := by
    have a := h.mass.partial_sum hk
    have e : Ev (∑ j ∈ Finset.range k, (ℓ (w (slot i (j+1))) - ℓ (w (slot i j))) =
        ℓ (w (slot i k)) - ℓ (w (slot i 0))) :=
      .of_forall (sum_range_sub (fun j => ℓ (w (slot i j))) k)
    change _ ≲[Y] _
    ugrow [e,a]
  have d := ((small g).trans m).trans (small (h.strip.first Ix.zero.stop)).symm
  ugrow [d.bound]

lemma frequency (hs : Ev (s ∈ Icc l t)) : w.freq s ≐[poly] w.freq l := by
  have e := exp_poly (h.variation hs)
  have q := radiance (h.ne hs) (h.ne h.strip.left)
  have lift {u : Hy ℝ} : rad (w u).2 ≐[poly] w.freq u :=
    ⟨(rad_size _).1.mono pay,(rad_size _).2.mono pay⟩
  ugrow [e,q,lift (u := s),lift (u := l)]

lemma green (g : Ride i l t a w' y) (m : Gap (loss a) ((x 0).1,(x n).2) ((y 0).1,(y n).2))
    (hk : Ix k) : Gap (loss a) (x k) (y k) :=
  h.stay.compare g.stay m.fst m.snd (fun _ => h.step) (fun _ => g.step) hk

end Ride

omit [Scale] [Rig] [Room] [CellAPI] [Cabin] in
lemma chain_loss (f g : Hy (ℕ → ℝ)) (e : Gap (loss a) (f 0) (g 0))
    (m : ∀ k : Hy ℕ, Pre k →
      Gap (loss a) (f (k+1) - f k) (g (k+1) - g k)) (hk : Ix k) :
    Gap (loss a) (f k) (g k) := by
  have step (k : Hy ℕ) (_ : Pre k) :
      Ev (‖f (k+1) - g (k+1)‖ ≤
        (1 + 0) * ‖f k - g k‖ + ‖(f (k+1) - f k) - (g (k+1) - g k)‖) :=
    .of_forall (by
      intro
      rw [add_zero, one_mul, sub_sub_sub_comm]
      exact norm_le_norm_add_norm_sub' ..)
  obtain ⟨j,hj,h⟩ := gronwall (Mass.const (by ugrow []))
    (fun k => ‖f k - g k‖) (fun k => ‖(f (k+1) - f k) - (g (k+1) - g k)‖)
    (fun _ _ => .of_forall (norm_nonneg _)) step hk
  exact h.trans (by ugrow [e.bound,(m j hj).bound])

namespace Ride

variable (h : Ride i l t a w x) (g : Ride i l t a w' y)
variable (m : Gap (loss a) ((x 0).1,(x n).2) ((y 0).1,(y n).2))
include h g m

lemma direction (hs : Ev (s ∈ Icc l t)) : Gap (loss a) (w.dir s) (w'.dir s) := by
  obtain ⟨k,hk,q⟩ := h.strip.reach hs
  have d := dir_gap ((h.size hk).widen _) ((g.size hk).widen _) (h.green g m hk)
  exact ((h.beat q).compare (g.beat q)
    (((Gap.eq (h.sample hk)).trans d).trans (Gap.eq (g.sample hk)).symm)).1

lemma log (src : Gap (loss a) (ℓ (w l)) (ℓ (w' l))) (hs : Ev (s ∈ Icc l t)) :
    Gap (loss a) (ℓ (w s)) (ℓ (w' s)) := by
  obtain ⟨k,hk,q⟩ := h.strip.reach hs
  apply (h.beat q).propagate (g.beat q) (h.direction g m q.left)
  refine chain_loss (fun k => ℓ (w (slot i k))) (fun k => ℓ (w' (slot i k))) ?_ ?_ hk
  · have b : Ev (adjacent i l t l (slot i 0)) :=
      (h.strip.first Ix.zero.stop).mono fun e => ⟨e.2.1,e.1,by rw [abs_sub_comm]; exact e.2.2⟩
    exact (h.beat b).propagate (g.beat b) (h.direction g m b.left) src
  · intro j hj
    have b := h.strip.step hj
    exact ((h.beat b).compare (g.beat b) (h.direction g m b.left)).2

lemma gap (b : Bright (w' l)) (src : Gap (loss a) (w l) (w' l)) (hs : Ev (s ∈ Icc l t)) :
    Gap (loss a) (w s) (w' s) := by
  have d := h.direction g m hs
  have e := h.log g m (src.ell (b.halo (src.halo h.tiny)) b) hs
  refine d.fst.pair ((momentum_gap (h.ne hs) (g.ne hs) ?_).mono pay |>.trans ?_)
  · exact Lim.of_real (by ugrow [(e.halo h.tiny).tiny])
  · have r := (rad_size (w' s).2).1.mono pay
    have f : ‖(w' s).2‖ ≲[poly] 1 := (g.frequency hs).1.trans (b.norm.1.mono pay)
    have j : ‖normed (w s) - normed (w' s)‖ ≲[poly] a := d.bound
    ugrow [j,e.bound,r,f]
end Ride

variable {z : Hy BP}

lemma Ride.shadow (h : Ride i l t a w x) (f : Launch z)
    (e : Gap (loss a) ((x 0).1,(x n).2) z) (hk : Ix k) :
    Gap (loss a) (x k) (X k z) :=
  f.compare h.stay e (fun _ => h.step) hk

omit [Cabin] in
lemma Train.halo (h : Train i l t a w)
    (f : Launch z) (e : ∀ k : Hy ℕ, Ix k → w.dir (slot i k) ≈₀ Dn (X k z)) :
    Ride i l t a w (samples i w) ∧
      ∀ k : Hy ℕ, Ix k → samples i w k ≈₀ X k z := by
  have b (k : Hy ℕ) (hk : Ix k) : samples i w k ≈₀ X k z :=
    (plot_coord ((f.margin hk).widen _)).halo (e k hk)
  refine ⟨⟨h,fun hk => (f.margin hk).halo _ (b _ hk), ?_⟩, b⟩
  intro k hk
  filter_upwards [info, inside ((f.margin hk).widen _) (e k hk)] with _ g d
  change w.dir (slot i k) = r.cell.dir (r.cell.coords (w.dir (slot i k)))
  rw [g.dir_coords d, Track.dir,normed_normed]

end

/-! ## Exact journeys

We stitch with *directions* only, not frequency, so in particular
these statements are independent of cut normalizations.
-/
section

variable [Scale] [Rig]

structure Hop [UIdx] (l : ℝ) (e : Phase) (t : ℝ) (d : Phase) : Prop where
  through : Through r.g core l e t
  endpt : pRay r.g l e t = normed d

namespace Hop
variable [UIdx] {e d p : Phase} {l t s : ℝ}

lemma rev (h : Hop l e t d) : Hop t d l e where
  through := through_normed.mp (by rw [← h.endpt]; exact h.through.p_rev)
  endpt := by rw [← pRay_normed, ← h.endpt]; exact h.through.lives.p_back

lemma trans (h : Hop l e s d) (g : Hop s d t p) : Hop l e t p := by
  have a : Through r.g core l e t :=
    h.through.p_iff.mp (by rw [h.endpt]; exact through_normed.mpr g.through)
  exact ⟨a,by rw [← h.through.lives.p_comp a.lives, h.endpt, pRay_normed, g.endpt]⟩

lemma land (h : Hop l e t d) (g : normed d = normed p) : Hop l e t p :=
  ⟨h.through,h.endpt.trans g⟩

end Hop

variable {l t s : Hy ℝ} {i j : Hy ℤ} {e d : Hy Phase}

lemma through_clamp (h : Leg l e t) : Ev (Through r.clamp core l e t) := by
  have reg : Ev (∀ z, Bichar.Regular r.clamp z) :=
    ev_forall.mpr fun z => (raw.medium _).regular (now _)
  exact filter_all _ => ((¡h.through).conformal core_open
    (fun z _ => (¡reg) z) (fun z m => (¡raw.conformal) z (core_sub m))).1

lemma end_hop (h : Ev (Hop l e t d)) :
    Ev (normed (ray r.clamp l e t) = normed d) := by
  have g : Leg l e t := ⟨h.mono Hop.through⟩
  exact filter_all _ => (congrArg normed ¡g.same).trans (¡h).endpt

variable [Room]

lemma Perch.hop [CellAPI] {u : Hy BP} (h : Perch s u) (ht : Ev (s + r.seam i = t)) :
    Ev (Hop (r.seam i) (Dn u) t (fly (s,u))) :=
  filter_all _ => ⟨¡((h.pass ht).through), congrArg normed ¡(seam_ray i ht)⟩

variable [Span] {z : Hy BP}

structure Journey (i : Hy ℤ) (z : Hy BP) (l : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) (d : Hy Phase) :
    Prop where
  strip : Strip i l t
  launch : Launch z
  hop : Ev (Hop l e t d)
  seam {k : Hy ℕ} : Ix k → Ev (Hop l e (slot i k) (Dn (X k z)))

lemma Launch.journey [CellAPI] [Cabin] (h : Launch z)
    (g : Grid i j) (p : Strip i l t)
    (entry : Ev (Hop (r.seam i) (Dn (X 0 z)) l e))
    (exit : Ev (Hop (r.seam j) (Dn (X n z)) t d)) :
    Journey i z l e t d := by
  have seam {k : Hy ℕ} (hk : Ix k) : Ev (Hop l e (slot i k) (Dn (X k z))) := by
    refine hk.induct (fun k => Hop l e (slot i k) (Dn (X k z))) ?_ ?_
    · exact filter_all _ => by rw [¡first_stop.time]; exact (¡entry).rev
    · intro k hk here
      have b := (h.bounds hk.here).widen 2
      have w := (perch b).hop (slot_next (i := i) (k := k))
      filter_upwards [here,w,X_step k z,step_dir b,Dn_unit (X (k+1) z)] with _ a f e x y
      exact a.trans (f.land (by rw [normed_eq y, x, e]))
  exact ⟨p,h,(filter_all _ => (¡(seam .last)).trans (by rw [¡g.last.time]; exact ¡exit)),seam⟩

namespace Journey

variable (h : Journey i z l e t d)
include h

lemma through : Ev (Through r.clamp core l e t) := through_clamp ⟨h.hop.mono Hop.through⟩
lemma endpt : Ev (normed (ray r.clamp l e t) = normed d) := end_hop h.hop
lemma inner : Ev (∀ s ∈ Icc l t, rad (ray r.clamp l e s).1 < 0.1289) :=
  h.through.mono fun q _ m => by
    simpa only [core,tube,mem_ofPred,sp_tx] using q.mem _ (Icc_subset_uIcc m)

lemma follows : Follows l t (ray r.clamp l e) :=
  filter_all _ => ⟨¡h.strip.le, fun s m =>
    ⟨((¡h.through).sub (Icc_subset_uIcc m)).lives.finish.2,
     ((¡h.inner) s m).le.trans (by norm_num)⟩⟩

lemma ride [CellAPI] {a : Hy ℝ} (tiny : a ≺[poly] 1) :
    Ride i l t a (ray r.clamp l e) (fun k => X k z) where
  strip := h.strip
  follows := h.follows
  tiny := tiny
  cost := h.through.mono fun q _ _ m => by
    rw [Track.err, (q.lives.sub (Icc_subset_uIcc m.1)).comp (q.lives.sub (Icc_subset_uIcc m.2.1))]
    simp [phaseErr]
  size hk := h.launch.bounds hk
  sample hk := filter_all _ => (¡(end_hop (h.seam hk))).trans (normed_eq ¡(Dn_unit _))

lemma zero [CellAPI] :
    Ride i l t 0 (ray r.clamp l e) (fun k => X k z) :=
  h.ride (by ugrow [])

lemma freq [CellAPI] [Cabin] (b : Bright e) (hs : Ev (s ∈ Icc l t)) :
    ‖(ray r.clamp l e s).2‖ ≐[poly] 1 := by
  have f := h.zero.frequency hs
  simp only [Track.freq,ray_self] at f
  ugrow [f,b.norm.1.mono pay,b.norm.2.mono pay]

end Journey
end

/-! ## Spells -/

variable [Scale] [Rig] [Room]

def ρ : Hy ℝ := 1/16 * R
lemma std_ρ : Std YY ρ := Room.std.map (1/16 * ·)
lemma ρ_pos : Ev (0 < ρ) := (R_clear_mul (1/16)).pos

abbrev Spree (i j : Hy ℤ) (w : Hy Track) := Spell r ρ i j w

namespace Spree
open scoped Ultra.UPar

variable [Span] {i j : Hy ℤ} {w : Hy Track} (h : Spree i j w) (g : Grid i j)
include h g

lemma timed : Timed := by
  unfold Timed
  ugrow [g.duration,h.travels.duration,period.unit]

lemma size {k : Hy ℕ} (hk : Ix k) : In (1/16) (samples i w k) :=
  filter_all _ => ((¡h.samples) _ ¡(g.indices hk)).1

lemma deck : Deck i w (samples i w) where
  size hk := (h.size g hk).widen _
  sample hk := filter_all _ => ((¡h.samples) _ ¡(g.indices hk)).2.symm

omit h [Room] in
lemma strip : Strip i (r.seam i) (r.seam j) :=
  g.strip (.of_forall le_rfl) (.of_forall le_rfl) .refl .refl

lemma ride : ∃ d : Hy ℝ, Ride i (r.seam i) (r.seam j) d w (samples i w) :=
  let ⟨_,t⟩ := (strip g).slow (h.timed g) h.travels
  ⟨_, t, h.deck g⟩

variable [CellAPI] [Cabin]

lemma stay : Stay (samples i w) :=
  let ⟨_,t⟩ := h.ride g
  t.stay

lemma clock (u : (samples i w 0).1.1 ≐[Y] 1) {a : Hy ℝ} (ha : Gap fog a (samples i w n).1.1) :
    Gap fog (θ .stable a) (θ .stable (samples i w 0).1.1 - n) :=
  let s := h.stay g
  (s.anchored.clock_fog u .last (ha.trans (s.close .last).symm) _).via
    (s.anchored.clock .last _)

lemma board {a : Hy ℝ} (ha : a ≈₀ (samples i w 0).1.1) (far : Far .stable a) :
    Board a (samples i w n).1.1 := by
  have l := (h.size g .zero).fst.fst
  have y := far.halo ha.symm
  exact ⟨l.halo _ ha,(h.size g .last).fst.fst.widen _,far,
    (((plot_θ l y).halo ha).sub .refl).trans (h.clock g y.unit .refl).light.symm⟩

lemma tag (u : (r.sample w i).1.1 ≐[Y] 1) {a : Hy ℝ} (ha : Gap fog a (r.sample w j).1.1) :
    r.tag .stable j a ≈₀ r.tag .stable i (r.sample w i).1.1 := by
  have e : Ev ((samples i w 0).1.1 = (r.sample w i).1.1) :=
    first_sample.mono (congrArg ax)
  have d := (h.clock g (by ugrow [e,u])
    (ha.trans (Gap.eq g.last_sample).fst.fst.symm)).light
  have eq : Ev (r.tag .stable j a - r.tag .stable i (r.sample w i).1.1 =
      r.μ*r.P*(θ .stable a - (θ .stable (samples i w 0).1.1 - n))) := by
    filter_upwards [e,g.count] with _ e c
    rw [e, ← c]; unfold θ Reel.tag; ring
  apply d.smaller; ugrow [eq,speed.unit,period.unit]

lemma inbound (u : (r.sample w i).1.1 ≐[Y] 1) : Inbound r i j w where
  tag := by ugrow [(h.tag g u .refl).tiny]
  factor a b := by
    have k := fade_tiny (Clear.const 0.001)
    have e : Ev (r.fade i j ^ (0.001:ℝ) = BVP.fade ^ (0.001:ℝ)) :=
      g.fade.mono fun e => by rw [e]
    have d : Gap fog a (r.sample w j).1.1 := by
      change _ ≺[poly] _
      ugrow [e,k,b.mono pay]
    ugrow [((h.tag g u d).trans (h.tag g u .refl).symm).tiny]
  faded {b} s e fast z := by
    have t := h.timed g
    obtain ⟨a,m,c⟩ := (strip g).fast t h.travels.follows s (by upar [e]) fast
    let k := Ride.mk m (h.deck g)
    obtain ⟨_,d,l,tail,bd⟩ := k.stay.envelope
    have err := (bd.mono (pay.trans t.pay)).trans (((k.step l).bound.mono t.pay).trans c)
    have drop := S_faded e.right (filter_all _ => by rw [← ¡g.fade]; exact ¡z)
    have p : ‖(samples i w n).1.2‖ ≲[Y] S + d := tail.p .last
    have lo : hh ^ b ≲[sub] hh ^ (b-0.011) := raw.ok.rpow_le (by upar)
    have eq : Ev (‖(samples i w n).1.2‖ = ‖(r.sample w j).1.2‖) :=
      g.last_sample.mono (congrArg fun u : BP => ‖u.1.2‖)
    ugrow [p.mono (pay.trans t.pay),err,lo,S_pos,drop,eq]

lemma law : SpellLaw r i j w where
  frequency := by
    have b : poly ≤ Budget.poly YY ((j:ℝ)-i) :=
      (long.poly_le_iff (Budget.poly_powers _ _)).mpr (by ugrow [h.long.same_poly,g.count])
    obtain ⟨_,m⟩ := h.ride g
    have f := m.frequency (strip g).right
    exact ⟨f.1.mono b, f.2.mono b⟩
  duration := by
    have e : Ev (max 0 (r.seam j - r.seam i - Param.t * L) =
        max 0 (n * r.P - Param.t * L)) :=
      g.duration.mono fun e => by rw [e]
    ugrow [e,(h.stay g).anchored.duration]
  inbound _ := h.inbound g

end Spree

lemma spell_law [CellAPI] [Cabin] {i j : Hy ℤ} {w : Hy Track}
    (h : Spell r ρ i j w) : SpellLaw r i j w :=
  let ⟨_,g⟩ := grid_of_long h.long
  Spree.law h g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
