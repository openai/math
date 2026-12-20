module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Lower

/-!
# Two-packet intersection

Low and middle bands, thicknesses a and b. Use natural low scale in
both. Whole triangles coincide. Intersect the low cap of width a with
the middle packet of width b (equivalently its cap), at variable
level t. On motion x > b the intersection moves strictly further
down the filtration of caps, while each low cap maps onto the one
at level t−x. Hence length of the intersection cannot exceed drop
on that cap; send x down to b to get a bound sharp at level a+b.

Consequences:
* At level a+b the two caps sum to the whole triangle (hence a
  rectangle inclusion).
* Their intersection stabilizes above this level.
* Hence its masked length is also exact.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap.Scene
open Filter Topology

variable {W : Coh} [W.Here] (s : Scene W)

abbrev ratio : ℝ := Real.exp s.lip
theorem one_lt : 1 < s.ratio := Real.one_lt_exp_iff.mpr s.pos

structure Couple (I : Band) (a b H : ℝ) : Prop where
  weak : s.F.WeakRF s.P
  lo : s.Fits I 0 s.lip H H
  mid : s.Fits I s.lip s.lip H H
  an : 0 ≤ a
  bn : 0 ≤ b
  room : a+b ≤ H

namespace Couple
variable {s} {I : Band} {a b H t w x δ u : ℝ} (c : s.Couple I a b H)

local notation "l" => s.lip
local notation "loTri" => s.tri I 0 s.lip
local notation "midTri" => s.tri I s.lip s.lip

local notation "B" => s.pkt (I.translate l) b
local notation "U" => (fun y => loTri y a)
local notation "V" => (fun y => midTri y b)
local notation "X" => (fun y z => U y z ⊓ B z)
local notation "k" => (l * (s.F.ρ * I.dNu))

include c

theorem asum : a ≤ a+b := le_add_of_nonneg_right c.bn
theorem bsum : b ≤ a+b := le_add_of_nonneg_left c.an
theorem nsum : 0 ≤ a+b := add_nonneg c.an c.bn
theorem ah : a ≤ H := c.asum.trans c.room
theorem bh : b ≤ H := c.bsum.trans c.room
theorem nh : 0 ≤ H := c.an.trans c.ah

theorem whole (ht : t ≤ H) : loTri t H w = midTri t H w :=
  (c.lo.earlier ht).cross (c.mid.earlier ht) c.weak (zero_add _).symm
    (by simp) ht c.nh

private theorem vle (ht : t ≤ H) : V t w ≤ loTri t H w :=
  (tri_mono le_rfl c.bh).trans (c.whole ht).ge

private theorem xv (ht : t ≤ H) : X t w ≤ V t w := by
  change _ ≤ midTri t b w
  rw [← (c.mid.earlier ht).inter c.bn c.bh, ← c.whole ht]
  exact inf_le_inf (tri_mono le_rfl c.ah) le_rfl

private theorem meet (ht : t ≤ H) : U t w ⊓ V t w = X t w :=
  le_antisymm (inf_le_inf le_rfl ((c.mid.earlier ht).pkt_bound c.bh))
    (le_inf inf_le_left (c.xv ht))

private theorem earlier (ht : t ≤ H) (step : s.Step u w x)
    (pos : 0 < δ) (save : δ ≤ (s.ratio-1)*max (x-b) 0) :
    s.move u (X t w) ≤ s.move u (U (t-δ) w) := by
  have le := sub_le_self t pos.le
  have le' := (sub_le_self (t-δ) step.nn).trans le
  have ht' := le'.trans ht
  have quick : s.move u (V t w) ≤ V (t-δ-x) u :=
    (c.mid.earlier ht).lower_quick step le' s.one_lt.le (mul_comm ..).le
      ht' c.bn c.bh (by linarith only [save])
  rw [(c.lo.earlier (le.trans ht)).lower step ht' c.an c.ah,
    ← (c.lo.earlier ht').inter c.an c.ah]
  exact le_inf ((s.move_mono u (c.xv ht)).trans (quick.trans (c.vle ht')))
    ((c.lo.see.thinner c.ah).move_pkt
      (inf_le_left.trans ((c.lo.earlier ht).pkt_bound c.ah)) u)

private theorem le_drop (ht : t ≤ H) (step : s.Step u w x)
    (pos : 0 < δ) (save : δ ≤ (s.ratio-1)*max (x-b) 0) :
    s.wtL (X t w) ≤ s.drop u (U t w) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  replace hn := (div_lt_iff₀ pos).mp hn
  induction n generalizing t with
  | zero =>
    have neg : t < 0 := by simpa using hn
    simp [tri_bot neg, drop, move_bot]
  | succ n ih =>
    have le := sub_le_self t pos.le
    rw [Nat.cast_succ] at hn
    have prev := ih (le.trans ht) (by linarith only [hn])
    have mono : U (t-δ) w ≤ U t w := (c.lo.earlier ht).mono le c.ah
    have inter : U (t-δ) w ⊓ X t w = X (t-δ) w := by
      dsimp only
      rw [← inf_assoc, inf_of_le_left mono]
    have bound := s.drop_mono (sup_le mono (inf_le_left (b := B w))) u
    rw [move_sup, sup_of_le_left (c.earlier ht step pos save)] at bound
    have val := s.wtL_val (U (t-δ) w) (X t w)
    rw [inter] at val
    unfold drop at prev ⊢
    linarith only [bound, val, prev]

private theorem bound (ht : t ≤ H) : s.wtL (X t w) ≤ k*a*b := by
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi b) (tendsto_id.const_mul (k*a)))
  filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
  have step : s.Step (w-x*l) w x := ⟨c.bn.trans hx.le, by ring⟩
  have pos := mul_pos (sub_pos.mpr s.one_lt)
    (lt_max_of_lt_left (c := 0) (sub_pos.mpr hx))
  exact (c.le_drop ht step pos le_rfl).trans ((c.lo.earlier ht).drop_le step c.an c.ah)

private theorem exact_pair (w) :
    U (a+b) w ⊔ V (a+b) w = loTri (a+b) H w ∧
    s.wtL (X (a+b) w) = k*a*b := by
  have le := sup_le (tri_mono le_rfl c.ah) (c.vle (w := w) c.room)
  have val := s.wtL_val (U (a+b) w) (V (a+b) w)
  have low := c.lo.earlier c.room
  rw [c.meet c.room, low.weight c.ah c.an c.asum,
    (c.mid.earlier c.room).weight c.bh c.bn c.bsum] at val
  have wt : s.wtL (loTri (a+b) H w) = k * area (a+b) (a+b) := by
    rw [tri_full c.room, low.weight c.room c.nsum le_rfl]
  unfold area at wt val
  have bound := c.bound (w := w) c.room
  refine ⟨eq_of_ge le ?_, le_antisymm bound ?_⟩
  · linarith only [wt,val,bound]
  · linarith only [wt,val,s.strict.monotone le]

private theorem stabilize (le : a+b ≤ t) (ht : t ≤ H) :
    X (a+b) w = X t w :=
  eq_of_ge (inf_le_inf ((c.lo.earlier ht).mono le c.ah) le_rfl)
    ((c.bound ht).trans (c.exact_pair w).2.ge)
theorem intersection {M : Mask (s.L w)} {m mν}
    (mass : I.Weighted m mν)
    (low : s.Laws M m I 0 H) (mid : s.Laws M m I l H)
    (le : a+b ≤ t) (ht : t ≤ H) :
    M.low (loTri t a w ⊓ s.pkt (I.translate l) b w) = l*mν I*a*b := by
  refine (congrArg M.low (c.stabilize (w := w) le ht).symm).trans ?_
  have f := c.lo.earlier c.room
  have u := f.has mass low c.ah c.an c.asum
  have v := (c.mid.earlier c.room).has mass mid c.bh c.bn c.bsum
  have val := u.tight.val v.tight
  rw [u.1,v.1,(c.exact_pair w).1,c.meet c.room,(f.has_full mass low c.nsum c.room).1] at val
  unfold area at val
  linarith only [val]

theorem prefix_le {y d} (hy : 0 ≤ y) (hd : 0 ≤ d) (dur : d ≤ (a+b-y)*(l*I.nuLo)) :
    s.rect (I.box y) d w ⊔ s.rect ((I.translate l).box y) d w ≤
      s.pkt I a w ⊔ s.pkt (I.translate l) b w := by
  have yy : y ≤ a+b := sub_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans dur)
    (mul_pos s.pos I.nuLo_pos))
  rw [mul_comm] at dur
  have yh := yy.trans c.room
  have f := c.lo.earlier c.room
  have g := c.mid.earlier c.room
  have le := sup_le (f.enter (w := w) le_rfl le_rfl hy yh yy hd dur)
    ((g.enter le_rfl le_rfl hy yh yy hd dur).trans (c.whole c.room).ge)
  rw [← (c.exact_pair w).1] at le
  simpa using le.trans (sup_le_sup (f.pkt_bound c.ah) (g.pkt_bound c.bh))

end Couple
end OAI.NumberTheory.BSD.RADCOM.C04.Overlap.Scene
