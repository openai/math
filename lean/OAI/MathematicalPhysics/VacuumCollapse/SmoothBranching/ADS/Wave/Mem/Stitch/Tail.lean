module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Rasp

/-!
# Sideband interaction estimates

ADS hstable. At high transfers we get inverse-frequency decay
with only haze losses for tame profiles on distinct rulings. On the
same ruling we need to account also for large mixers; still there
is enough decay for the necessary differences.

* `dark_gain` accounts for the large mixers and reassigned term.
* `light_far` already dealt with frequencies beyond the width range.
* `bridge_gain`: on a simple crossing we get the sharp bound via
  `rasp`. For the ideal term we've done the hard work; here we
  sequester even the *dilation* error into the small remainder.
* `sideband` assembles the estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Sideband

variable {p q : Pair} {k x y b : K} {ζ : ℝ} {X : Desk} {s : Stencil}

structure HighMode (r ζ : ℝ) (k : K) : Prop where
  range : Range r k
  pos : 0 < ζ
  exact : ExactPrice (-ζ) k

namespace HighMode

variable (h : HighMode r ζ k)
include h

theorem ceiling : ζ ≤ 1.95*r := by zprice [h.exact,h.range.2]

theorem close (hz : ζ ≤ r) : Close r k :=
  ⟨h.range.1,h.exact.price.mono (neg_le_neg hz)⟩

theorem step (l : Spool r m ℓ) : Step ℓ (bump ℓ k) :=
  range_step l.price l.positive h.range

theorem bump_exact (l : Spool r m ℓ) : ExactPrice (2*r-ζ) (bump ℓ k) := by
  unfold bump; zprice [l.price,h.exact]

theorem sharp {z : KC} (hz : High ζ z) : z.abs ≲ₖ[haze] k⁻¹ :=
  (haze_strict (show High ζ z.abs by zprice [hz]) (by zprice [h.exact])).bound

end HighMode

abbrev Yield (r ζ : ℝ) (k : K) (s : Stencil) (p q : Pair) (z : KC) :=
  Gain r ζ k s.i s.j p q z

theorem sharp_add {x y : KC} {t : K} (hx : x.abs ≲ₖ[haze] t) (hy : y.abs ≲ₖ[haze] t) :
    (x+y).abs ≲ₖ[haze] t :=
  KBound.trans (.of_le (KC.abs_nonneg _) (KC.abs_add_le ..)) (hx.add hy)

namespace Yield

variable {u v : KC}

theorem add (f : Yield r ζ k s p q u) (g : Yield r ζ k s p q v) :
    Yield r ζ k s p q (u+v) where
  tiny := f.tiny.add g.tiny
  sharp e a b w := sharp_add (f.sharp e a b w) (g.sharp e a b w)
  plain e i j := (f.plain e i j).add (g.plain e i j)
  mixed e w := (f.mixed e w).add (g.mixed e w)

theorem fast (c : HighMode r ζ k) (hu : High (2*ζ) u) : Yield r ζ k s p q u :=
  have hz := hu.mono (show ζ ≤ 2*ζ by price [c.pos])
  ⟨hz.mono c.pos.le,fun _ _ _ _ => c.sharp hz,
   fun _ _ _ => hu.mono (min_le_left ..),fun _ _ => hz⟩

theorem zero (c : HighMode r ζ k) : Yield r ζ k s p q 0 :=
  fast c (by zprice [])

end Yield

/-! ## Dark contribution and far transfers -/

namespace Spool

variable (l : Spool r m ℓ) (c : HighMode r ζ k)
include l c

-- Large proof needs sharp only if unequal, where darkCard vanishes.

theorem large_earn {z : KC} (eq : p.a.L = q.a.L) (hz : Price (largeFee r m s) z) :
    Yield r ζ k s p q z where
  tiny := hz.high (by price [l.large_min s,l.room,l.active])
  sharp e := False.elim (e eq)
  plain _ hi hj := hz.high (by
    rw [largeFee,s.cost_zero _ hi hj]
    price [l.room,l.active])
  mixed _ w := hz.high (by
    have t := s.cost_one l.large_nonneg (by
      by_cases g : s.i = .rise
      · exact .inr (w.mp g)
      · exact .inl g)
    unfold largeFee; price [c.ceiling,l.room,l.active,t])

variable [Rack] [QuadTheory] [RibbonTheory] [EdgeTheory]
  (h : Duet p q) (w : SetMark ℓ p q s)
include h w

theorem dark_gain :
    Yield r ζ k s p q (s.atMark (darkCard r m ℓ k p q)) := by
  by_cases eq : p.a.L = q.a.L
  · exact l.large_earn c eq (l.marked_dark h (c.step l) w)
  · rw [darkCard,s.sub,w.congr (l.score_ne h (c.step l) eq),sub_self]
    exact Yield.zero c

theorem far_gain (hz : tick m 115 < ζ-r) :
    Yield r ζ k s p q (s.atMark (scoreCard ℓ k p q)) := by
  have e : ¬ Price (closeW r m) (bump ℓ k) := by zprice [hz,l.active,c.bump_exact l]
  rw [score_split s r m,w.zero (l.light_far h (c.step l) e),add_zero]
  exact l.dark_gain c h w

end Spool

/-! ## Light, close transfers -/

structure Near (r m ζ : ℝ) (k : K) : Prop extends HighMode r ζ k where
  top : ζ ≤ r
  paid : tick m 115 < ζ

abbrev Joint (p q : Pair) := p.a.L = q.a.L ∨ trapped p q

theorem Duet.split (h : Duet p q) : Joint p q ∨ Separate p q :=
  or_assoc.mpr h.spaced

namespace Spool

variable (l : Spool r m ℓ) (c : Near r m ζ k)
include l c

omit l in
private theorem close : Close r k := c.toHighMode.close c.top

theorem paid : 10^30 * bigW m < ζ := by price [l.active,c.paid]

theorem toll_lt : toll m < ζ := by price [l.active,c.paid]

theorem high_marks [ArcTheory] {F : Paper} {i j : ℝ}
    (w : SetMark ℓ p q s) (h : SmoothPrice (zone p q) (toll m) (i-toll m) F)
    (e : j+ζ ≤ i) :
    High j (s.atMark F) :=
  (w.pay l.toll_nonneg h).high (by price [e,l.active,c.paid,s.cost_two l.toll_nonneg])

variable [Rack] [QuadTheory] [EdgeTheory] (h : Duet p q)
include h

theorem joint_price (g : Joint p q) :
    SmoothPrice (zone p q) (toll m) (3*ζ - toll m)
      (refrain r m ℓ k p q (bump ℓ k)) := by
  refine ⟨l.refrain_actual_smooth h (close c),fun X hx => ?_⟩
  have d := l.arranged h (close c) (l.bump_high (close c)) hx
  refine l.singing_of d joined (fun β => ?_)
  rw [stanza_mode]
  exact l.law.high_same (l.joined_good d _ _) (matched ..) g c.range.1.neg c.exact.neg
    (l.paid c) c.top

variable [CLogTheory]

section
variable (g : Separate p q)
include g

theorem bridge_approx (hb : High 0 b) (hx : X ∈ zone p q) :
    Price (2*ζ - toll m)
      (refrain r m ℓ k p q b X - rasp ℓ k p q b X) := by
  have d := l.arranged h (close c) hb hx
  refine l.singing_sub d joined (fun β => ?_)
  rw [stanza_mode,← seat_edge l.active _ _ _ β]
  exact l.law.high_cross (l.joined_good d _ _) (matched ..)
    (l.joined_cross d ..) (l.sep_low g) c.range.1.neg c.exact.neg (l.paid c) c.top

theorem bridge_price (hb : High 0 b) (hx : X ∈ zone p q) :
    Price ζ (refrain r m ℓ k p q b X) := by
  rw [← sub_add_cancel (refrain _ _ _ _ _ _ _ X) (rasp ℓ k p q b X)]
  exact ((l.bridge_approx c h g hb hx).mono (by price [l.toll_lt c])).add
    (h.rasp_price g l.pos c.exact hb hx)

theorem bridge_error :
    SmoothPrice (zone p q) (toll m) (2*ζ - toll m)
      (refrain r m ℓ k p q (bump ℓ k) - rasp ℓ k p q 0) := by
  refine ⟨(l.refrain_actual_smooth h (close c)).sub
    (h.rasp_smooth g l.pos k l.toll_nonneg),fun X hx => ?_⟩
  rw [Pi.sub_apply,← sub_add_sub_cancel _ (refrain r m ℓ k p q 0 X)]
  exact ((l.refrain_dilate h (close c) hx (fun _ hb => l.bridge_price c h g hb hx)
    (c.bump_exact l).price).mono (by price [c.top,l.toll_nonneg])).add
      (l.bridge_approx c h g (by zprice []) hx)

theorem bridge_gain [SobTheory] (w : SetMark ℓ p q s) :
    Yield r ζ k s p q (s.atMark (refrain r m ℓ k p q (bump ℓ k))) where
  tiny :=
    l.high_marks c (i := ζ) w
      ⟨l.refrain_actual_smooth h (close c),
       fun _ hx => (l.bridge_price c h g (l.bump_high (close c)) hx).mono
         (sub_le_self _ l.toll_nonneg)⟩ (by price [])
  sharp _ hp hq hi := by
    have e := l.high_marks c (j := ζ) w (l.bridge_error c h g) (by price [])
    rw [s.sub] at e
    rw [← sub_add_cancel (s.atMark _) (s.atMark (rasp ℓ k p q 0))]
    exact sharp_add (c.sharp e) (h.rasp_sharp g hp hq l.pos k w hi)
  plain eq := False.elim (g.ne eq)
  mixed eq := False.elim (g.ne eq)

end

theorem near_gain [SobTheory] [RibbonTheory] (w : SetMark ℓ p q s) :
    Yield r ζ k s p q (s.atMark (scoreCard ℓ k p q)) := by
  rw [score_split s r m,w.congr (l.light_eq h (close c))]
  refine Yield.add (l.dark_gain c.toHighMode h w) ?_
  rcases h.split with g|g
  · exact Yield.fast c.toHighMode (l.high_marks c w (l.joint_price c h g) (by price []))
  · exact l.bridge_gain c h g w

end Spool

/-! ## Assembly -/

structure Tempo (r : ℝ) (ℓ : K) : Prop where
  positive : 0 < r
  pos : 0 < ℓ
  exact : ExactPrice r ℓ

namespace Tempo
variable (h : Tempo r ℓ)
include h

theorem tiny {d : ℝ} (hd : 0 < d) : ∃ m, Spool r m ℓ ∧ tick m 115 < d := by
  let m := min d r / 10^116
  have a : 0 < m := by unfold m; price [hd,h.positive]
  have g : tick m 115 < min d r := by unfold m; price [hd,h.positive]
  obtain ⟨e,f⟩ := lt_min_iff.mp g
  exact ⟨m,⟨⟨h.pos,h.exact,a.le,by price [a,f]⟩,f,a⟩,e⟩

theorem step (hk : Range r k) : Step ℓ (bump ℓ k) :=
  range_step h.exact h.positive hk

theorem step_low (hk : LowMode k) : Step ℓ (bump ℓ k) :=
  h.step ⟨hk.int,hk.price.mono (by price [h.positive])⟩

variable [Rack] [QuadTheory] [EdgeTheory] [RibbonTheory] [CLogTheory]

theorem low (d : Duet p q) (hk : LowMode k) (w : SetMark ℓ p q s) :
    Price r (s.atMark (scoreCard ℓ k p q - leadCard ℓ k p q)) :=
  Price.close fun _ ha =>
    let ⟨_,l,e⟩ := h.tiny (sub_pos.mpr ha)
    (l.score_low d hk w).mono (by price [e,l.active])

theorem second (d : Duet p q) (hk : LowMode k) (hx : (x,y) ∈ actual ℓ p q)
    {t : K} (ht : Step ℓ t) :
    Second r t (fun u => score ℓ k p q u y - lead ℓ k p q u y) x where
  center := h.low d hk (s := ⟨t,.x,.x,.front,.front,(x,y)⟩) ⟨ht,hx⟩
  first := h.low d hk (s := ⟨t,.x,.x,.front,.rise,(x,y)⟩) ⟨ht,hx⟩
  second := h.low d hk (s := ⟨t,.x,.x,.rise,.rise,(x+t,y)⟩)
    ⟨ht,ht.add hx.1,hx.2⟩

variable [SobTheory]

theorem high (d : Duet p q) (c : HighMode r ζ k) (w : SetMark ℓ p q s) :
    Yield r ζ k s p q (s.atMark (scoreCard ℓ k p q)) := by
  rcases le_or_gt ζ r with g|g
  · obtain ⟨_,l,e⟩ := h.tiny c.pos
    exact l.near_gain ⟨c,g,e⟩ d w
  · obtain ⟨_,l,e⟩ := h.tiny (sub_pos.mpr g)
    exact l.far_gain c d w e

theorem law : Sideband.Law r ℓ where
  mismatch {a b c d u v w z i j x y} ha hb hc hd gap hg hu hv hw hz :=
    let ⟨_,l,_⟩ := h.tiny one_pos
    l.mismatch (a := ⟨⟨a,u,i⟩,⟨b,v,j⟩,⟨c,w,x⟩,⟨d,z,y⟩⟩)
      ⟨⟨ha,hu⟩,⟨hb,hv⟩,⟨hc,hw⟩,⟨hd,hz⟩⟩ gap hg
  direct hg _ hk :=
    h.second (duet hg) ⟨.zero,by zprice []⟩ (actual_good hg) (h.step hk)
  low {_ _ x y k} hg _ hk hp i j := by
    rw [print_mark]
    exact h.low (duet hg) ⟨hk,hp⟩ (s := ⟨bump ℓ k,.x,.y,i,j,(x,y)⟩)
      ⟨h.step_low ⟨hk,hp⟩,actual_good hg⟩
  high {_ _ x y k _} hg _ hk hz hp i j := by
    rw [print_mark]
    exact h.high (duet hg) ⟨hk,hz,hp⟩ (s := ⟨bump ℓ k,.x,.y,i,j,(x,y)⟩)
      ⟨h.step hk,actual_good hg⟩
  corner hg ht hk hp hy hz :=
    Price.close fun _ ha =>
      let ⟨_,l,e⟩ := h.tiny (sub_pos.mpr ha)
      (l.corner (duet hg) ht ⟨hk,hp⟩ hy hz (actual_good hg)).mono
        (by price [e,l.active])

end Tempo

omit [Zoom] in
theorem sideband [Rack] [QuadTheory] [EdgeTheory] [RibbonTheory] [CLogTheory] [SobTheory] :
    SidebandTheory where
  law hl _ he hp := Tempo.law ⟨by price [hl],he,hp⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Stitch.sideband

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
