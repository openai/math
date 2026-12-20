module
public import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Balance
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Stair
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Filter Topology

variable {W : Coh} {A B : W.C.Ob} {V a b Y : W.G.Cut}

local notation "G" => W.η.ob
local notation "D" => W.D

public theorem at_reg [W.Strict] (bv : W.Reg (A * B) V) (bb : W.Bundle B)
    (ra : W.Reg A a) :
    W.Reg (A * B) (atCut (G B) V a) :=
  bv.inf (ra.mul bb.reg_full)

variable [W.Metric]

/-- Increment inequality on a slice via saturation and penalized supermodularity. -/
theorem incr_slice {c : W.C.Slice} (hc : W.Sat c) (r : W.Reg c.host V)
    {p : Pens Unit W.G.Cut} (hp : p.Nonneg) (u : ℝ) :
    (D c.host).pObj p u (V ⊓ (W.η.slice c).hi) -
      (D c.host).pObj p u (V ⊓ (W.η.slice c).lo) ≤
    (D c.obj).P (p.map (W.η.slice c).push) u := by
  have x := hc.host.law.supermod_pObj hp u (r.inf hc.reg_hi) hc.reg_lo
  rw [inf_assoc, inf_of_le_right (W.η.slice c).lo_le_hi] at x
  rw [hc.P]
  have l := (W.η.slice c).lo_le_hi
  have hh : ((D c.host).restrict (· ∈ Set.Icc (W.η.slice c).lo (W.η.slice c).hi)).Feasible :=
    hc.host.good.feasible.restrict ⟨_, hc.reg_lo, le_rfl, l⟩
  have y := hh.P_le_iff.mp (le_refl (((D c.host).restrict _).P p u)) _
    ⟨(r.inf hc.reg_hi).sup hc.reg_lo, le_sup_right, sup_le inf_le_right l⟩
  rw [Deg.pObj_restrict] at y
  linear_combination x + y

omit [W.Metric] in
theorem push_cyl {s : W.G.Slice} (hs : s.Valid) {C : W.G.Ob}
    (ha : a ≤ s.lo) (hy : Y ≤ C.full) :
    (s * C.whole).push (s.host.cross C a Y) = s.obj.full * Y := by
  have lo : a * C.full ≤ (s * C.whole).lo := by
    rw [hs.lo_mul_whole]
    exact mul_le_mul_left ha _
  have hi := lo.trans (s * C.whole).lo_le_hi
  rw [Ob.cross, sup_comm, Slice.push_sup _ hi, hs.push_mul_any C.valid_whole le_rfl hy,
    hs.push_full, Ob.push_whole, inf_of_le_left hy,
    ((hs.mul C.valid_whole).push_eq_bot_iff hi).mpr lo, sup_bot_eq]

variable [W.Strict] [W.TiltCompat] [TensorPressureTheory]

/-- Weighted objective on slot cuts x. At x intersect V with that cylinder;
penalize outside Y-cylinder + a-cylinder. Also subtract the scaled
B-pressure. -/
def bill (A B : W.C.Ob) (V a Y : W.G.Cut) (n t : ℝ) (x : W.G.Cut) : ℝ :=
  (D (A * B)).pObj (.single (n+n) (W.cyl A B a Y)) (-t+n) (atCut (G B) V x)
  - len x * (D B).P (.single (n+n) Y) n

theorem bill_incr {s : W.C.Slice} (hs : W.Sat s)
    (hb : W.Bundle B) (hv : W.Reg (s.host * B) V)
    (ha : a ≤ (W.η.slice s).lo) (hy : Y ≤ (G B).full)
    {n : ℝ} (hn : 0 ≤ n) (t : ℝ) :
    bill s.host B V a Y n t (W.η.slice s).hi -
      bill s.host B V a Y n t (W.η.slice s).lo ≤ W.r B * (D s.obj).H t := by
  have pos (y : W.G.Cut) : (Pens.single (n+n) y).Nonneg := fun _ => add_nonneg hn hn
  have tilt :
      (Pens.single (n+n) (W.cyl s.host B a Y)).map ((W.η.slice s) * (G B).whole).push =
        (Pens.single (n+n) Y).map ((G s.obj).full * ·) := by
    exact Pens.ext rfl (funext fun _ => push_cyl hs.eta ha hy)
  have l := incr_slice (hs.mul hb.whole) hv (pos (W.cyl s.host B a Y)) (-t+n)
  rw [hs.eta_mul hb.whole, W.eta_whole, tilt, Slice.hi_mul, Ob.hi_whole,
    hs.eta.lo_mul_whole, Slice.host_mul, Slice.obj_mul,
    Ob.host_whole, Ob.obj_whole] at l
  have r := (hs.obj.P_full_mul hb (pos Y) (fun _ => hy)).le (-t) n
  rw [hs.r_obj, neg_neg] at r
  unfold bill atCut
  linear_combination l + r

abbrev part (A : W.C.Ob) (a b : W.G.Cut) : Deg W.G.Cut ℝ :=
  (D A).restrict (· ∈ Set.Icc a b)

omit [W.TiltCompat] [W.Strict] [TensorPressureTheory] in
theorem closed_part (ra : W.Reg A a) (ab : a ≤ b) : (part A a b).ClosedLaw :=
  ra.bundle.good.closedLaw.restrict_Icc ⟨_,ra,le_rfl,ab⟩

namespace Balanced

variable (hb : W.Bundle B) (hv : W.Reg (A * B) V)
include hb hv

theorem step {x y : W.G.Cut} (rx : W.Reg A x) (ry : W.Reg A y)
    (ax : a ≤ x) (xy : x ≤ y)
    (hy : Y ≤ (G B).full) {n} (hn : 0 ≤ n) (t : ℝ) :
    ∃ z, W.Reg A z ∧ x ≤ z ∧ z ≤ y ∧
      bill A B V a Y n t y - bill A B V a Y n t x ≤
        W.r B * ((D A).score t z - (D A).score t x) := by
  have o := (closed_part rx xy).hi_opt t
  have le := bill_incr (a := a) (rx.slice ry xy) hb hv (by rwa [rx.eta_lo_slice ry xy]) hy hn t
  rw [host_slice, rx.eta_hi_slice ry xy, rx.eta_lo_slice ry xy, obj_slice, rx.H_cell ry xy] at le
  rw [← o.2] at le
  exact ⟨_,o.1.1,o.1.2.1,o.1.2.2,le⟩

variable {h : ℝ} (p : Balanced (W.η.ob A) (W.η.ob B) h V)
include p

theorem stair_bound (ra : W.Reg A a) (rb : W.Reg A b) (ab : a ≤ b)
    (ta : Tight (G A) (G B) h V a)
    (hy : Y ≤ (G B).full) {n} (hn : 0 ≤ n) (t : ℝ) :
    bill A B V a Y n t b - bill A B V a Y n t a ≤
      h * ((part A a b).H t - (D A).score t a) := by
  let d := part A a b
  have c : d.ClosedLaw := closed_part ra ab
  have ok t : d.Reg (d.hi t) := (c.hi_opt t).1
  have lo : d.Reg a := ⟨ra,le_rfl,ab⟩
  have up : d.Reg b := ⟨rb,ab,le_rfl⟩
  refine stair d.score _ (fun t => len (d.hi t) - len a) (fun t => d.H t - d.score t a) d.hi
    p.nonneg (W.r_nonneg B) lo up ?_ ok (fun s => (ok s).2.1) (fun s => (ok s).2.2)
    (fun _ _ l => c.antitone_hi l) ?_ (c.relativeLaw.H_tail_atTop lo (fun _ x => x.2.1)) ?_ ?_ t
  · intro x y xd yd xy s
    obtain ⟨z,rz,l,r,e⟩ := step hb hv xd.1 yd.1 xd.2.1 xy hy hn s
    exact ⟨z,⟨rz,xd.2.1.trans l,r.trans yd.2.2⟩,e⟩
  · exact fun _ _ z => sub_le_sub (c.score_le_H _ z) le_rfl
  · intro u v
    rw [← (c.hi_opt v).2]; unfold Deg.score; ring
  · intro u v le
    have reg : W.Reg A (d.hi u) := (ok u).1
    simp only [bill, Deg.pObj, ta.eq]
    linear_combination mul_le_mul_of_nonneg_left (p.len_le reg.le) (sub_nonneg.mpr le)

/-- Coarse estimate, without tightness at the top.
Used for the growth bound. -/
public theorem coarse (ha : W.Bundle A) (nb : W.Neutral B)
    (gen : (D A).H 0 ≤ W.d A) :
    W.deg (A * B) V ≤ h * W.d A := by
  have zero : (D B).P (.single 0 ⊥) 0 = 0 := by
    have eq (x : W.G.Cut) : (D B).pObj (.single 0 ⊥) 0 x = W.deg B x := by
      simp [Deg.pObj_single]
    have f := hb.good.feasible
    refine le_antisymm (f.P_le_iff.mpr ?_) ?_
    · intro x hx; rw [eq]; exact nb.le hx
    · exact ((eq ⊥).trans hb.deg_bot).ge.trans (f.P_le_iff.mp le_rfl _ hb.reg_bot)
  have d : part A ⊥ (G A).full = D A := by
    refine Deg.ext ?_ (fun _ => rfl)
    intro x
    exact ⟨And.left, fun r => ⟨r, bot_le, (show W.Reg A _ from r).le⟩⟩
  have v : V ≤ ((G A) * (G B)).full := by
    rw [← W.η.ob_mulT]
    exact hv.le
  have l := p.stair_bound hb hv ha.reg_bot ha.reg_full bot_le (.bot ..) bot_le le_rfl 0
  rw [d, ha.score_bot, sub_zero] at l
  simp only [bill, at_full v, at_bot, zero, mul_zero, sub_zero, Deg.pObj_single,
    add_zero, neg_zero, zero_mul, Coh.D_deg, (ha.mul hb).deg_bot] at l
  exact l.trans (mul_le_mul_of_nonneg_left gen p.nonneg)

/-- The balanced degree inequality. On a tight interval we can
pay for the coefficient at a pin cost, with penalty for leakage. -/
public theorem incr (ra : W.Reg A a) (rb : W.Reg A b) (ab : a ≤ b)
    (ta : Tight (G A) (G B) h V a)
    (tb : Tight (G A) (G B) h V b)
    (hy : Y ≤ (G B).full) (ly : len Y = h) {n : ℝ} (hn : 0 ≤ n) :
    (W.deg (A * B) (atCut (G B) V b) - h * W.deg A b) -
      (W.deg (A * B) (atCut (G B) V a) - h * W.deg A a) ≤
      -(D B).pinCost Y n n * (len b - len a) +
      (n+n) * gap (atCut (G B) V b) (W.cyl A B a Y) := by
  have c := closed_part ra ab
  have tail : Tendsto (fun t => (part A a b).H t - (D A).score t b) atBot (𝓝 0) :=
    c.relativeLaw.H_tail_atBot (x := b) ⟨rb,ab,le_rfl⟩ (fun _ x => x.2.2)
  have z : atCut (G B) V a ≤ W.cyl A B a Y :=
    le_sup_of_le_left inf_le_right
  rw [Deg.pinCost, ly, ← sub_nonpos, ← mul_zero h]
  refine ge_of_tendsto (tail.const_mul h) (Eventually.of_forall fun t => ?_)
  have l := p.stair_bound hb hv ra rb ab ta hy hn t
  simp only [bill, Deg.pObj_single, gap_of_le z, ta.eq, tb.eq, Deg.score, D_deg] at l
  simp only [Deg.score, D_deg]
  linear_combination l

end Balanced
end OAI.NumberTheory.BSD.RADCOM.Renew

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Set Filter MeasureTheory

variable {G : QGroup} {W : Coh} {T : Track G}

/-- Continuous degree majorant for coefficient cuts on the track. -/
structure Bounds (T : Track G) (B : W.C.Ob) (Y : Z G → W.G.Cut)
    (g : Z G → ℝ) : Prop where
  targets : Continuous Y
  continuous : Continuous g
  bound (z) : z ∈ closure T.top.support → W.Reg B (Y z) ∧ W.deg B (Y z) ≤ g z

/-- Moment criterion. Along the endpoint path k, the increments
of m are asymptotically bounded below by those of lengths times g
at step location. -/
@[expose] def Moment (T : Track G) (k : Profile G → W.G.Cut)
    (g : Z G → ℝ) (m : Profile G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ {L M z}, T.Step L M z δ →
    g z * (len (k L) - len (k M)) ≤ m L - m M + ε * T.size L M

variable {A B : W.C.Ob} {Y : Z G → W.G.Cut} {g : Z G → ℝ}
/-- Uniform approximation using compactness. -/
theorem Bounds.pin [W.Metric] (b : Bounds T B Y g) (hb : W.Bundle B)
    {ε : ℝ} (e : 0 < ε) :
    ∃ n : ℝ, 0 < n ∧ ∀ z ∈ T.top.support, -(W.D B).pinCost (Y z) n n ≤ g z + ε := by
  let U (i : ℝ) := {z | -(W.D B).pinCost (Y z) i i < g z + ε}

  have f := hb.good.feasible
  have op i : IsOpen (U i) := isOpen_lt
    (f.continuous_pinCost' b.targets continuous_const continuous_const).neg
    (b.continuous.add continuous_const)
  have mono : Monotone U := fun _ _ ij _ hz =>
    lt_of_le_of_lt (neg_le_neg (f.monotone_pinCost _ ij)) hz
  have cov : closure T.top.support ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨r,l⟩ := b.bound z hz
    have lim := (hb.good.tendsto_pinCost_diag r).neg
    rw [D_deg, neg_neg] at lim
    obtain ⟨i,u⟩ := (lim.eventually
      (gt_mem_nhds (l.trans_lt (lt_add_of_pos_right _ e)))).exists
    exact mem_iUnion.mpr ⟨i,u⟩
  obtain ⟨i,use⟩ := T.top.isCompact_closure_support.elim_directed_cover
    U op cov mono.directed_le
  exact ⟨max i 1, zero_lt_one.trans_le (le_max_right ..), fun z hz =>
    le_of_lt (mono (le_max_left ..) (use (subset_closure hz)))⟩

variable {V : W.G.Cut} {k : Profile G → W.G.Cut} {h : ℝ} {m : Profile G → ℝ}

/-- Telescoped degree estimate along the endpoint path. -/
theorem Strand.degree [W.Strict] [W.Metric] [W.TiltCompat] [TensorPressureTheory]
    (s : Strand T (W.η.ob A) (W.η.ob B) V k h Y)
    (p : Balanced (W.η.ob A) (W.η.ob B) h V)
    (hb : W.Bundle B) (hv : W.Reg (A * B) V)
    (reg : ∀ {L}, T.Node L → W.Reg A (k L))
    (tight : ∀ {L}, T.Node L → Tight (W.η.ob A) (W.η.ob B) h V (k L))
    (b : Bounds T B Y g) (mom : Moment T k g m) :
    W.deg (A * B) (atCut (W.η.ob B) V (k 0)) - h * W.deg A (k 0) - m 0 ≤
      W.deg (A * B) (atCut (W.η.ob B) V (k T.top)) - h * W.deg A (k T.top) - m T.top := by
  refine s.chain_le ⟨s.zero,s.top,bot_le⟩
    (fun L => W.deg (A * B) (atCut (W.η.ob B) V (k L)) - h * W.deg A (k L) - m L) ?_
  intro ε e
  have e' : 0 < ε / 3 := by positivity
  obtain ⟨n,hn,price⟩ := b.pin hb e'
  obtain ⟨δ,d,measure⟩ := mom _ e'
  obtain ⟨r,rp,leak⟩ := s.leak _ (div_pos e' (add_pos hn hn))
  refine ⟨min δ r, lt_min d rp, ?_⟩
  intro L M z a
  have u := leak (a.mono (min_le_right ..))
  rw [div_mul_eq_mul_div, le_div_iff₀' (add_pos hn hn)] at u
  have le := s.anti a.toSpan
  have l := s.gap_le a.toSpan
  rw [gap_of_ge le] at l
  have q := p.incr hb hv (reg a.hi) (reg a.lo) le (tight a.hi) (tight a.lo)
    (s.Y_le z) (s.Y_len z) hn.le
  unfold Coh.cyl at q
  linear_combination q + u + measure (a.mono (min_le_left ..)) +
    mul_le_mul_of_nonneg_right (price z a.pt) (sub_nonneg.mpr (len_mono le)) + ε/3 * l

private theorem int_weighted (hg : Continuous g) (P : Profile G) :
    Integrable (fun z => g z * P z) (kappa G) := by
  have i := IntegrableOn.continuousOn_mul hg.continuousOn P.integrable.integrableOn
    P.isCompact_closure_support
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp i
  intro x h
  apply subset_closure
  exact (mul_ne_zero_iff.mp (show g x * P x ≠ 0 from h)).2

private theorem moment_integral (tv : T.Valid)
    (rank : ∀ {L M}, T.Span L M → len (k L) - len (k M) = T.size L M)
    (hg : Continuous g) :
    Moment T k g (fun L => -(T.ρ * ∫ z, g z * L z ∂kappa G)) := by
  intro ε e
  obtain ⟨δ,d,c⟩ := Metric.uniformContinuousOn_iff.mp
    (T.top.isCompact_closure_support.uniformContinuousOn_of_continuous hg.continuousOn) ε e
  refine ⟨δ/2, half_pos d, ?_⟩
  intro L M z a
  have l : (g z - ε) * (M - L).mass ≤
      (∫ x, g x * M x ∂kappa G) - (∫ x, g x * L x ∂kappa G) := by
    rw [Profile.mass, ← integral_const_mul, ← integral_sub (int_weighted hg M) (int_weighted hg L)]
    refine integral_mono ((M-L).integrable.const_mul _) ((int_weighted hg M).sub' (int_weighted hg L)) ?_
    intro x
    dsimp only
    rw [← mul_sub, ← Profile.sub_apply_of_le a.le]
    rcases ((M-L).nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    apply mul_le_mul_of_nonneg_right _ hx.le
    have mem : x ∈ T.top.support :=
      Profile.support_mono (tsub_le_self.trans a.hi.le) ((M-L).mem_support.mpr hx)
    have i := c x (subset_closure mem) z (subset_closure a.pt)
      ((a.thin.dist_le hx).trans_lt (half_lt_self d))
    rw [Real.dist_eq] at i
    linear_combination (abs_lt.mp i).1.le
  rw [rank a.toSpan, Track.size]
  linear_combination mul_le_mul_of_nonneg_left l tv.pos.le

/-- Overall bound on degree. The only input besides rank and leakage
is a continuous upper bound on target degrees. -/
theorem Web.degree [W.Strict] [W.Metric] [W.TiltCompat] [TensorPressureTheory]
    (s : Web T (W.η.ob A) (W.η.ob B) V k h Y)
    (rank : ∀ {L M}, T.Span L M → len (k L) - len (k M) = T.size L M)
    (lenV : len V = W.r A * h)
    (hb : W.Bundle B) (hv : W.Reg (A * B) V)
    (reg : ∀ {L}, T.Node L → W.Reg A (k L))
    (b : Bounds T B Y g) :
    W.deg (A * B) V ≤ h * W.d A + T.ρ * ∫ z, g z * T.top z ∂kappa G := by
  have l := s.toStrand.degree s.balanced hb hv reg (fun n => s.tight lenV n) b
    (moment_integral s.toValid rank b.continuous)
  simp only [s.high, s.low, at_full s.le, at_bot, W.deg_full,
    hv.bundle.deg_bot, (reg s.zero).bundle.deg_bot, Profile.zero_apply,
    mul_zero, integral_zero] at l
  linear_combination l

end OAI.NumberTheory.BSD.RADCOM.Renew
