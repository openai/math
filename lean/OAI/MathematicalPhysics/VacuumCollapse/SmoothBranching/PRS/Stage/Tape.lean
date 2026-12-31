module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer.Aligned
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Outer placement

PRS. The outer tape already provides the necessary two solutions in
central gauge to start the outer extension. Here we verify the
matching in that gauge, early conditions, late conditions. In
particular early darkness (radiation confined near the would-be horizon)
only needs to hold *eventually*; no premature uniformity required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Tape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Set Filter Sphere Ultra
open scoped Topology FastInstances Stage.Notation

variable {W : Tape} {S : Strip} {n : ℕ} {p : Pair} {i : Bool} {t v : ℝ} {x : ℝ × ℝ}

/-- Central solution with cut given by the seam. -/
def sleeve (W : Tape) (i : Bool) : PRS.Outer.Sleeve :=
  ⟨W.center i, (W.dial i).σ, fun t => ((W.dial i).tag (t, 0)).2⟩

namespace Ready

variable (h : W.Ready S n)
include h

lemma old_back (i t v) : (W.dial i).old ((W.dial i).σ t, v) = (t, W.back i t v) := by
  simp only [Dial.old, (h.good i).time_σ, back]

lemma sleeve_zone (l : v ≤ (W.sleeve i).cut.y t) :
    ((W.dial i).σ t, v) ∈ W.zone i S := by
  have e : W.back i t v ≤ 0 :=
    ((h.back_strict i t).monotone l).trans (h.back_tag (x := (t, 0)) i).le
  simp only [zone, mem_ofPred, h.old_back]
  exact lt_of_le_of_lt e h.strip.pos

lemma width (i t) : -3.9 < (W.sleeve i).cut.y t :=
  h.collar_top i h.strip.zero.1.le

lemma painted_edge (i t) :
    (W.sleeve i).p.Same (W.paint i) ((W.sleeve i).cut.coords t) (t, 0) :=
  h.collar_paint (x := (t, 0)) i h.strip.zero.1.le

lemma slope (i) : deriv (W.sleeve i).cut.s = (W.dial i).a :=
  funext fun t => ((h.good i).dσ t).deriv

lemma lapse (i) : (W.sleeve i).cut.d (W.sleeve i).p = fun t => (W.raw i).q (t, 0) := by
  funext t
  have e : deriv (W.sleeve i).cut.y t = _ :=
    ((((Fwd.self t 1).prod (Fwd.const 0)).thenDo ((h.good i).fwd_tag ..)).snd.deriv).deriv
  rw [Caps.Cut.d, h.slope, e, (h.painted_edge i t).q_eq]
  simp only [paint, Dial.repaint, mul_one]
  rw [mul_div_cancel₀ _ ((h.good i).a_ne t), ← sub_div, mul_div_cancel₀ _ ((h.good i).a_ne t)]
  rarith

lemma gain (i t) : (W.sleeve i).cut.gain (W.sleeve i).p t = -(W.raw i).k (t, 0) := by
  rw [Caps.Cut.gain, h.slope, ((h.good i).da t).deriv, (h.painted_edge i t).k_eq]
  simp only [paint, Dial.repaint, div_mul_cancel₀ _ ((h.good i).a_ne t)]
  rarith

lemma radiation (i t z) :
    (W.sleeve i).p.f ((W.sleeve i).cut.coords t) z =
      (W.raw i).f (t, 0) ((W.dial i).a t * z) / (W.dial i).d t := by
  rw [(h.painted_edge i t).f_eq]
  exact ((h.good i).same.f_eq z).symm.trans ((h.good i).f z)

lemma diff (i j t) :
    Real.exp ((W.sleeve i).cut.s t - (W.sleeve j).cut.s t) =
      (W.dial j).d t / (W.dial i).d t := by
  rw [Real.exp_sub, div_eq_div_iff (Real.exp_pos _).ne' ((h.good i).d_ne t)]
  rw [mul_comm ((W.dial j).d t)]
  exact ((h.good i).exp t).trans ((h.good j).exp t).symm

lemma pair (i t) : (W.sleeve i).Pairing (W.sleeve (!i)) t := by
  have s := (h.slice t).seam i
  have q := ((h.slice t).q i _ h.strip.zero).1.ne'
  constructor
  · rw [h.lapse, h.lapse]
    exact s.q.symm
  · rw [h.gain, h.gain, h.lapse]
    rarith [s.k]
  · rw [(h.painted_edge _ _).R_eq, (h.painted_edge _ _).R_eq, h.diff]
    simp only [paint, Dial.repaint]
    rw [s.R, ← mul_assoc, div_mul_cancel₀ _ ((h.good i).d_ne _)]
  · rw [h.lapse, h.slope, h.slope, (h.painted_edge _ _).l_eq, (h.painted_edge _ _).P_eq]
    simp only [paint, Dial.repaint]
    rw [s.l, mul_left_comm, mul_div_cancel₀ _ q, mul_assoc, mul_left_comm ((W.dial i).a t),
      mul_div_cancel₀ _ ((h.good i).a_ne _)]
  · intro z p
    rw [h.lapse, h.slope, h.slope, h.radiation, h.radiation, h.diff, mul_comm ((W.dial i).a t),
      mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ ((h.good _).a_ne _)]
    dsimp only
    rw [s.f _ (mul_pos ((h.good i).a_pos _) p), div_mul_eq_mul_div,
      mul_div_cancel₀ _ ((h.good _).d_ne _)]

end Ready

def Early (W : Tape) (i : Bool) (Z t : ℝ) : Prop :=
  (W.sleeve i).cut.y t ∈ Icc (-1.1) (-0.9) ∧
  ∀ v ∈ Icc (-4) ((W.sleeve i).cut.y t), (W.sleeve i).Near Z ((W.dial i).σ t) v

lemma Late.edge (k : W.Late S p) (h : W.Ready S n) (hp : p.Valid) (i) :
    ∀ᶠ t in atTop,
      (W.dial i).σ t = t - Real.log (p.offset i) ∧ (W.sleeve i).cut.y t = p.m i ∧
      ∀ v ≤ p.m i, (W.center i).Agree (p.rad i).pulse ((W.dial i).σ t, v) := by
  obtain ⟨a, r⟩ := eventually_atTop.mp k
  filter_upwards [eventually_gt_atTop a] with t b
  have f := (r t b.le).1
  have w : (W.sleeve i).cut.y t = p.m i :=
    (congrArg Prod.snd (f.tag i 0)).trans (zero_add _)
  refine ⟨f.σ i, w, fun v l => ?_⟩
  have z := h.sleeve_zone (l.trans_eq w.symm)
  have e : a < ((W.dial i).old ((W.dial i).σ t, v)).1 := by rw [h.old_back]; exact b
  filter_upwards [(h.zone_open i).mem_nhds z,
    (h.good i).cd_old.continuous.fst.continuousAt.eventually (lt_mem_nhds e)] with y z l
  exact (r _ (le_of_lt l)).1.center h hp z

lemma Ready.aligned (h : W.Ready S n) (hp : p.Valid) (k : W.Late S p)
    {Z : ℝ} (e : ∀ i, ∀ᶠ t in atBot, W.Early i Z t) :
    PRS.Outer.Aligned n p W.sleeve := by
  refine ⟨fun i => ?_, h.pair⟩
  let g := h.good i
  refine ⟨g.cd_σ, (g.cd_tag.comp (contDiff_id.prodMk contDiff_const)).snd,
    ?_, ?_, fun _ => lt_trans (by norm_num) (h.width ..), g.early, ?_,
    fun _ _ l => h.floor i (l.trans (by norm_num)), k.edge h hp i, ⟨Z, e i⟩⟩
  · intro t; rw [h.slope]; exact g.a_pos t
  · intro t; rw [h.lapse]; exact ((h.slice t).q i _ h.strip.zero).1
  · intro t v l
    filter_upwards [(h.zone_open i).mem_nhds (h.sleeve_zone l)] with y z
    let a := h.center z
    exact ⟨a.regular, a.solves, a.positive⟩

/-! ## Early estimates -/

lemma Ready.dk (h : W.Ready S n) (l : -4.1 ≤ x.2) (z : x ∈ W.zone i S) :
    Pulse.dy (W.center i).k x = Pulse.dy (W.raw i).k ((W.dial i).old x) := by
  let g := h.good i
  let e := h.above i l
  have a := g.A (p := W.raw i) (x := (W.dial i).old x)
  have c := g.C (p := W.raw i) (x := (W.dial i).old x)
  rw [g.tag_old] at a c
  rw [(h.center z).solves.dy_k, (h.valid i (h.bulk z l)).solves.dy_k, e.A_eq, e.C_eq]
  exact congrArg₂ (fun u v : ℝ => -2 + 3 * u + 3 * v) a c

lemma Ready.black (h : W.Ready S n) (l : -4.1 < x.2) (z : x ∈ W.zone i S)
    (d : ∀ᶠ s in 𝓝 ((W.dial i).old x).1, W.Dark S s)
    (a : 0.05 < |((W.dial i).old x).2 + 1|) :
    ∀ᶠ y in 𝓝 x, ∀ u, (W.center i).gas (y, u) = 0 := by
  have c := (h.good i).cd_old.continuous.continuousAt (x := x)
  filter_upwards [h.above_agree i l, c.snd.eventually (isOpen_Ioo.mem_nhds (h.bulk z l.le)),
    c.fst.eventually d, (c.snd.add continuousAt_const).abs.eventually (lt_mem_nhds a)]
    with y e b d a u
  rw [(e.trans (W.central_same ..)).gas_eq]
  have vac : ∀ z, (W.raw i).gas ((W.dial i).old y, z) = 0 := d i _ b (le_of_lt a)
  simp [paint, Dial.repaint, vac]

namespace Outer
open Ultra.Extensions
open scoped DecArith

private lemma tiny {x : Hy ℝ} {a : ℝ} (h : x ⇒ₒ a) (e : a = 0) :
    Ev (|x| ≤ 0.1) :=
  (h.norm.ev_lt (.const (0.1 : ℝ)) (by rw [e, norm_zero]; norm_num)).mono fun d => d.le

variable {W : Hy Tape} {p₀ : Pair} (h : Outer W S n p₀ p)
include h

lemma strip : S.Valid := ev_const.mp (h.ready.mono fun r => r.strip)

lemma m (i) : p₀.m i = -1 := (h.valid.vacuum h.vacuum i).2.1

variable {t : Hy ℝ} (l : Ev (t ≤ 0))
include l

lemma edge (i) : (W.sleeve i).cut.y t ⇒ₒ -1 :=
  also ((h.low l).edge i (.const 0)) (by rw [zero_add, h.m])

/-- Near-flatness by `Beat.center`. Also `Beat.back`
sends points far from −2 to points far from −1; apply darkness. -/
lemma early (d : Ev (∀ᶠ s in 𝓝 t, W.Dark S s)) (i) :
    Ev (W.Early i (max 2 (4 * S.Z)) t) := by
  have w := h.edge l i
  have b := w.open isOpen_Ioo (by constructor <;> norm_num : (-1 : ℝ) ∈ Ioo (-1.1) (-0.9))
  unfold Early
  rw [ev_and]
  refine ⟨b.mono (fun x => ⟨x.1.le, x.2.le⟩), ev_forall.mpr fun v => ev_imp.mpr fun g => ?_⟩
  have bd : Ev (v ∈ Icc (-4) (-0.9)) := by
    filter_upwards [b, g] with _ b g using ⟨g.1, g.2.trans b.2.le⟩
  obtain ⟨y, _, k⟩ := isCompact_Icc.exists_near bd
  have u := k.le w (g.mono fun g => g.2)
  have ne : y ≠ 0 := (lt_of_le_of_lt u (by norm_num)).ne
  have m := h.m i
  have a := (h.low l).center (i := i) h.valid h.ready (by darith [m, h.strip.depth]) k
    (by rarith [u, m, h.strip.pos])
  have f := (h.valid.vacuum h.vacuum i).2.2 y (by darith [bulk_top h.valid i, m, u])
  have P : (p₀.rad i).P y = -y / 2 := (f.pulse_same (t := (0, y)) ne).P_eq
  have o := Near.const (1 : ℝ)
  have two := Near.const (2 : ℝ)
  have two' : (2 : ℝ) ≠ 0 := by norm_num
  have sep := (((h.low l).back i k).add o).norm
  have el := ((k.add two).norm.sub (.const (0.05 : ℝ))).ev_lt sep
    (by rw [show y - p₀.m i + 1 = y + 2 from by rarith [m]]; darith)
  filter_upwards [g, h.ready, h.bound, l, d, el,
      tiny (a.q.add ((k.mul (k.add two)).div two two')) (by rarith [f.q]),
      tiny (a.k.sub (k.add o)) (by rw [f.k, sub_self]),
      tiny (a.R.add k) (by rarith [f.R]),
      tiny (a.l.add (o.div k ne)) (by rarith [f.l]),
      tiny (a.P.add (k.div two two')) (by rarith [P])]
    with _ g r bd l d el q k R l' P
  have z := r.sleeve_zone g.2
  have lo : -4.1 < v := lt_of_lt_of_le (by norm_num) g.1
  refine ⟨q, k, ?_, R, l', P, (r.center z).support.mono (le_max_right ..), fun gt => r.black lo z ?_ ?_⟩
  · have b := r.bulk z lo.le
    change |Pulse.dy (W.center i).k _| ≤ _
    rw [r.dk lo.le z]
    rw [r.old_back] at b ⊢
    exact (bd t l i _ b).trans (le_max_left ..)
  · rwa [r.old_back]
  · rw [r.old_back]
    exact lt_trans (show 0.05 < |v + 2| - 0.05 from by darith [gt]) el

omit l

/-- Deliver a pair of aligned sleeves for the outer construction. -/
lemma moves (hp : p.Valid) {m : ℕ} (hm : 4 ≤ m) (u : m ≤ n) :
    PRS.Outer.Moves m p := by
  have e : Ev (∀ i, ∀ᶠ t in atBot, W.Early i (max 2 (4 * S.Z)) t) := by
    apply ev_every
    intro i
    have a : Ev (∀ t ≤ 0, (∀ᶠ s in 𝓝 t, W.Dark S s) → W.Early i (max 2 (4 * S.Z)) t) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun l => ev_imp.mpr fun d => h.early l d i
    filter_upwards [a, h.dark] with _ a d
    obtain ⟨b, f⟩ := eventually_atBot.mp d
    filter_upwards [eventually_le_atBot 0, eventually_lt_atBot b] with t l k
    exact a t l ((gt_mem_nhds k).mono fun _ y => f _ (le_of_lt y))
  obtain ⟨_, r, k, e⟩ := (h.ready.and (h.late.and e)).exists_point
  exact ⟨_, (r.mono hm u).aligned hp k e⟩

end Outer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Tape
