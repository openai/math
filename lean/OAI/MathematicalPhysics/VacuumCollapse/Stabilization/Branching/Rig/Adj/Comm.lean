module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.AdjGreen
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Dyadic commutator tests

Assume energy hypotheses (Hall) at all recenterings.
At each dyad assume a test saving for the two commutator expressions
with the wide band input on the gravity side (`spent`).
Reorder in the second expression so the two operator products
pair against the same two bands (`earn`). Expand, then use
the symbol results via quantization: away from borders
this is almost nonnegative after subtracting the annular flux,
with gain of restricted energy.
We show also how the flux cancels between recenterings.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Render SmoothBranching.Render.Gravity SmoothBranching.Cyl SmoothBranching.Rig.Zoom SmoothBranching.Rig.Spaces Branching.Rig.Adj.Mode SmoothBranching.Render.Mode SmoothBranching.Rig.Adj.Mode SmoothBranching.Micro MeasureTheory

lemma cost_sum {ι : Type*} {b : Budget} {f : Hy (ι → ℝ)} {s : Finset ι} {a : Hy ℝ}
    (h : ∀ i ∈ s, f i ≲[b] a) : ∑ i ∈ s, f i ≲[b] a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i s g ih =>
    simp only [Finset.sum_insert g]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma paint_off {A : Code} {x : X4} (h : ∀ ξ, A (x, ξ) = 0) (u : Vec) :
    paint A u x = 0 := by
  simp [paint_def, kern, h, ift]

lemma paint_blank (u : Vec) : paint 0 u = 0 :=
  funext fun _ => paint_off (fun _ => rfl) _

namespace Seat

abbrev sy (s : Seat) (L : ℝ → ℝ) := localSym L s.d s.w

variable (s : Seat) (L : ℝ → ℝ)

/-- The two commutator tests. -/
def spent (k : ℝ) :=
  tp (paint ((s.sy L).left k) (dyad k s.u)) (s.d.P.run (Q k s.u)) +
  tp (dyad k s.u) (paint ((s.sy L).right k) (s.d.P.run (Q k s.u)))

def debit (k j : ℝ) :=
  tp (dyad k s.u) (paint ((s.sy L).right k) (s.d.P.run (dyad j s.u)))

def earn (k : ℝ) :=
  s.spent L k +
    ∑ i ∈ halo, (s.debit L (orbit k i) k - s.debit L k (orbit k i))

/-- Pairing after expansion, body and flux. -/
def bin (k : ℝ) (A : Code) := tp (Q k s.u) (paint A (dyad k s.u))

def body (k : ℝ) := s.bin k ((s.sy L).body k)
def flux (i : Side) (k : ℝ) := s.bin k ((s.sy L).mark i k)

/-- Remainder in second operator product. -/
def spillage (j k : ℝ) :=
  tp (dyad j s.u)
    (second ((s.sy L).right j) s.d.P (dyad k s.u)
      - paint ((s.sy L).right j) (s.d.P.run (dyad k s.u)))

end Seat

section
variable [Zoom] [Depth] {c : Adj.Mode} {s : Hy Seat} {k j : Hy ℝ}

lemma Quiet.off (h : Quiet c s) (kp : Ev (0 < k)) (g : ¬ Active s.w k) :
    Ev (s.spent c.L k = 0 ∧ (∀ j, s.debit c.L k j = 0) ∧ ∀ i, s.flux c.L i k = 0) := by
  filter_upwards [off_stage (d := s.d) h.window kp g] with _ hg
  simp [Seat.spent, Seat.debit, Seat.flux, Seat.bin, Seat.sy, hg.1, hg.2.1, hg.2.2.2, paint_blank]

variable [Early] [Slow] [Gravity.API]

omit [Zoom] [Depth] [Early] [Slow] [Gravity.API] in
lemma Ledger.firm {B : Budget} {δ : Hy ℝ} {n : ℕ} {W : Hy Weight}
    {a : Hy ℝ} {A : Hy Code} (h : Ledger B δ k n W a A)
    {u : Hy Vec} {Ω : Hy (Set X4)} (hu : Ev (FieldOK u)) (hb : Ev (Built Ω u))
    (hn : 80 ≤ n := by decide) :
    Ev (Firm (paint A u)) := by
  filter_upwards [hb, (h.trail hn).ok hu, h.ready] with _ hb hok hr
  exact ⟨hok.per, (hr.plays (by omega)).cd hb (fun ξ _ => (hr.spatial ξ).of_le
    (by exact_mod_cast (show 2 ≤ n by omega)))⟩

namespace Session

variable (h : Session c s k)
include h

local notation "Σₛ" => s.sy c.L
local notation "leftTest" => s.d.P.run (paint (SymData.left Σₛ k) (dyad k s.u))

lemma swap :
    Ev (tp (paint (SymData.left Σₛ k) (dyad k s.u)) (s.d.P.run (Q k s.u)) =
      tp (Q k s.u) leftTest) := by
  have hf := h.stage.left.firm h.dyadOK (h.dyadBand.mono Spaces.Band.built)
  filter_upwards [h.gravity, hf, h.QBand] with _ g hf hb
  refine (move g hf hb.firm ?_).symm
  intro x hx
  refine paint_off (fun ξ => ?_) _
  rw [SymData.left, roll, SymData.center_left (s := Σₛ) rfl _ hx, smul_zero]

local notation "net" =>
  (paint (SymData.body Σₛ k) (dyad k s.u) +
    (paint (SymData.mark Σₛ Side.inner k) (dyad k s.u) - paint (SymData.mark Σₛ Side.outer k) (dyad k s.u)))

lemma halo_op (i : ℤ) (hi : i ∈ halo) :
    Ev (leftTest + second ((Σₛ).right (orbit k i)) s.d.P (dyad k s.u) = net) := by
  have g := h.orbit_at i
  filter_upwards [h.stage.left.ready, g.stage.right.ready, h.stage.body.plays,
    (h.stage.mark .inner).plays, (h.stage.mark .outer).plays, h.data.P_cd, h.dyadBand,
    h.big (4*wideC), g.big (4*wideC), h.kp]
    with _ l r b m n cd hb hk hj kp
  refine ((l.plays.left (fun ξ => (l.spatial ξ).of_le (by decide)) s.d.P).add
    (plays_second (fun x => r.slice x) (fun i => (cd i).of_le (by decide)))).eq
    (b.add (m.sub n)) hb.built ?_
  intro x ξ hξ
  exact SymData.identify (s := Σₛ) rfl (Recur.of_P _) (wide_on hk.le hξ)
    (halo_wide hi hj.le kp.le hξ) _

lemma expand :
    Ev (s.earn c.L k + ∑ i ∈ halo, s.spillage c.L (orbit k i) k =
      s.body c.L k + (s.flux c.L .inner k - s.flux c.L .outer k)) := by
  have op : Ev (∀ i ∈ halo,
      leftTest + second ((Σₛ).right (orbit k i)) s.d.P (dyad k s.u) = net) :=
    (eventually_all_finset _).mpr h.halo_op
  filter_upwards [op, h.swap, h.ok, h.big (2^64)] with _ op swap hok hk
  have d :
      tp (dyad k s.u) (paint ((Σₛ).right k) (s.d.P.run (Q k s.u))) =
        ∑ i ∈ halo, s.debit c.L k (orbit k i) := by
    rw [Qsum hok hk]
    have e : s.d.P.run (∑ i ∈ halo, dyad (orbit k i) s.u) =
        ∑ i ∈ halo, s.d.P.run (dyad (orbit k i) s.u) := by
      rw [Finset.sum_fn]
      ext x
      rw [Finset.sum_apply]
      exact Op.run_sum _ (fun i hi => (dyad_band hok (halo_one hk hi).le).firm.cd.contDiffAt)
    rw [e, map_sum, map_sum]; rfl
  rw [Seat.earn, Seat.spent, d, swap, Finset.sum_sub_distrib, add_assoc _ (∑ i ∈ halo, _),
    add_sub_cancel]
  rw [Seat.body, Seat.flux, Seat.flux]
  unfold Seat.bin
  rw [← map_sub, ← map_add, Qsum hok hk, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Seat.debit, Seat.spillage, map_sub, add_assoc, add_sub_cancel, ← map_add, op i hi]

lemma body_page (g : Bulk s.w k) :
    Ev (s.body c.L k = tp (Q k s.u) (paint ((Σₛ).page k) (Q k s.u))) := by
  filter_upwards [h.ok, h.QBand, h.stage.body.plays, (h.stage.page g).plays,
    h.big (4*Qc), h.big (4*wideC), h.big 1, h.kp] with _ hu hb db dp hq hw hk kp
  rw [Seat.body, Seat.bin, ← Q_bell hu hq.le]
  congr 1
  refine (db.mul (bell_good.shape_ok kp).plays).eq dp hb.built ?_
  intro x ξ _
  simp only [diag, SymData.body, SymData.page, roll, mul_smul_comm, mul_one]
  by_cases e : shape bell k ξ = 0
  · simp [e]
  rw [bell_eq hk] at e
  rw [(wide_on hw.le (dyad_supp hk.le e)).eq_of_nhds, one_smul]

local notation "B" => c.cost k
local notation "bill" => (c.L k)⁻¹

lemma third (w : Wd) :
    Third B s.d.W
      (c.E * (c.δ⁻¹)^2 * k^2 / k^w.len) (s.d.P.c w) := by
  refine ⟨.of_forall (Ptor_period _ _ _), h.data.P_cd.mono (fun g => (g _).of_le (by decide)),
    fun i j l x => ?_⟩
  have d := (h.data.coeff_high h.high x w).2.1 i
  have z := ((d.pd c.δne j).pd c.δne l).val
  have e := h.high.eps (h.data.Wpos x) (by ugrow [h.data.W_one x])
  ugrow [z, e, c.subp_cost k, c.δpos]

omit [Early] [Slow] [Gravity.API] in
lemma balance : (s.aim k)^2 * (k * s.w.σ k ^ 2) ≐ 1 := by
  unfold Seat.aim target
  ugrow [h.kp, h.sp]

variable [TorAPI]

lemma spill_bound (g : Session c s j) (e : j ≐ k) :
    s.spillage c.L k j ≲[B] bill := by
  simp only [Seat.spillage, second_diff, map_sum]
  refine cost_sum fun w _ => ?_
  have ok := g.dyadBand.mono fun a => (bands.band_pds a w.l).ok
  have m : mass s.d.W (pds w.l (dyad j s.u)) ≲[subp] k ^ w.len * s.aim k :=
    (pds_mass g.stage.temp_sub (by norm_num) g.dyadBand w.l).trans (by
      ugrow [g.dya, h.aimSame g.kp e, e.1.pow w.len])
  obtain ⟨a, l⟩ := h.stage.right.trail.spilled h.stage.temp (h.third w) ok
  have p := h.data.positive.cs B h.dyadOK a
  have sh := h.stage.scales
  ugrow [p, l, m, h.dya, c.subp_cost k, h.balance, sh.tau, sh.e, sh.l, sh.pos]

lemma net_gain :
    (s.body c.L k + (s.flux c.L .inner k - s.flux c.L .outer k)) - s.earn c.L k
      ≲[B] bill := by
  have m : ∑ i ∈ halo, s.spillage c.L (orbit k i) k ≲[B] bill := by
    refine cost_sum fun i _ => ?_
    have g := h.orbit_at i
    have e := orbit_same k i
    have f := g.spill_bound h e.symm
    rw [c.cost_eq (k := k) (by ugrow [e])] at f
    ugrow [f, c.L_same g.kp h.kp (by ugrow [e]), c.subp_cost k]
  refine Budget.Bound.trans (.of_abs_le ?_) m
  exact h.expand.mono fun g => by rw [← g, add_sub_cancel_left]

lemma edge (g : Border s.w k) : s.body c.L k ≲[B] bill := by
  refine (h.stage.body.trail.test h.stage.temp h.QOK h.dyadOK).trans ?_
  ugrow [h.wide_edge g, h.dya_edge g, h.balance, c.subp_cost k, c.Lpos h.kp, c.E_tick]

local notation "claim" =>
  mass (pad s.d part) (psi k s.u)
local notation "gain" =>
  k * (s.w.σ k)^2

lemma award (g : Bulk s.w k) :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ t ≐[subp] 1 ∧
      Above B bill (s.body c.L k - gain * t * claim^2) := by
  obtain ⟨t, p, r, m⟩ := h.stage.page_lower g h.QOK (h.QBand.mono Spaces.Band.built)
  refine ⟨t, p, r, (m.mono ?_).congr ?_⟩
  · ugrow [h.balance, h.wide, c.subp_cost k, h.stage.scales.l]
  · filter_upwards [h.body_page g, h.ok, h.big (4*Qc)] with _ e hok hi
    rw [Q_root hok hi.le, e]

lemma lower : Above B bill (s.body c.L k) := by
  rcases h.on_.cases with g | g
  · obtain ⟨t, p, r, m⟩ := h.award g
    apply m.up
    filter_upwards [p, h.kp] with _ p q
    exact sub_le_self _ (by positivity)
  · exact .of_bound (h.edge g)

lemma local_small (g : Bulk s.w k) (hb : s.body c.L k ≺[subp] 1) :
    claim ≺[subp] s.aim k := by
  obtain ⟨t, p, r, x, hx, e⟩ := h.award g
  have b : gain * t * claim^2 ≲ s.body c.L k - x :=
    Bound.of_le (by filter_upwards [h.kp, p] with _ a b; positivity)
      (e.mono fun y => le_sub_comm.mp y)
  ugrow [b, h.balance, r, hb, hx, h.high.l, c.subp_cost k]

end Session

end

/-! ## Flux matching -/

namespace Flux

open Side

lemma paint_ok {A : Code} (ha : Ripe (kern A)) {v : Vec} (hv : FieldOK v) :
    FieldOK (paint A v) := by
  rw [paint_eq]
  exact (ripe_shot ha hv).pile_ok

def giant (u : Vec) : Vec := (16:ℝ) • Adj.pull 4 0 u

lemma giant_ok {u} (hu : FieldOK u) : FieldOK (giant u) :=
  (hu.pull cov4 0).const_smul _

section
open Classical in
def stripFn (i : Side) (A : Code) (u v : Vec) (x : X4) :=
  if x ∈ i.strip then ⟪u x, paint A v x⟫ else (0:ℝ)

lemma strip_short (i : Side) (A : Code) (u v : Vec) : Cyl.Short (stripFn i A u v) := by
  intro x hx
  unfold stripFn at hx
  split at hx
  · exact (ann_norm (heart_ann (i.heart ‹_›))).le
  · contradiction

lemma strip_wrap (i : Side) (k : ℝ) (s : SymData) (ha : Ripe (kern (s.mark i k)))
    {u v : Vec} (hu : FieldOK u) (hv : FieldOK v) :
    wrapFun (stripFn i (s.mark i k) u v) = fun x => ⟪u x, paint (s.mark i k) v x⟫ := by
  funext x
  unfold wrapFun stripFn
  split
  · rw [tPer_wrap hu.per, tPer_wrap (paint_ok ha hv).per]
  · rw [paint_off (s.mark_off i k ‹_›), inner_zero_right]

lemma match_tp {r s : SymData} {j k : ℝ}
    (ha : Ripe (kern (s.mark .outer k))) (hb : Ripe (kern (r.mark .inner j)))
    (e : ∀ x ∈ inner.strip, ∀ ξ,
      r.mark .inner j (x, (4:ℝ) • ξ) = s.mark .outer k ((4:ℝ) • x, ξ))
    {u v : Vec} (hu : FieldOK u) (hv : FieldOK v) :
    tp (giant u) (paint (r.mark .inner j) (giant v)) =
      tp u (paint (s.mark .outer k) v) := by
  have hu' := hu.pull cov4 0
  have hv' := hv.pull cov4 0
  have z : zoom (stripFn .outer (s.mark .outer k) u v) =
      stripFn .inner (r.mark .inner j) (Adj.pull 4 0 u) (Adj.pull 4 0 v) := by
    funext x
    unfold zoom stripFn
    by_cases h : x ∈ Side.inner.strip
    · rw [ite_eq_left ((strip_scale _).mpr h), ite_eq_left h,
        paint_pull hv cov4 hb ha (fun ξ => by simpa [cover] using e _ h ξ)]
      simp [Adj.pull, cover]
    · rw [ite_eq_right (mt (strip_scale _).mp h), ite_eq_right h]
  unfold giant
  simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_eq_mul]
  rw [
    ← mul_assoc, show (16:ℝ)*16 = 4^4 by norm_num,
    tp_eq hu'.cont (paint_ok hb hv').cont, tp_eq hu.cont (paint_ok ha hv).cont]
  exact (zoom_integral (strip_short ..) (hu.cont.inner (paint_ok ha hv).cont)
    (strip_wrap _ _ _ ha hu hv) (hu'.cont.inner (paint_ok hb hv').cont)
    (by rw [z]; exact strip_wrap _ _ _ hb hu' hv')).symm

end

def rawMask := mask 0.017 0.018 0.027 0.029
abbrev zone := ring 0.017 0.029
def screen := wrapFun rawMask
def big := (16:ℝ) • screen

lemma cutOK : Cut inner.strip zone rawMask :=
  cut (by norm_num [lo, hi, scale])

lemma zone_here : zone ⊆ middle := ring_mono (by norm_num) (by norm_num)

lemma zone_there {x : X4} (hx : x ∈ zone) : (4:ℝ) • x ∈ middle := by
  rw [← dy_two, mem_ring, rad_dy]
  obtain ⟨p, q⟩ := hx
  norm_num
  constructor <;> linarith

lemma on_screen (s : SymData) (k : ℝ) (v : Vec) :
    veil screen (paint (s.mark .inner k) v) = paint (s.mark .inner k) v := by
  ext x
  by_cases h : wrap x ∈ inner.strip
  · simp [veil, screen, wrapFun, (cutOK.on_ h).eq_of_nhds]
  · rw [veil, paint_off (s.mark_off _ _ h), smul_zero]

lemma overlap {z : Sheets} {p a} (hz : NiceTest p a z) (i : ℤ) :
    veil screen (Adj.pull 1 0 (Z z (i+2))) = veil big (Adj.pull 4 0 (Z z i)) := by
  rw [pull1]
  ext x
  simp only [veil, big, screen, wrapFun, Pi.smul_apply, smul_eq_mul]
  by_cases h : wrap x ∈ zone
  · have hx := zone_here h
    have hy := zone_there h
    rw [← tPer_wrap (Z_per z (i+2)) x, ← wrap_pull (hz.firm i).ok cov4,
      Z_eq (middle_ann hx), Z_eq (middle_ann hy),
      outerDen, outerDen, (outer_cut.on_ hx).eq_of_nhds, (outer_cut.on_ hy).eq_of_nhds]
    rw [← dy_two, Local.den_dy, dy_add, smul_smul, smul_smul]
    congr 1
    unfold Local.span
    ring
  · simp [(cutOK.off h).eq_of_nhds]

variable [Zoom]

lemma mac : MacField screen := stock cutOK.ok.per cutOK.wrapped
lemma big_mac : MacField big :=
  mac_map mac ((16:ℝ) • ContinuousLinearMap.id ℝ ℝ)

lemma compare {b : Budget} (le : subp ≤ b) {k y r : Hy ℝ} {A : Hy Code}
    (ha : Trail b k 1 y A)
    (hs : Ev (∀ v, veil screen (paint A v) = paint A v))
    {u v u' v' : Hy Vec}
    (hu : Ev (FieldOK u)) (hv : Ev (FieldOK v)) (hu' : Ev (FieldOK u')) (hv' : Ev (FieldOK v'))
    (mn : mass 1 v ≲[b] r) (mn' : mass 1 u' ≲[b] r) (mn₂ : mass 1 v' ≲[b] r)
    (cmp : mass 1 (veil screen (u-u')) ≲[b] r/k)
    (cmp' : mass 1 (veil screen (v-v')) ≲[b] r/k) :
    tp u (paint A v) - tp u' (paint A v') ≲[b] y*r^2/k := by
  have sm : Ev (FieldOK screen) := mac_ok mac
  have ou := ((hu.and hu').and sm).mono fun p => (p.1.1.sub p.1.2).veil p.2
  have ok := (hv.and hv').mono fun p => p.1.sub p.2
  have ov := (ok.and sm).mono fun p => p.1.veil p.2
  have g := mac_gentle mac
  have gm : Gentle b 1 1 screen := ⟨g.per, g.diff, fun i x => (g.bound i x).mono le⟩
  have wt := Temper.one b ha.kp
  have mv : mass 1 (v-v') ≲[b] r := by
    apply (Mass.plain ok).mp
    exact L_ev.sub ((Mass.plain hv).mpr mn) ((Mass.plain hv').mpr mn₂)
  have price := ha.veil wt gm ok
  simp only [inv_one] at price
  have err := cs1 b hu' (((ha.ok ov).and (((ha.ok ok).and sm).mono fun p => p.1.veil p.2)).mono
    fun p => p.1.sub p.2)
  have e : Ev (tp u (paint A v) - tp u' (paint A v') =
      tp (veil screen (u-u')) (paint A v) + tp u' (paint A (veil screen (v-v'))) -
      tp u' (paint A (veil screen (v-v')) - veil screen (paint A (v-v')))) := by
    filter_upwards [hs] with _ hs
    have m : tp (veil screen (u-u')) (paint A v) = tp (u-u') (paint A v) := by
      exact (tp_rmul ..).symm.trans (congrArg (tp (u-u')) (hs _))
    rw [m, hs, map_sub, map_sub, map_sub, map_sub]
    simp only [LinearMap.sub_apply]
    ring
  ugrow [price, err, e, mv, ha.test wt ou hv, ha.test wt hu' ov, mn, mn', cmp, cmp']

end Flux

namespace Flux

lemma screen_diff (u v : Vec) :
    veil screen (u - giant v) = veil screen (Adj.pull 1 0 u) - veil big (Adj.pull 4 0 v) := by
  ext
  simp [veil, big, giant, smul_sub, smul_smul, mul_comm]

lemma giant_mass {u : Hy Vec} (hu : Ev (FieldOK u)) :
    mass 1 (giant u) ≲ mass 1 u := by
  have e : Ev (mass 1 (giant u) = |16| * mass 1 (Adj.pull 4 0 u)) :=
    hu.mono fun g => mass_smul (.const _) (g.pull cov4 0) _
  ugrow [e, pull_mass (.of_forall cov4) hu 0]

section

variable [Zoom] [Depth]
    {a : Atlas} {w : Hy Window} {z : Hy Sheets} {k : Hy ℝ}
    (h : Hall a w z) (g : Active w k) (i : Hy ℤ)

local notation "out" => row a w z i
local notation "inn" => row a w z (i+2)

include h g

omit h [Zoom] [Depth] in
lemma active_four : Active w (4*k) :=
  g.shift (by ugrow [g.pos]) (by ugrow [])

variable [TorAPI]

local notation "here" => Z z i
local notation "there" => Z z (i+2)

lemma twins {m} (hm : Cuff m)
    {u v : Hy Vec} (hu : Ev (FieldOK u)) (hv : Ev (FieldOK v))
    (e : Ev (u = filterOp (shape m (4*k)) there))
    (d : Ev (v = filterOp (shape m k) here)) :
    mass 1 (veil screen (u - giant v)) ≲[subp] target w.σ (4*k) / (4*k) := by
  have f := h.session (active_four g) (i+2)
  have x : Exhibit (target w.σ) (4*k) (4*k) screen 1 there :=
    ⟨f.room, f.big 1, f.kp, mac, cov1, .of_forall (one_mul _).symm⟩
  have y : Exhibit (target w.σ) (4*k) k big 4 here :=
    ⟨(h.quiet i).room, f.big 1, g.pos, big_mac, cov4, .of_forall rfl⟩
  have ok : Ev (FieldOK (veil screen (u - giant v))) :=
    (hu.and hv).mono fun p => (p.1.sub (giant_ok p.2)).veil cutOK.ok
  refine (Mass.plain ok).mp ((x.compare y (h.nice.mono fun g => overlap g i) hm).congr ?_)
  filter_upwards [e, d] with _ e d
  rw [screen_diff, e, d]

variable [Early] [Slow] [Gravity.API]

omit [TorAPI] in
lemma match_flux :
    Ev ((out).flux a.c.L .outer k =
      tp (giant (Q k here))
        (paint (((inn).sy a.c.L).mark .inner (4*k)) (giant (dyad k here)))) := by
  have f := h.session (active_four g) (i+2)
  have j := h.session g i
  filter_upwards [j.QOK, j.dyadOK, (j.stage.mark .outer).trail.ripe, (f.stage.mark .inner).trail.ripe]
    with _ u v a₀ b₀
  refine (match_tp a₀ b₀ (fun x hx ξ => ?_) u v).symm
  change (localSym a.c.L (a.source.move (i+2)) w).mark _ _ _ = _
  rw [move_add, mark_scale _ _ _ _ hx]
  rfl

lemma align :
    (inn).flux a.c.L .inner (4*k) - (out).flux a.c.L .outer k ≲[a.c.cost k] (a.c.L k)⁻¹ := by
  have ce : a.c.cost k = a.c.cost (4*k) := a.c.cost_eq (by ugrow [])
  rw [ce]
  have f := h.session (active_four g) (i+2)
  have j := h.session g i
  let r : Hy ℝ := (inn).aim (4*k)
  have same : (out).aim k ≐[subp] r := f.aimSame g.pos (by ugrow [])
  have q := twins h g i crest_cuff f.QOK j.QOK (.of_forall rfl) (.of_forall rfl)
  have d := twins h g i bell_cuff f.dyadOK j.dyadOK
    ((f.ok.and (f.big 1)).mono fun p => dyad_bell p.1 p.2)
    ((j.ok.and (j.big 1)).mono fun p => dyad_bell p.1 p.2)
  have le := a.c.subp_cost (4*k)
  have price := compare le (r := r) (f.stage.mark .inner).trail
    (.of_forall (on_screen _ _)) f.QOK f.dyadOK (j.QOK.mono giant_ok) (j.dyadOK.mono giant_ok)
    ((f.room.dya _ f.k1).mono le)
    (((a.c.cost _).of_bound (giant_mass j.QOK)).trans (((j.room.project (j.big _)).trans same.1).mono le))
    (((a.c.cost _).of_bound (giant_mass j.dyadOK)).trans (((j.room.dya _ j.k1).trans same.1).mono le))
    (q.mono le) (d.mono le)
  refine Budget.Bound.trans ?_ (price.trans ?_)
  · exact .of_abs_le ((match_flux h g i).mono fun p => by rw [p]; exact le_rfl)
  unfold r
  have m : a.c.L k ≲[subp] k := by
    have e := j.high.l_sub
    unfold Mode.q at e
    tempoB [e, g.pos, j.high.huge, a.c.δpos, a.c.δsmall]
  ugrow [f.balance, m, le, a.c.Lpos g.pos, g.pos]

end
end Flux

lemma tp_rotate (a : Circle) (u v : Vec) :
    tp ((a:ℂ) • u) ((a:ℂ) • v) = tp u v := by
  refine tp_congr fun x => ?_
  change (inner ℂ ((a:ℂ) • u x) ((a:ℂ) • v x)).re = (inner ℂ (u x) (v x)).re
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', Circle.norm_coe]
  simp

section

variable [Zoom] [Depth] {a : Atlas} {w : Hy Window} {z : Hy Sheets} {k : Hy ℝ}

lemma Hall.flux_step (h : Hall a w z) (i : Hy ℤ) (t : Side) (kp : Ev (0 < k)) :
    Ev ((row a w z (i+a.p)).flux a.c.L t k = (row a w z i).flux a.c.L t k) := by
  by_cases g : Active w k
  · filter_upwards [h.valid.repeats, h.nice, (h.session g i).big 1] with _ rep nice hk
    change tp (Q k (Z z (i+a.p)))
      (paint ((localSym a.c.L (a.source.move (i+a.p)) w).mark _ _) (dyad k (Z z (i+a.p)))) =
      tp (Q k (Z z i))
      (paint ((localSym a.c.L (a.source.move i) w).mark _ _) (dyad k (Z z i)))
    rw [mark_step rep, dyad_bell (nice.firm _).ok hk, dyad_bell (nice.firm _).ok hk, Z_step nice]
    rw [map_smul (Q k), map_smul (filterOp _), map_smul (paint _), tp_rotate]
  filter_upwards [(h.quiet (i+a.p)).off kp g, (h.quiet i).off kp g] with _ p q
  rw [p.2.2, q.2.2]

end

/-! ## The commutator sum -/

namespace Audit

/-- Net with automatic sum cancellation. -/
def net (r : ℤ → Seat) (L : ℝ → ℝ) (i : ℤ) (k : ℝ) :=
  ((r i).earn L k - (r i).spent L k) +
    ((r (i+2)).flux L .inner (4*k) - (r i).flux L .inner k)

/-! First prove ordinary finite sum identity. -/

section

variable {l u : ℤ}

lemma shift_sum (f : ℤ → ℝ)
    (h : ∀ n, n ∉ Finset.Icc (l+64) (u-64) → f n = 0)
    (j : ℤ) (hj : j ∈ halo) :
    ∑ n ∈ Finset.Icc l u, f (n+j) = ∑ n ∈ Finset.Icc l u, f n := by
  rw [halo, Finset.mem_Icc] at hj
  rw [← Finset.sum_image (f := f) (g := fun n => n+j) (by intro x _ y _; simp)]
  trans ∑ n ∈ Finset.Icc (l+64) (u-64), f n
  · symm
    refine Finset.sum_subset (fun x hx => ?_) (fun x _ => h x)
    rw [Finset.mem_Icc] at hx
    exact Finset.mem_image.mpr ⟨x-j, Finset.mem_Icc.mpr (by omega), sub_add_cancel _ _⟩
  · exact Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) (fun x _ => h x)

variable {L : ℝ → ℝ} {k : ℝ}

lemma balance_debit (s : Seat)
    (h : ∀ n, n ∉ Finset.Icc (l+64) (u-64) → ∀ t, s.debit L (orbit k n) t = 0) :
    ∑ n ∈ Finset.Icc l u, (s.earn L (orbit k n) - s.spent L (orbit k n)) = 0 := by
  simp only [Seat.earn, add_sub_cancel_left, ← orbit_add]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  refine Finset.sum_nbij' Neg.neg Neg.neg (fun _ => halo_neg) (fun _ => halo_neg)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro j hj
  rw [← shift_sum (fun n => s.debit L (orbit k n) (orbit k (n + -j))) (fun n hn => h n hn _) j hj]
  simp

lemma cycle (p : ℕ) (f : ℤ → ℝ) (h : ∀ i, f (i+p) = f i) (m : ℤ) :
    ∑ i ∈ Finset.range p, f (m+i+2) = ∑ i ∈ Finset.range p, f (m+i) := by
  have e := Finset.sum_range_sub (fun i : ℕ => f (m+i) + f (m+i+1)) p
  push_cast at e
  rw [add_right_comm m (p:ℤ) 1, h, h, add_zero, sub_self] at e
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_assoc m (i:ℤ), show m+i+1+1=m+i+2 by ring]
  ring

lemma net_zero (r : ℤ → Seat)
    (h : ∀ i n, n ∉ Finset.Icc (l+64) (u-64) →
      (∀ t, (r i).debit L (orbit k n) t = 0) ∧ (r i).flux L .inner (orbit k n) = 0)
    (p : ℕ) (hp : ∀ i n, (r (i+p)).flux L .inner (orbit k n) = (r i).flux L .inner (orbit k n))
    (m : ℤ) :
    ∑ i ∈ Finset.range p, ∑ n ∈ Finset.Icc l u, net r L (m+i) (orbit k n) = 0 := by
  let F i := ∑ n ∈ Finset.Icc l u, (r i).flux L .inner (orbit k n)
  trans ∑ i ∈ Finset.range p, (F (m+i+2) - F (m+i))
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold net
    rw [Finset.sum_add_distrib, balance_debit _ (fun n hn => (h _ n hn).1),
      zero_add, Finset.sum_sub_distrib]
    congr 1
    have e (n) : 4 * orbit k n = orbit k (n+2) := by rw [orbit_add]; unfold orbit; norm_num
    simp_rw [e]
    exact shift_sum (fun n => (r (m+i+2)).flux L .inner (orbit k n))
      (fun n hn => (h _ n hn).2) 2 (by decide)
  · rw [Finset.sum_sub_distrib, cycle _ _ (fun i => Finset.sum_congr rfl (fun n _ => hp i n)), sub_self]

end

def purse (k : ℝ) := (max 1 (logFee k))⁻¹
def coin (k : ℝ) := purse k - purse (2*k)

lemma purse_bounds (k : ℝ) : purse k ∈ Icc 0 1 :=
  ⟨inv_nonneg.mpr (zero_le_one.trans (le_max_left ..)), inv_le_one_of_one_le₀ (le_max_left ..)⟩

lemma coin_nn {k : ℝ} (hk : 0 < k) : 0 ≤ coin k := by
  unfold coin purse logFee
  rw [sub_nonneg]
  gcongr; linarith

lemma sum_coin (k : ℝ) {l u : ℤ} (h : l ≤ u) :
    ∑ n ∈ Finset.Icc l u, coin (orbit k n) ≤ 1 := by
  let f (n : ℤ) := -purse (orbit k (n+1))
  have e (n) : coin (orbit k n) = f n - f (n-1) := by
    unfold f coin; rw [sub_add_cancel, orbit_add]
    rw [show orbit (orbit k n) 1 = 2*orbit k n by simp [orbit]]
    ring
  simp_rw [e, halo_tel_aux h]
  simp only [f, sub_add_cancel]
  linarith [(purse_bounds (orbit k (u+1))).1, (purse_bounds (orbit k l)).2]

lemma coin_big {k : Hy ℝ} (hk : Ev (1 ≤ k)) :
    (logFee k ^ 2)⁻¹ ≲ coin k := by
  have cp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := hk.mono one_le_logFee
  have e : Ev (coin k = Real.log 2 / (logFee k * (logFee k + Real.log 2))) := by
    filter_upwards [hk, h] with _ hk h
    have f : logFee (2*k) = logFee k + Real.log 2 := by
      rw [logFee, logFee, Real.log_mul (by norm_num) (by linarith)]; ring
    unfold coin purse
    rw [f, max_eq_right h, max_eq_right (by linarith)]
    have p := one_pos.trans_le h
    field_simp; ring
  ugrow [h, e, cp]

lemma singleton {k q : ℝ} {l u m : ℤ} {p : ℕ} (hq : 0 ≤ q) (hl : l ≤ 0) (hu : 0 ≤ u) (hp : 0 < p) (kp : 0 < k)
    (f : ℤ → ℝ → ℝ)
    (hz : ∑ i ∈ Finset.range p, ∑ n ∈ Finset.Icc l u, f (m+i) (orbit k n) = 0)
    (bound : ∀ i n, (f i (orbit k n))⁻ ≤ q * coin (orbit k n)) :
    |f m k| ≤ q * p := by
  let g (i : ℕ) (n : ℤ) := f (m+i) (orbit k n) + q * coin (orbit k n)
  have nn (i n) : 0 ≤ g i n :=
    neg_le_iff_add_nonneg'.mp ((neg_le_negPart _).trans (bound _ _))
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    have b := bound m 0
    rw [orbit_zero] at b
    refine (neg_le_negPart _).trans (b.trans (mul_le_mul_of_nonneg_left ?_ hq))
    refine LE.le.trans ?_ (show (1:ℝ) ≤ p by exact_mod_cast hp)
    exact (sub_le_self _ (purse_bounds _).1).trans (purse_bounds _).2
  calc
    f m k ≤ g 0 0 := by simpa [g, orbit_zero] using mul_nonneg hq (coin_nn kp)
    _ ≤ ∑ n ∈ Finset.Icc l u, g 0 n :=
      Finset.single_le_sum (fun n _ => nn 0 n) (Finset.mem_Icc.mpr ⟨hl, hu⟩)
    _ ≤ ∑ i ∈ Finset.range p, ∑ n ∈ Finset.Icc l u, g i n :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun n _ => nn i n)) (Finset.mem_range.mpr hp)
    _ ≤ q*p := by
      simp only [g, Finset.sum_add_distrib, hz, zero_add, ← Finset.mul_sum]
      gcongr
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_of_le_one_right (by positivity) (sum_coin k (hl.trans hu))

lemma bounds {k R : ℝ} (kp : 0 < k) :
    ∃ l u : ℤ, l ≤ 0 ∧ 0 ≤ u ∧
      ∀ n ∉ Finset.Icc (l+64) (u-64), orbit k n < 1 ∨ R < orbit k n := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt k (by norm_num : (1:ℝ)<2)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R/k) (by norm_num : (1:ℝ)<2)
  have m : Monotone (orbit k) := fun _ _ h =>
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) h) kp.le
  refine ⟨-i-64, j+64, by omega, by omega, fun n hn => ?_⟩
  rw [Finset.mem_Icc] at hn
  rcases lt_or_ge n (-i) with g | g
  · left; refine (m g.le).trans_lt ?_
    rw [orbit, zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hi
  right; refine lt_of_lt_of_le ?_ (m (by omega : (j:ℤ) ≤ n))
  rw [orbit, zpow_natCast]
  exact (div_lt_iff₀ kp).mp hj

end Audit

open Audit

section

variable [Zoom] [Depth]

/-- Test saving hypothesis on the window. -/
def Paid (a : Atlas) (w : Hy Window) (z : Hy Sheets) :=
  ∀ (i : Hy ℤ) {k : Hy ℝ}, Active w k →
    (row a w z i).spent a.c.L k ≲[a.c.cost k] (a.c.L k)⁻¹

namespace Hall

variable {a : Atlas} {w : Hy Window} {z : Hy Sheets}
    (h : Hall a w z) (f : Paid a w z) {k : Hy ℝ}
include h

local notation "netAt" => net (row a w z) a.c.L

lemma net_off (kp : Ev (0 < k)) (g : ¬ Active w k) (i : Hy ℤ) :
    Ev (netAt i k = 0) := by
  have d : Ev (∀ t ∈ halo, (row a w z i).debit a.c.L (orbit k t) k = 0) := by
    refine (eventually_all_finset _).mpr fun t _ => ?_
    exact ((h.quiet i).off (kp.mono fun _ => by unfold orbit; positivity)
      (fun x => g (x.shift kp (orbit_same k t).symm))).mono fun p => p.2.1 k
  have op : Ev (0 < 4*k) := by ugrow [kp]
  have on_ : ¬ Active w (4*k) := fun x => g (x.shift kp (by ugrow []))
  filter_upwards [d, (h.quiet i).off kp g, (h.quiet (i+2)).off op on_] with _ d x y
  rw [net, x.2.2, y.2.2, sub_self, add_zero, Seat.earn, add_sub_cancel_left]
  exact Finset.sum_eq_zero (fun t ht => by rw [d t ht, x.2.1, sub_self])

lemma interval (kp : Ev (0 < k)) (m : Hy ℤ) :
    Ev (∃ l u : ℤ, l ≤ 0 ∧ 0 ≤ u ∧
      ∑ i ∈ Finset.range a.p, ∑ n ∈ Finset.Icc l u, netAt (m+i) (orbit k n) = 0) := by
  have op (n : Hy ℤ) : Ev (0 < orbit k n) := kp.mono fun _ => by unfold orbit; positivity
  have e : Ev (∀ i n,
      orbit k n < 1 ∨ w.hi^2 < orbit k n →
      (∀ t, (row a w z i).debit a.c.L (orbit k n) t = 0) ∧
      (row a w z i).flux a.c.L .inner (orbit k n) = 0) := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_
    have off : ¬ Active w (orbit k n) := by
      intro g
      rcases ev_or.mp hn with lo|hi
      · ugrow [lo, g.pos, (h.window.high_of g).huge]
      · ugrow [hi, g.hi, g.pos, (h.window.high_of g).huge]
    exact ((h.quiet i).off (op n) off).mono fun p => ⟨p.2.1, p.2.2 _⟩
  have hp : Ev (∀ i n,
      (row a w z (i+a.p)).flux a.c.L .inner (orbit k n) =
        (row a w z i).flux a.c.L .inner (orbit k n)) :=
    ev_forall.mpr fun i => ev_forall.mpr fun n => h.flux_step i .inner (op n)
  filter_upwards [kp, e, hp] with _ kp e hp
  obtain ⟨l, u, hl, hu, b⟩ := bounds (R := w.hi^2) kp
  exact ⟨_, _, hl, hu, net_zero _ (fun i n hn => e i n (b _ hn)) _ hp _⟩

variable [Early] [Slow] [TorAPI] [Gravity.API]
include f

lemma net_difference (g : Active w k) (i : Hy ℤ) :
    (row a w z i).body a.c.L k - netAt i k ≲[a.c.cost k] (a.c.L k)⁻¹ := by
  have b := (h.session g i).net_gain
  refine Budget.Bound.trans ?_ ((b.add (f i g)).sub (Flux.align h g i))
  exact .of_abs_le (.of_forall (fun [_] => le_of_eq (by unfold net; congr 1; ring)))

variable [Deep]

lemma net_lower (kp : Ev (0 < k)) (i : Hy ℤ) :
    (netAt i k)⁻ ≺₀[subp] coin k := by
  by_cases g : Active w k
  · have n := ((h.session g i).lower.of_diff (h.net_difference f g i)).negPart
    have big := h.window.fee g
    have hk := (h.window.high_of g).one
    right
    ugrow [n, big, coin_big hk, a.c.subp_cost k, hk.mono one_le_logFee]
  left
  exact (h.net_off kp g i).mono fun p => congrArg NegPart.negPart p |>.trans (by simp)

lemma net_small (kp : Ev (0 < k)) (m : Hy ℤ) : netAt m k ≺[subp] 1 := by
  obtain ⟨q, hq, p, e⟩ := subp.uniform_little (fun t : ℤ × ℝ => 0 < t.2)
    (fun t => (netAt t.1 t.2)⁻) (fun t => coin t.2)
    (fun t g => h.net_lower f g t.1)
  have bnd : Ev (|netAt m k| ≤ q * a.p) := by
    filter_upwards [h.interval kp m, e, p, h.valid.pos, kp] with _ hm e p hp kp
    obtain ⟨l, u, hl, hu, hz⟩ := hm
    refine Audit.singleton p.le hl hu hp kp _ hz (fun i n => ?_)
    have op : 0 < orbit k n := by unfold orbit; positivity
    apply (le_abs_self _).trans
    simpa [abs_of_nonneg (coin_nn op)] using e (i, orbit k n) op
  ugrow [bnd, hq, (h.valid.std.map (fun j => (j:ℝ))).level_bound, mac_subp]

lemma partialEnergy : PartialEnergy a w z := by
  intro k g i
  apply (h.session g.active i).local_small g
  ugrow [h.net_small f g.pos i, h.net_difference f g.active i,
    (h.session g.active i).high.l, a.c.subp_cost k]

/-- Window commutator conclusion. -/
theorem commutator (g : Bulk w k) (i : Hy ℤ) :
    mass (a.atIndex i).W (psi k (Z z i)) ≺[subp] target w.σ k :=
  h.restore (h.partialEnergy f) g i

end Hall

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
