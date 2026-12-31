module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgePortable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding.MoldFit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Molding

/-!
# A mold persists across nudges

The strict tests of `Built` pass directly to the nudge.
Temporal strictness on the barrier (away from red)
is by the sharp outflow calculation, using `Honed`
for the nudge metric itself.

For horizon coverage all the way down the wedge, avoid
issues of quantitative strictness at the tip by using
dynamics. In the nudge spacetime the new wedge is a past
set; as the design still contains the periodic sink, we
can propagate coverage backwards along all nonred generators.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.RealArith
open SmoothBranching SmoothBranching.Wedge SmoothBranching.Wedge.Molding

open _root_.Filter _root_.Set SmoothBranching.Ultra _root_.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame SmoothBranching.Geometry SmoothBranching.Bichar Branching.Stab SmoothBranching.Stab Cal
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {a : ℕ} {R : Ref a} {S : Hy (Ref a)} {M : Mold}

def Margin (M : Mold) (R : Ref a) : Prop :=
  ∃ ε > 0, ∀ x, R.h.gap x ≤ ε → M.f x < -2

def Covers (M : Mold) (R : Ref a) : Prop :=
  ∀ x, R.h.gap x ≤ 0 → R.view.coord x ≠ 0 → x ∈ M.D R.view (-2) (-2)

structure Change (R : Ref a) (S : Hy (Ref a)) : Prop where
  ok : Ev S.OK
  per : Ev (S.P = R.P)
  rad : Ev (S.R = R.R)
  slots : CloseSlots R S.r S.s
  test : ∀ x : Hy (V 4), Ev (x ∈ R.chamber) → Ev (Regular S.g x) ∧ Honed R S.view S.g x

variable [ReadingAPI] in
lemma Change.close (h : Change R S) (hr : R.OK) : Close R S.view :=
  close_slot hr h.slots

lemma port [InstantAPI] [ZoomAPI] [ReadingAPI] (b : M.Built R) (h : Change R S)
    (m : Ev (Margin M S)) (c : Ev (Covers M S)) :
    Ev (M.Built S) := by
  have cl := h.close b.ok
  have cap : Ev (∀ x, |M.f x| ≤ 2 → (Cone.ofSlice (S.g x)).temporal (grad M.f x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    exact temporal_approx b (h.test x (chamber b (hx.mono fun h => (abs_le.mp h).2))).2.toApprox hx
  have edge : Ev (∀ x, ‖S.view.coord x‖ = M.rad → M.f x ≤ 2 →
      S.view.v x < S.view.ρ x * (M.hi - 2 - S.view.ρ x ^ M.δ)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun e => ev_imp.mpr fun hx => ?_
    obtain ⟨_, he⟩ := echo b.ok (chamber b hx)
    have w := he.sight (chamber b hx) cl
    exact w.edge b ((w.coord.val.norm.congr e).unique (.const _)) ((w.cap b).val.le (.const _) hx)
  have patch : Ev (∀ x, ‖S.view.coord x‖ ≤ M.rad →
      (rad (sp x) < R.R ∧ S.view.ρ x < 1) ∧
      ∀ z ∈ Icc (M.lo - 2) (M.hi + 2), ∀ τ, |τ| ≤ M.maxShear →
        0 < sp (M.normal S.view z τ x) ⬝ᵥ sp x ∧
        (S.view.v x = S.view.ρ x * (z - S.view.ρ x ^ M.δ) →
          Molding.Faces S.view x (S.g x) (M.normal S.view z τ x))) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hp => ?_
    obtain ⟨_, he⟩ := echo_coord_slot b.ok h.slots hp
    have w := he.sight_slot h.slots
    have a := w.patch b hp
    refine ev_and.mpr ⟨a, ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      ev_forall.mpr fun τ => ev_imp.mpr fun ht => ?_⟩
    have hx := a.mono fun a => mem_ch.mpr a.1.le
    exact ev_and.mpr ⟨w.radial_normal b (w.patch₀ b hp).1 hz ht,
      ev_imp.mpr (faces b cl hx hp (h.test x hx).2 hz ht)⟩
  have fit : Ev (∀ x, S.view.coord x ∈ M.box S.view →
      ‖S.view.coord x‖ < M.rad ∧ M.f x < -2) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_, w⟩ := echo_box_slot b h.slots hx
    exact w.box b hx
  filter_upwards [h.ok, h.per, h.rad, boxed_close b cl, m, cap, c, edge, patch, fit]
    with _ ok p r box margin temporal covers edge patch fit
  exact {
    ok := ok
    lo := b.lo
    hi := b.hi
    δ := b.δ
    rad_pos := b.rad_pos
    core_valid := box.core (by norm_num)
    smooth := b.smooth
    periodic := by rw [p]; exact b.periodic
    inside := by rw [r]; exact b.inside
    margin := margin
    cap_radial := b.cap_radial
    cap_temporal := temporal
    covers := covers
    edge := edge
    radial := fun hx _ hb _ ht => ((patch _ hx).2 _ hb _ ht).1
    patch_small := fun hx => by rw [r]; exact (patch _ hx).1
    temporal := fun hx hn _ hb _ ht hv => (((patch _ hx).2 _ hb _ ht).2 hv).2 hn
    box_fits := fit
  }

/-! ## Convergence in low jets -/

structure Move (R : Ref a) (S : Hy (Ref a)) : Prop where
  base : R.OK
  ok : Ev S.OK
  per : Ev (S.P = R.P)
  chamber : Ev (S.R = R.R)
  rate : Near (𝓝 R.r) S.r
  slot : TendsCOn 1 uf (fun _ => S.s) R.s univ
  metric : TendsCOn 0 uf (fun _ => S.g) R.g R.chamber
  red (x) : R.view.coord x = 0 → TendsCAt (a+3 : ℕ) uf (fun _ => S.g) R.g x
  sheet : TendsCOn 0 uf (fun _ => S.h.state) R.h.state {v | rad v.2 = 1}

lemma per_sub {Y : Type} {f : ℝ → Y} (hp : Function.Periodic f R.P)
    (k : ℤ) (t : ℝ) : f (t - k * R.P) = f t := by
  simpa using (hp.zsmul k).sub_eq t

namespace Move

variable (h : Move R S)
include h

lemma slots [ReadingAPI] : CloseSlots R S.r S.s := by
  have P : Ev (Function.Periodic S.s R.P) := by
    filter_upwards [h.ok, h.per] with _ hr e
    rw [← e]; exact hr.aligned.periodic
  refine ⟨nearBoth h.rate (.const _), h.ok.mono (fun hr => slot_diff hr), ?_, ?_⟩
  · intro t
    obtain ⟨t₀, ht⟩ := tick h.base t
    obtain ⟨k, hk⟩ := ht.near
    exact nearBoth (((h.slot _ trivial).near hk).congr (P.mono fun hp => per_sub hp _ _))
      (ht.slot (close_slots h.base))
  · intro t
    obtain ⟨t₀, ht⟩ := tick h.base t
    obtain ⟨k, hk⟩ := ht.near
    have d := ((h.slot _ trivial).deriv_right (m := 0) (by simp)).near hk
    exact nearBoth (d.congr (P.mono fun hp =>
      congrArg (fun L => L 1) (per_sub (per_d hp) k t))) (ht.deriv_slot (close_slots h.base))

lemma periodic : Ev (Function.Periodic S.g (tx R.P 0)) := by
  filter_upwards [h.ok, h.per] with _ hr e
  rw [← e]; exact hr.aligned.periodic_g

variable {x : Hy (V 4)} {x₀ : V 4}

lemma jet (he : Echo R x₀ x) (hz : R.view.coord x₀ = 0) :
    JetAt .base (a+3) 1 S.g x := by
  obtain ⟨k, hk⟩ := he.near
  have en (P : ℝ) (y : V 4) : y + tx (-P) 0 = y - tx P 0 := by
    rw [sub_eq_add_neg]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => by simp) i
  have hk' : Near (𝓝 x₀) (x + tx (-(k * R.P)) 0) :=
    hk.congr (.of_forall (en _ _).symm)
  apply (Sharp.jet_shift ((h.red _ hz).jetAt hk')).congr
  filter_upwards [h.periodic] with _ hp
  exact .of_forall (fun y => by rw [Bichar.shift, en, (zper hp k).sub_eq])

lemma reg (hx : Ev (x ∈ R.chamber)) : Ev (Regular S.g x) := by
  filter_upwards [h.ok, h.chamber, hx] with _ hr e hx
  exact regular hr (mem_ch.mpr (by rw [e]; exact mem_ch.mp hx))

lemma test [ReadingAPI] (hx : Ev (x ∈ R.chamber)) : Honed R S.view S.g x := by
  obtain ⟨x₀, he⟩ := echo h.base hx
  have base := he.mem hx
  have app : Approx R S.g x := by
    obtain ⟨k, hk⟩ := he.near
    exact ⟨nearBoth (((h.metric _ base).near hk).congr (h.periodic.mono fun hp =>
      (zper hp k).sub_eq x)) (he.metric base), (h.reg hx).mono fun r => r.sliced.isSymm⟩
  refine honed_slots app h.slots (h.ok.mono fun r => (r.aligned.hasDerivAt _).deriv) ?_
  intro z y hy
  have hz := norm_eq_zero.mp ((he.sight_slot h.slots).coord.val.norm.unique (near_zero_iff.mpr z))
  have ye := he.more hy
  exact ⟨h.jet ye hz, (h.reg (ye.inside (inside_of_gap h.base (gap_red h.base hz).le))).mono
    fun r => r.sliced.isSymm⟩

lemma change [ReadingAPI] : Change R S :=
  ⟨h.ok, h.per, h.chamber, h.slots, fun _ hx => ⟨h.reg hx, h.test hx⟩⟩

lemma radius {u : Hy (V 3)} {u₀ : V 3} {t₀ : ℝ} {t : Hy ℝ}
    (ht : Tick R t₀ t) (hu : Near (𝓝 u₀) u) (h₀ : rad u₀ = 1) :
    Near (𝓝 (R.h.r t₀ u₀)) (S.h.r t u) := by
  obtain ⟨k, hk⟩ := ht.near
  apply ((h.sheet (t₀, u₀) h₀).near (hk.prodMk hu)).fst.congr
  filter_upwards [h.ok, h.per] with _ hr e
  change S.h.r (t - k * R.P) u = _
  rw [← e]
  exact per_sub (per_r hr u) _ _

lemma margin (b : M.Built R) : Ev (Margin M S) := by
  obtain ⟨ε, p, m⟩ := b.margin
  suffices Ev (∀ x, S.h.gap x ≤ ε/2 → M.f x < -2) from this.mono fun h => ⟨_, half_pos p, h⟩
  refine ev_forall.mpr fun x => ?_
  obtain ⟨t₀, ht⟩ := tick h.base (x 0)
  obtain ⟨u₀, hu⟩ := exists_near_of_norm_le
    (.of_forall ((norm_le_rad _).trans (rad_angle (sp x)).le))
  have e := ((hu.map_nhds continuous_rad.continuousAt).congr
    (.of_forall (rad_angle _))).unique (.const _)
  have near := (h.radius ht hu e).sub (ht.radius hu e)
  filter_upwards [near.ev_lt (.const (ε/2)) (by rw [sub_self]; exact half_pos p)] with _ n
  rw [gap_eq]
  intro hx
  apply m
  rw [gap_eq]
  rarith [n, hx]

end Move

/-! ## Horizon coverage -/

structure Compass (R : Ref a) (p q : ℝ → V 3) : Prop where
  ok : R.OK
  ns : R.h.NS R.g 1 p q
  per : Function.Periodic q R.P
  red (t : ℝ) {u} (hu : rad u = 1) : R.view.coord (R.h.pt t u) = 0 ↔ u = p t

def area (M : Mold) (R : Ref a) := M.D R.view (-2) (-2)

lemma per_area (hr : R.OK) (hf : Function.Periodic M.f (tx R.P 0)) :
    Function.Periodic (fun x => x ∈ area M R) (tx R.P 0) := by
  intro x
  have e : R.view.coord (x + tx R.P 0) = R.view.coord x := by
    simp [Ref.view, View.slot, hr.aligned.periodic (x 0), sp_add]
  simp only [area, Mold.mem_D, Mold.cap, mem_ofPred, hf x, View.v, View.ρ, e]

lemma along [Lor.PathCalc] (hr : R.OK) {s t : ℝ} (hst : s ≤ t) (u : V 3) :
    (Lor.ofSlice R.g).Causal univ (R.h.pt s u) (R.h.pt t (R.h.step R.g s u t)) := by
  have lives := hr.setting.valid.lives s u
  rw [Sheet.pt, Sheet.pt, ← hr.setting.valid.invariant, pRay_fst]
  nth_rw 1 [← ray_self R.g s (R.h.phase s u)]
  refine Lor.Causal.of_deriv hst (fun v _ => (lives v).base_deriv.differentiableAt)
    (mapsTo_univ ..) ?_
  intro v _
  rw [(lives v).base_deriv.deriv]
  exact tang_causal (lives v).finish.1.sliced (lives v).finish.2

variable {p q : ℝ → V 3}

lemma hit [Lor.PathCalc] (w : Compass R p q) (hf : Function.Periodic M.f (tx R.P 0))
    (ho : IsOpen (area M R)) (past : (Lor.ofSlice R.g).PastSet univ (area M R))
    (sink : R.h.pt 0 (q 0) ∈ area M R)
    (s : ℝ) {u} (hu : rad u = 1) (hn : u ≠ p s) :
    R.h.pt s u ∈ area M R := by
  have per (v : V 3) : Function.Periodic (fun t => R.h.pt t v ∈ area M R) R.P := by
    intro t
    dsimp only
    rw [← Sheet.shift_pt, w.ok.setting.periodic.sheet]
    exact per_area w.ok hf _
  have hc : ContinuousAt (R.h.pt 0) (q 0) := continuousAt_const.tx
    ((w.ok.setting.valid.reg.phase 0 (w.ns.sinkPole.orbit.rad _)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).fst
  obtain ⟨ε, hε, n⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.preimage_mem_nhds (ho.mem_nhds sink))
  obtain ⟨T, hT⟩ := w.ns.forward hu hn ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max s (s + T) / R.P)
  obtain ⟨a, b⟩ := max_lt_iff.mp ((div_lt_iff₀ w.ok.aligned.pos).mp hk)
  refine past (along w.ok a.le _) ?_
  have d := hT (k*R.P) (by rarith [b])
  rw [(w.per.nat_mul k).eq] at d
  exact Eq.mpr ((per _).nat_mul k).eq (n d)

lemma inward {U : Set (V 4)} {ε t : ℝ} (h : Roomy ε U) (he : 0 < ε)
    {u : V 3} (hu : rad u = 1) {a r : ℝ} (ha : tx t (a • u) ∈ closure U)
    (hr : 0 ≤ r) (lt : r < a) :
    tx t (r • u) ∈ U := by
  have step {a b} (ha : tx t (a • u) ∈ closure U) (pos : 0 < a)
      (lt : b < a) (d : a - b ≤ ε * ε) : tx t (b • u) ∈ U := by
    have den := add_pos pos he
    have k := h.cone ha (v := tx 0 ((-(a+ε)) • u)) (by
        rw [sp_tx, ← tx_add, ← add_smul, norm_tx, add_zero, norm_zero,
          show -(a + ε) + a = -ε by ring, norm_smul, norm_neg, Real.norm_of_nonneg he.le]
        exact max_le he.le (mul_le_of_le_one_right he.le ((norm_le_rad _).trans hu.le)))
      (t := (a-b)/(a+ε)) ⟨div_pos (sub_pos.mpr lt) den, (div_le_iff₀ den).mpr
        (by rarith [d, pos * he])⟩
    rwa [← tx_smul, ← tx_add, mul_zero, add_zero, smul_smul, mul_neg,
      div_mul_cancel₀ _ den.ne', ← add_smul, neg_sub, add_sub_cancel] at k
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-r)/(ε*ε))
  have d := (div_lt_iff₀ (mul_pos he he)).mp hn
  clear hn
  induction n generalizing a with
  | zero => rw [Nat.cast_zero] at d; exfalso; rarith [d, lt]
  | succ n ih =>
    rcases le_or_gt (a-r) (ε*ε) with close | far
    · exact step ha (hr.trans_lt lt) lt close
    rw [Nat.cast_succ] at d
    have na : a - ε*ε < a := sub_lt_self _ (mul_pos he he)
    exact ih (subset_closure (step ha (hr.trans_lt lt) na (by rarith))) (by rarith [far])
      (by rarith [d])

lemma low : |(-2 : ℝ)| ≤ 2 := by norm_num

lemma coverage [Lor.PathCalc] (w : Compass R p q)
    {R₀ : Ref a} {ε} (fit : M.Fit R₀ R.view ε) (per : R.P = R₀.P)
    (m : Margin M R)
    (past : (Lor.ofSlice R.g).PastSet univ (area M R))
    (sink : R.h.pt 0 (q 0) ∈ area M R) :
    Covers M R := by
  intro x hx hn
  let t := x 0
  let u := angle (sp x)
  have hu : rad u = 1 := rad_angle _
  have e : R.h.pt t u = tx t (R.h.r t u • u) := by
    rw [Sheet.pt, Sheet.phase_fst, angle_eq hu]
  have room := fit.roomy_D low low
  have inside (hz : R.view.coord (R.h.pt t u) ≠ 0) : R.h.pt t u ∈ area M R :=
    hit w (by rw [per]; exact fit.built.periodic) room.isOpen past sink t hu
      (mt (w.red _ hu).mpr hz)
  rcases (sub_nonpos.mp hx : rad (sp x) ≤ R.h.r t u).eq_or_lt with eq | lt
  · have eq' : R.h.pt t u = x := by rw [e, ← eq, rad_smul_angle, tx_sp]
    exact eq' ▸ inside (eq'.symm ▸ hn)
  have closed : R.h.pt t u ∈ closure (area M R) := by
    by_cases h : R.view.coord (R.h.pt t u) = 0
    · obtain ⟨_, he, m⟩ := m
      exact (fit.closed_D low low _).mpr
        ⟨(m _ ((gap_red w.ok h).le.trans he.le)).le, fun _ => by simp [View.v, View.ρ, h, sp_zero]⟩
    exact subset_closure (inside h)
  have mem := inward room fit.pos hu (e ▸ closed) (rad_nonneg _) lt
  rwa [rad_smul_angle, tx_sp] at mem

theorem Move.port [Lor.PathTheory] [Lor.PushAPI] [ReadingAPI] [InstantAPI] [ZoomAPI]
    (h : Move R S) (w : Compass R p q)
    {P Q : Hy (ℝ → V 3)} (W : Ev (Compass S P Q))
    (n : Near (𝓝 (q 0)) (Q 0)) (b : M.Built R) : Ev (M.Built S) := by
  have u := w.ns.sinkPole.orbit.rad 0
  have ht : Tick R 0 0 := ⟨w.ok, 0, by simp [Near.const]⟩
  have e : Echo R (R.h.pt 0 (q 0)) (S.h.pt 0 (Q 0)) := by
    apply Echo.of_tick ht
    simp only [Sheet.sp_pt, Sheet.phase_fst, angle_eq u]
    exact (h.radius ht n u).smul (n.congr (W.mono fun c =>
      (angle_eq (c.ns.sinkPole.orbit.rad _)).symm))
  have hc := h.change.close b.ok
  have sink := (e.persists b low low hc).1
    (b.covers _ (b.ok.setting.valid.gap_pt ..).le (mt (w.red _ u).mp (w.ns.ne 0).symm))
  have m := h.margin b
  obtain ⟨_, _, f⟩ := fits b
  apply Molding.port b h.change m
  filter_upwards [W, f _ hc, h.per, m, past b low low hc h.change.test, sink] with _ c
  exact coverage c

/-! ## Application to nudges -/

variable [SiteCore] [SiteData] [HeaderFace] [ReferenceAPI] [ReadingAPI]
  {e : Env} {s : Show e.θ}

lemma compass (h : Story e false s) :
    Compass s.ref s.site.shell.src s.site.shell.sink where
  ok := h.ref_ok
  ns := h.posture.header.ns
  per := show Function.Periodic _ s.P from h.period.symm ▸ h.posture.header.periodic_sink
  red t u hu := by
    rw [Show.ref_view, h.coord_zero_iff, Sheet.sp_pt]
    change (s.ref.h.phase t u).1 = (s.ref.h.phase t (s.site.shell.src t)).1 ↔ _
    constructor
    · intro he
      have v := h.ref_ok.setting.valid
      have hu' := h.posture.header.ns.sourcePole.orbit.rad t
      simpa only [v.angle_phase, angle_eq hu, angle_eq hu'] using congrArg angle he
    · rintro rfl
      rfl

theorem portable [Tracks] [Stage] [StoryAPI] [HeaderStrong] [InstantAPI] [ZoomAPI]
    [Lor.PathTheory] [Lor.PushAPI] : PortableAPI where
  port {e s} hs _ b σ hσ fix := by
    have h := hs.bare.story
    have family : Ev (Story e false σ) := hσ.render.mono fun h => h.bare.story
    have face := h.posture.header.faceConvergence' hσ.strong
    have m : Move s.ref σ.ref := {
      base := h.ref_ok
      ok := family.mono fun h => h.ref_ok
      per := fix.mono fun h => h.1
      chamber := .of_forall rfl
      rate := hσ.rates
      slot := fun x hx => (hσ.frame x hx).of_le (by
        exact_mod_cast (show 1 ≤ e.θ.a + 30 by omega))
      metric := fun x _ => (hσ.strong.chamber_i x trivial).of_le (by exact_mod_cast Nat.zero_le _)
      red := fun x hx => by
        have g := sub_nonpos.mp (gap_red h.ref_ok hx).le
        have u := h.posture.header.front.band (x 0) (angle (sp x))
        exact (hσ.west x (g.trans_lt (u.2.trans (by norm_num)))).of_le
          (by exact_mod_cast Nat.add_le_add_left (by decide) _)
      sheet := fun x hx => (face.sheet x hx).of_le (by exact_mod_cast Nat.zero_le _)
    }
    exact m.port (compass h) (family.mono fun h => compass h)
      ((face.sink 0 trivial).near (.const _)) b

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.Molding.portable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Molding
