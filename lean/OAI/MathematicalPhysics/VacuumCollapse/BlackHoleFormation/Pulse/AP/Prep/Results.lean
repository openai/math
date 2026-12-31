module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Driver
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveMask
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTurn
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.ThinBox
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Margin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Raw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureSmoothTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-! # Proofs of Goursat theorems

Three applications of preparation + solver. We obtain:
* Finite-order perturbative existence (`finite_order`);
* Local existence on thin boxes from scri (`thin_order`);
* Upgrade to smooth solutions given smooth data (`smooth_order`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Finite perturbation theorem -/

public theorem finite_order [SolveAPI] (k : ℕ) :
    ∃ q, k + 2 ≤ q ∧ Problem.CanSolve k q := by
  let n := k+2+40
  let q := price (n+2)
  have bound : n+2 ≤ q := by have := le_price (n+2); omega
  refine ⟨q, by omega, ?_⟩
  rintro Y ι _ _ _ K hK B b z P R s ref c ⟨d, pos, w⟩
  obtain ⟨d', pos', sol⟩ := ref.margin
  have low : (2 : ℕ∞ω) ≤ q := Nat.cast_le.mpr (show 2 ≤ _ by omega)
  have setting : Setting B K R := .inl ⟨b, fun y hy => ⟨s y,
    ((sol.self_of_nhdsSet y hy).2.1.ungrow pos'.le).of_le low⟩⟩
  have prep := prepare (n := n) hK setting c
    ((small_le pos').mono fun _ le => sol.mono fun _ h => h.1.shrink le)
    ((small_le pos).mono fun _ le => w.mono fun _ h => h.shrink le)
  obtain ⟨r, ⟨hr, le⟩, v, pv, pack, cv⟩ :=
    ((small_pos.and (small_le pos')).and prep).exists
  -- Recenter: two preparations for the reference data differ by
  -- something we can freely add to *any* preparation.
  let f i y p := v (P i y) p + (s y p - v (R y) p)
  have h : Start B r n False K z R s P f :=
    { compact := hK
      tidy := b.tidy
      pos := hr
      conv := c.of_le (by omega)
      cf x hx := by
        have cs : CD (n+1) (Function.uncurry s) x := CD.lower (ref.cd x hx) (by omega)
        filter_upwards [cv x hx, cs.near] with y t d
        have e := t.add (d.sub t.contDiffAt).tendsCAt
        simp only [add_sub_cancel] at e
        exact e
      packs := by
        filter_upwards [pack, tendsto_snd.eventually pv,
          tendsto_snd.eventually sol] with j p pv so
        have ps : Pack (B.grow r) r (R j.2) n (s j.2) :=
          Pack.of_solves pv.data ((so.2.1.shrink le).of_le (Nat.cast_le.mpr bound))
            (fun hb _ _ => Eventually.of_forall (congrFun (so.2.2 hb).symm))
        exact ⟨p.add (ps.sub pv), False.elim⟩
      smooth := False.elim }
  obtain ⟨u, cu, a⟩ := h.exact (by omega) b pos'
    (sol.mono fun _ x => ⟨x.1.inv, x.2.1.of_le low⟩) ref.fence
  obtain ⟨δ, hd, ok⟩ := (small_pos.and a).exists
  have lower : (k : ℕ∞ω) ≤ ((k+2 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (by omega)
  exact ⟨u, fun x hx => (cu x hx).mono fun _ t => t.of_le lower, δ, hd,
    ok.mono fun _ x => x.2.1.of_le lower⟩

/-! ## The incoming boundary and delays

For boxes based at scri, we can translate both incoming faces
simultaneously. This will apply in two situations: delaying a residual
to obtain local existence; smoothly approximating a field flat along
both faces. -/

section
open Mask.Extensions

variable {B : Box} {p : Pt} {n : ℕ} {r t : ℝ}

def edge (B : Box) (p : Pt) := min (p.v - B.lo) p.w

lemma edge_cont (B : Box) : Continuous (edge B) :=
  (continuous_fst.fst.sub continuous_const).min continuous_fst.snd

lemma edge_nonneg (hb : B.bot = 0) (ne : p.u ≠ 0) :
    0 ≤ edge B p ↔ p ∈ B.quadrant := by
  rw [edge, le_min_iff, sub_nonneg, Box.quadrant, mem_ofPred_eq, hb, Pi.zero_apply,
    and_iff_left ne]

lemma edge_zero (hb : B.bot = 0) (ne : p.u ≠ 0) :
    edge B p = 0 ↔ p ∈ B.front ∪ B.bottom := by
  simp only [Box.front, Box.bottom, mem_union, mem_ofPred]
  rw [← and_or_left, ← edge_nonneg hb ne, hb, Pi.zero_apply, ← sub_eq_zero (a := p.v)]
  constructor
  · intro e
    exact ⟨e.ge, (min_choice _ _).imp (·.symm.trans e) (·.symm.trans e)⟩
  · exact fun h => le_antisymm (min_le_iff.mpr (h.2.imp Eq.le Eq.le)) h.1

def ago (t : ℝ) (p : Pt) : Pt := ((p.v - t, p.w - t), p.u)

lemma edge_ago (B : Box) (t : ℝ) (p : Pt) :
    edge B (ago t p) = edge B p - t := by
  change min (p.v - t - B.lo) (p.w - t) = min _ _ - _
  rw [sub_right_comm, min_sub_sub_right]

lemma ago_zero (p : Pt) : ago 0 p = p := by
  unfold ago; rw [sub_zero, sub_zero]

lemma ago_cd : ContDiff ℝ n (Function.uncurry ago) :=
  ((contDiff_snd.fst.fst.sub contDiff_fst).prodMk
    (contDiff_snd.fst.snd.sub contDiff_fst)).prodMk contDiff_snd.snd

/-- Regularity after cutting off at a flat boundary. -/
lemma after_cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f : X → State} {σ : X → ℝ} (c : Continuous σ)
    (cf : CD n f x) (flat : ∀ᶠ y in 𝓝 x, σ y = 0 → Flat n f y) :
    CD n ({y | 0 ≤ σ y}.indicator f) x :=
  cf.indicator_flat (flat.mono fun _ z hy _ hj =>
    (z (frontier_le_subset_eq continuous_const c hy).symm).iter hj)

/-! ## Thin existence

No reference solution is needed. Use a thin nominal box (base = top =
scri). As reference field use the preparation itself; its residual masked
to the preparation box gives the reference forcing. Translating this
forcing slightly to the future gives nearby problems, with same preparation.
The answers will solve at least on tiny unforced strips; take outflow
tops for these using compactness and the structure at scri. -/

variable {P : Problem} {v : Pt → State}

def force (B : Box) (P : Problem) (v : Pt → State) :=
  B.set.indicator (Res P v)

lemma force_equiv (h : Pack B r P n v) : IsEquiv (force B P v) := by
  intro p hp c hc
  unfold force
  by_cases m : p ∈ B.set
  · have q : p.turn c ∈ B.set := ⟨m.1, m.2.1, Pt.turn_ne hp hc⟩
    rw [indicator_of_mem q, indicator_of_mem m]
    exact (TurnAt.of_equiv hc hp (h.cd p m).diff (h.data.l_two m).diff
      h.equiv h.data.works.inv).apRes P.e
  · have q : p.turn c ∉ B.set := fun q => m ⟨q.1, q.2.1, hp⟩
    rw [indicator_of_notMem q, indicator_of_notMem m]
    exact (map_zero (State.turnL c)).symm

lemma force_ago (hb : B.bot = 0) (hp : edge B p < t) :
    force B P v (ago t p) = 0 := by
  refine indicator_of_notMem (fun m => ?_) _
  have h := (edge_nonneg hb m.2.2).mpr (B.set_subset_quadrant m)
  rw [edge_ago] at h
  exact hp.not_ge (sub_nonneg.mp h)

open Function (uncurry)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set Y}
  {R : Y → Problem} {f : Y → Pt → State}

lemma force_cd (b : Thin B) (h : Start B r n False K small R f (fun _ => R) (fun _ => f))
    (x) (hx : x ∈ K ×ˢ B.set) :
    CD n (uncurry fun y => force (B.grow r) (R y) (f y)) x := by
  -- Every point on the thin box lies on the incoming boundary. The
  -- preparation guarantees joint residual flatness along that boundary,
  -- so we can cut off. Other boundaries irrelevant by margin.
  have ne := continuousAt_snd.snd.eventually_ne hx.2.2.2
  have bot : x.2 ∈ B.bottom := ⟨B.set_subset_quadrant hx.2, (b.base hx.2).2⟩
  obtain ⟨_, jets⟩ := (h.jets x hx).curry.exists
  have cd : CD n ({y | 0 ≤ edge B y.2}.indicator (JointRes R f)) x := by
    refine after_cd ((edge_cont B).comp continuous_snd)
      (jets.self_of_nhds (.inr bot) n (.inl le_rfl)).left ?_
    filter_upwards [ne, jets] with y hy j e
    exact j ((edge_zero b.bot hy).mp e) n (.inl le_rfl)
  suffices Prod.snd ⁻¹' (B.grow r).set =ᶠ[𝓝 x] {y | 0 ≤ edge B y.2} from
    cd.congr_of_eventuallyEq (indicator_eventuallyEq .rfl this)
  filter_upwards [ne, continuousAt_snd.eventually (h.tidy.nhds_grow hx.2 h.pos)]
    with y hy m
  exact propext ((edge_nonneg b.bot hy).trans ⟨m, fun a =>
    (B.grow r).set_subset_quadrant a⟩).symm

lemma thin_source (b : Thin B)
    (h : Start B r n False K small R f (fun _ => R) (fun _ => f)) :
    Source B n False K small R f
      (fun y => force (B.grow r) (R y) (f y))
      (fun t y => force (B.grow r) (R y) (f y) ∘ ago t) where
  anchor y hy := by
    obtain ⟨_, a⟩ := h.packs.curry.exists
    have d := (a.self_of_nhdsSet y hy).1
    exact
      { inv := d.data.works.inv
        equiv := d.equiv
        good := fun _ hp => d.data.good d.trace
          (.inr ⟨B.subset_grow h.pos.le hp, (b.base hp).2⟩)
        bot := fun ne => (ne b.bot).elim }
  exact₀ x hx :=
    (continuousAt_snd.eventually (h.tidy.nhds_grow hx.2 h.pos)).mono
      fun _ mem hm => (indicator_of_mem (mem hm) _).symm
  conv x hx := by
    filter_upwards [(force_cd b h x hx).near] with y cy
    have d : TendsCAt n small (fun t _ => t) (fun _ => 0) y :=
      tendsCAt_const nhdsWithin_le_nhds
    have m := tendsCAt_fst.prodMk ((d.prodMk tendsCAt_snd).andThen ago_cd.contDiffAt.tendsCAt)
    simp only [uncurry, ago_zero] at m
    exact m.andThen cy.tendsCAt
  equiv := h.packs.mono fun j d p hp => force_equiv d.1 (ago j.1 p) hp
  silent := by
    filter_upwards [small_pos] with t ht x hx
    have ne := hx.elim (·.1.2.2) (·.1.2.2)
    have lt := ((edge_zero b.bot ne).mpr hx).trans_lt ht
    exact (((edge_cont B).comp continuous_snd).continuousAt.eventually (gt_mem_nhds lt)).mono
      fun _ e => force_ago (B := B.grow r) b.bot e
  smooth := False.elim

lemma thin_start [FiniteDimensional ℝ Y]
    (hK : IsCompact K) (b : Thin B)
    (reg : Problem.ThinRegular (price (n+2)) K B R)
    (works : ∃ δ > 0, ∀ᶠ y in 𝓝ˢ K, (R y).Works (price (n+2)) (B.grow δ) δ) :
    ∃ r f, Start B r n False K small R f (fun _ => R) (fun _ => f) := by
  obtain ⟨δ, pos, w⟩ := works
  have conv := repeat_conv small reg
  have setting : Setting B K R := .inr ⟨b, fun y hy =>
    ⟨_, δ, (w.self_of_nhdsSet y hy).ungrow pos.le⟩⟩
  have w₀ := (small_le pos).mono fun _ le => w.mono fun _ h => h.shrink le
  have prep := prepare hK setting conv w₀ (w₀.mono fun _ w => tendsto_snd.eventually w)
  obtain ⟨r, hr, v, -, p, c⟩ := (small_pos.and prep).exists
  exact ⟨r, v ∘ R,
    { compact := hK
      tidy := b.tidy
      pos := hr
      conv := conv.of_le (by have := le_price (n+2); omega)
      cf := c
      packs := p.mono fun _ a => ⟨a, False.elim⟩
      smooth := False.elim }⟩

end

public theorem thin_order [SolveAPI] (k : ℕ) :
    ∃ q, k + 2 ≤ q ∧ Problem.CanThin k q := by
  let n := k+2+40
  refine ⟨price (n+2), by have := le_price (n+2); omega, ?_⟩
  intro Y _ _ _ K hK B time bot top R reg w ε he
  have b : Thin B := ⟨time, bot, top⟩
  obtain ⟨r, f, h⟩ := thin_start hK b reg w
  obtain ⟨u, cu, e⟩ := h.solve (thin_source b h) (by omega)

  -- Settle on one candidate at a positive delay, also taking account
  -- of joint regularity of the answer.
  obtain ⟨_, can⟩ := e.exists
  have cd := StrongNear.fatten_cd (f := u) (g := f) cu hK b.tidy
    (can.mono fun _ c => c.equiv.radialSpin)
  obtain ⟨d, pos, de, c, cd⟩ := (small_pos.and ((small_le he).and (e.and cd))).exists
  obtain ⟨t, ht, td, ca, cd⟩ :=
    (small_pos.and ((small_le pos).and (c.curry.and cd.curry))).exists

  -- Find a small strip with strict outflow. It fits inside the
  -- candidate's region, and within the unforced region.
  obtain ⟨g, δ, hδ, g₀, g₁, height, speed⟩ := ThinBox.exists_top hK time bot top
    (l := fun y => (R y).l) (s := u t)
    (ca.mono fun _ c => ⟨c.inv, c.equiv⟩)
    (fun x hx => ⟨(reg.l x hx).continuousAt,
      (cd.self_of_nhdsSet _ hx.1 _ (B.subset_fatten pos.le hx.2)).continuousAt,
      (ca.self_of_nhdsSet _ hx.1).good _ hx.2⟩) ht
  let T := { B with top := g }
  have wlt (p) (hp : p ∈ (T.grow δ).set) : p.w < t :=
    hp.2.1.2.trans_lt (height _ hp.1)
  have i : Inner (T.grow δ) (B.grow d) := by
    refine ⟨g₁, rfl, rfl, fun p hp => ⟨⟨hp.1.1,
      hp.1.2.trans (add_le_add le_rfl (hδ.2.le.trans td))⟩,
      ⟨hp.2.1.1, ?_⟩, hp.2.2⟩⟩
    change _ ≤ B.top p.v + d
    rw [top, Pi.zero_apply, zero_add]
    exact (wlt p hp).le.trans td
  have sub := T.subset_grow hδ.1.le
  have low : (k : ℕ∞ω) ≤ ((k+2 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (by omega)
  refine ⟨g, u t, g₀, ?_, ?_, ?_, δ, hδ.1, ?_⟩
  · intro v hv
    exact (lt_add_of_pos_right _ hδ.1).trans
      ((height v ⟨hv.1, hv.2.trans (le_add_of_nonneg_right hδ.1.le)⟩).trans_le (td.trans de))
  · exact fun _ hx => (cd.self_of_nhdsSet _ hx.1 _
      (B.grow_subset_fatten pos.le (i.subset (sub hx.2)))).of_le low
  · exact fun y hy => ⟨fun p hp _ => speed.self_of_nhdsSet y hy p (sub hp),
      fun hbot => (hbot bot).elim⟩
  · filter_upwards [ca, speed] with y v s
    refine (v.solve i ?_ ?_).of_le low
    · intro p hp _
      change deriv (fun x => g x + δ) p.v ≤ _
      rw [deriv_add_const]
      exact (s p hp).le
    · exact fun p hp => force_ago (B := B.grow r) bot ((min_le_right ..).trans_lt (wlt p hp))

/-! ## Smooth persistence

Given smooth data and an existing solution of finite high order, the
solution is actually smooth (admits a smooth re-extension).

Besides an all-orders Borel preparation we need smooth preparations
that approximate the existing solution over the whole box. To get these
we subtract the Borel preparation and approximately smooth the resulting
difference, which is flat to high finite order at the incoming boundaries.
This is again an instance of recentering as in the finite perturbation
theorem. -/

section
variable {B : Box} {v : Pt → State} {n : ℕ} {r : ℝ} {P : Problem}

def Silent (B : Box) (v : Pt → State) : Prop :=
  ∀ p, edge B p = 0 → v =ᶠ[𝓝 p] fun _ => 0

abbrev twice := (atTop : Filter ℕ).curry (atTop : Filter ℕ)

/-- Smooth approximation preserving silence at the edge. -/
lemma silent_density (c : ContDiff ℝ n v) (silent : Silent B v) :
    ∃ w : ℕ → Pt → State, (∀ i, ContDiff ℝ ∞ (w i)) ∧
      TendsCOn n atTop w v univ ∧ (∀ i, Silent B (w i)) := by
  have d : Disjoint (tsupport v) {p | edge B p = 0} :=
    disjoint_right.mpr fun p hp => notMem_tsupport_iff_eventuallyEq.mpr (silent p hp)
  obtain ⟨χ, cd, -, one, zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (isClosed_tsupport v) (isClosed_eq (edge_cont B) continuous_const) d
  have e : (fun p => χ p • v p) = v := by
    funext p
    rcases eq_or_ne (v p) 0 with h | h
    · rw [h, smul_zero]
    · rw [one.self_of_nhdsSet p (subset_tsupport v h), one_smul]
  obtain ⟨g, sm, a, -⟩ := PDE.smoothApprox (n := n) c
  refine ⟨fun i p => χ p • g i p, fun i => cd.smul (sm i), ?_, ?_⟩
  · rw [← e]
    exact fun p hp => ((cd.of_le (castBelow n)).contDiffAt.tendsCAt).smul (a p hp)
  · intro i p hp
    filter_upwards [eventually_nhdsSet_iff_forall.mp zero p hp] with q e
    rw [e, zero_smul]

/-- Approximate a field flat at the incoming boundary by smooth ones
silent there. Split across the boundary, translate the two pieces apart,
then smoothly approximate; take an iterated limit. -/
lemma flat_density (c : ContDiff ℝ n v) (flat : ∀ p, edge B p = 0 → Flat n v p) :
    ∃ w : ℕ × ℕ → Pt → State, (∀ i, ContDiff ℝ ∞ (w i)) ∧
      TendsCOn n twice w v univ ∧ (∀ i, Silent B (w i)) := by
  let f := {p | 0 ≤ edge B p}.indicator v
  let g p := v p - f p
  have cf : ContDiff ℝ n f :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      after_cd (edge_cont B) c.contDiffAt (.of_forall flat)
  have cg : ContDiff ℝ n g := c.sub cf
  let t (i : ℕ) := 1 / ((i : ℝ) + 1)
  have pos (i) : 0 < t i := by unfold t; positivity
  have tt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let H (z : ℝ × Pt) := f (ago z.1 z.2) + g (ago (-z.1) z.2)
  let u i p := H (t i, p)
  have h : ContDiff ℝ n H :=
    (cf.comp ago_cd).add (cg.comp (ago_cd.comp (contDiff_fst.neg.prodMk contDiff_snd)))
  have cd i : ContDiff ℝ n (u i) := h.comp (contDiff_const.prodMk contDiff_id)
  have conv : TendsCOn n atTop u v univ := by
    have e : (fun p => H (0, p)) = v := by simp only [H, neg_zero, ago_zero, g, add_sub_cancel]
    rw [← e]
    exact fun p _ => ((tendsCAt_const tt).prodMk tendsCAt_id).andThen h.contDiffAt.tendsCAt
  have silent i : Silent B (u i) := by
    intro p hp
    have nh : Ioo (-t i) (t i) ∈ 𝓝 (edge B p) :=
      hp.symm ▸ Ioo_mem_nhds (neg_neg_of_pos (pos i)) (pos i)
    filter_upwards [(edge_cont B).continuousAt.eventually nh] with q hq
    have z : ago (t i) q ∉ {p | 0 ≤ edge B p} :=
      not_le.mpr ((edge_ago ..).trans_lt (sub_neg.mpr hq.2))
    have e : ago (-t i) q ∈ {p | 0 ≤ edge B p} :=
      (sub_nonneg.mpr hq.1.le).trans_eq (edge_ago ..).symm
    dsimp only [u, H, g, f]
    rw [indicator_of_notMem z, indicator_of_mem e, sub_self, add_zero]
  choose w sm a z using fun i => silent_density (cd i) (silent i)
  exact ⟨Function.uncurry w, fun _ => sm _ _,
    TendsCOn.curry isOpen_univ conv (.of_forall a), fun _ => z _ _⟩

/-- Approximation at finite order within the space of allowed
modifications of preparations. -/
lemma free_density (b : B.Tidy) (hb : B.bot = 0) (hr : 0 < r)
    (h : Free (B.grow r) n v) :
    ∃ u : ℕ × ℕ → Pt → State, StrongNear (n+1) twice u v B.set ∧
      (∀ i, SmoothField (u i)) ∧ (∀ i m, Free (B.grow r) m (u i)) := by
  -- Globalize, keeping flatness where the edge coordinate is zero.
  let U := {p | edge B p = 0 → Flat (n+1) v p}
  have near p (hp : p ∈ B.set) : U ∈ 𝓝 p := by
    filter_upwards [b.nhds_grow hp hr, continuousAt_snd.eventually_ne hp.2.2]
      with q m ne eq
    exact h.flat q (((edge_zero hb ne).mp eq).imp
      (fun ha => ⟨m ha.1, ha.2⟩) (fun hb => ⟨m hb.1, hb.2⟩))
  obtain ⟨χ, c, cd, e, z⟩ := trim b h.equiv
    (fun p hp => (h.cd p (B.subset_grow hr.le hp)).pred) near
  have flat p (eq : edge B p = 0) : Flat (n+1) (fun q => χ q • v q) p := by
    by_cases hp : p ∈ U
    · exact (hp eq).smul c.contDiffAt
    · exact Flat.zero.congr_left (z p hp)
  obtain ⟨w, sm, a, silent⟩ := flat_density cd flat
  -- Project, recovering equivariance.
  have s i : SmoothField (project (w i)) :=
    SmoothField.project fun _ _ => (sm i).contDiffAt
  refine ⟨_, project_strong a e, s, fun i m => ?_⟩
  refine
    { equiv := project_equiv _
      cd := fun p hp => (s i p hp.2.2).of_le (castBelow _)
      flat := ?_
      thick := fun h => (h hb).elim }
  intro p hp
  have hs : p ∈ B.quadrant :=
    (B.grow r).set_subset_quadrant (hp.elim (·.1) (·.1))
  have eq : edge B p = 0 :=
    (edge_zero hb hs.2.2).mpr (hp.imp (fun a => ⟨hs, a.2⟩) (fun a => ⟨hs, a.2⟩))
  exact Flat.zero.congr_left (project_germ hs.2.2
    (fun _ _ c _ => (map_zero (State.turnL c)).symm)
    (fun _ _ => silent i _ eq))

/-- Approximate a finite-order pack by smooth ones. -/
lemma smooth_start (b : B.Tidy) (hb : B.bot = 0) (reg : P.Smooth B) (hr : 0 < r)
    (pack : Pack (B.grow r) r P n v) (all : ∀ m, Data (B.grow r) r P m) :
    ∃ g, Start B r n True ({0} : Set ℝ) twice
      (fun _ => P) (fun _ => v) (fun _ _ => P) g := by
  obtain ⟨f, sm, packs⟩ := smooth_pack all hb
  obtain ⟨u, c, s, free⟩ := free_density b hb hr (pack.sub (packs n))
  refine ⟨fun i _ p => f p + u i p,
    { compact := isCompact_singleton
      tidy := b
      pos := hr
      conv := dummy reg twice
      cf := ?_
      packs := Eventually.of_forall fun _ =>
        ⟨(packs n).add (free _ _), fun _ m => (packs m).add (free _ _)⟩
      smooth := ?_ }⟩
  · intro x hx
    filter_upwards [continuousAt_snd.eventually (c x.2 hx.2),
      continuousAt_snd.snd.eventually_ne hx.2.2.2] with y t ne
    have a := ((sm _ ne).of_le (castBelow _)).tendsCAt.add t
    simp only [add_sub_cancel] at a
    exact tendsCAt_snd.andThen (x := y) a
  · intro _ x hx
    filter_upwards [
      tendsto_snd.eventually (continuousAt_snd.eventually (reg.l x.2 hx.2)),
      tendsto_snd.eventually (continuousAt_snd.snd.eventually_ne hx.2.2.2)]
      with j l ne
    exact ⟨contDiffAt_const.prodMk (contDiffAt_snd.fst.snd.prodMk (l.comp _ contDiffAt_snd)),
      ((sm _ ne).add (s j.1 _ ne)).comp _ contDiffAt_snd⟩

end

public theorem smooth_order [SolveAPI] :
    ∃ q, 2 ≤ q ∧ Problem.CanSmooth q := by
  let n := 2+40
  refine ⟨n+2, by decide, ?_⟩
  rintro B b hb P reg s fence ⟨d, pos, w, sol⟩
  have low : P.Solves 2 (B.grow d) s := sol.of_le (by decide)
  have dat := smooth_data b reg (low.ungrow pos.le)
    ((small_le pos).mono fun _ le => w.shrink le)
  obtain ⟨r, hr, le, all⟩ := (small_pos.and ((small_le pos).and dat)).exists
  have pack : Pack (B.grow r) r P n s :=
    Pack.of_solves (all _) (sol.shrink le) (fun h => (h hb).elim)

  -- Apply perturbation theorem in smooth-output mode. Then one of the
  -- answers gives a smooth solution; it agrees with the original by
  -- uniqueness.
  obtain ⟨g, start⟩ := smooth_start b.tidy hb reg hr pack all
  obtain ⟨u, -, ans⟩ := start.exact le_rfl b pos
    (.of_forall fun _ => ⟨w.inv, low⟩) (fun _ _ => fence)
  obtain ⟨δ, pos, le', b', ok⟩ := (small_pos.and ((small_le hr).and (b.grow.and ans))).exists
  obtain ⟨_, a⟩ := (eventually_curry_iff.mp ok.curry).exists
  obtain ⟨_, z⟩ := a.exists
  obtain ⟨out, sol, sm⟩ := z.self_of_nhdsSet 0 rfl
  specialize sm trivial
  exact ⟨_, fun p hp => (b.tidy.nhds_fatten hp pos).mono fun q => sm q, δ, pos,
    { sol with cd := fun q hq => sm q (B.grow_subset_fatten pos.le hq) },
    unique b' (fun _ hp => pack.data.l_two (B.grow_mono le' hp))
      out sol (low.shrink (le'.trans le))⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
