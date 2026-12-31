module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.DenseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Through

/-!
# Stability of the influence: finite-corridor arguments

* Upper bound: local uniform metric convergence (on finite windows of
  the possibly infinite past) implies upper semicontinuity of eternal
  influence, including at the gate.
* For the lower bound at the gate, assume every point in the reference
  influence at the E exit (the *floor*) is approximated by persistent
  points (each belongs to the floor influence in all sufficiently good
  approximations). For the closed gate cap also require strict signals to
  its edge in the reference case.

This module packages the compactness/limit arguments for both the
calibration of the reference case and the eventual passage to actual
runs; the run-specific dynamical input for the floor will come separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

set_option autoImplicit false

noncomputable section

section
open SmoothBranching

open Set Filter SmoothBranching.Middle SmoothBranching.Lor SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Crease.Through
open scoped Topology Matrix.Norms.Elementwise

variable {ι X : Type} [TopologicalSpace X] {l : Ultrafilter ι} {f : Filter ι}
  {e g : Met} {E G : ι → Met} {B : Middle.Base}
  {U W : Set (V 4)} {M N : ℝ}
  {x : V 3} {p : V 4}

local notation "Tube" g:max => Geometry.Tube g rim stop (Iic 0)

public lemma floor_annulus (h : x ∈ floorSet e) : x ∈ annulus :=
  let ⟨_, _, c⟩ := h (-1) (by norm_num)
  (tx_mem_eCoords.mp c.right_mem).2

public lemma reach_hold (h : p ∈ reach e B g) : p ∈ B.hold :=
  let ⟨_, _, c⟩ := h
  c.right_mem

lemma still {K : Set (V 4)} : TendstoLocallyUniformlyOn (fun _ : ι => g) g f K :=
  TendstoUniformlyOn.tendstoLocallyUniformlyOn fun _ h =>
    Eventually.of_forall fun _ _ _ => refl_mem_uniformity h

/-! ## Upper bounds -/

/-- Every selection has a limit belonging to the reference set. -/
def Pulls (l : Ultrafilter ι) (s : ι → Set X) (t : Set X) : Prop :=
  ∀ (x : ι → X), (∀ᶠ i in l, x i ∈ s i) → ∃ p ∈ t, Tendsto x l (𝓝 p)

lemma upper [Nonempty X] {s : ι → Set X} {t V : Set X}
    (h : ∀ l : Ultrafilter ι, (l : Filter ι) ≤ f → Pulls l s t) (ho : IsOpen V) (hv : t ⊆ V) :
    ∀ᶠ i in f, s i ⊆ V := by
  refine mem_iff_ultrafilter.mpr fun l hl => ?_
  change ∀ᶠ i in l, ∀ x, x ∈ s i → x ∈ V
  refine all_x fun x => assuming fun hx => ?_
  obtain ⟨p, hp, hx⟩ := h l hl x hx
  exact hx (ho.mem_nhds (hv hp))

lemma cp {t : Set X} (h : ∀ l : Ultrafilter X, Pulls l (fun _ => t) t) : IsCompact t := by
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun l hl => ?_
  obtain ⟨p, hp, ht⟩ := h l id hl
  exact ⟨p, hp, tendsto_id'.mp ht⟩

section

variable [Geometry.TubeAPI]

lemma pulls_floor (tube : Tube e) (tubes : ∀ᶠ i in l, Tube (E i))
    (lim : TendstoLocallyUniformlyOn E e l eCoords) :
    Pulls l (fun i => floorSet (E i)) (floorSet e) := by
  intro y hy
  obtain ⟨x, -, hx⟩ := grab isCompact_annulus (hy.mono fun _ h => floor_annulus h)
  refine ⟨x, fun s hs => ?_, hx⟩
  obtain ⟨q, hq⟩ := pick (hy.mono fun _ h => h s hs)
  obtain ⟨p, hp, tq⟩ := grab (f := q)
    (compact_tx (isCompact_singleton (x := s)) isCompact_annulus)
    (hq.mono fun _ h => ⟨h.1, h.2.left_mem.2⟩)
  exact ⟨p, hp.1, tube.causal_limit isClosed_Iic lim tubes (hq.mono fun _ h => h.2)
    tq (limit_tx _ hx)⟩

lemma pulls_reach (k : Kit B U g M)
    (kits : ∀ᶠ i in l, Kit B W (G i) N)
    (lim : TendstoLocallyUniformlyOn G g l B.hold)
    (fl : Pulls l (fun i => floorSet (E i)) (floorSet e)) :
    Pulls l (fun i => reach (E i) B (G i)) (reach e B g) := by
  intro y hy
  obtain ⟨x, hx⟩ := pick hy
  obtain ⟨u, hu, hx'⟩ := fl x (hx.mono fun _ h => h.1)
  have ta := limit_tx 0 ((contDiff_invert.continuous.tendsto u).comp hx')
  obtain ⟨a, q, ta', ty, c⟩ := k.limit kits lim (hx.mono fun _ h => h.2) (Or.inl ta)
  obtain rfl := tendsto_nhds_unique ta' ta
  exact ⟨q, ⟨u, hu, c⟩, ty⟩

omit [Geometry.TubeAPI] in
lemma pulls_gate (ok : B.Ok 1 10)
    (h : Pulls l (fun i => reach (E i) B (G i)) (reach e B g)) :
    Pulls l (fun i => gate (E i) B (G i)) (gate e B g) := by
  intro y hy
  obtain ⟨z, hz⟩ := pick hy
  obtain ⟨q, hq, tq⟩ := h _ (hz.mono fun _ h => h.1)
  obtain ⟨u, tz, rfl⟩ := extract_tx tq
  have hi := (hold_tx.mp (reach_hold hq)).2.trans_lt ok.gap
  have cont := (ok.mark.cd hi).continuousAt
  exact ⟨B.Z u, ⟨u, hq, rfl⟩, (cont.tendsto.comp tz).congr' (hz.mono fun _ h => h.2)⟩

lemma floor_cp (tube : Tube e) : IsCompact (floorSet e) :=
  cp fun _ => pulls_floor tube (.of_forall fun _ => tube) still

lemma reach_cp (fl : IsCompact (floorSet e)) (k : Kit B U g M) :
    IsCompact (reach e B g) :=
  cp fun _ => pulls_reach k (.of_forall fun _ => k) steady fun _ => grab fl

lemma gate_cp (tube : Tube e) (k : Kit B U g M) : IsCompact (gate e B g) :=
  cp fun _ => pulls_gate k.ok fun _ => grab (reach_cp (floor_cp tube) k)

public theorem compactAPI [ReferenceAPI] : CompactAPI where
  floor_cp t := floor_cp (t.mono (subset_univ _))
  reach_cp fl ok tail := by
    obtain ⟨_, _, k⟩ := of_ref ok tail
    exact reach_cp fl k
  causal_closed ok tail := by
    obtain ⟨_, _, k⟩ := of_ref ok tail
    refine isClosed_iff_ultrafilter.mpr fun z l hz hl => ?_
    have hx := (continuous_fst.tendsto z).mono_left hz
    have hy := (continuous_snd.tendsto z).mono_left hz
    obtain ⟨p, q, hx', hy', c⟩ := k.limit (y := Prod.snd) (.of_forall fun _ => k) steady hl
      (Or.inl hx)
    rwa [tendsto_nhds_unique hx' hx, tendsto_nhds_unique hy' hy] at c

end

/-! ## Lower bounds -/

/-- Perturb the endpoint **on the time slice** to make a causal relation strict. -/
public lemma slice_chron [PathTheory]
    {P : Mfd 4} {g : Lor P} {U O : Set P} {τ : P → ℝ} {x y : P}
    (good : g.GoodOn U) (push : g.PushUp U) (t : g.TemporalOn τ U)
    (c : g.Causal U x y) (ne : x ≠ y) (hy : U ∈ 𝓝 y) (ho : O ∈ 𝓝 y) :
    ∃ z ∈ O, τ z = τ y ∧ g.Chron U x z := by
  -- Continue timelike to b beyond y in a small V. Nearby points
  -- can still do this; enter this neighborhood via a point a on the
  -- original path. Then split a-to-b by time in V.
  obtain ⟨V, sub, op, vy⟩ := mem_nhds_iff.mp (inter_mem hy ho)
  have vu : V ⊆ U := sub.trans inter_subset_left
  have gv := good.mono vu
  have tv := t.mono vu
  obtain ⟨b, yb⟩ := (gv.frequent_chron (op.mem_nhds vy)).1.exists
  have tb := PathTheory.temporal_lt_chron yb gv tv
  obtain ⟨K, nk, ck, sk⟩ := exists_mem_nhds_isClosed_subset
    ((yb.eventually_left gv op).and (eventually_ne_nhds ne.symm))
  have ik := mem_interior_iff_mem_nhds.mpr nk
  obtain ⟨a, ha, xa, ay⟩ := c.enter isOpen_interior (fun hx => (sk (interior_subset hx)).2 rfl) ik
  rw [isOpen_interior.frontier_eq] at ha
  have ta := PathTheory.temporal_lt_causal (ay.mono inter_subset_left) good t
    (ne_of_mem_of_not_mem ik ha.2).symm
  obtain ⟨p, hp, m, rfl, rfl⟩ := (sk (closure_minimal interior_subset ck ha.1)).1
  have cont : ContinuousOn τ V := fun _ h => (tv _ h).cdAt.continuousAt.continuousWithinAt
  obtain ⟨s, hs, e⟩ := intermediate_value_Ioo zero_le_one (cont.comp hp.continuousOn m) ⟨ta, tb⟩
  have j := hp.chron_of_lt m hs.1 (Icc_subset_Icc le_rfl hs.2.le)
  exact ⟨p s, (sub j.right_mem).2, e, push.right xa (j.mono vu)⟩

/-- A well-behaved reference geometry where strict signals reach the gate edge. -/
public structure Ready (e : Met) (B : Middle.Base) (g : Met) : Prop where
  tube : Tube e
  kit : ∃ U M, Kit B U g M
  tail : ∃ μ, B.StaticTail μ
  top : ∀ z, B.A z = B.last →
    ∃ x ∈ floorSet e, (ofSlice g).Chron B.hold (tx 0 (invert x)) (tx 1 z)

/-- Stable approximations, assuming enough persistence of the influence at
the floor. -/
public structure Approximates (e : Met) (B : Middle.Base) (g : Met)
    (f : Filter ι) (E G : ι → Met) : Prop extends Ready e B g where
  tubes : ∀ᶠ i in f, Tube (E i)
  lim : TendstoLocallyUniformlyOn E e f eCoords
  kits : ∃ W N, (∀ᶠ i in f, Kit B W (G i) N) ∧ TendstoLocallyUniformlyOn G g f W
  dense : floorSet e ⊆ closure {x | ∀ᶠ i in f, x ∈ floorSet (E i)}

lemma Ready.ok (h : Ready e B g) : B.Ok 1 10 :=
  let ⟨_, _, k⟩ := h.kit
  k.ok

lemma far_mem (ok : B.Ok 1 10) :
    tx B.G x ∈ Far.core B.G B.last ↔ x ≠ 0 ∧ L x ≤ B.last := by
  simp [Far.core, t_eq_L, ok.pos.le]

lemma far_lift (ok : B.Ok 1 10) (h : tx B.G x ∈ Far.core B.G B.last) :
    ∃ z, tx 1 z ∈ B.hold ∧ B.Z z = x := by
  obtain ⟨ne, le⟩ := (far_mem ok).mp h
  obtain ⟨z, hz, rfl⟩ := ok.mark.bij.surjOn ⟨ne, le.trans_lt ok.gap⟩
  exact ⟨z, hold_tx.mpr ⟨⟨zero_le_one, le_rfl⟩, (ok.le_iff hz ok.lo_le).mpr le⟩, rfl⟩

lemma gate_mem (ok : B.Ok 1 10) :
    MapsTo (tx B.G) (gate e B g) (Far.core B.G B.last) := by
  rintro _ ⟨z, hz, rfl⟩
  have le := (hold_tx.mp (reach_hold hz)).2
  have hi := le.trans_lt ok.gap
  exact (far_mem ok).mpr ⟨(ok.mark.bij.mapsTo hi).1, (ok.le_iff hi ok.lo_le).mp le⟩

/-- As gate labels approach the last far time, they subconverge to the
gate edge. No escape to the static end. -/
lemma cap (h : Ready e B g) {z : ι → V 3}
    (hz : ∀ᶠ i in l, tx 1 (z i) ∈ B.hold)
    (t : ∀ m < B.last, ∀ᶠ i in l, m ≤ L (B.Z (z i))) :
    ∃ y, B.A y = B.last ∧ Tendsto z l (𝓝 y) := by
  obtain ⟨_, tail⟩ := h.tail
  obtain ⟨_, _, k⟩ := h.kit
  have ok := k.ok
  obtain ⟨m, hm⟩ := exists_lt B.last
  obtain ⟨a, ha⟩ := label_low ok tail hm
  have cp : ∀ᶠ i in l, tx 1 (z i) ∈ B.hold ∧ a ≤ Far.t (tx 1 (z i)) := by
    filter_upwards [hz, t m hm] with i hi ht
    refine ⟨hi, le_of_not_gt fun hl => ht.not_gt ?_⟩
    simpa using (ha _ hi hl).2
  obtain ⟨p, hp, tp⟩ := grab (k.compact a) cp
  obtain ⟨y, ty, rfl⟩ := extract_tx tp
  have le := (hold_tx.mp hp.1).2
  have hi := le.trans_lt ok.gap
  refine ⟨y, le.antisymm (le_of_not_gt fun lt => ?_), ty⟩
  obtain ⟨s, lo, hs⟩ := exists_between ((ok.lt_iff hi ok.lo_le).mp lt)
  have tz := (ok.mark.cd hi).continuousAt.tendsto.comp ty
  have ev : ∀ᶠ i in l, B.Z (z i) ∈ outside s :=
    tz ((outside_open s).mem_nhds ⟨(ok.mark.bij.mapsTo hi).1, lo⟩)
  obtain ⟨_, h₁, h₂⟩ := ((t s hs).and ev).exists
  exact h₁.not_gt h₂.2

variable {κ : Type} {f' : Filter κ} {a : κ → ι}

public lemma reindex (ta : Tendsto a f' f) (h : TendstoLocallyUniformlyOn G g f U) :
    TendstoLocallyUniformlyOn (G ∘ a) g f' U := by
  intro _ hu _ hp
  obtain ⟨_, hv, ev⟩ := h _ hu _ hp
  exact ⟨_, hv, ta.eventually ev⟩

namespace Approximates
open SmoothBranching.Extensions

variable [Geometry.TubeAPI] (h : Approximates e B g f E G)

include h

lemma pulls_floor' (hl : (l : Filter ι) ≤ f) :
    Pulls l (fun i => floorSet (E i)) (floorSet e) :=
  pulls_floor h.tube (h.tubes.filter_mono hl) (reindex (tendsto_id'.mpr hl) h.lim)

lemma pulls_reach' (hl : (l : Filter ι) ≤ f) :
    Pulls l (fun i => reach (E i) B (G i)) (reach e B g) := by
  obtain ⟨_, _, k⟩ := h.kit
  obtain ⟨_, _, kits, lim⟩ := h.kits
  have ev := kits.filter_mono hl
  obtain ⟨_, ki⟩ := ev.exists
  exact pulls_reach k ev ((reindex (tendsto_id'.mpr hl) lim).mono ki.sub) (h.pulls_floor' hl)

public lemma upper_floor (O : Set (V 3)) (ho : IsOpen O) (sub : floorSet e ⊆ O) :
    ∀ᶠ i in f, floorSet (E i) ⊆ O :=
  upper (fun _ => h.pulls_floor') ho sub

public lemma upper_reach (O : Set (V 4)) (ho : IsOpen O) (sub : reach e B g ⊆ O) :
    ∀ᶠ i in f, reach (E i) B (G i) ⊆ O :=
  upper (fun _ => h.pulls_reach') ho sub

variable [PathTheory]

/-- An endpoint fed by a strict signal from the reference floor
persists (even if the endpoint moves a little within the closed slab). -/
lemma send [f'.NeBot] {q : κ → V 4}
    (ta : Tendsto a f' f)
    (tq : Tendsto q f' (𝓝 p)) (hq : ∀ᶠ i in f', q i ∈ B.hold)
    (hx : x ∈ floorSet e) (j : (ofSlice g).Chron B.hold (tx 0 (invert x)) p) :
    ∀ᶠ i in f', q i ∈ reach (E (a i)) B (G (a i)) := by
  obtain ⟨U, _, k⟩ := h.kit
  obtain ⟨_, _, kits, lim⟩ := h.kits
  have ev := ta.eventually kits
  have near : {y | (ofSlice g).Chron U (tx 0 (invert y)) p} ∈ 𝓝 x :=
    ((continuous_const.tx contDiff_invert.continuous).tendsto x)
      ((j.mono k.sub).eventually_left k.good k.openU)
  obtain ⟨y, jy, hy⟩ := mem_closure_iff_nhds.mp (h.dense hx) _ near
  have hp := j.right_mem
  have fy : tx 0 (invert y) ∈ B.hold :=
    ⟨by simp, k.low (Chron.causal jy k.good) hp.2⟩
  have sent := k.send ev (reindex ta lim) tendsto_const_nhds (.of_forall fun _ => fy)
    tq hq (k.catchPath fy hp jy)
  have floor : ∀ᶠ i in f', y ∈ floorSet (E (a i)) := ta hy
  filter_upwards [ev, sent, floor] with i ki ji yi
  exact ⟨y, yi, ji.causal (ki.good.mono ki.sub)⟩

/-- As gate labels approach the edge along the approximating family, the
gate is eventually painted. -/
lemma late :
    ∀ᶠ i in f ×ˢ 𝓝 B.last, ∀ z, tx 1 z ∈ B.hold → i.2 ≤ L (B.Z z) →
      tx 1 z ∈ reach (E i.1) B (G i.1) := by
  refine mem_iff_ultrafilter.mpr fun l hl => ?_
  have ta := tendsto_fst.mono_left hl
  have ts := tendsto_snd.mono_left hl
  change ∀ᶠ i : ι × ℝ in l, ∀ z, tx 1 z ∈ B.hold → i.2 ≤ L (B.Z z) →
    tx 1 z ∈ reach (E i.1) B (G i.1)
  refine all_x fun z => assuming fun hz => assuming fun ht => ?_
  have late : ∀ m < B.last, ∀ᶠ i in l, m ≤ L (B.Z (z i)) := fun m hm => by
    filter_upwards [ht, ts.eventually (le_mem_nhds hm)] with i hi hm
    exact hm.trans hi
  obtain ⟨y, eq, ty⟩ := cap h.toReady hz late
  obtain ⟨x, hx, j⟩ := h.top y eq
  exact h.send ta (limit_tx _ ty) hz hx j

public lemma valid :
    ∀ᶠ i in f, Cut.Gate.Valid B.G B.last (gate (E i) B (G i)) := by
  obtain ⟨_, _, kits, -⟩ := h.kits
  filter_upwards [kits, h.tubes, h.late.curry] with i k t late
  refine ⟨gate_mem k.ok, gate_cp t k, ?_⟩
  obtain ⟨s, lt, hs⟩ := ((frequently_lt_nhds _).and_eventually late).exists
  refine ⟨s, lt, fun z hz htime => ?_⟩
  obtain ⟨y, hy, rfl⟩ := far_lift k.ok hz
  rw [t_eq_L, sp_tx] at htime
  exact ⟨y, hs _ hy htime, rfl⟩

public lemma converges [f.NeBot] [PushAPI] :
    Cut.Gate.Converges B.G B.last f (fun i => gate (E i) B (G i)) (gate e B g) where
  upper _ := upper (fun _ hl => pulls_gate h.ok (h.pulls_reach' hl))
  lower := by
    rintro _ ⟨z, ⟨x, hx, c⟩, rfl⟩ ht O ho
    rw [t_eq_L, sp_tx] at ht
    obtain ⟨_, _, k⟩ := h.kit
    have ok := k.ok
    have hi := (hold_tx.mp c.right_mem).2.trans_lt ok.gap
    have lt := (ok.lt_iff hi ok.lo_le).mpr ht
    -- Below the edge time: the given label need not be fed strictly.
    -- A small perturbation on the gate slice makes the path strict
    -- while staying on the allowed side of the exit boundary.
    have n : {p | B.A (sp p) < B.last ∧ B.Z (sp p) ∈ O} ∈ 𝓝 (tx 1 z) := by
      have s := continuous_sp.tendsto (tx 1 z)
      rw [sp_tx] at s
      exact s (inter_mem ((ok.region_open _).mem_nhds lt)
        ((ok.mark.cd hi).continuousAt ho))
    have ne : tx 0 (invert x) ≠ tx 1 z := fun eq => by
      simpa using congrArg (fun p => p 0) eq
    obtain ⟨p, hp, eq, j⟩ := slice_chron k.good k.regular.pushUp k.clock
      (c.mono k.sub) ne (k.openU.mem_nhds (k.sub c.right_mem)) n
    have e1 : p 0 = 1 := by simpa using eq
    have mem : p ∈ B.hold := ⟨by simp [e1], hp.1.le⟩
    have ev := h.send tendsto_id tendsto_const_nhds (.of_forall fun _ => mem) hx
      (k.catchPath c.left_mem mem j)
    have txp : tx 1 (sp p) = p := by rw [← e1, tx_sp]
    filter_upwards [ev] with i hi
    exact ⟨_, ⟨sp p, show tx 1 (sp p) ∈ _ by rwa [txp], rfl⟩, hp.2⟩

end Approximates

public lemma Ready.valid [Geometry.TubeAPI] [PathTheory] (h : Ready e B g) :
    Cut.Gate.Valid B.G B.last (gate e B g) := by
  obtain ⟨_, _, k⟩ := h.kit
  have c : Approximates e B g (pure ()) (fun _ => e) (fun _ => g) := {
    toReady := h
    tubes := .of_forall fun _ => h.tube
    lim := still
    kits := ⟨_, _, .of_forall fun _ => k, still⟩
    dense := fun _ hx => subset_closure (show ∀ᶠ _ in pure (), _ from .of_forall fun _ => hx) }
  exact eventually_pure.mp c.valid

public lemma Ready.compact [Geometry.TubeAPI] (h : Ready e B g) :
    IsCompact (reach e B g) :=
  let ⟨_, _, k⟩ := h.kit
  reach_cp (floor_cp h.tube) k

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Paint.compactAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint
