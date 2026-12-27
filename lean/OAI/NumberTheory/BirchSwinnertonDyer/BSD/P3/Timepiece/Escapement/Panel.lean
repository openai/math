module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Readout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Fold

/-! Positions on a seat ray. -/

/-!
### Stamps

Synchronizing the stamps under a time rotation. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
namespace BSD.P3.Timepiece.Escapement
open Filter _root_.MeasureTheory MeasureTheory Set
open scoped Topology
open P2 Phase Track

variable {p : Nat.Primes}

/-- Rotation does not change the relative cost. -/
lemma dial_fold (s : Seam) (α : ℝ) (r q : Phase p) :
    foldAt s (dial α • r) (dial α • q) = foldAt s r q := by
  obtain ⟨x, _, rfl⟩ := exists_of_mem q 0
  obtain ⟨y, _, rfl⟩ := exists_of_mem r 0
  have e (c) : dial α * x * c / (dial α * y) = x * c / y := by
    rw [mul_assoc, dial_mul_comm, dial_mul_comm]
    simp [div_eq_mul_inv, mul_assoc]
  rw [smul_of, smul_of, foldAt_of, foldAt_of, fold_of, fold_of]
  simp_rw [e]

variable {f : Duration p} {b : ℝ}

/-- A coarse stamp works with a little slack for any sufficiently
fine block, if their reading phases overlap after rotation. Recall
that tracking does not require a strict subordination, just a cap
estimate. -/
lemma slack {m} {A : PhaseBlock p m} {ε : ℝ} {z : Stamp} (hε : 0 < ε)
    (h : Close b A f z (ε/2)) (α : ℝ) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∀ r ∈ B.phases, dial α • r ∈ A.phases →
      Close b B (wetRot α f) z ε := by
  obtain ⟨g, gc, gi, cg⟩ := h.cap
  let F : C(Phase p × Phase p, ℝ) := ⟨_, continuous_foldAt z.2.val.smooth.continuous
    h.compact.hasCompactSupport⟩
  have fc := F.curry.continuous
  filter_upwards [PhaseBlock.eventually_small (fun t => F.curry ⁻¹' Metric.ball (F.curry t) (ε/4))
    (fun t => fc.continuousAt (Metric.ball_mem_nhds _ (by positivity)))] with n hn B r rb ra
  let g' := fun q => g (dial α • q)
  have gc' : Continuous g' := gc.comp (by fun_prop)
  refine { (h.mono (half_le_self hε.le)) with
    mass_eq := h.mass_eq.trans (mass_wetRot ..).symm
    cap := ⟨fun q => g' q + ε/2, gc'.add continuous_const, ?_, ?_⟩ }
  · have gi' : (∫ q, |g' q - wetRot α f q|) ≤ ε/2 := by
      have k := dial_pres p α
      refine le_trans (le_of_eq ?_) gi
      conv_rhs =>
        rw (occs := .pos [1]) [← k.map_eq]
        rw [integral_map k.measurable.aemeasurable
          (by rw [k.map_eq]; exact (cap_integrable _ gc).aestronglyMeasurable)]
      apply integral_congr_ae
      filter_upwards [wetRot_ae α f] with q hq using congrArg (fun x => |g' q - x|) hq
    calc
      _ ≤ ∫ q, |g' q - wetRot α f q| + ε/2 :=
        integral_mono (cap_integrable _ (gc'.add continuous_const))
          ((cap_integrable _ gc').add (integrable_const _))
          (fun q => by
            rw [Pi.add_apply, add_sub_right_comm]
            simpa [abs_of_pos (half_pos hε)] using abs_add_le (g' q - wetRot α f q) (ε/2))
      _ ≤ ε := by rw [integral_add (cap_integrable _ gc') (integrable_const _)]; simp; linarith
  · obtain ⟨t, ht⟩ := hn B
    intro r' hr' q
    have c := cg _ ra (dial α • q)
    rw [dial_fold, place_dial_smul] at c
    have d : dist (F.curry r' q) (F.curry r q) < ε/2 :=
      calc
        _ ≤ dist (F.curry r') (F.curry r) := ContinuousMap.dist_apply_le_dist q
        _ ≤ _ := dist_triangle_right _ _ (F.curry t)
        _ < ε/4 + ε/4 := add_lt_add (ht hr') (ht rb)
        _ = ε/2 := by ring
    change dist (foldAt z.2.val r' q) (foldAt z.2.val r q) < _ at d
    rw [Real.dist_eq, abs_lt] at d
    unfold g'
    linarith only [d.2, c]

/-- Blocks synchronizing on times α (source), β (typically 0, relative),
and a common place. -/
@[expose] def Coupled (α β : ℝ) {n} (A B : PhaseBlock p n) : Prop :=
  ∃ w, (α, w) ∈ A.event ∧ (β, w) ∈ B.event

variable {n : ℕ} {α β : ℝ} {A A' B : PhaseBlock p n}

lemma Coupled.unique (h : Coupled α β A B) (h' : Coupled α β A' B) : A = A' := by
  obtain ⟨w, ⟨ha, pc⟩, _, pc'⟩ := h
  obtain ⟨w', ⟨ha', pd⟩, _, pd'⟩ := h'
  change PhaseBlock.pcode n w = A.pc at pc
  change PhaseBlock.pcode n w' = A'.pc at pd
  exact PhaseBlock.ext (ha.2.symm.trans ha'.2)
    ((pc.symm.trans pc').trans (pd.symm.trans pd').symm)

lemma Coupled.hit (h : Coupled α β A B) :
    ∃ r ∈ B.phases, dial (α - β) • r ∈ A.phases := by
  obtain ⟨w, a, b⟩ := h
  refine ⟨_, PhaseBlock.read_mem b, ?_⟩
  have e : dial (α - β) • Phase.read (β, w) = Phase.read (α, w) := by
    rw [Phase.read, Phase.read, smul_of]
    exact congrArg _ (by ext <;> simp)
  rw [e]
  exact PhaseBlock.read_mem a

lemma sync (b : ℝ) (hf : 0 ≤ f) (α β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ X Y : PhaseBlock p n → Stamp,
      (∀ A, Close b A f (X A) ε) ∧
      (∀ B, Close b B (wetRot (α - β) f) (Y B) ε) ∧
      ∀ A B, Coupled α β A B → X A = Y B := by
  obtain ⟨x, hx⟩ := exists_follows b hf
  obtain ⟨y, hy⟩ := exists_follows b (map_nonneg (wetRot (α - β)) hf)
  obtain ⟨k, xk, yk⟩ := ((hx _ (half_pos hε)).and (hy _ hε)).exists
  filter_upwards [eventually_ge_atTop k.2, eventually_all.mpr
    (fun A => slack hε (xk A) (α - β))] with n h slack_n
  have pair (B : PhaseBlock p n) :
      ∃ z, Close b B (wetRot (α - β) f) z ε ∧
        ∀ A, Coupled α β A B → x k (A.lower h) = z := by
    by_cases ra : ∃ A, Coupled α β A B
    · obtain ⟨A, ab⟩ := ra
      obtain ⟨r, hr, ha⟩ := ab.hit
      refine ⟨_, slack_n _ B r hr (A.phases_lower h ha), ?_⟩
      intro A' ab'
      rw [ab'.unique ab]
    exact ⟨_, (yk (B.lower h)).raise, fun A ab => (ra ⟨A, ab⟩).elim⟩
  choose Y Yc Yp using pair
  exact ⟨_, Y, fun A => ((xk (A.lower h)).mono (half_le_self hε.le)).raise,
    Yc, fun A B => Yp B A⟩

end BSD.P3.Timepiece.Escapement

end

/-!
### Screen

Convergence and covariance of the limiting kernels K on a measured screen. -/

public noncomputable section
namespace BSD.P3.Timepiece.Escapement
open Filter
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track Track.Screen
open scoped Cut Topology

variable {p : Nat.Primes} {I : Type} [Finite I]
variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable (F G : Screen p I C)
variable {D : Root I}

private lemma tiny {ε : ℝ} (h : ε > 0) (c d : ℝ) :
    ∃ δ > 0, δ ≤ 1 ∧ δ * c < ε ∧ δ * d < ε := by
  have k (a : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * a < ε :=
    (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (by simpa))
  exact (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds zero_lt_one)).and ((k c).and (k d)))).exists

section Turn

variable (α β : ℝ) (u : F.V ⟶ G.V)
    (couple : ∀ (D) (n) (A B : PhaseBlock p n), ¬ Coupled α β A B →
      (F.read D n).e A ≫ u.app D ≫ (G.read D n).e B = 0)

include couple

omit [Length C] in
private lemma turn_mix [F.Shuttle] {n} (X Y : PhaseBlock p n → Cut (Root I))
    (on : ∀ A B, Coupled α β A B → X A = Y B) :
    (F.mix D X).push (u.app D) ≤ G.mix D Y := by
  conv_lhs => rw [mix, Partition.blend, Subobject.push_finset_sup]
  refine Finset.sup_le fun A _ => (G.read D n).le_of_parts fun B => ?_
  by_cases c : Coupled α β A B
  · refine le_trans ?_ (G.slice_le_mix D Y B)
    apply (G.read D n).part_mono
    refine le_trans (Subobject.push_mono (u.app D) (F.dec_stable _ _ _ A)) ?_
    rw [on A B c, dec, ← Subobject.image_comp, down, inc, u.naturality]
    exact imageSubobject_comp_le _ _
  · rw [Partition.part, Partition.part, ← Subobject.push_comp, ← Subobject.push_comp,
      couple D _ A B c, Subobject.push_zero]
    exact bot_le

/-- An operator across screens, supported only between coupled blocks,
respects K with this time rotation. -/
lemma turn_kernel [F.Laced] [G.Laced] (b : F.b = G.b) {q q' : Cut (Fine p I)}
    (e : q'.val = twistRot (α - β) q.val) :
    (F.K D q).push (u.app D) ≤ G.K D q' := by
  have et : trunk q' = trunk q := Subtype.ext (by simp [e]; rfl)
  let S : Set (Subobject _ × Subobject _) := {p | p.1.push (u.app D) ≤ p.2}
  have c : IsClosed S := isClosed_le ((continuous_push _).comp continuous_fst) continuous_snd
  change (F.K D q, G.K D q') ∈ S
  refine c.closure_subset (Metric.mem_closure_iff.mpr ?_)
  intro ε hε
  obtain ⟨a, ha⟩ := F.near D q
  obtain ⟨a', ha'⟩ := G.near D q'
  obtain ⟨δ, hδ, δ1, lt, lt'⟩ := tiny hε a a'
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i =>
    sync F.b (frond i q).property α β hδ).exists
  choose X Y xc yc xy using hn
  have rot (i : I) : (frond i q').val = wetRot (α - β) (frond i q).val := by simp [e]
  have r := (ha hδ δ1 X xc).trans_lt lt
  have s := (ha' hδ δ1 Y (by simpa only [rot, ← b])).trans_lt lt'
  refine ⟨(_, _), ?_, (Prod.dist_eq ..).trans_lt (max_lt r s)⟩
  apply turn_mix F G α β u couple
  intro A B c
  simp only [et, fun i => xy i A B c]

end Turn

variable (rd : ℕ → ∀ D n, Partition (F.V.obj D) (PhaseBlock p n))

lemma stable_kernel (q : Cut (Fine p I)) (near : ∃ c, F.Near D q c ∧
    ∀ k, (F.reset (rd k)).Near D q c)
    (lim : ∀ n, ∀ᶠ k in atTop, ∀ A, (rd k D n).e A = (F.read D n).e A) :
    Tendsto (fun k => (F.reset (rd k)).K D q) atTop (𝓝 (F.K D q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, base, hr⟩ := near
  obtain ⟨δ, hδ, δ1, lt, -⟩ := tiny (half_pos hε) c c
  choose x hx using fun i => exists_follows F.b (frond i q).property
  obtain ⟨⟨d, n⟩, hn⟩ := (eventually_all.mpr fun i => hx i _ hδ).exists
  filter_upwards [lim n] with k hk
  have eq (X : PhaseBlock p n → Cut (Root I)) :
      (F.reset (rd k)).mix D X = F.mix D X := by
    unfold mix Partition.blend Partition.part
    exact Finset.sup_congr rfl fun A _ => congrArg (fun e => Subobject.push e _) (hk A)
  let X i := x i (d, n)
  have l := add_lt_add ((hr k hδ δ1 X hn).trans_lt lt) ((base hδ δ1 X hn).trans_lt lt)
  rw [eq, add_halves] at l
  exact (dist_triangle_right ..).trans_lt l

end BSD.P3.Timepiece.Escapement

end

/-!
### Panel

The relative and absolute kernels in concrete panels. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

open Track Filter TopologicalSpace
open scoped Topology Cut RootOrder

namespace Window

variable (R : Realization) [R.World] {I : Type} [Finite I] [LinearOrder I]
variable (p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I))

local notation "F" => film R p p n B
local notation "P" => poolTest R p n B

/-- Screen at mode s, resetting notation so that V is syntactically independent. -/
abbrev screen (s : SeatMode p) :=
  (plate R p p n B .absolute).E.reset (plate R p p n B s).E.read

instance (s : SeatMode p) : (screen R p n B s).Valid :=
  inferInstanceAs (plate R p p n B s).E.Valid

abbrev ray := (screen R p n B .absolute).V

local notation "S" => screen R p n B
local notation "V" => ray R p n B
local notation "D" => Daylight.dial R p p n B

attribute [local irreducible] QSlot

def record : End F →+* End V where
  toFun a := {
    app x := ObjectProperty.homMk ((P).map (a.app x))
    naturality _ _ h := ObjectProperty.hom_ext _ (((P).map_comp ..).symm.trans
      ((congrArg (P).map (a.naturality h)).trans ((P).map_comp ..))) }
  map_mul' _ _ := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ ((P).map_comp ..))
  map_one' := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ ((P).map_id ..))
  map_add' _ _ := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ ((P).map_add ..))
  map_zero' := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ ((P).map_zero ..))

def sun : Events ℝ (End V) :=
  (Daylight.time R p p n B).map (record R p n B)

def place (U : Clopens (PhasePlace p)) : End V :=
  record R p n B (Daylight.place R p p n B U)

local notation "e" => sun R p n B
local notation "p!" => place R p n B

/-- Purely from the two increases on the measured ray. -/
theorem place_spec (U : Clopens (PhasePlace p)) (x : Root I) :
    QSlot.SplitsAlong (QSlot.inc V (Daylight.w R.b U) x)
      (QSlot.inc V (Daylight.w R.b Uᶜ) x) ((p! U).app x) := by
  have h := ((Daylight.tint R p p n B U).splits x).map P
  obtain ⟨h₁, h₂, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  exact ⟨ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂,
    ⟨ObjectProperty.homMk u, ObjectProperty.hom_ext _ hu⟩,
    ⟨ObjectProperty.homMk v, ObjectProperty.hom_ext _ hv⟩⟩

theorem place_central (U : Clopens (PhasePlace p)) (u : End V) :
    Commute (p! U) u :=
  NatTrans.ext (funext fun x =>
    have h := place_spec R p n B U x
    (h.commute h ⟨_, u.naturality _⟩ ⟨_, u.naturality _⟩).symm)

variable {l : ℕ}

theorem read (s : SeatMode p) (x) (A : PhaseBlock p l) :
    ((S s).read x l).e A =
      ((e) (s.time ⁻¹' A.times) * p! A.places).app x := by
  have h : ((ribbon R p p n B s).read x l).e A = ((D s).event A).app x :=
    by rw [ribbon_eq]; rfl
  unfold place sun
  rw [Events.map_apply, ← map_mul, ← Daylight.event_eq]
  exact ObjectProperty.hom_ext _ (congrArg (P).map h)

open Classical in
theorem read_relative (x) (A : PhaseBlock p l) :
    ((S .relative).read x l).e A =
      if 0 ∈ A.times then (p! A.places).app x else 0 := by
  rw [read]
  change ((e) ((fun _ => 0) ⁻¹' A.times) * _).app x = _
  split <;> simp_all [Set.preimage]

theorem range : (e) (Set.Ico 0 (Phase.period p)) = 1 := by
  rw [sun, Events.map_apply, Daylight.time_range, map_one]

theorem read_sketch (k) (h : l ≤ k) (x) (A : PhaseBlock p l) :
    ((S (sketch p k)).read x l).e A = ((S .absolute).read x l).e A := by
  rw [read, read]
  have a (s : SeatMode p) : (e) (s.time ⁻¹' A.times) =
      (e) (Set.Ico 0 (Phase.period p) ∩ (s.time ⁻¹' A.times)) := by
    rw [(e).inter measurableSet_Ico (s.measurable A.measurableSet_times), range, one_mul]
  rw [a, a .absolute]
  congr 3
  ext t
  apply and_congr_right fun h' => ?_
  change scanTime p k t ∈ A.times ↔ t ∈ A.times
  simp only [PhaseBlock.times, Set.mem_inter_iff, _root_.Set.mem_ofPred_eq, h', scanTime_mem,
    scanTime_code p k h t h']

/-- An extent on which a display is constant. -/
def Still (s : SeatMode p) (α : ℝ) (E : Set ℝ) : Prop :=
  ∀ x ∈ E, x ∈ Set.Ico 0 (Phase.period p) → s.time x = α

private lemma couples {s t : SeatMode p} {α β : ℝ} {E : Set ℝ}
    (hs : Still p s α E) (ht : Still p t β E) (x) (A B' : PhaseBlock p l)
    (no : ¬ Coupled α β A B') :
    ((S s).read x l).e A ≫ ((e) E).app x ≫ ((S t).read x l).e B' = 0 := by
  rw [read, read]
  suffices
    (e) (t.time ⁻¹' B'.times) * p! B'.places * (e) E *
      ((e) (s.time ⁻¹' A.times) * p! A.places) = 0 from
    congrArg (fun f : End V => f.app x) this
  by_cases hm : MeasurableSet E
  swap
  · simp [hm]
  have a := t.measurable B'.measurableSet_times
  have b := s.measurable A.measurableSet_times
  rw [mul_assoc _ _ ((e) E), (place_central ..).eq, ← mul_assoc _ ((e) E),
    (place_central ..).mul_mul_mul_comm, ← (e).inter a hm, ← (e).inter (a.inter hm) b,
    ← one_mul ((e) _), ← range R p n B, ← (e).inter measurableSet_Ico ((a.inter hm).inter b)]
  let c := (D s).map (record R p n B)
  rw [show p! B'.places * p! A.places = _ from (c.meet ..).symm]
  generalize h : (_ : Set ℝ) ∩ _ = X
  rcases Set.eq_empty_or_nonempty X with rfl | ⟨u, hu⟩
  · simp
  obtain ⟨wu, ⟨ut, ue⟩, us⟩ := h.symm ▸ hu
  have k : B'.places ⊓ A.places = ⊥ :=
    le_bot_iff.mp fun w ww => (no ⟨w, ⟨by rw [← hs _ ue wu]; exact us, ww.2⟩,
      ⟨by rw [← ht _ ue wu]; exact ut, ww.1⟩⟩).elim
  rw [k, c.bot, mul_zero]

variable {x : Root I} {q q' : Cut (Fine p I)}

theorem turn {s t : SeatMode p} {α β : ℝ} {E : Set ℝ}
    (hs : Still p s α E) (ht : Still p t β E)
    (rot : q'.val = twistRot (α - β) q.val) :
    ((S s).K x q).push (((e) E).app x) ≤ (S t).K x q' :=
  turn_kernel (S s) (S t) α β ((e) E) (fun x _ => couples R p n B hs ht x) rfl rot

theorem converge :
    Tendsto (fun k => (S (sketch p k)).K x q) atTop (𝓝 ((S .absolute).K x q)) := by
  let rd k := (S (sketch p k)).read
  obtain ⟨c, h⟩ : ∃ c, ∀ s, (S s).Near x q c := by
    obtain ⟨c, h⟩ := (plays R (p.val ^ n) p B).near x q
    exact ⟨c, fun s => h (ribbon R p p n B s)⟩
  exact stable_kernel (S .absolute) rd q ⟨c, h _, fun k => h (sketch p k)⟩
    (fun l => (eventually_ge_atTop l).mono fun k hk => read_sketch R p n B k hk x)

theorem preserve_relative (u : End V) :
    ((S .relative).K x q).push (u.app x) ≤ (S .relative).K x q := by
  refine (S .relative).sends_K _ (fun _ _ => ⟨_, u.naturality _⟩) ?_
  intro l A
  rw [read_relative]
  split
  · exact congrArg (fun v : End V => v.app x) (place_central R p n B _ u).eq.symm
  · rw [zero_comp, comp_zero]

open scoped RankMetric ERankMetric

theorem sun_countable (x : Root I) {s : ℕ → Set ℝ}
    (hs : ∀ k, MeasurableSet (s k)) (hm : Monotone s) :
    Tendsto (fun k => ((e) (s k)).app x) atTop (𝓝 (((e) (⋃ k, s k)).app x)) := by
  apply LengthInf.isometry_hom.isUniformInducing.isInducing.tendsto_nhds_iff.mpr
  have h := R.broadcast p n B none rfl
  let := TowerEnd.rank P (Daylight.X R p n B) [window p none 1]
  rw [sun, Daylight.time_hit]
  exact ((h.setting.continuous_probe (R.window_regular p (p.val ^ n) B none _)
    (Daylight.seatLive R p p n B) x).tendsto _).comp (h.countable hs hm)

end Window

end BSD.P3.Timepiece.Escapement

end

end OAI.NumberTheory.BirchSwinnertonDyer
