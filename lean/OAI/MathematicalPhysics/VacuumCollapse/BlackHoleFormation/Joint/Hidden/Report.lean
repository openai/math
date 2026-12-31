module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Arrangement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Metrizable.Urysohn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureRide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureComparison

/-!
# Binding and publishing

Proof of `ReportAPI`. The reference attachment now contains all desired sites.
For either experiment:

* cut into scenes at the crossing points of interest,
* take independent local solutions,
* bind these into one diverse family of maximal editions
  (arrangement calculus; transfinite thinning),
* verify crossings, readings, ability to distinguish.

See `free` for prescriptions and the last part of `reportAPI` for samples.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff

open SmoothBranching.Future SmoothBranching.Lor Cardinal
open scoped Matrix

variable {X : Mission} {ι α : Type}

/-! ## Cutting into scenes -/

lemma Probe.base_mem (p : Probe) (vx : X.Valid) : (p.velocity X).base ∈ X.U :=
  vx.toDev.mem _

namespace Attachment

/-- Piece used as a smooth futures input. -/
def scene (A : Attachment X) (s : Dir) (P : Set X.M) : Scene :=
  ⟨X.M, X.U, P, A.horizon s ∩ P, s.orient A.g, 0⟩

structure Cut (A : Attachment X) (P : Set X.M) : Prop where
  isOpen : IsOpen P
  sub : X.U ⊆ P
  inc : P ⊆ A.D

variable {A : Attachment X} {P : Set X.M} {p : Probe}

namespace Valid
variable (va : A.Valid)
include va

lemma mat : EqOn A.g.mat X.g.mat X.U := fun _ hx => congrArg Cone.g (va.agree hx)

variable (vx : X.Valid)
include vx

lemma rest {v} (hv : Rest X.g (p.velocity X) v) :
    Rest (p.s.orient A.g) (p.velocity X) v := by
  rw [Rest, orient_mat, va.mat (p.base_mem vx)]
  exact hv

lemma tetrad {b} (hb : Tetrad X.g (p.velocity X) b) :
    Tetrad (p.s.orient A.g) (p.velocity X) b := by
  rw [Tetrad, orient_mat, va.mat (p.base_mem vx)]
  exact hb

lemma ctx (s : Dir) : (s.orient A.g).ObserverCtx A.D X.U X.σ :=
  ⟨(initial_slice vx s).congr ((s.agree va.agree).mono vx.cauchy.subset), (va.regular s).two,
    vx.isOpen, vx.cauchy.subset, va.proper.subset⟩

lemma launch (p : Probe) : (p.s.orient A.g).launch X.σ p.l = p.velocity X :=
  launch_congr (p.s.agree va.agree (vx.toDev.mem _))

lemma pos (p : Probe) :
    (p.s.orient A.g).pos A.D ((p.s.orient A.g).launch X.σ p.l) (p.T X) = A.landing p :=
  congrArg₂ _ (va.launch vx p) rfl

lemma atH (hc : A.Cross p) : A.landing p ∈ A.horizon p.s :=
  va.pos vx p ▸ hc.atH

lemma landing_mem (hc : A.Cross p) : A.landing p ∈ A.D :=
  (va.atH vx hc).1.1

lemma transfer [ObserverAPI] {B : Attachment X} (vb : B.Valid)
    (hc : A.Cross p) (h : A.landing p ∈ B.horizon p.s) :
    B.landing p = A.landing p ∧ B.Cross p := by
  obtain ⟨c, e, -⟩ := Lor.Cross.transfer hc (va.ctx vx _) (vb.ctx vx p.s).regular
    vb.proper.subset (p.s.agree (vb.agree.trans va.agree.symm))
    ((va.pos vx p).symm ▸ h.1.1)
  have em := (congrArg Tangent.base (e _ ⟨hc.pos.le, le_rfl⟩)).trans (va.pos vx p)
  exact ⟨(vb.pos vx p).symm.trans em,
    c.pos, c.lives, c.before, c.outside, (congrArg (· ∈ B.horizon p.s) em).mpr h⟩

end Valid

namespace Cut
variable (k : A.Cut P) (vx : X.Valid) (va : A.Valid)
include k vx va

lemma good [LimitAPI] (w : KretschWitness X) (s : Dir) : (A.scene s P).Good where
  isOpen := vx.isOpen
  subset := k.sub
  horizon := inter_subset_right
  connected := vx.connected
  panels := by
    refine panels_local fun x hx => ⟨_, _, va.panels s, ?_⟩
    filter_upwards [k.isOpen.mem_nhds hx.2] with y hy
    exact ⟨rfl, fun h => h.1, fun h => ⟨h, hy⟩⟩
  einstein := (s.vacuum va.vacuum).einstein.mono k.isOpen k.inc
  strong := s.strong (va.strong.mono k.inc)
  witness := by
    obtain ⟨x, hx, ne⟩ := w
    have e := va.mat.eventuallyEq_of_mem (vx.isOpen.mem_nhds hx)
    have eq : A.g.kretsch x = X.g.kretsch x := by
      unfold kretsch
      rw [X.M.riemann_congr e, e.eq_of_nhds]
    refine ⟨x, hx, eq.trans_ne ?_⟩
    simpa [scene] using ne

lemma crossing [ObserverAPI] (hc : A.Cross p) (hx : A.landing p ∈ P) :
    (A.scene p.s P).Cross (p.velocity X) (p.T X) ∧
      (p.s.orient A.g).pos P (p.velocity X) (p.T X) = A.landing p := by
  obtain ⟨c, e, -⟩ := Lor.Cross.transfer hc (va.ctx vx _)
    ((va.regular p.s).two.mono k.isOpen k.inc) k.sub (eqOn_refl ..)
    ((va.pos vx p).symm ▸ hx)
  have em := (congrArg Tangent.base (e _ ⟨hc.pos.le, le_rfl⟩)).trans (va.pos vx p)
  rw [← va.launch vx]
  exact ⟨⟨(va.ctx vx _).unit _, c.pos, c.lives, c.before, c.atH, (congrArg (· ∈ P) em).mpr hx⟩, em⟩

end Cut

end Attachment

variable {A : Attachment X}

/-- Cut apart a discrete family of points. -/
lemma separate (vx : X.Valid) (va : A.Valid)
    (z : ι → X.M) (hz : ∀ i, z i ∈ A.D)
    (sep : ∀ i, ∀ᶠ x in 𝓝 (z i), ∀ j, z j = x → j = i) :
    ∃ P : ι → Set X.M, (∀ i, A.Cut (P i)) ∧ (∀ i, z i ∈ P i) ∧
      Pairwise fun i j => P i ∩ P j ⊆ X.U := by
  let := TopologicalSpace.metrizableSpaceMetric X.M
  choose r hr sub using fun i => Metric.mem_nhds_iff.mp (sep i)
  have bound {i j} (ne : i ≠ j) : r j ≤ dist (z i) (z j) :=
    le_of_not_gt fun h => ne (sub j h i rfl)
  let B i := Metric.ball (z i) (r i / 2)
  have half_le_half {a b : ℝ} (h : a ≤ b) : a / 2 ≤ b / 2 :=
    div_le_div_of_nonneg_right h zero_le_two
  have dis {i j} (ne : i ≠ j) : Disjoint (B i) (B j) :=
    Metric.ball_disjoint_ball (by
      rw [← add_halves (dist (z i) (z j))]
      exact add_le_add (half_le_half ((bound ne.symm).trans_eq (dist_comm ..)))
        (half_le_half (bound ne)))
  refine ⟨fun i => X.U ∪ (A.D ∩ B i),
    fun i => ⟨vx.isOpen.union (va.vacuum.isOpen.inter Metric.isOpen_ball), subset_union_left,
      union_subset va.proper.subset inter_subset_left⟩,
    fun i => .inr ⟨hz i, Metric.mem_ball_self (half_pos (hr i))⟩, ?_⟩
  rintro i j ne x ⟨a|a,b⟩
  · exact a
  exact b.resolve_right fun h => disjoint_left.mp (dis ne) a.2 h.2

/-- The reference readings (hence ball centres) are unchanged on shrinking,
as long as we still live. -/
lemma observe_eq [GeoAPI] [ConnectAPI] [ParallelAPI]
    {N : Mfd 4} {g : Lor N} {U W : Set N} {p t}
    (hg : g.Regular ∞ W) (ho : IsOpen U) (sub : U ⊆ W) (ht : g.Lives U p t) (m b) :
    observe m ⟨N, g, W⟩ p b t = observe m ⟨N, g, U⟩ p b t := by
  obtain ⟨-, e, e'⟩ := ht.include (hg.mono ho sub) hg (eqOn_refl ..) sub
  dsimp only [observe, pos]
  rw [e, e']

/-! ## Persistence of a measurement window -/

section
variable {s : Dir} {P : Set X.M}

/-- F's member k appears as a subregion of the first attachment,
with the attached panel part of the genuine horizon. This suffices
to carry observations, by `Incorporates.slot`. -/
structure Incorporates (e : Edition X) (F : Family (A.scene s P) α) (k : α) : Prop where
  iso : (F.region k).IsoEmb (e.first.world s) ∞ id
  horizon : F.face ⊆ e.first.horizon s

lemma Incorporates.enlarge {e : Edition X} {F : Family (A.scene s P) α} {k}
    (h : Incorporates e F k) (ve : e.Valid) :
    (F.region k).IsoEmb (e.oriented s) ∞ e.mark :=
  (s.iso ve.iso).comp h.iso

lemma agree_crossing [GeoCore] {N : Mfd 4} {g g' : Lor N} {M : Set N} {v T δ}
    {Y : Region} {f q} (c : Crossing g M v T δ Y f q) (ho : IsOpen M)
    (h : EqOn g.mat g'.mat M) :
    Crossing g' M v T δ Y f q where
  lives := c.lives
  unit := c.unit
  before := flow_congr ho h ▸ c.before
  exit := c.exit
  panel := c.panel
  after := c.after
  axis := c.axis
  through := c.through

-- Simplify a retained window under an identity embedding.

lemma via_id {S : Scene} {α : Type} {F : Family S α} {p T δ k g D}
    (r : Retains F p T δ k ⟨S.N, g, D⟩ id) :
    Crossing S.g S.M p T δ ⟨S.N, g, D⟩ id p ∧
    (∀ v, EqOn (tide (F.region k) p v) (tide ⟨S.N, g, D⟩ p v) (Icc 0 (T + δ))) ∧
    (∀ m b, Tetrad S.g p b →
      EqOn (observe m (F.region k) p b) (observe m ⟨S.N, g, D⟩ p b) (Icc 0 (T + δ))) := by
  refine ⟨?_, fun v t ht => ?_, fun m b hb t ht => ?_⟩
  · simpa only [SmoothBranching.tangentMap_id, id_eq] using r.crossing
  · simpa only [SmoothBranching.tangentMap_id, id_eq, jac_id, Matrix.one_mulVec] using (r.tide_eq v t ht).symm
  · simpa only [SmoothBranching.tangentMap_id, id_eq, jac_id, one_mul] using (r.observe_eq m b t hb ht).symm

variable {e : Edition X} {p : Probe}
  {F : Family (A.scene p.s P) α} {k : α} {δ : ℝ}

/-- Probe realized and readings carried over from the local solution F. -/
structure Carries (e : Edition X) (p : Probe) (F : Family (A.scene p.s P) α) (k : α)
    (δ : ℝ) : Prop where
  slot : e.Slot p (A.landing p) δ
  scalar_eq : ∀ v, EqOn (e.scalar p v) (tide (F.region k) (p.velocity X) v)
    (Icc 0 (p.T X + δ))
  record_eq : ∀ m b, Tetrad X.g (p.velocity X) b →
    EqOn (e.record p b m) (observe m (F.region k) (p.velocity X) b)
      (Icc 0 (p.T X + δ))

lemma Incorporates.slot [ObserverAPI] [GeoCore]
    (h : Incorporates e F k) (vx : X.Valid) (va : A.Valid) (ve : e.Valid) (cut : A.Cut P)
    (hc : A.Cross p) (hx : A.landing p ∈ P)
    (w : Window F (p.velocity X) (p.T X) δ) :
    Carries e p F k δ := by
  have hit : A.landing p ∈ F.face :=
    (cut.crossing vx va hc hx).2 ▸ w.at_face
  obtain ⟨landing, crosses⟩ := va.transfer vx ve.initial hc (h.horizon hit)

  have full := w.persists k (e.oriented p.s) e.mark (p.s.vacuum ve.vacuum).toRegular
    (h.enlarge ve)
  obtain ⟨cr, tide, obs⟩ := via_id (w.persists k (e.first.world p.s) id
    (ve.initial.regular _) h.iso)

  exact {
    slot := {
      landing := landing
      horizon := crosses
      initial := agree_crossing cr vx.isOpen va.mat
      enlarged := agree_crossing full.crossing vx.isOpen va.mat
      scalar_eq := fun v t ht => (full.tide_eq v t ht).trans (tide v ht)
      record_eq := fun m b hb t ht =>
        (full.observe_eq m b t (va.tetrad vx hb) ht).trans (obs m b (va.tetrad vx hb) ht)
      frame := fun b hb => full.frame b (va.tetrad vx hb)
      rest := fun v hv => full.rest v (va.rest vx hv)
    }
    scalar_eq := fun v t => full.tide_eq v t
    record_eq := fun m b hb t => full.observe_eq m b t (va.tetrad vx hb)
  }

end

/-! ## Transferring guarantees -/

section Transfer

variable {Z : Set ℝ} {k : ℕ} {c : Plan} {T δ : ℝ}
  {β : Type} {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}
  {e : β → α}

theorem SmoothMatch.transfer (h : SmoothMatch T f) (hT : 0 < T) (hδ : 0 < δ)
    (eq : ∀ i t, t ∈ Icc 0 (T + δ) → g i t = f (e i) t) :
    SmoothMatch T g := by
  have ee (i) : g i =ᶠ[𝓝 T] f (e i) :=
    eventually_of_mem (Icc_mem_nhds hT (lt_add_of_pos_right _ hδ)) (eq i)
  intro i j m
  rw [(ee i).iteratedDeriv_eq, (ee j).iteratedDeriv_eq, h _ (e j)]

theorem Encoded.transfer {w} (h : Encoded c T w f) (hc : c.Good T δ)
    (hT : 0 < T) (hδ : 0 < δ) (inj : Function.Injective e)
    (eq : ∀ i t, t ∈ Icc 0 (T + δ) → g i t = f (e i) t) :
    Encoded c T w g := by
  refine ⟨h.match_at.transfer hT hδ eq, h.exceptions, ?_⟩
  intro a i j ne
  obtain ⟨hl, hu⟩ := hc.gap_mem a.1
  have ee (i) : g i =ᶠ[𝓝 (c.gap a.1)] f (e i) :=
    eventually_of_mem (Icc_mem_nhds (hT.trans hl) hu) (eq i)
  rw [(ee i).iteratedDeriv_eq, (ee j).iteratedDeriv_eq]
  exact h.test a _ _ (inj.ne ne)

theorem Detectable.transfer (h : Detectable Z k T δ f) (hT : 0 < T) (hδ : 0 < δ)
    (inj : Function.Injective e)
    (eq : ∀ i t, t ∈ Icc 0 (T + δ) → g i t = f (e i) t) :
    Detectable Z k T δ g where
  match_at := h.match_at.transfer hT hδ eq
  finite i j ne t ht := by
    filter_upwards [h.finite _ _ (inj.ne ne) t ht, mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (hT.trans ht.1) ht.2)] with s hs hs'
    rw [eq _ _ hs', eq _ _ hs']
    exact hs
  bounded i j ne := by
    refine (encard_mono ?_).trans (h.bounded _ _ (inj.ne ne))
    rintro u ⟨hu, e⟩
    have ht : T + u ∈ Icc 0 (T + δ) :=
      ⟨(add_pos hT hu.2.1).le, (add_lt_add_right hu.2.2 T).le⟩
    exact ⟨hu, (eq i _ ht).symm.trans (e.trans (eq j _ ht))⟩

end Transfer

/-! ## Binding the pieces and publishing editions -/

/-- Transport sheet and strong causality results by agreement. -/
lemma on_sheet {N : Mfd 4} {g g' : Lor N} {M P : Set N}
    (h : Sheet g M P) (s : g.StronglyCausal P)
    (eq : EqOn g'.cone g.cone P) :
    Sheet g' M P ∧ g'.StronglyCausal P := by
  refine ⟨⟨h.open_M, h.sub, h.ricciFlat.congr eq, panels_local ?_⟩, ?_⟩
  · intro x hx
    exact ⟨_, _, h.panels, (h.isOpen.eventually_mem hx.1).mono fun _ hy => ⟨eq hy, .rfl⟩⟩
  intro x hx V hv
  obtain ⟨W, hw, e⟩ := s hx V hv
  exact ⟨W, hw, fun _ ha _ hb _ a b => e ha hb (causal_congr eq a) (causal_congr eq b)⟩

/-- A metric on the union of compatible pieces. -/
lemma glue {N : Mfd 4} {g : Lor N} {M : Set N}
    {s : ι → Dir} {P : ι → Set N} {f : ι → Lor N}
    (agree : ∀ i, EqOn (f i).cone ((s i).orient g).cone M)
    (overlap : Pairwise fun i j => P i ∩ P j ⊆ M) :
    ∃ h : Lor N, EqOn h.cone g.cone M ∧ ∀ i, EqOn ((s i).orient h).cone (f i).cone (P i) := by
  let t (i) := (s i).orient (f i)
  have et (i) : EqOn g.cone (t i).cone M :=
    (s i).twice g ▸ (s i).agree (agree i).symm
  have get (x) : ∃ c, (x ∈ M → c = g.cone x) ∧ ∀ i, x ∈ P i → c = (t i).cone x := by
    by_cases e : ∃ i, x ∈ P i
    · obtain ⟨i, hi⟩ := e
      refine ⟨_, fun hm => (et i hm).symm, fun j hj => ?_⟩
      by_cases eq : i = j
      · exact congrArg (fun i => (t i).cone x) eq
      have hm := overlap eq ⟨hi, hj⟩
      exact (et i hm).symm.trans (et j hm)
    · exact ⟨_, fun _ => rfl, fun i hi => (e ⟨i, hi⟩).elim⟩
  choose c core fit using get
  let h : Lor N := ⟨c⟩
  have eq (i) : EqOn h.cone (t i).cone (P i) := fun x => fit x i
  exact ⟨h, core, fun i => (s i).twice (f i) ▸ (s i).agree (eq i)⟩

variable [SheetAPI] [PathTheory] [LimitAPI] [MaximalAPI]

section
variable [Nonempty ι]
    {P : ι → Set X.M} {s : ι → Dir} {F : ∀ i, Family (A.scene (s i) (P i)) α}
    (vx : X.Valid) (va : A.Valid)
    (overlap : Pairwise fun i j => P i ∩ P j ⊆ X.U)
    (good : ∀ i, (F i).Good)
include vx va overlap good

/-- First glue and enlarge, label by label. -/
theorem one (k : α) :
    ∃ e : Edition X, e.Valid ∧ ∀ i, Incorporates e (F i) k := by
  let D (i) := (F i).D
  let f (i) := (F i).g k

  have agree (i) : EqOn (f i).cone ((s i).orient A.g).cone X.U :=
    fun _ hx => (good i).agree k (.inl hx)
  have meet : Pairwise fun i j => D i ∩ D j ⊆ X.U :=
    fun i j ne _ hx => overlap ne ⟨(good i).subset hx.1, (good j).subset hx.2⟩
  obtain ⟨h, core, fit⟩ := glue agree meet

  have sh (i) : Sheet (f i) X.U (D i) :=
    ⟨vx.isOpen, (good i).proper.subset, ((good i).einstein k).ricciFlat, (good i).panels k⟩
  have piece (i) := on_sheet (sh i) ((good i).strong k) (fit i)

  let B : Attachment X := ⟨⋃ i, D i, h⟩
  have match_core := core.trans va.agree
  have hc := cauchy_congr match_core.symm vx.cauchy
  have a : Arrangement B.g X.U B.D s D := ⟨fun i => (piece i).1, rfl, meet⟩
  have strong (i) : h.StronglyCausal (D i) :=
    (s i).twice h ▸ (s i).strong (piece i).2
  have vb : B.Valid := a.valid vx match_core hc (fun i => (good i).proper)
    (fun i => (good i).connected) strong

  obtain ⟨Y, vac, largest, mark, iso⟩ := MaximalAPI.exists_maximal (B.world .future) vb.vacuum
  refine ⟨⟨B, Y, mark⟩, ⟨vb, iso, vac, largest⟩, fun i => ⟨?_, ?_⟩⟩
  · have e := (sh i).ricciFlat.toRegular.isoEmb_id.congr_cone (eqOn_refl ..) (fit i)
    exact e.mono (sh i).isOpen subset_rfl (a.inc i)
  · exact fun _ hx => (a.horizon hc hx.1).mpr ⟨rfl, hx.2⟩

/-- Combine local families and enlarge maximally; thin out to get
diversity while realizing all requested records. -/
theorem publish [CountAPI] {ρ : Type}
    (sparse : ∀ i, Sparse (F i).region)
    (labels : α ≃ ρ × ℝ) (hr : #ρ ≤ 𝔠) :
    ∃ (pick : α ↪ α) (e : α → Edition X),
      (∀ k, (labels (pick k)).1 = (labels k).1) ∧ Diverse e ∧
      ∀ k i, Incorporates (e k) (F i) (pick k) := by
  choose e ve inc using one vx va overlap good
  obtain ⟨i⟩ := ‹Nonempty ι›
  let record (k) := (labels k).1
  have hf (a) : 𝔠 ≤ #{k // record k = a} :=
    mk_real.symm.le.trans (mk_le_of_injective
      (f := fun x => ⟨labels.symm (a, x), by simp [record]⟩)
      (fun _ _ h => congrArg Prod.snd (labels.symm.injective (congrArg Subtype.val h))))
  have selects : Selects (F i).region record :=
    selects_of_sparse (fun _ emb _ _ _ => (sparse i _ _ _).mono fun k h =>
      CountAPI.of_isoEmb h (emb k).choose_spec) record hr hf
  obtain ⟨pick, read, pair⟩ := selects (fun k => (e k).oriented (s i))
    (fun k => ⟨_, (inc k i).enlarge (ve k)⟩)
  exact ⟨labels.toEmbedding.trans pick, e ∘ pick ∘ labels, fun _ => read _,
    ⟨fun _ => ve _, fun _ _ ne => pair (labels.injective.ne ne)⟩, fun _ => inc _⟩

end

variable [ObserverAPI] [GeoAPI] [CountAPI]

/-! ## Prescriptions -/

variable [RecordsAPI] [ConnectAPI] [ParallelAPI]

theorem free (vx : X.Valid) (w : KretschWitness X) (va : A.Valid) : A.Free := by
  intro ι _ _ p b cross sep frame
  obtain ⟨P, cut, hx, overlap⟩ := separate vx va _
    (fun i => va.landing_mem vx (cross i)) sep
  let S i := A.scene (p i).s (P i)
  let v i := (p i).velocity X
  choose δ pos live get using fun i => RecordsAPI.records (S i)
    ((cut i).good vx va w _) rfl (v i) ((p i).T X) (b i)
    ((cut i).crossing vx va (cross i) (hx i)).1
    (va.tetrad (p := p i) vx (frame i))
  refine ⟨δ, pos, fun i => (live i).mono (cut i).inc, ?_⟩

  intro c hc
  choose r rad solve using fun i => get i (c i) (hc i)
  have mem (i j) : (c i).t j ∈ Icc 0 ((p i).T X + δ i) := by
    obtain ⟨lo, hi⟩ := (hc i).mem j
    exact ⟨((cross i).pos.trans lo).le, hi.le⟩

  -- Labels: all joint records times a free real parameter.
  -- These records project to valid requests on each piece.
  let R := A.Records p b c r
  have center (i j m) :
      observe m (A.world (p i).s) (v i) (b i) ((c i).t j) =
        observe m (S i).ref (v i) (b i) ((c i).t j) :=
    observe_eq (va.regular _) (cut i).isOpen (cut i).inc
      ((live i).of_mem (mem_uIcc.mpr (.inl (mem i j)))) _ _
  let y (i) (k : R × ℝ) : Records (S i) (v i) (b i) (c i).t (c i).m (r i) :=
    fun j => ⟨(k.1 i j).val, by rw [← center]; exact (k.1 i j).property⟩

  choose F good sparse win read enc using fun i => solve i (R × ℝ) (small_card _) (y i)
  obtain ⟨pick, e, picked, div, inc⟩ := publish vx va overlap good sparse
    (Equiv.refl _) (small_card R)

  have carry k i := Incorporates.slot (p := p i) (inc k i) vx va (div.valid k) (cut i)
    (cross i) (hx i) (win i)
  refine ⟨r, e, rad, div, fun k i => (carry k i).slot, ?_, ?_⟩
  · intro k i j
    have eq := congrArg (fun a : R => (a i j).val) (picked k)
    exact ((carry k i).record_eq ((c i).m j) (b i) (frame i) (mem i j)).trans
      ((read i (pick k) j).trans eq)
  · intro i v hv
    exact (enc i v (va.rest (p := p i) vx hv)).transfer (hc i) (cross i).pos (pos i)
      pick.injective (fun k _ ht => (carry k i).scalar_eq v ht)

/-! ## Samples (and conclusion) -/

public theorem reportAPI [CurvatureAPI] [JetAPI] [SamplingAPI] : ReportAPI where
  readout := {
    carriage := fun hg hp => hg.carriage hp
    smooth := fun hg => hg.smooth_tide
    tetrad := exists_tetrad
    faithful := JetAPI.faithful
    sharp := RecordsAPI.sharpness
  }
  records := fun vx w _ va => free vx w va
  samples {ι} _ {X A} vx w va s z hz sep := by
    obtain ⟨P, cut, mem, overlap⟩ := separate vx va z (fun i => (hz i).1.1) sep
    choose U op here get using fun i => SamplingAPI.sample _
      ((cut i).good vx va w (s i)) (z i) ⟨hz i, mem i⟩
    refine ⟨fun i => P i ∩ U i, fun i => (cut i).isOpen.inter (op i),
      fun i => ⟨mem i, here i⟩, ?_⟩

    intro a cross patch Z hz C hc
    choose F good sparse read using fun i => get i Z hz C hc
    obtain ⟨pick, e, -, div, inc⟩ := publish vx va overlap good sparse
      ((Equiv.punitProd ℝ).symm : ℝ ≃ Unit × ℝ) (small_card _)

    refine ⟨e, div, ?_⟩
    intro i l hl p
    have cr : A.Cross p := cross i l hl
    obtain ⟨hx, hu⟩ := patch i ⟨l, hl, rfl⟩
    obtain ⟨c, ep⟩ := (cut i).crossing vx va cr hx
    obtain ⟨δ, win, det⟩ := read i _ _ c ((congrArg (· ∈ U i) ep).mpr hu)
    have carry k := Incorporates.slot (p := p) (inc k i) vx va (div.valid k) (cut i) cr hx win
    refine ⟨δ, win.pos, fun k => (carry k).slot, fun v hv => ?_⟩
    exact (det v (va.rest (p := p) vx hv)).transfer cr.pos win.pos pick.injective
      (fun k _ ht => (carry k).scalar_eq v ht)

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.reportAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden
