module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI

/-!
# Low extension: building physical scenes

See `Rig`. Preparing the correction problem
on a single block. We have:

* the reference cycle, metric g₀ and settings s₀;
* a fixed rig (`interior_rig` or `exterior_rig`);
* another setting s and a trial metric v, still close in high jets
  (`interior_scene` or `Splice.scene`).

We `produce` a small payload. A small flight then yields a physical
solution v + correction (`Scene.physical`). For exterior we also record
properties like seam compatibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public section
noncomputable section

open Set Filter Topology ER Wave Cyl Cyl.Stow
open SecondJet ER.Ports

open scoped EO

variable {m : ℕ} {bc : Boundary} {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}

local notation "W" => (strip a (a+L))
local notation "R₀" => (s₀.recipe s₀.portCount)
local notation "r₀" => (Recipe.read R₀ g₀)

variable {k : ℕ∞} {x : X 4} {ε μ : ℝ} {s : Settings} {v : TenF}

section General
variable (r : Rig m bc R a L s₀ g₀)

/-! ## Physical scenes

Interior: trial g₀ itself. Exterior: trial spliced to buffer, already
solving the equation in a collar and unchanged from g₀ where the sensors
look. Thus sensors (when centered) remain the same program. A scene
abstracts these two cases.
-/

/-- Where we require closeness. Outflow needs the wider box because we
use trial samples beyond R. -/
def region := box (if bc = .supp then R else r.wide) a L

theorem region_in : box R a L ⊆ r.region := by
  unfold region
  split
  · exact .rfl
  · exact r.box_wide

theorem region_wide : r.region ⊆ box r.wide a L := by
  unfold region
  split
  · exact r.box_wide
  · exact .rfl

/-- One step's perturbed settings and trial. -/
structure Scene (ε : ℝ) (s : Settings) (v : TenF) : Prop where
  near : Near (m+30 : ℕ) r.region s s₀ ε
  trial : JetsBd (m+30 : ℕ) (v - g₀) r.region ε
  sensors (x j) :
    (s.recipe s₀.portCount).sensor (x, (atPoint v x).lo + j) =
      (R₀).sensor (x, (atPoint g₀ x).lo + j)
  collar : bc = .supp → ∀ x ∈ box R a L \ r.core, s.base.F v x = 0

/-- Uncorrected score for a sample. -/
def raw (_ : Rig m bc R a L s₀ g₀) (x : X 4) (b : Sample) : Ten ℝ :=
  score s₀ x b 0 r₀

/-- Extend to the torus by projection and a cutoff on changes. Sample
and source tapered separately: outside the core, the uncorrected score
needn't be small even at baseline, and it's not linear in the sample. -/
def payload (s : Settings) (v : TenF) : Payload := fun x =>
  let y := r.proj.move x
  let b₀ := sample s₀ g₀ y
  let b := sample s v y
  (b₀ + r.tap.gain x • (b - b₀), r.tap.gain x • (r.raw y b - r.raw y b₀))

theorem payload_ref : r.payload s₀ g₀ = r.ref := by
  funext x
  simp [payload, ref]

theorem raw_eq : r.raw x (sample s v x) =
    -(atPoint v x).F (merge (s.base.data x) (Ports.gain s₀ x r₀)) :=
  drive_zero ..

theorem raw₀ (hx : x ∈ box R a L) : r.raw x (sample s₀ g₀ x) = 0 := by
  rw [r.raw_eq, r.data₀ (r.box_wide hx), ← SecondJet.frozen _ (r.cycle.temporal _ hx.2)
    ((r.cycle.field _ hx.2).lower (by enat_omega))]
  exact neg_eq_zero.mpr (r.cycle.solves_one _ hx)

theorem payload_box (hx : x ∈ r.core) :
    r.payload s v x = (sample s v x, r.raw x (sample s v x)) := by
  have hy := r.core_box hx
  simp only [payload, (r.proj.move_id hy.2).self_of_nhds, (r.tap.gain_one hx.2).self_of_nhds,
    one_smul, add_sub_cancel, r.raw₀ hy, sub_zero]

/-! ## Physical transfer -/

open MeasureTheory

theorem sensor_int_block {D : Set (X 4)} {g : TenF}
    (h : BlockOK 2 D s g) (n) (i) :
    Integrable fun x => (s.recipe n).sensor (x, first g x) i := by
  obtain ⟨_, _, hc⟩ := h.channels
  exact sensor_int (Ports.placed hc _) (h.field.lower (by decide))
    (fun x hx => ((reg (k := 1) h.base hc _).sensor _ ⟨hx, h.temporal x hx⟩).continuousAt) i

namespace Scene
variable {r} {w g : TenF} (h : r.Scene ε s v)
include h

theorem v_reg : COn (m+30 : ℕ) v r.region :=
  reg_of_sub (fun _ hx => r.ok.field _ (r.region_wide hx)) h.trial

theorem reg (hx : x ∈ box R a L) : CAt 2 v x :=
  (h.v_reg _ (r.region_in hx)).lower (by enat_omega)

theorem safe (hm : r.Margin μ) (he : ε ≤ μ) {z} (hz : ‖z‖ ≤ μ) (hx : x ∈ box R a L) :
    Temporal (unpack (v x + z)) :=
  hm x (r.box_wide hx) ((h.trial.norm_le (r.region_in hx)).trans he) hz

theorem safe_v (hm : r.Margin μ) (he : ε ≤ μ) (hx : x ∈ box R a L) :
    Temporal (unpack (v x)) := by
  have hb := (h.trial.norm_le (r.region_in hx)).trans he
  simpa using h.safe hm he (norm_zero.trans_le ((norm_nonneg _).trans hb)) hx

theorem collar_F (hs : bc = .supp) (hm : r.Margin μ) (he : ε ≤ μ)
    (hx : x ∈ box R a L \ r.core) (e : Bus s₀) :
    (atPoint v x).F (merge (s.base.data x) (Ports.gain s₀ x e)) = 0 := by
  have ht := h.safe_v hm he hx.1
  rw [r.cap_merge hs (fun he => hx.2 (interior_subset he)), ← SecondJet.frozen _ ht (h.reg hx.1),
    h.collar hs _ hx]

theorem supported (hm : r.Margin μ) (he : ε ≤ μ)
    (hs : bc = .supp) : Keeps r.ρ (Icc a (a+L)) (source (r.payload s v)) := by
  intro x hx ho
  by_cases hz : r.tap.gain x = 0
  · simp [source, payload, hz]
  have hy := r.moved_off hs hx ho hz
  simp only [source, payload, r.raw₀ hy.1]
  rw [r.raw_eq, h.collar_F hs hm he hy, neg_zero, sub_self, smul_zero]

theorem channels : s.Channels ⊤ (interior r.core) r.d := by
  constructor
  · rw [h.near.gauge]; exact r.channels.gauge
  · rw [h.near.constraint]; exact r.channels.constraint
  · rw [h.near.cap]; exact r.channels.cap
  · rw [h.near.scale]; exact r.channels.scale

theorem ok (hk : k ≤ ↑(m+30 : ℕ)) (hg : COn k g (box R a L))
    (ht : ∀ x ∈ box R a L, Temporal (unpack (g x))) :
    BlockOK k (box R a L) s g :=
  ⟨((h.near.base (r.ok.base.mono r.region_wide)).lower hk).mono r.region_in,
    ⟨_, r.step, h.channels.weaken le_top (interior_mono r.core_box) le_rfl⟩, hg, ht⟩

/-- Incremental readings on the correction w, using the rig sensors,
give exactly the physical readings minus baseline. -/
theorem read_add (hg : BlockOK 2 (box R a L) s g)
    (he : ∀ x ∈ r.core, (atPoint g x).lo = (atPoint v x).lo + (atPoint w x).lo) :
    (s.recipe s₀.portCount).read g = r₀ + r.read w := by
  funext i
  simp only [Rig.read, Recipe.read, Pi.add_apply, Recipe.readJet]
  rw [← sub_eq_iff_eq_add', ← integral_sub (sensor_int_block hg _ _)
    (sensor_int_block (r.cycle.blockOK.of_le (by enat_omega)) _ _)]
  apply integral_congr_ae
  filter_upwards with x
  change _ = r.listen _ _
  simp only [first, ← lo_atPoint]
  rw [← add_sub_cancel (atPoint v x).lo (atPoint g x).lo, h.sensors]
  change r.listen (x, (atPoint g x).lo - (atPoint v x).lo) i = _
  by_cases hx : x ∈ r.core
  · rw [he x hx, add_sub_cancel_left]
  · rw [r.listen_off hx, r.listen_off hx]

theorem merged (hg : BlockOK 2 (box R a L) s g) (hx : x ∈ box R a L) :
    (s.law.freeze g).data x =
      merge (s.base.data x) (Ports.gain s₀ x ((s.recipe s₀.portCount).read g)) :=
  (freeze_data (k := 1) h.near.same hg hx).self_of_nhds

/-- Matching the residuals on the core. -/
theorem core (hg : BlockOK 2 (box R a L) s g)
    (he : ∀ x ∈ r.core, atPoint g x = atPoint v x + atPoint w x)
    (hx : x ∈ r.core) :
    s.law.F g x = pds [0, 0] w x - (r.recipe (r.payload s v)).acc w x := by
  have hy := r.core_box hx
  change (s.law.freeze g).F g x = _
  rw [SecondJet.frozen _ (hg.temporal _ hy) (hg.field _ hy), he x hx, correction,
    h.merged hg hy, h.read_add (w := w) hg (fun x hx => congrArg SecondJet.lo (he x hx))]
  rw [Recipe.acc, r.read_eq]
  simp only [QSym.acc, QSym.vel, Recipe.freeze, recipe, sym, Packet.center, pack,
    r.payload_box hx, (r.tap.gain_one hx.2).self_of_nhds, one_smul,
    (r.proj.move_id hy.2).self_of_nhds, raw, sub_add_cancel]
  rfl

/-- A small flight yields a solution. We also allow modifying w outside,
provided its second jets on the box do not change. -/
theorem physical (hm : r.Margin μ) (he : ε ≤ μ)
    (hw : r.Flight (r.payload s v) w) (hb : ∀ x ∈ W, ‖w x‖ ≤ μ)
    {w' : TenF} (hj : ∀ x ∈ box R a L, JEq x 2 w' w) :
    ∀ x ∈ box R a L, Temporal (unpack ((v+w') x)) ∧ s.law.F (v+w') x = 0 := by
  have hg : BlockOK 2 (box R a L) s (v+w') := by
    refine h.ok (by enat_omega) (fun x hx => (h.reg hx).add (hj x hx).left) (fun x hx => ?_)
    rw [Pi.add_apply, (hj x hx).value]
    exact h.safe hm he (hb x hx.1) hx
  have ha {x} (hx : x ∈ box R a L) : atPoint (v+w') x = atPoint v x + atPoint w x := by
    rw [add (h.reg hx) (hj x hx).left, SecondJet.congr (hj x hx)]
  intro x hx
  refine ⟨hg.temporal x hx, ?_⟩
  by_cases hc : x ∈ r.core
  · rw [h.core hg (fun _ hx => ha (r.core_box hx)) hc, hw.solves _ hx.1, sub_self]
  -- Off core: correction vanishes to second order. Trial already solves.
  obtain ⟨hs, ho⟩ := r.off_core hx hc
  have hi := r.tap.small.mem_islands (Radius.cube r.cycle.radius hx.2)
  have hz : JEq x 2 w 0 := (hw.keeps hs).jets_zero r.lt hx.1 (hw.reg _ hx.1)
    (fun hi' => ho.not_ge (hi.mp hi'))
  change (s.law.freeze _).F _ x = _
  rw [SecondJet.frozen _ (hg.temporal _ hx) (hg.field _ hx), ha hx, SecondJet.congr hz,
    SecondJet.zero, add_zero, h.merged hg hx, h.collar_F hs hm he ⟨hx, hc⟩]

end Scene

/-! ## Smallness of payload

`painted`: transfer a dominance bound on region to the torus, by sampling
and tapering. Then `payload_est` by pulse calculus on the region; turn
it into the quantitative `produce`.
-/

/-- Localize a dominance estimate by a smooth cutoff (no control needed
where the cutoff vanishes near the point). -/
theorem mask {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℋ ℝ} {f : ℋ (X 4 → E)} {u : ScalF} {D D' : Set (X 4)}
    (hf : JetDom k f D η) (hu : JetDom k u D' 1)
    (hs : ∀ x ∈ D', x ∉ D → u =ᶠ[𝓝 x] 0) :
    JetDom k (fun x => u x • f x) D' η := by
  intro x hx
  by_cases h : Ev (x ∈ D)
  · simpa only [one_mul] using (hu x hx).smul (hf x h)
  · refine Gauge.Sym.zero.congr ?_
    evt [hx, Ev.not_iff.mpr h] with hx hd
    filter_upwards [hs x hx hd] with y hy
    simp [hy]

theorem periodic_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} (hp : ∀ x z, f (hop x z) = f x) (hf : COn k f W) :
    JetDom k f W 1 := by
  intro x hx
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp (hx.mono fun hx => hop_brick hx)
  have ht := JetDom.fixed (compact_brick a (a+L)) (fun x hx => hf x hx.1) _ hz
  exact ht.translate.congr (Ev.all (Eventually.of_forall fun y => (hp y _).symm))

theorem painted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℋ ℝ} {f : ℋ (X 4 → E)} (hf : JetDom k f r.region η) :
    JetDom k (fun x => r.tap.gain x • f (r.proj.move x)) W η := by
  have hm : JetDom k r.proj.move W 1 :=
    periodic_fixed r.proj.move_hop (fun _ _ => r.proj.move_cAt)
  have hg : JetDom k r.tap.gain W 1 :=
    periodic_fixed r.tap.gain_hop (fun _ _ => r.tap.gain_cAt)
  let D := W ∩ r.proj.move ⁻¹' r.region
  refine mask (D := D) (hf.comp (hm.mono (Ev.all fun h => h.1)) (Ev.all fun h => h.2))
    hg ?_
  intro x hx hd
  have ho : r.proj.move x ∉ r.region := fun h => hd ⟨hx, h⟩
  unfold region at ho
  split at ho
  · rename_i hs
    exact by_contra fun he => ho (r.active hs hx he).1
  · exact (ho (r.proj.move_in hx)).elim

theorem pulse_atPoint {u : ℋ TenF} {x : ℋ (X 4)} {y} {η : ℋ ℝ}
    (h : Pulse (k+2) η u x v y) : Pulse k η (atPoint u) x (atPoint v) y := by
  have h₁ (i) := h.pd i (l := k+1) (by enat_omega)
  have h₂ (i j) := (h₁ j).pd i le_rfl
  have hw (i) : Pulse k η (pds (word i) u) x (pds (word i) v) y := by
    rcases i with ⟨(_ | _) | _, _⟩
    · exact h.lower le_self_add
    · exact (h₁ _).lower le_self_add
    · exact h₂ _ _
  exact Pulse.prod (Pulse.pi fun i =>
    (hw i).post (fun z => z i.2) (contDiffAt_apply ..)) (h₂ 0 0)

theorem payload_est {η : ℋ ℝ} {s : ℋ Settings} {v : ℋ TenF}
    (ht : Tiny η) (h : Ev (r.Scene η s v)) :
    JetDom (m+10 : ℕ) (r.payload s v - r.ref) W η := by
  let bundle (s : Settings) (v : TenF) (x) :=
    (sample s v x, r.raw x (sample s v x))
  suffices hh : JetDom (m+10 : ℕ) (bundle s v - bundle s₀ g₀) r.region η by
    apply (r.painted hh).congr
    exact Ev.all (funext fun x => Prod.ext
      (by simp [payload, bundle, ref]) (by simp [payload, bundle, ref]))
  intro x hx
  obtain ⟨y, hy, hp⟩ := exists_cv_mem (compact_box ..) hx
  have hv : Pulse (↑(m+10 : ℕ)+2) η v x g₀ y :=
    ⟨ht, hp, (r.ok.field _ (r.region_wide hy)).lower (by enat_omega),
      (JetDom.of_bd (h.mono Scene.trial) x hx).lower (by enat_omega)⟩
  have hb := (r.ok.base.mono r.region_wide).lower (l := ↑(m+10 : ℕ)+1) (by enat_omega)
  have hd : Pulse (m+10 : ℕ) η s.base.data x s₀.base.data y :=
    ⟨ht, hp, base_data hb hy, base_diff (compact_box ..) hb ht
      (h.mono fun h => h.near.mono .rfl (by enat_omega) le_rfl) x hx⟩
  have hg : Pulse (m+10 : ℕ) η (sample s v) x (sample s₀ g₀) y :=
    (pulse_atPoint hv).prod hd
  have hr := r.ok.temporal _ (r.region_wide hy)
  exact (hg.prod (((Pulse.fixed ht hp contDiffAt_id).prod hg).post
    (fun z => r.raw z.1 z.2) (r.score_smooth contDiffAt_fst contDiffAt_snd
      (CAt.const 0) (CAt.const r₀) (by simpa [sample] using hr)))).diff

/-- Sufficiently small scenes produce allowed payloads, with linear bound. -/
theorem produce :
    ∃ δ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Ioc 0 δ, ∀ s v, r.Scene ε s v →
      r.Allows (C * ε) (r.payload s v) := by
  obtain ⟨μ, hμ, hm⟩ := r.margin
  refine quantify fun ε c ht hc => Ev.forall_iff.mpr fun s => Ev.forall_iff.mpr fun v =>
    Ev.imp_iff.mpr fun h => ?_
  evt [h, tiny_le ht hμ, (r.payload_est ht h).bd hc ht.pos] with h he hb
  exact ⟨by simp [payload], hb, h.supported hm he⟩

end General

/-! ## Interior and exterior scenes -/

theorem widen_cycle (h : Cycle (m+30 : ℕ) bc R a L s₀ g₀) :
    ∃ U, Nonempty (Taper R U) ∧ BlockOK (m+30 : ℕ) (box U a L) s₀ g₀ := by
  have smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : X 4 → E} {n : ℕ} (hf : COn n f (Cyl.tube R)) :
      ∀ᶠ U in 𝓝[>] R, COn n f (box U a L) :=
    (widen (fun _ hx => (hf _ hx.2).ev_nat)).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ U in 𝓝 R, ∀ x ∈ box U a L, Temporal (unpack (g₀ x)) :=
    widen (fun _ hx => (h.field _ hx.2).continuousAt.eventually
      (temporal_eventually (h.temporal _ hx.2)))
  have hb := h.base
  have H : ∀ᶠ U in 𝓝[>] R, Nonempty (Taper R U) ∧
      BlockOK (m+30 : ℕ) (box U a L) s₀ g₀ := by
    filter_upwards [Ioo_mem_nhdsGT h.radius.2, ht.filter_mono nhdsWithin_le_nhds, smooth h.field,
      smooth (n := m+30+1) hb.ell, smooth hb.conn, smooth hb.T, smooth hb.b, smooth hb.f]
      with U hu ht hg e c t b f
    refine ⟨Radius.taper ⟨h.radius.1.trans hu.1, hu.2⟩ ⟨h.radius.1, hu.1⟩,
      ⟨e, c, t, b, f⟩, ?_, hg, ht⟩
    obtain ⟨_, hd, hc⟩ := h.channels
    exact ⟨_, hd, hc.weaken le_top (interior_mono (box_mono hu.1.le)) le_rfl⟩
  exact H.exists

theorem interior_rig (hm : 300 ≤ m) (h : Cycle (m+30 : ℕ) .out R a L s₀ g₀)
    (hs : (s₀.eBlock g₀).Stable m .out (ball R) a (a+L)) :
    Nonempty (Rig m .out R a L s₀ g₀) := by
  obtain ⟨U, ⟨p⟩, hok⟩ := widen_cycle h
  obtain ⟨d, hd, hc⟩ := h.channels
  exact ⟨⟨hm, h, hs, U, p, hok, R, le_rfl, fun _ => rfl, d, hd, hc, U, nofun, p, nofun⟩⟩

theorem interior_scene (r : Rig m .out R a L s₀ g₀) {z} (hz : |z| ≤ ε) :
    r.Scene ε {s₀ with Lambda := z} g₀ := by
  have he := (abs_nonneg z).trans hz
  refine ⟨?_, by rw [sub_self]; exact JetsBd.zero.mono he, fun _ _ => rfl, nofun⟩
  have hz' : |z - s₀.Lambda| ≤ ε := by rwa [r.cycle.periodic.Lambda, sub_zero]
  refine ⟨rfl, rfl, rfl, rfl, hz', ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only; rw [sub_self]; exact JetsBd.zero.mono he

variable (r : Rig m .supp R a L s₀ g₀)

/-- Splicing into an exterior buffer of inner radius b. -/
structure Splice (b : ℝ) where
  inner : ℝ
  le : b ≤ inner
  mask : Taper inner r.ρ
  channels : s₀.Channels ⊤ (interior (box inner a L)) r.d

variable {b : ℝ}

theorem exterior_rig (hm : 300 ≤ m) (h : Cycle (m+30 : ℕ) .supp R a L s₀ g₀)
    (hs : (s₀.eBlock g₀).Stable m .supp (ball R) a (a+L)) (hb : b ∈ Ioo 0 R) :
    ∃ r : Rig m .supp R a L s₀ g₀, Nonempty (r.Splice b) := by
  obtain ⟨U, ⟨p⟩, hok⟩ := widen_cycle h
  obtain ⟨d, hd, hc⟩ := h.channels
  obtain ⟨i, hi, hc, ht⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hb.2)).and
    ((((h.cap rfl).shrink hc).and (h.rim.collar h.period h.periodic_g h.field)).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨ρ, hir, hR⟩ := exists_between hi.2
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hR
  have hip := hb.1.trans hi.1
  have hρ := hip.trans hir
  obtain ⟨mask⟩ := Radius.taper ⟨hρ, hR.trans h.radius.2⟩ ⟨hip, hir⟩
  obtain ⟨tap⟩ := Radius.taper ⟨hρ.trans ht₁, ht₂.trans h.radius.2⟩ ⟨hρ, ht₁⟩
  refine ⟨⟨hm, h, hs, U, p, hok, ρ, hR.le, nofun, d, hd,
    hc.enlarge (interior_mono (box_mono hir.le)), t, fun _ => ht₂, tap,
    fun _ x hx he => ht x hx.2 (he.symm ▸ hir.le)⟩, ?_⟩
  exact ⟨⟨i, hi.1.le, mask, hc⟩⟩

abbrev ring (b R a L) := cyl (ann b R) a (a+L)

theorem compact_ring (b R a L) : IsCompact (ring b R a L) :=
  (compact_box R a L).of_isClosed_subset ((strip_closed a (a+L)).inter
    (isClosed_Icc.preimage continuous_rad)) (fun _ hx => ⟨hx.1, hx.2.2⟩)

/-! ## Exterior inputs

Splice setup: radii

`b ≤ inner < ρ < tight < R`.

The trial is unchanged up to inner (hence also on sensor supports).
It agrees with the prescription from ρ on; we only need the prescription
controlled on the ring.
-/

namespace Splice

variable {r} (q : r.Splice b)

def trial (v : TenF) : TenF := fun x =>
  g₀ x + (1 - q.mask.mask x) • (v x - g₀ x)

theorem inside (hx : rad x ≤ q.inner) : q.trial v =ᶠ[𝓝 x] g₀ := by
  filter_upwards [q.mask.mask_one hx] with y hy
  simp [trial, hy]

theorem outside (hx : r.ρ ≤ rad x) : q.trial v =ᶠ[𝓝 x] v := by
  filter_upwards [q.mask.mask_zero hx] with y hy
  simp [trial, hy]

theorem sensors (he : SameChannels s s₀) (x j) :
    (s.recipe s₀.portCount).sensor (x, (atPoint (q.trial v) x).lo + j) =
      (R₀).sensor (x, (atPoint g₀ x).lo + j) := by
  have eq : (s.recipe s₀.portCount).sensor = (R₀).sensor := by
    -- Cap sensors are independent of base settings.
    have ho := r.cap_port rfl (P := fun p => p.c = 0) (fun _ _ => rfl) rfl
    funext z i
    simp [Settings.recipe, port_eq he, sense, senseRaw, ho]
  rw [eq]
  funext i
  by_cases hx : x ∈ (R₀).supp i
  · have hb := interior_subset ((Ports.placed q.channels _).sub i hx)
    have hr : q.inner ≤ R := q.mask.sep.2.le.trans r.le
    rw [SecondJet.congr ((JEq.of_eq
      ((r.cycle.field _ (box_mono hr hb).2).lower (l := 2) (by enat_omega))
      (q.inside (v := v) hb.2).symm).symm)]
  · simp only [Recipe.sensor_zero hx]

include q in
theorem tight : r.tight ∈ Ioo b R :=
  ⟨(q.le.trans_lt q.mask.sep.2).trans r.tap.sep.2, r.small rfl⟩

/-- The setting is close and v a close buffer solution. -/
def Input (_ : r.Splice b) (ε : ℝ) (s : Settings) (v : TenF) : Prop :=
  Near (m+30 : ℕ) (box R a L) s s₀ ε ∧ JetsBd (m+30 : ℕ) (v-g₀) (ring b R a L) ε ∧
    ∀ x ∈ ring b R a L, s.base.F v x = 0

theorem off {y} (hy : y ∈ ball R) (ho : y ∉ ann b R) : len y ≤ q.inner :=
  (le_of_not_ge (fun h => ho ⟨h, hy⟩)).trans q.le

theorem scene_of (hi : q.Input ε s v) (he : ε ≤ μ)
    (ht : JetsBd (m+30 : ℕ) (q.trial v - g₀) (box R a L) μ) :
    r.Scene μ s (q.trial v) := by
  refine ⟨hi.1.mono .rfl le_rfl he, ht, q.sensors hi.1.same, fun _ x hx => ?_⟩
  have ho := (r.off_core hx.1 hx.2).2.le
  have eqm : Match {x} 0 (q.trial v) v :=
    Match.at0_iff.mpr (by rintro _ rfl; exact q.outside ho)
  rw [((FrozenLink.refl _).F eqm).eqOn rfl]
  exact hi.2.2 x ⟨hx.1.1, q.le.trans (q.mask.sep.2.le.trans ho), hx.1.2⟩

/-- The splice supplies a scene, with a fixed linear cost. -/
theorem scene :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε > 0, ∀ s v, q.Input ε s v → r.Scene (C * ε) s (q.trial v) := by
  suffices ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ ε > 0, ∀ s v, q.Input ε s v →
      r.Scene (C * ε) s (q.trial v)) from by
    obtain ⟨C, h, g⟩ := this; exact ⟨C, h, g.exists.choose_spec⟩
  refine of_huge fun c hc => Ev.forall_iff.mpr fun ε => Ev.imp_iff.mpr fun he =>
    Ev.forall_iff.mpr fun s => Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hi => ?_
  have hd := JetDom.of_bd (hi.mono fun h => h.2.1)
  have hu := JetDom.fixed (compact_box R a L)
    (fun _ _ => (CAt.const 1).sub (q.mask.mask_cAt (k := ↑(m+30 : ℕ))))
  have hm := Rig.mask hd hu (by
    intro x hx ho
    filter_upwards [q.mask.mask_one (q.off hx.2 (fun h => ho ⟨hx.1, h⟩))] with y hy
    simp [hy])
  have ht : JetDom (m+30 : ℕ) (q.trial v - g₀) (box R a L) ε :=
    hm.congr (Ev.all (funext fun _ => by simp [trial]))
  evt [hi, hc.one, he, ht.bd hc he] with hi hone he hb
  exact q.scene_of hi (le_mul_of_one_le_left he.le hone) hb

end Splice

/-! ## Exterior output -/

/-- A flight controlled at classical order. -/
structure Good (p : Payload) (α : ℝ) (w : TenF) : Prop where
  flight : r.Flight p w
  jets : JetsBd (m-4 : ℕ) w W α

/-- Exterior physical solution. -/
structure Block (k : ℕ∞) (R a L : ℝ) (s : Settings) (u : TenF) : Prop
    extends BlockOK k (box R a L) s u where
  cap : CapOnly s
  solves : ∀ x ∈ box R a L, s.law.F u x = 0

/-- Physical solution, with estimate and agreement far away. -/
structure Output (s : Settings) (v : TenF) (β : ℝ) (u : TenF) : Prop
    extends Block (m-10 : ℕ) R a L s u where
  jets : JetsBd (m-10 : ℕ) (u-g₀) (box R a L) β
  far : ∀ x, r.tight ≤ rad x → u x = v x

variable {r}

namespace Splice

variable (q : r.Splice b) {w : TenF} {α : ℝ}

/-- The torus input. -/
def load (s : Settings) (v : TenF) := r.payload s (q.trial v)

/-- Use a cutoff on w to get agreement even beyond the slab; on
the box it still has the same jets by support in the core. -/
def fill (v w : TenF) := q.trial v + r.tap.cut w

/-- Transfer from torus to physical. -/
theorem output (hm : r.Margin μ) (he : ε ≤ μ) (ha : α ≤ μ)
    (hs : r.Scene ε s (q.trial v)) (hw : r.Good (q.load s v) α w) :
    r.Output s v (ε + α) (q.fill v w) := by
  have hk := hw.flight.keeps rfl
  have h := hs.physical hm he hw.flight (fun _ hx => (hw.jets.norm_le hx).trans ha)
    (fun _ hx => r.tap.cut_jets hk r.lt hw.flight.reg hx.1 (Radius.cube r.cycle.radius hx.2))
  have cap := r.cycle.cap rfl
  have jets : JetsBd (m-10 : ℕ) (q.fill v w - g₀) (box R a L) (ε + α) := by
    rw [fill, add_sub_right_comm]
    exact ((hs.trial.subset r.region_in).lower (by enat_omega)).add
      (((r.tap.cut_jbd r.lt hw.jets hk).subset (fun _ hx => hx.1)).lower (by enat_omega))
  exact {
    toBlockOK := hs.ok (by enat_omega)
      (reg_of_sub (fun _ hx => (r.cycle.field _ hx.2).lower (by enat_omega)) jets)
      (fun _ hx => (h _ hx).1)
    cap := ⟨hs.near.gauge.trans cap.gauge, hs.near.constraint.trans cap.constraint,
      hs.near.scale.trans cap.scale⟩
    solves := fun _ hx => (h _ hx).2
    jets := jets
    far := fun _ hx => by
      simp [fill, (q.outside (v := v) (r.tap.sep.2.le.trans hx)).eq_of_nhds,
        (r.tap.cut_zero w hx).self_of_nhds] }

end Splice

/-! ### Cauchy seams -/

theorem periodic_data {v : TenF} (hp : Periodic v L) : ydata v (a+L) = ydata v a :=
  Prod.ext (funext (hp.cons a)) (funext ((periodic_pds hp [0]).cons a))

namespace Splice

variable (q : r.Splice b) {w : TenF}

def pair (d : Datum) (y : X 3) := (d.1 y, d.2 y)

/-- The fill formula holds for the Cauchy data too. -/
def Traced (v w : TenF) : Prop :=
  ∀ t ∈ Icc a (a+L), ∀ y ∈ ball R, pair (ydata (q.fill v w) t) y =
    pair (ydata g₀ t) y + (1 - q.mask.χ y) • (pair (ydata v t) y - pair (ydata g₀ t) y)
      + r.tap.χ y • pair (ydata w t) y

theorem traced {β} (hi : q.Input ε s v)
    (hu : r.Output s v β (q.fill v w)) (hw : COn 2 w W) : q.Traced v w := by
  intro t ht y hy
  have := r.order
  have hx : X.cons t y ∈ box R a L := ⟨ht, by simpa⟩
  have he (z) : slice (q.fill v w) z y =
      slice g₀ z y + (1 - q.mask.χ y) • (slice v z y - slice g₀ z y) +
      r.tap.χ y • slice w z y := by simp [fill, trial, Taper.cut, Taper.mask, slice]
  refine Prod.ext (he t) ?_
  apply (hasDerivAt_slice ((hu.field _ hx).diff (by enat_omega))).unique
  simp only [he, pair, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
  have hg := (r.cycle.field _ hx.2).diff (by enat_omega)
  refine HasDerivAt.add (HasDerivAt.add (hasDerivAt_slice hg) ?_)
    ((hasDerivAt_slice ((hw _ hx.1).diff (by decide))).const_smul (r.tap.χ y))
  by_cases hc : y ∈ ann b R
  · have hv : DifferentiableAt ℝ v (X.cons t y) := by
      rw [← sub_add_cancel v g₀]
      exact ((hi.2.1.smooth _ ⟨ht, by rw [X.tail_cons]; exact hc⟩).diff (by enat_omega)).add hg
    exact ((hasDerivAt_slice hv).sub (hasDerivAt_slice hg)).const_smul (1 - q.mask.χ y)
  · simp only [(q.mask.core (q.off hy hc)).self_of_nhds, sub_self, zero_smul]
    exact hasDerivAt_const ..

variable {q} in
theorem Traced.seam (h : q.Traced v w) {v' w'} (h' : q.Traced v' w')
    (he : PairOn (ann b R) (ydata v (a+L)) (ydata v' a))
    (hw : ydata w (a+L) = ydata w' a) :
    PairOn (ball R) (ydata (q.fill v w) (a+L)) (ydata (q.fill v' w') a) := by
  suffices EqOn (pair (ydata (q.fill v w) (a+L))) (pair (ydata (q.fill v' w') a)) (ball R) from
    ⟨fun _ hy => congrArg Prod.fst (this hy), fun _ hy => congrArg Prod.snd (this hy)⟩
  intro y hy
  rw [h _ r.right y hy, h' _ r.left y hy, periodic_data r.cycle.periodic_g, hw]
  by_cases hc : y ∈ ann b R
  · simp only [pair, he.1 hc, he.2 hc]
  · simp [(q.mask.core (q.off hy hc)).self_of_nhds]

end Splice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig
