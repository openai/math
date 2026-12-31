module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.RigNPolygonFestivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates.Music
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Camera
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates

/-!
# Gate requirements through placement (Nb2)

Choose the nominal gate frames and a seed for actualizing them. After
placement we'll read the desired data in

* repaired cameras at logic gates;
* cameras reframed against the transported seed at write gates.

We check that they have moved negligibly compared with the tilt. We use

* separation from dirty holes at logic gates,
* the high-precision ballast estimates at write gates,
* the fact that smooth operations (in local parameters set before
  placing) respect small errors at level 1.

We check continuity for use in strong play, then assemble the strong
programming stage as `StrongLaw`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Common setup.

set_option linter.unusedSectionVars false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates

open _root_.Set _root_.Filter Cal SmoothBranching.Code SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Spin Palette
open Branching.Rig.Flight (redMetric)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix

section Focus
variable [SiteCore] [HeaderFace]

section

variable {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
include hs

lemma red_beam (t : ℝ) : Spin.Beam (redMetric s t) (s.red t).2 :=
  ⟨(hs.lives_red t t).start.1.sliced, red_ne_p hs t⟩

lemma screen_pos [CurvatureAPI] (P : Palette) (h : Pos (redMetric s 0) (s.red 0).2 (P.seed s)) (t : ℝ) :
    Pos (redMetric s t) (s.red t).2 (P.screen s t) := by
  have l := hs.lives_red 0 t
  rw [redMetric, ← hs.pRay_red 0 t]
  exact (moved_pos l h).rescale (inv_pos.mpr (rad_pos_iff.mpr l.finish.2))

end

def Primed (s : Shell) (P : Palette) : Prop :=
  (Cone.ofSlice (redMetric s 0)).time (P.init 0) ∧
    InitOK (redMetric s 0) (s.red 0).2 (P.init 0) (P.init 1) (P.init 2)

lemma Primed.seed {s : Shell} {P : Palette} (h : Primed s P)
    {φ : Farm} {r : ℝ} (hs : Header φ r s) : Pos (redMetric s 0) (s.red 0).2 (P.seed s) :=
  h.2.pos (red_beam hs 0).sliced h.1

lemma primed_exists {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s) : ∃ P, Primed s P := by
  have b := red_beam hs 0
  obtain ⟨T, ht⟩ := b.sliced.good.exists_time
  obtain ⟨e, he⟩ := exists_pos b.sliced b.ne
  exact ⟨⟨0, ![T, e 0, e 1]⟩, ht, he.initOK b.sliced _⟩

/-! ## Refocus -/

section Refocus

/-- Nominal frames before placement. At writes, their observer is
arbitrary, but the frames are constructed from the common seed by
transport along red at the host. -/
structure Focus (P : Hy Palette) (D : Reel) (τ : Hy Tune) : Prop extends Deck D τ P.A where
  seed : Std 1 P.init
  prime : Ev (Primed D.s P)
  writes {l} : l ∈ D.c.gates → ¬l.Emits →
    Ev (P.A.Exhibits D l (P.screen D.s (τ.gateTime D.w l)))

namespace Timing

variable {D : Reel} {τ : Hy Tune} (h : Timing D τ)
include h

lemma repeated (l : Hy Gate) :
    Ev (D.s.red (τ.gateTime D.w l) = D.s.red (D.time l) ∧
      D.s.i (tx (τ.gateTime D.w l) (D.x l)) = D.G l) := by
  filter_upwards [h.base l] with _ b
  obtain ⟨n, e⟩ := b
  rw [gateTime, e, h.reel.clean]
  have c := (chorus h.reel.host).int_mul n
  exact ⟨c.red _, c.clean.met _ _⟩

lemma written (l : Hy Gate) :
    Ev (¬l.Emits → D.s.red (τ.gateTime D.w l) = D.wr ∧
      redMetric D.s (τ.gateTime D.w l) = D.G l) := by
  filter_upwards [h.repeated l] with i e hl
  obtain ⟨a, b⟩ := e
  rw [Reel.time, ite_eq_right hl] at a
  rw [Reel.x, ite_eq_right hl] at b
  exact ⟨a, by rw [redMetric, a]; exact b⟩

lemma focus [CurvatureAPI] : ∃ P : Hy Palette, Focus P D τ := by
  obtain ⟨P, hP⟩ := primed_exists h.reel.host
  have s := screen_pos h.reel.host P (hP.seed h.reel.host)
  let e : Hy (Gate → Pair) := P.screen D.s ∘ τ.gateTime D.w
  have se : Std 1 e := h.timeStd.map (P.screen D.s ∘ ·)
  have pe : Ev (∀ l ∈ D.c.gates, ¬l.Emits → Pos (D.G l) D.wr.2 (e l)) := by
    refine ev_forall.mpr fun l => ?_
    filter_upwards [h.written l] with i r _ hl
    rw [← (r hl).1, ← (r hl).2]
    exact s _
  obtain ⟨A, d, a⟩ := h.deck se pe
  exact ⟨⟨A, P.init⟩, d, .const _, .of_forall hP, fun hl hn => a.mono fun u => u _ hl hn⟩

end Timing
end Refocus

end Focus

namespace Blur

open SmoothBranching.Ultra.Budget

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x y : Hy E} {r : Hy ℝ} (h : Blur r x y)
include h

lemma cd [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F)
    (hd : Ev (ContDiffAt ℝ 1 f x)) : Blur r (f x) (f y) :=
  h.map (.const f) (hd.mono fun c => c.differentiableAt (by simp))

lemma ev (p : E → Prop) (hp : Ev (∀ᶠ z in 𝓝 x, p z)) : Ev (p y) :=
  h.near.ev (.const p) hp

lemma weaken {s : Hy ℝ} (hs : s ≲[level 1] 1) (hrs : r ≲[level 1] s) : Blur s x y :=
  ⟨h.std, by ugrow [h.error, hrs], hs⟩

lemma fixed {z : Hy F} (sz : Std 1 z) : Blur r z z :=
  ⟨sz, by simp only [sub_self, norm_zero]; ugrow [h.error], h.small⟩

end Blur

variable [SiteCore] [HeaderFace]

/-- Perturbation by a strong placement, for frame use. -/
structure FlightOK (P : Hy Palette) (D : Reel) (τ : Hy Tune) (s : Hy Shell) : Prop
    extends Focus P D τ where
  header : Ev (Header D.φ 0.200 s)
  period : Ev (s.P = τ.P)
  ball : Ev (Flight.Ballist D.s s τ.b)
  clean {l} : l ∈ D.c.emitters → Ev (Palette.gate D τ s l ∉ s.dirty)

namespace FlightOK

variable {P : Hy Palette} {D : Reel} {τ : Hy Tune} {s : Hy Shell} (h : FlightOK P D τ s)
include h

def band (τ : Tune) := τ.b ^ 6900

open SmoothBranching.Ultra.Budget

lemma weaken {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (z : Blur (band τ) x y) : Blur (δ τ) x y :=
  z.weaken (by ugrow [h.δ₁]) (by unfold band δ; ugrow [h.b₁])

lemma red {t : Hy ℝ} (st : Std 1 t) : Blur (band τ) (D.s.red t) (s.red t) :=
  ⟨st.map _, by unfold band; vgrow [h.ball.mono (fun b => b.red t), h.b₁, h.b_pos], by unfold band; ugrow [h.b₁]⟩

lemma met {t : Hy ℝ} (st : Std 1 t) : Blur (band τ) (redMetric D.s t) (redMetric s t) :=
  ⟨st.map _, by unfold band; vgrow [h.ball.mono (fun b => b.red_metric t), h.b₁, h.b_pos],
    (h.red st).small⟩

def paletteData (s : Shell) (P : Palette) :=
  (redMetric s 0, (s.red 0).2, P.init 0, P.init 1, P.init 2)

lemma palette : Blur (band τ) (paletteData D.s P) (paletteData s P) := by
  have bp := (h.red (.const 0)).cd Prod.snd (.of_forall contDiffAt_snd)
  exact (h.met (.const 0)).prod (bp.prod (bp.fixed (by ustd [h.seed])))

lemma reseed : Ev (Primed s P) := by
  refine h.palette.ev (fun x => (Cone.ofSlice x.1).time x.2.2.1 ∧
    InitOK x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ?_
  filter_upwards [h.prime] with i p
  exact (eventually_time p.1 (continuous_fst.tendsto (paletteData D.s P)) continuousAt_snd.snd.fst).and
    (p.2.eventually (red_beam h.reel.host 0).sliced p.1)

lemma seed_blur : Blur (band τ) (P.seed D.s) (P.seed s) :=
  h.palette.cd (fun x => init x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (h.prime.mono fun p => p.2.cd (red_beam h.reel.host 0).sliced p.1)

lemma screen {t : Hy ℝ} (st : Std 1 t) (ht : Ev (t ∈ Icc 0 τ.P)) :
    Blur (δ τ) (P.screen D.s t) (P.screen s t) := by
  have close : Ev (dist (P.seed s) (P.seed D.s) ≤ τ.b ^ 6900) := by
    have e := h.seed_blur.abs
    unfold band at e
    vgrow [e, h.b_pos]
  have moved : Ev (dist (P.screen s t) (P.screen D.s t) ≤ τ.b ^ 6500) := by
    filter_upwards [close, h.prime, h.reseed, h.ball, h.header, ht, h.period] with i c p r b hd ht e
    exact b.moved _ _ (p.seed h.reel.host).toScreen (r.seed hd).toScreen c _ (by rwa [e])
  exact ⟨by unfold Palette.screen; ustd [h.seed_blur.std, st],
    by unfold δ; vgrow [moved, h.b₁, h.b_pos], by ugrow [h.δ₁]⟩

lemma stamp (l : Gate) : Std 1 (τ.gateTime D.w l) := h.timeStd.app (.const _)

variable {l : Gate}

lemma record (hl : ¬l.Emits) : Blur (δ τ) D.wr (s.red (τ.gateTime D.w l)) :=
  (h.weaken (h.red (h.stamp l))).congr ((h.written l).mono fun a => (a hl).1) (.of_forall rfl)

lemma station (l : Gate) : Blur (δ τ) (D.x l) (sp (Palette.gate D τ s l)) := by
  simp only [Palette.gate, Reel.x]
  split
  · simp only [sp_tx]
    exact (h.weaken h.palette).fixed (.const _)
  · simp only [redEvent, sp_tx]
    exact (h.record (by assumption)).cd Prod.fst (.of_forall contDiffAt_fst)

lemma sliced (hl : l ∈ D.c.gates) :
    Ev (Sliced (s.i (Palette.gate D τ s l))) := by
  by_cases e : l.Emits
  · filter_upwards [h.clean (D.c.mem_emitters.mpr ⟨hl, e⟩), h.header] with i c hd
    rw [(Shell.notMem_dirty_imp.mp c (by norm_num [Palette.gate, e])).eq_of_nhds]
    exact (vault_reg hd (by norm_num [Palette.gate, vault, e])).sliced
  · simp only [Palette.gate, ite_eq_right e]
    exact h.header.mono fun hd => (red_beam hd _).sliced

lemma metric (hl : l ∈ D.c.gates) :
    Blur (δ τ) (D.G l) (s.i (Palette.gate D τ s l)) := by
  by_cases e : l.Emits
  · refine ⟨.const _, ?_, by ugrow [h.δ₁]⟩
    have d : Ev (dist (s.i (Palette.gate D τ s l)) (D.G l) < τ.b ^ 900000) := by
      filter_upwards [h.clean (D.c.mem_emitters.mpr ⟨hl, e⟩), h.repeated l, h.ball] with i c r b
      rw [(Shell.notMem_dirty_imp.mp c (by norm_num [Palette.gate, e])).eq_of_nhds,
        ← r.2, Reel.x, ite_eq_left e, h.reel.clean, Palette.gate, ite_eq_left e]
      exact b.metric _ (by norm_num)
    unfold δ
    vgrow [d, h.b₁, h.b_pos]
  · simp only [Palette.gate, ite_eq_right e]
    exact (h.weaken (h.met (h.stamp l))).congr
      ((h.written l).mono fun a => (a e).2) (.of_forall rfl)

lemma data_blur (hl : l ∈ D.c.gates) :
    Blur (δ τ) (D.G l, P.A l) (s.i (Palette.gate D τ s l), P.A l) :=
  (h.metric hl).prod ((h.metric hl).fixed (h.std.app (.const _)))

lemma nominal (hl : l ∈ D.c.gates) : Ev (Camera (D.G l) (P.A l)) :=
  h.ready.mono fun r => (r.lens hl).camera

lemma repair (hl : l ∈ D.c.gates) :
    Ev (RepairOK (s.i (Palette.gate D τ s l)) (P.A l)) := by
  have r := (h.data_blur hl).ev (fun x => x.1.IsSymm → RepairOK x.1 x.2)
  refine ev_imp.mp (r ?_) ((h.sliced hl).mono fun b => b.isSymm)
  filter_upwards [h.nominal hl] with i c
  apply (eventually_nhdsWithin_iff (s := {z : Mat 4 4 × Mat 4 4 | z.1.IsSymm})).mp
  exact c.repairOK.eventually (continuousAt_fst.mono_left nhdsWithin_le_nhds)
    (continuousAt_snd.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin

lemma lens [CurvatureAPI] (hl : l ∈ D.c.gates) : Ev (Lens (s.i (Palette.gate D τ s l)) (P.glass D τ s l)) := by
  filter_upwards [h.sliced hl, h.repair hl, h.header, h.reseed] with i sl r hd p
  refine ⟨sl, ?_⟩
  simp only [glass]
  split
  · exact r.camera
  · refine Pos.camera ?_ sl r.time
    rw [Palette.gate, ite_eq_right (by assumption)]
    exact screen_pos hd P (p.seed hd) _

lemma ok [CurvatureAPI] : Ev (P.OK D τ s) := by
  have r : Ev (∀ l ∈ τ.c.gates, RepairOK (s.i (Palette.gate D τ s l)) (P.A l)) :=
    h.gates (fun _ => h.repair)
  have c : Ev (∀ l ∈ τ.c.gates, Lens (s.i (Palette.gate D τ s l)) (P.glass D τ s l)) :=
    h.gates (fun _ => h.lens)
  filter_upwards [r, c, h.reseed] with i r c p
  exact ⟨p.1, p.2, fun hl => r _ (τ.c.mem_emitters.mp hl).1,
    fun hl => (r _ (τ.c.mem_writes.mp hl).1).time, c _⟩

lemma glass (hl : l ∈ D.c.gates) : Blur (δ τ) (P.A l) (P.glass D τ s l) := by
  simp only [Palette.glass]
  split
  · refine ((h.data_blur hl).cd (fun x => Spin.repair x.1 x.2)
      ((h.nominal hl).mono fun c => c.repairOK.cd)).congr ?_ (.of_forall rfl)
    exact (h.nominal hl).mono fun c => c.repair_eq
  rename_i w
  have te : Ev (τ.gateTime D.w l ∈ Icc 0 τ.P) := by
    filter_upwards [h.gate_time, h.gate hl, h.H_pos] with i e g hp
    exact ⟨(hp.trans (e l g).1).le, ((e l g).2.trans (sub_lt_self _ hp)).le⟩
  have b : Spin.Beam (D.G l) D.wr.2 := ⟨h.reel.sliced _, red_ne_p h.reel.host _⟩
  have col : Std 1 ((P.A l).col 0) := h.std.map (fun A => (A l).col 0)
  have args := (h.metric hl).prod (((h.record w).cd Prod.snd (.of_forall contDiffAt_snd)).prod
    (((h.record w).fixed col).prod (h.screen (h.stamp l) te)))
  exact (args.cd (fun x => frame x.1 x.2.1 x.2.2.1 x.2.2.2)
    ((h.nominal hl).mono fun c => b.cd_frame c.time _)).congr (h.writes hl w) (.of_forall rfl)

end FlightOK

omit [SiteCore] [HeaderFace] in
lemma demand_cd {F : Mat 4 4} (h : F.det ≠ 0) (k : V 4) :
    ContDiffAt ℝ 1 (fun M => demand M k) F :=
  ((contDiffAt_id.matrix_inv h).matrix_transpose.matrix_mulVec contDiffAt_const).sp

lemma FlightOK.want {P : Hy Palette} {D : Reel} {τ : Hy Tune} {s : Hy Shell}
    (h : FlightOK P D τ s) {a} (ha : a ∈ D.c.arms) :
    Blur (δ τ) (P.A.mom D a) (P.want D τ s a) :=
  let hl := (D.c.mem_arms.mp ha).1
  (h.glass hl).cd _ ((h.nominal hl).mono fun c => demand_cd c.det.ne' _)

/-! ## Continuity in a strong family -/

open SmoothBranching.Rig.Strong

structure Vibe (φ : Farm) (K : Set Desk) (s : Desk → Shell) : Prop where
  header : ∀ t ∈ K, Header φ 0.200 (s t)
  strong : ∀ t ∈ K, StrongShell φ (𝓝[K] t) s (s t)
  tracks : ∀ t ∈ K, TendsCOn 2 (𝓝[K] t) (fun x => (s x).i) (s t).i univ

lemma Vibe.of_tracks {φ : Farm} {K : Set Desk} {s : Desk → Shell}
    (headers : ∀ t ∈ K, Header φ 0.200 (s t))
    {p n : ℕ} (same : ∀ t ∈ K, (s t).p = p) (hj : φ.j ≤ n) (hn : 2 ≤ n)
    (tg : Tracks n K (Shell.g ∘ s)) (tf : Tracks n K (Shell.f ∘ s)) :
    Vibe φ K s where
  header := headers
  strong t ht := {
    same := eventually_nhdsWithin_of_forall fun _ hx => (same _ hx).trans (same _ ht).symm
    coated := eventually_nhdsWithin_of_forall fun _ hx => (headers _ hx).coated
    tends := fun _ h => (tg t ht _ h).of_le (by exact_mod_cast hj)
    tends_f := fun _ h => (tf t ht _ h).of_le (by exact_mod_cast hj)
  }
  tracks t ht := Cyl.tendsCOn_back (by decide) (fun _ h => (tg t ht _ h).of_le (by exact_mod_cast hn)) .i

namespace Vibe

variable [HeaderStrong] {φ : Farm} {K : Set Desk} {s : Desk → Shell}
    (h : Vibe φ K s) {t : Desk} (ht : t ∈ K)
include h ht

lemma red (u : ℝ) : Tendsto (fun x => (s x).red u) (𝓝[K] t) (𝓝 ((s t).red u)) :=
  (((h.header t ht).faceConvergence (h.strong t ht)).red u trivial).tendsto_apply tendsto_const_nhds

lemma redMet (u : ℝ) :
    Tendsto (fun x => redMetric (s x) u) (𝓝[K] t) (𝓝 (redMetric (s t) u)) :=
  (h.tracks t ht _ trivial).tendsto_apply
    (((txCLE 3).continuous.tendsto _).comp ((tendsto_const_nhds (x := u)).prodMk_nhds (h.red ht u).fst_nhds))

lemma regular (u : ℝ) :
    ∀ᶠ y in (𝓝[K] t) ×ˢ 𝓝 (redEvent (s t) u), Regular (s y.1).i y.2 := by
  have hv : redEvent (s t) u ∈ vault := by
    have a := (red_in_band (h.header t ht) u).2
    rw [vault, mem_ofPred_eq, redEvent, sp_tx]
    exact a.trans (by norm_num)
  filter_upwards [tendsto_fst self_mem_nhdsWithin, tendsto_snd (vault_open.mem_nhds hv)]
    with y (hy : y.1 ∈ K) hv
  exact (h.header _ hy).setting.setup.regular _ (vault_sub hv)

variable {P : Palette} {D : Reel} {τ : Tune} (hp : P.OK D τ (s t))
include hp

lemma seed : Tendsto (fun x => P.seed (s x)) (𝓝[K] t) (𝓝 (P.seed (s t))) := by
  have a := (hp.seed.cd (n := 0) (red_beam (h.header t ht) 0).sliced hp.time).continuousAt.tendsto
  have b := ((h.redMet ht 0).prodMk_nhds ((h.red ht 0).snd_nhds.prodMk_nhds
    (tendsto_const_nhds (x := (P.init 0, P.init 1, P.init 2)))))
  have c := a.comp b
  unfold redMetric at c
  unfold Palette.seed redEvent
  exact c

lemma screen (u : ℝ) :
    Tendsto (fun x => P.screen (s x) u) (𝓝[K] t) (𝓝 (P.screen (s t) u)) := by
  have hd := h.header t ht
  have near := ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
    ((h.red ht 0).prodMk_nhds (tendsto_const_nhds (x := u)))).prodMk_nhds (h.seed ht hp)
  unfold Palette.screen
  have c := (tends_moved (hd.lives_red 0 u) le_rfl (by simp)
    (fun _ _ => h.tracks t ht _ trivial) (by
      intro v _
      have e : event (s t).i 0 ((s t).red 0) v = redEvent (s t) v := by
        rw [redEvent, ← hd.pRay_red 0 v]
        rfl
      rw [e]
      exact h.regular ht _) _).tendsto_apply near
  unfold inputs at c
  exact c

lemma glass {l} (hl : l ∈ τ.c.gates) :
    Tendsto (fun x => P.glass D τ (s x) l) (𝓝[K] t) (𝓝 (P.glass D τ (s t) l)) := by
  let u := τ.gateTime D.w l
  by_cases he : l.Emits
  · have r := hp.logic (τ.c.mem_emitters.mpr ⟨hl, he⟩)
    rw [gate, ite_eq_left he] at r
    simp only [Palette.glass, gate, ite_eq_left he]
    have met := (h.tracks t ht (tx u 0) trivial).tendsto_apply tendsto_const_nhds
    have c := (r.cd (n := 0)).continuousAt.tendsto.comp (met.prodMk_nhds tendsto_const_nhds)
    exact c
  have w := hp.write (τ.c.mem_writes.mpr ⟨hl, not_not.mp he⟩)
  rw [gate, ite_eq_right he] at w
  have f := (red_beam (h.header t ht) u).cd_frame (n := 0) w (P.screen (s t) u)
  have c := f.continuousAt.tendsto.comp
    ((h.redMet ht u).prodMk_nhds ((h.red ht u).snd_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (h.screen ht hp u))))
  unfold redMetric at c
  simp only [Palette.glass, gate, ite_eq_right he, redEvent]
  exact c

lemma want {a} (ha : a ∈ τ.c.arms) :
    Tendsto (fun x => P.want D τ (s x) a) (𝓝[K] t) (𝓝 (P.want D τ (s t) a)) := by
  have l := (τ.c.mem_arms.mp ha).1
  unfold Palette.want
  have c := (demand_cd (hp.lens l).camera.det.ne' (D.d.normal a)).continuousAt.tendsto.comp
    (h.glass ht hp l)
  exact c

end Vibe

/-! ## Gate and ray test at one game leaf -/

open SmoothBranching.Geometry

/-- A strong dial response at one parameter. -/
structure Take (P : Hy Palette) (D : Reel) (τ : Hy Tune) (L : Hy Leaf) : Prop
    extends Focus P D τ where
  cut : Ev (L.B.R = 0.200)
  header : Ev (Header D.φ 0.200 L.s)
  period : Ev (L.s.P = τ.P)
  valid : Ev (L.p.Valid τ L.s.i)
  stylePlay : Player.Style L.p τ D.M L.s.i
  booth : Booth L.p.toDrum L.B.m τ D.w L.B.f L.B.g L.B.slots
  desk : Ev (L.B.f = P.A.desk D τ L.d)
  monitor : Monitor D L.B.g (pin τ)
  live : Live L.p L.B.m τ L.B.g L.s.i
  ward : Ward L.p τ L.B.g L.s.i
  ball : Ev (Flight.Ballist D.s L.s τ.b)
  recut : ∃ v : Hy ℝ, Near atTop v ∧ Ev (Flight.Recut D.s L.s v)
  dirt : Ev (∀ x ∈ L.s.dirty, ∃ y ∈ floorplan τ L.p, dist x y ≤ τ.b ^ 900000)

variable [Flight.RecutAPI] [ICycleAPI]

namespace Take

variable {D : Reel} {τ : Hy Tune} {P : Hy Palette} {L : Hy Leaf} (h : Take P D τ L)
include h

lemma flight : FlightOK P D τ L.s where
  toFocus := h.toFocus
  header := h.header
  period := h.period
  ball := h.ball
  clean {l} hl := by
    obtain ⟨g, e⟩ := D.c.mem_emitters.mp hl
    have gain : Ev (τ.b ^ 900000 < τ.b ^ 400) := by ugrow [h.b, h.b_pos]
    filter_upwards [h.booth.positions, h.booth.opens, h.dirt, h.desk, h.gate g, h.score, gain]
      with i p o d f g sc gain dirty
    obtain ⟨_, ⟨k, hk, rfl⟩, b⟩ := d _ dirty
    let a : Hb.Arm := .into ⟨l, 0⟩
    have ha : a ∈ τ.c.arms := τ.c.mem_arms.mpr ⟨g, fun q => by cases q⟩
    have atgate : L.p.z (τ.gate a 0) = Palette.gate D τ L.s l := by
      rw [o.gate ha, f, Frames.desk_logic _ _ _ _ a.gate e, Palette.gate, ite_eq_left e]
      simp only [Int.cast_zero, zero_mul, add_zero]
      rfl
    rw [← atgate, dist_comm] at b
    refine gain.not_ge ((p.sep hk.corner (sc.gate_post ha _) ?_).trans b)
    rw [hk.fixed, sc.place_gate]
    exact fun c => τ.not_corner_gate a 0 (c ▸ hk.corner)

lemma sky : Sky D L.B.R L.s ∧ ∃ c : Hy Corr, ITracks L.s c D.s Sector.R := by
  obtain ⟨v, hv, r⟩ := h.recut
  obtain ⟨⟨c, hc⟩, k⟩ := Flight.Recut.unpack h.reel.host hv r
  have m := hc.transfer h.reel.host (h.header.mono fun a => ⟨_, _, a⟩)
  refine ⟨Sky.build h.reel.toBase ?_ m ?_, c, m⟩
  · filter_upwards [h.cut, h.header] with i e hd
    rwa [e]
  intro q hq
  rw [← h.reel.clean]
  obtain ⟨n, e⟩ := ev_exists.mp hq
  have sub : vault ⊆ {z | rad (sp z) < 0.14} := fun _ hx =>
    (show _ < (0.110 : ℝ) from hx).trans (by norm_num)
  refine ⟨vault_open, fun _ hx => (k n).regular _ (sub hx), ?_, ?_⟩
  · intro x hx
    filter_upwards [(k n).eventually_regular _ (sub hx), tendsto_fst.eventually e] with i p e
    dsimp only at *
    rwa [e]
  · intro x hx
    refine ((k n).metric _ (sub hx)).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually e] with i e
    dsimp only at *
    rw [e]

lemma scene : Scene D τ L.p L.s L.B :=
  ⟨h.toTiming, h.period, h.sky.1, h.valid, h.stylePlay, h.booth, h.monitor, h.live, h.ward⟩

lemma check [CurvatureAPI] : Soundcheck P D τ L :=
  ⟨h.scene, h.toDeck, h.desk, h.flight.ok, fun ha => (h.flight.want ha).abs,
    fun _ => (h.flight.station _).abs⟩

end Take

/-! ## Strong play with the placed gates -/

/-- Strong family (internal part). -/
structure Venue (D : Reel) (τ : Tune) (K : Set Desk) (f : Desk → Leaf)
    (q : Profile) (β θ : ℝ) : Prop where
  maps : MapsTo (fun x => (f x).d) K cube
  dial : ContinuousOn (fun x => (f x).d) K
  family : Player.Family (fun x => (f x).p) K τ (fun x => (f x).s.i)
  pulse : ∀ x ∈ K, (f x).p.Pulses τ q (τ.amp β θ (f x).d)
    (fun t => (Key.shim (τ.rep t)).read (f x).d)
  vibe : Vibe D.φ K (fun x => (f x).s)
  slots {t} : τ.Step t → ContinuousOn (fun x => (f x).B.slots t 0) K

structure Setlist (P : Hy Palette) (D : Reel) (τ : Hy Tune) (K : Hy (Set Desk))
    (f : Hy (Desk → Leaf)) (q : Hy Profile) (β θ : ℝ) : Prop where
  tempo : Tempo τ
  field : Ev (Venue D τ K f q β θ)
  play (x : Hy Desk) : Ev (x ∈ K) → Take P D τ (f x)

def game (P : Palette) (D : Reel) (τ : Tune) (K : Set Desk) (f : Desk → Leaf) : Game where
  T := K
  dial x := (f x).d
  card x := P.card D τ (f x)
  index e := (linkBeat τ e).i

namespace Setlist

variable [HeaderStrong]
    {P : Hy Palette} {D : Reel} {τ : Hy Tune} {K : Hy (Set Desk)}
    {f : Hy (Desk → Leaf)} {q : Hy Profile} {β θ : ℝ}
    (h : Setlist P D τ K f q β θ)
include h

lemma on [CurvatureAPI] : Ev ((game P D τ K f).Play τ q D.M β θ) := by
  have g : Ev (∀ x ∈ K,
      (P.card D τ (f x)).Ready τ D.M (game P D τ K f).index (f x).d ∧
      P.OK D τ (f x).s ∧
      (f x).B.f = P.A.desk D τ (f x).d) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      let k := (h.play x hx).check
      k.ready.and (k.ok.and k.desk)
  filter_upwards [h.field, h.tempo.score, g] with i b sc g
  refine ⟨b.maps, b.dial, fun _ hx => (g _ hx).1, b.pulse, b.family, ?_, ?_, ?_⟩
  · intro l hl
    change ContinuousOn (fun x => (P.card D τ (f x)).target l) K
    simp only [card]
    split
    · exact (placeKey_continuous l).comp_continuousOn b.dial
    refine ContinuousOn.sub ?_ ?_
    · refine ((P.A.desk_x D τ l).comp_continuousOn b.dial).congr ?_
      intro x hx
      exact congrArg (fun F : Prelude => F.x l) (g x hx).2.2
    · exact fun _ hx => (b.vibe.red hx _).fst_nhds
  · intro a ha x hx
    exact b.vibe.want hx (g _ hx).2.1 ha
  · intro e he
    exact b.slots (linkStep sc he)

end Setlist

/-- Success, for use at the barrier. -/
structure Success (D : Reel) (τ : Tune) (L : Leaf) (w : ℝ) (q : Hb.Program) : Prop where
  mark : Hb.IsMarked (job D τ) L.s.i q
  geo : Hb.MarkedGeo τ.c L.s.P Sector.R L.s.i L.s.sheet L.s.src L.s.sink q
  period : L.s.P = τ.P
  lawn : ∃ Y, Lawn D τ L q w Y

def Finish (D : Reel) (τ : Tune) (K : Set Desk) (f : Desk → Leaf) (w : ℝ) : Prop :=
  ∃ W, Reap K (fun x => (f x).d) W ∧ ∃ q, ContinuousOn q W ∧
    ∀ x ∈ W, Success D τ (f x) w (q x)

variable [Sheet.LabelAPI] [Sheet.GentleTransferAPI] [Sheet.BasinAPI] [Hb.EndAPI]
  [Lor.PathCalc] [Sheet.ArenaAPI] [Hb.ReadingAPI] [Hb.MarkAPI]
  [Hb.Skill] [Hb.SkillAPI] [Hb.CellAPI]

def CenterRound (D : Reel) : Prop :=
  IsRound (D.g 0) (upright D.g 0) 0.0001

variable [CurvatureAPI]

lemma Take.success {D : Reel} {τ : Hy Tune} {P : Hy Palette} {L : Hy Leaf}
    (h : Take P D τ L) (r : CenterRound D) {w : ℝ} (hw : 0 < w)
    {η : Hy ℝ} {m : Hy Medal} (e : η ≺ 1) (g : Ev (m.Gold τ (P.card D τ L) D.Λ η)) :
    Ev (Recital P D τ L m η ∧ Success D τ L w (P.music D τ L m)) := by
  have p := h.check.concert g e
  obtain ⟨_, k⟩ := h.sky.2
  have geo := p.register.marked k (.of_forall rfl)
  filter_upwards [p.recital, p.isMarked, geo, h.period, p.lawn hw r] with i a b c d e
    using ⟨a, b, c, d, e⟩

/-- Prepare constants for strong play; then solve. -/
theorem performance [Solver] [HeaderStrong] {D : Reel} (d : D.Good) (r : CenterRound D)
    (Λ : 0 ≤ D.Λ) {w : ℝ} (hw : 0 < w) (R : Profile.Long) :
    ∃ β θ A : ℝ, 0 < θ ∧ θ < β ∧
      ∀ (P : Hy Palette) (τ : Hy Tune) (K : Hy (Set Desk)) (f : Hy (Desk → Leaf)),
      Ev (A ≤ τ.A) → Setlist P D τ K f (R.p τ.L) β θ →
        Ev (Finish D τ K f w) := by
  obtain ⟨β, θ, A, a, b, win⟩ := Solver.win R D.M D.Λ ((by norm_num : (1:ℝ) ≤ 2).trans d.bound) Λ
  refine ⟨β, θ, A, a, b, ?_⟩
  intro P τ K f large h
  obtain ⟨η, e, g⟩ := win τ h.tempo.style large (game P D τ K f) h.on
    (fun x hx => (h.play x hx).stylePlay)
  have good : Ev (∀ x ∈ K, ∀ m : Medal, m.Gold τ (P.card D τ (f x)) D.Λ η →
      Recital P D τ (f x) m η ∧ Success D τ (f x) w (P.music D τ (f x) m)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun _ =>
      ev_imp.mpr ((h.play x hx).success r hw e)
  filter_upwards [g, good, h.field, h.on] with i wi gg b o
  obtain ⟨W, m, reap, mf, mg⟩ := wi
  have success x (hx : x ∈ W) := gg x (reap.subset hx) _ (mg x hx)
  exact ⟨W, reap, fun x => P.music D τ (f x) (m x),
    continuous_music (fun x hx => (success x hx).1) reap.subset b.family.toFamily
      o.seat (fun _ hx => b.vibe.red hx _) mf,
    fun x hx => (success x hx).2⟩

end

/-! ## Assembly of the strong stage -/

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates

open Set Filter Cal SmoothBranching.Code SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Geometry SmoothBranching.Rig.Strong Mirror Mirror.Festival
open SmoothBranching.Hb (Arm)
open scoped Topology Matrix.Norms.Elementwise
sb_fix_matrix

variable [SiteCore]

namespace Session

variable [HeaderFace]
    {D : Reel} {τ : Hy Tune} {A : Hy Frames} {d : Hy Desk} {g : Hy Met}
    (h : Session D τ A d g) {a : Arm} (ha : a ∈ D.c.arms)
include h ha

local notation "F" => A.desk D τ d

lemma write_pos (hw : ¬a.gate.Emits) : ‖(F).x a.gate‖ ≐ 1 := by
  apply unit (h.listens ha).fst
  rw [show (D.seat a).1 = D.x a.gate from rfl, Reel.x, ite_eq_right hw]
  exact rad_pos_iff.mp ((by norm_num : (0:ℝ)<0.0995).trans (red_in_band h.reel.host D.w).1)

lemma trail {u : Hy ℝ}
    (hu : Ev (u ∈ uIcc (τ.gateTime D.w a.gate) (τ.termTime a))) :
    ‖(ray g (τ.gateTime D.w a.gate) ((F).seat a) u).2‖ ≐ 1 := by
  have hs := clockGate D τ a.gate
  obtain ⟨t, ht, hu⟩ := hs.interval (h.term a) hu
  have k := (h.reel.line ha).through.sub ht
  have p := h.monitor.pan h.reel.toBase (h.base a.gate)
  exact unit (p.ray_near hs (h.listens ha) hu k).snd k.lives.finish.2

lemma pitch :
    ‖(F).back τ D.w g a -
      ray D.g (D.time a.gate) (A.seat D a) (lag τ a)‖ ≲ δ τ := by
  obtain ⟨_, _, _, _, _, _, _, clip⟩ := h.monitor.clip
  have k := clip.ray_err (h.reel.line ha).through.lives
    ((h.listens ha).prodMk (h.lag_zero a)) ((h.seat ha).prodMk (h.lag_zero a))
    (h.seatδ a) (by simp; ugrow []) (by ugrow [h.pinδ])
  refine k.congr ?_ (.of_forall rfl)
  filter_upwards [h.monitor.echo (h.base a.gate)] with i e
  rw [Prelude.back, gateTime, termTime, e.ray]

end Session

/-- Beyond timing, the agreement with a mirror brief. -/
structure Schedule (m : Brief) (f : Forte) (D : Reel) : Prop where
  good : D.Good
  farm : D.φ = m.φ
  circuit : D.c = m.c
  design : D.d = m.π.design
  Λ : D.Λ = m.θ.Λ
  shell : D.s = f.bg 0
  round : CenterRound D

variable {m : Brief} {f : Forte} {D : Reel}

lemma disk {f : Forte} (h : f.Hire m) : f.basis.K ∈ 𝓝 (0 : ℝ) :=
  Icc_mem_nhds (neg_lt_zero.mpr h.d) h.d

-- Also IsRound.smul for this change of scale.

omit [SiteCore] in
lemma round_center {g : Met} (h : IsRound (g 0) (tx 1 0) 0.0001) :
    IsRound (g 0) (upright g 0) 0.0001 := by
  let c := (Real.sqrt (-(g 0 0 0)))⁻¹
  have hp : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr h.vertical))
  rw [show upright g 0 = c • tx 1 0 by rw [← tx_smul, smul_zero, mul_one]; rfl]
  obtain ⟨E, h⟩ := h
  obtain ⟨a, ha, ea⟩ := h.axis
  exact ⟨E, { h with
    target := h.sliced.good.time_smul hp h.target
    axis := ⟨_, div_pos ha hp, by rw [smul_smul, div_mul_cancel₀ _ hp.ne', ea]⟩ }⟩

lemma schedule [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI] [Sheet.ArenaAPI]
    (v : m.Valid) (h : f.Hire m) : ∃ D, Schedule m f D := by
  have r := h.extra.round 0
  rw [tx_zero_zero] at r
  obtain ⟨F, w, p, M, g⟩ :=
    Reel.exists_good (h.header _ (mem_of_mem_nhds (disk h))) rfl r.vertical v.design
  exact ⟨_, g, rfl, rfl, rfl, rfl, rfl, round_center r⟩

variable {τ : Hy Tune} {P : Hy Palette}

namespace Schedule

variable (d : Schedule m f D)
include d

lemma monitor (h : f.Hire m) (t : Tempo τ) {x : Hy Desk} (hx : Ev (x ∈ cube)) :
    Monitor D (model f τ x) (pin τ) := by
  have small : Forte.dial τ.b x ≲ pin τ := by
    unfold Forte.dial pin
    ugrow [t.b, hx.mono (fun e => e 0)]
  apply Monitor.of_disk _ _ (p := f.p) _ _ _ small
  · obtain ⟨E, _, _, _, z, g, hz, he, hc⟩ := h.extra.disk
    exact ⟨_, _, _, inferInstance, z, g, hz.differentiableAt (by simp), he, hc⟩
  · rw [Reel.g, d.shell]; rfl
  · rw [d.shell]; rfl
  · exact eventually_mem_set.mpr (disk h) |>.mono fun _ hx => (h.header _ hx).echo
  · unfold pin at small
    ugrow [small, t.b]

/-- Our offer to the polygon placement. -/
lemma offers [HeaderFace] [Sheet.ArenaAPI] (h : f.Hire m) (p : Focus P D τ) :
    Offers f D.w D.M τ (P.A.desk D τ) := by
  have k (x : Hy Desk) (hx : Ev (x ∈ cube)) : Session D τ P.A x (model f τ x) :=
    ⟨p.toDeck, hx, d.monitor h p.toTempo hx⟩
  refine ⟨p.family _ _, fun hx => (k _ hx).prelude, ?_, ?_, ?_⟩
  · intro x a hx ha e
    obtain ⟨b, hb, eb⟩ := p.lift_arm ha
    have hw : ¬b.gate.Emits := ev_const.mp ((e.and eb).mono fun v => v.2 ▸ v.1)
    change ‖(P.A.desk D τ x).x a.gate‖ ≐ 1
    ugrow [eb.mono (fun e => congrArg (fun a : Arm => ‖(P.A.desk D τ x).x a.gate‖) e),
      (k _ hx).write_pos hb hw]
  · intro x a u hx ha hu
    obtain ⟨b, hb, eb⟩ := p.lift_arm ha
    let v : Hy (Arm → ℝ) := fun a =>
      ‖(ray (model f τ x) (τ.gateTime D.w a.gate) ((P.A.desk D τ x).seat a) u).2‖
    have e : Ev (v a = v b) := eb.mono fun e => congrArg v e
    have ub : v b ≐ 1 := (k _ hx).trail hb ((eb.and hu).mono fun z => z.1 ▸ z.2)
    change v a ≐ 1
    ugrow [e, ub]
  · intro x a hx ha
    obtain ⟨b, hb, eb⟩ := p.lift_arm ha
    have h₁ := (k x hx).pitch hb
    have h₂ := (k _ (.of_forall zero_mem_cube)).pitch hb
    have r : δ τ ≲ τ.b ^ 2000 := by unfold δ; ugrow [p.b]
    simp only [dist_eq_norm]
    let q : Hy Phase := ray D.g (D.time b.gate) (P.A.seat D b) (lag τ b)
    have e : Ev (
        (P.A.desk D τ x).back τ D.w (model f τ x) a -
        (P.A.desk D τ 0).back τ D.w (model f τ 0) a =
        ((P.A.desk D τ x).back τ D.w (model f τ x) b - q) -
        ((P.A.desk D τ 0).back τ D.w (model f τ 0) b - q)) :=
      eb.mono fun c => by rw [c, sub_sub_sub_cancel_right]
    dsimp only [q] at e
    vgrow [e, h₁, h₂, r]

end Schedule

def gig (D : Reel) (f : Forte) (τ : Tune) (P : Palette) (t : Tour) (x : Desk) : Leaf where
  s := t.d.shell x
  p := t.p x
  B := ⟨0.200, model f τ (t.d.σ x), t.wick x, P.A.desk D τ (t.d.σ x), t.slots⟩
  d := t.d.σ x

namespace Schedule

section Local

variable {R : Profile.Long} {β θ : ℝ} {s : Tune} {t : Tour}
    (h : t.Setup m f R β θ s)
include h

lemma floor {x} (hx : x ∈ t.d.T) :
    slotSet (t.a.d (t.d.σ x)) = floorplan s (t.p x) := by
  rw [h.spots hx]; ext; exact exists_congr fun _ => and_congr_right fun _ => eq_comm

lemma health {x} (hx : x ∈ t.d.T) :
    Header m.φ 0.200 (t.d.shell x) ∧ (t.d.shell x).P = s.P ∧
    (t.p x).Valid s (t.d.shell x).i ∧
    Flight.Ballist (f.bg 0) (t.d.shell x) s.b ∧
    Flight.Recut (f.bg 0) (t.d.shell x) t.B ∧
    ∀ z ∈ (t.d.shell x).dirty, ∃ y ∈ floorplan s (t.p x), dist z y ≤ s.b ^ 900000 := by
  obtain ⟨_, _, _, a, _⟩ := h.trouble.payload
  exact ⟨h.trouble.legal.header _ hx,
    by rw [Shell.P, h.trouble.legal.period _ hx, h.period, Nat.cast_mul],
    h.play.valid hx, (a x hx).ballist, (a x hx).recut, floor h hx ▸ (a x hx).dirty⟩

variable (d : Schedule m f D) (p : Palette)
include d

lemma venue [HeaderFace] : Venue D s t.d.T (gig D f s p t) (R.p s.L) β θ := by
  have b := h.trouble.legal
  refine ⟨b.maps, b.cont, h.play.family, fun _ hx => h.play.pulses hx, ?_, fun _ => continuousOn_const⟩
  rw [d.farm]
  exact Vibe.of_tracks b.header b.period
    (by unfold Brief.order; omega) (by unfold Brief.order; omega)
    b.tracks b.tracks_f

lemma stop (e : s.c = D.c) : ¬ Finish D s t.d.T (gig D f s p t) f.w := by
  rintro ⟨W, reap, q, cont, win⟩
  refine Bad.Stop.reject h.trouble.legal.stop reap cont ?_
  intro x hx
  let leaf := gig D f s p t x
  obtain ⟨mark, geo, per, Y, lawn⟩ := win x hx
  have ec := e.trans d.circuit
  have job_eq : job D s = m.job .base leaf.s.p := by
    rw [job, Brief.job, ec, d.design, d.farm, ← per]
  rw [job_eq] at mark
  rw [ec] at geo
  refine ⟨⟨mark, geo, fun e => by cases e⟩, Y, lawn.board ec per d.Λ ?_⟩
  exact (floor h (reap.subset hx)).subset

end Local

variable (d : Schedule m f D)
include d

lemma list [HeaderFace] {R : Profile.Long} {β θ : ℝ} (h : f.Hire m) (p : Focus P D τ)
    {t : Hy Tour}
    (i : Itinerary m f R D.w D.M β θ τ (P.A.desk D τ) t) :
    Setlist P D τ t.d.T (gig D f τ P t) (R.p τ.L) β θ := by
  refine ⟨p.toTempo, i.setup.mono (fun s => venue s d _), ?_⟩
  intro x hx
  have fit := i.equipped hx
  have z : Ev (Header m.φ 0.200 (t.d.shell x) ∧ (t.d.shell x).P = τ.P ∧
      (t.p x).Valid τ (t.d.shell x).i ∧
      Flight.Ballist (f.bg 0) (t.d.shell x) τ.b ∧
      Flight.Recut (f.bg 0) (t.d.shell x) t.B ∧
      ∀ z ∈ (t.d.shell x).dirty, ∃ y ∈ floorplan τ (t.p x), dist z y ≤ τ.b ^ 900000) :=
    (i.setup.and hx).mono fun e => health e.1 e.2
  simp only [ev_and] at z
  obtain ⟨head, per, valid, ball, cut, dirt⟩ := z
  refine ⟨p, .of_forall rfl, ?_, per, valid, fit.style, fit.booth, .of_forall rfl,
    d.monitor h p.toTempo ?_, fit.live, fit.ward, ?_, ⟨_, i.window, ?_⟩, dirt⟩
  · rw [d.farm]; exact head
  · exact ((i.setup.and hx).mono fun e => e.1.trouble.legal.maps e.2)
  · rw [d.shell]; exact ball
  · rw [d.shell]; exact cut

end Schedule

variable [HeaderFace] [HeaderStrong] [Flight.RecutAPI] [ICycleAPI]
    [Sheet.LabelAPI] [Sheet.GentleTransferAPI] [Sheet.BasinAPI] [Hb.EndAPI]
    [Lor.PathCalc] [Sheet.ArenaAPI] [Hb.ReadingAPI] [Hb.MarkAPI]
    [Hb.Skill] [Hb.SkillAPI] [Hb.CellAPI]
    [CurvatureAPI] [Solver] [Profile.LongDesign] [FestivalAPI]

/-- Solve the strong placement challenge. -/
public theorem strongLaw : StrongLaw := by
  constructor
  intro m f v h
  obtain ⟨D, d⟩ := schedule v h
  obtain ⟨c, good, e, o⟩ := plan d.good.good.valid d.good.good
  have l : 0 ≤ D.Λ := by
    have hp := d.good.good.gap
    linarith only [hp.1, hp.2]
  obtain ⟨R⟩ := Profile.exists_long
  obtain ⟨β, θ, A, pos, lt, win⟩ := performance d.good d.round l h.w.1 R
  obtain ⟨τ, timed, make⟩ := FestivalAPI.arrange R v h good d.good.write.time d.good.bound
    pos lt (show (0 : ℝ) < max A 1 from lt_max_of_lt_right zero_lt_one)
  have run : Timing D τ := by
    refine ⟨⟨timed.style⟩, d.good, timed.plan.mono (fun ep =>
      (congrArg ScorePlan.c ep).trans e), ?_, ?_⟩
    · filter_upwards [timed.plan] with i ep
      rw [ep]; exact o
    · rw [BaseTime, d.shell]; exact timed.bar
  obtain ⟨P, p⟩ := run.focus
  obtain ⟨t, i⟩ := make _ (d.offers h p)
  have big : Ev (A ≤ τ.A) := by
    filter_upwards [timed.tempo] with i e
    rw [e]; exact le_max_left ..
  have result := win P τ _ _ big (d.list h p i)
  exact ev_const.mp <| (result.and (i.setup.and run.circuit)).mono
    fun g => Schedule.stop g.2.1 d _ g.2.2 g.1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Gates.strongLaw

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates
