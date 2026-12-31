module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI

/-!
# Intrinsic slot readings in the working tube

When the bridge test has succeeded we use the intrinsic exponent for
a rate test. Also use the centered phase at a ray on a wing with regular
projection. For continuous dependence of high-order readings on the
successful parameters, we record convergence facts under strong metric
convergence (as needed *within* one perturbation family).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section
open Hb hiding Phase
open Bichar _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff

lemma tube_open : IsOpen tube :=
  isOpen_Iio.preimage (continuous_rad.comp (spCLM 3).continuous)

structure Clean (P : ℝ) (n : ℕ) (g : Met) : Prop where
  per : Function.Periodic g (tx P 0)
  reg : ∀ z ∈ tube, Regular g z
  cd : ∀ z ∈ tube, ContDiffAt ℝ n g z

structure Smooth (P : ℝ) (n : ℕ) {ι : Type} (l : Filter ι) (g : ι → Met)
    (g₀ : Met) : Prop where
  base : Clean P n g₀
  ev : ∀ᶠ i in l, Clean P n (g i)
  tends : TendsCOn n l g g₀ tube

variable {P : ℝ} {n : ℕ} {ι : Type} {l : Filter ι} {g : ι → Met} {g₀ : Met}

lemma Clean.of_le (h : Clean P n g₀) {m} (hm : m ≤ n) : Clean P m g₀ :=
  {h with cd := fun z hz => (h.cd z hz).of_le (Nat.cast_le.mpr hm)}

lemma Clean.smooth (h : Clean P n g₀) (l : Filter ι) :
    Smooth P n l (fun _ => g₀) g₀ :=
  ⟨h, .of_forall fun _ => h, fun z hz => (h.cd z hz).tendsCAt⟩

namespace Smooth

lemma of_le (h : Smooth P n l g g₀) {m} (hm : m ≤ n) : Smooth P m l g g₀ :=
  ⟨h.base.of_le hm, h.ev.mono fun _ h => h.of_le hm,
    fun z hz => (h.tends z hz).of_le (Nat.cast_le.mpr hm)⟩

lemma reindex (h : Smooth P n l g g₀) {κ : Type} {l' : Filter κ} {f : κ → ι}
    (hf : Tendsto f l' l) : Smooth P n l' (fun i => g (f i)) g₀ :=
  ⟨h.base, hf.eventually h.ev, fun z hz => (h.tends z hz).reindex hf⟩

lemma ev_reg (h : Smooth P n l g g₀) (z) (hz : z ∈ tube) :
    ∀ᶠ y in l ×ˢ 𝓝 z, Regular (g y.1) y.2 := by
  filter_upwards [tendsto_fst.eventually h.ev,
    tendsto_snd.eventually (tube_open.eventually_mem hz)] with y h hz using h.reg _ hz

lemma lite (h : Smooth P n l g g₀) (hn : 2 ≤ n) : Lite l g g₀ tube := by
  have ray : ∀ a ∈ throughSet g₀ tube,
      TendsCAt 1 l (fun i => inputs (ray (g i))) (inputs (ray g₀)) a ∧
      (∀ᶠ y in l ×ˢ 𝓝 a, y.2 ∈ (rays (g y.1)).flowSet) := by
    rintro ⟨s,e,t⟩ (ha : Through _ _ _ _ _)
    exact ha.lives.tends le_rfl (by simp)
      (fun u hu => (h.of_le hn).tends _ (ha.mem u hu))
      (fun u hu => h.ev_reg _ (ha.mem u hu))
  exact ⟨⟨tube_open, h.base.reg, h.ev_reg,
    fun z hz => (h.tends z hz).of_le (by simp)⟩,
    fun a ha => (ray a ha).2, fun a ha => (ray a ha).1.of_le (by simp)⟩

lemma dummy (h : Smooth P n l g g₀) (z) (hz : z ∈ tube) :
    PlotAt n l (fun i _ => g i) (fun _ => g₀) ((0:ℝ), z) :=
  plotAt_dummy (h.tends _ hz) (h.base.reg _ hz) (h.ev_reg _ hz) _

end Smooth

/-- Projective arrival in a converging family. -/
lemma lite_pRay (h : Lite l g g₀ tube)
    {s₀ t₀ : ℝ} {e₀ : Phase} {s t : ι → ℝ} {e : ι → Phase}
    (hm : Through g₀ tube s₀ e₀ t₀)
    (hs : Tendsto s l (𝓝 s₀)) (he : Tendsto e l (𝓝 e₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => pRay (g i) (s i) (e i) (t i)) l (𝓝 (pRay g₀ s₀ e₀ t₀)) :=
  ((cd_normed (n := 0) hm.lives.finish.2).continuousAt.tendsto).comp
    ((h.flow _ hm).tendsto_apply (hs.prodMk_nhds (he.prodMk_nhds ht)))

/-! ## The exponent -/

structure Center (P : ℝ) (g : Met) (b : Phase) : Prop where
  bridge : ∃ v, AtBridge P g b v
  through : Through g tube 0 b P

def growth (P : ℝ) (g : Met) (b : Phase) : ℝ :=
  Classical.epsilon fun q => ∃ v, AtBridge P g b v ∧ exponent v = q

lemma growth_eq [BridgeAPI] {b : Phase} {v}
    (h : AtBridge P g₀ b v) : growth P g₀ b = exponent v := by
  obtain ⟨w, hw, he⟩ : ∃ w, AtBridge P g₀ b w ∧ exponent w = growth P g₀ b :=
    Classical.epsilon_spec (show ∃ q v, AtBridge P g₀ b v ∧ exponent v = q from
      ⟨_, v, h, rfl⟩)
  exact he.symm.trans (hw.exponent h)

lemma growth_about [BridgeAPI] {b : Phase} {c : Cell}
    (h : c.About P g₀ b) : growth P g₀ b = c.chart.exponent :=
  h.center ▸ growth_eq (h.valid.bridge h.zero)

namespace Center

variable [Skill] [SkillAPI] {b : Phase} (h : Center P g₀ b)
include h

lemma setting (hg : Clean P 60 g₀) (m : ℕ) :
    ∃ k : Setting, k.Works m P ∧ k.keep ⊆ tube ∧ k.pass g₀ ∧ (k.cell g₀).About P g₀ b := by
  obtain ⟨_, hb⟩ := h.bridge
  obtain ⟨k, hw, -, -, -, ht, -, hp, hc, hd⟩ := SkillAPI.build m hb
    (by simp only [interior_univ, mem_univ] : _ ∈ interior univ)
    (h.through.mono hg.cd) (tube_open.interior_eq.symm ▸ h.through) univ_mem
  exact ⟨_, hw, ht, hp, ⟨⟨hw.valid hp, hd, hg.per⟩, hc⟩⟩

lemma about (hg : Clean P 60 g₀) : ∃ c : Cell, c.About P g₀ b :=
  let ⟨_, _, _, _, hc⟩ := h.setting hg 1; ⟨_, hc⟩

variable [CellAPI] [BridgeAPI]

/-- Follow the bridge with a cell setting for a converging family. -/
lemma plot (hg : Smooth P (n+60) l g g₀) {bs : ι → Phase} (hb : Tendsto bs l (𝓝 b))
    (hc : ∀ᶠ i in l, Center P (g i) (bs i)) :
    ∃ k : Setting, (k.cell g₀).About P g₀ b ∧
      (∀ᶠ i in l, (k.cell (g i)).About P (g i) (bs i)) ∧
      TendsCellAt n l (fun i _ => k.cell (g i)) (fun _ => k.cell g₀) (0 : ℝ) := by
  obtain ⟨k, hw, ht, hp, ca⟩ := h.setting (hg.base.of_le (by omega)) n
  obtain ⟨-, pp, pl⟩ := hw.plot le_rfl hp (fun z hz => by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hg.dummy z (ht hz))
  refine ⟨k, ca, ?_, pl⟩
  have inn : (k.cell g₀).inside b := ca.center ▸ ca.valid.facts.inside_dir
    (by simpa using ca.valid.chart.pos)
  filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually pp, hg.ev, hc,
    (tendsto_id.prodMk hb).eventually ((pl.boxAt.convergence ca.valid).inside inn)]
     with i hp hg hc hi
  obtain ⟨_, hbi⟩ := hc.bridge
  obtain ⟨hd, he⟩ := (hw.valid hp).of_fixed hi hbi.fixed
  exact ⟨⟨hw.valid hp, hd, hg.per⟩, he.symm.trans (normed_eq hbi.unit)⟩

lemma tendsto_growth (hg : Smooth P 61 l g g₀) {bs : ι → Phase} (hb : Tendsto bs l (𝓝 b))
    (hc : ∀ᶠ i in l, Center P (g i) (bs i)) :
    Tendsto (fun i => growth P (g i) (bs i)) l (𝓝 (growth P g₀ b)) := by
  obtain ⟨k, ca, ev, pl⟩ := h.plot (n := 1) hg hb hc
  rw [growth_about ca]
  exact ((pl.chart.exponent (n := 0) ca.valid.chart le_rfl).tendsto_apply
    tendsto_const_nhds).congr' (ev.mono fun _ h => (growth_about h).symm)

end Center

/-! ## Representing an endpoint ray state -/

structure Rep (P : ℝ) (g : Met) (s : End) (b : Phase)
    (t : ℝ) (e : Phase) (c : Cell) (a : Address) : Prop where
  about : c.About P g b
  valid : a.Valid c P g s
  time : a.x.1 = t
  dir : a.direction c P g s = normed e

/-- Regular projection at an endpoint ray state. -/
def Clear (P : ℝ) (g : Met) (s : End) (b : Phase) (t : ℝ) (e : Phase) : Prop :=
  ∃ c a, Rep P g s b t e c a ∧ a.Visible c P g s

variable {s : End} {b : Phase} {t : ℝ} {e : Phase} {c : Cell} {a : Address}

namespace Rep

variable (h : Rep P g₀ s b t e c a)
include h

lemma event : a.event c P g₀ s = tx t e.1 := by
  rw [Address.event, h.time, h.dir]; rfl

lemma peel [EndAPI] : Peeled g₀ s b t e := by
  rw [← peeled_normed, ← h.dir, ← h.time]
  exact h.valid.toPeel h.about

lemma matchAddr {c' a'} (h' : Rep P g₀ s b t e c' a') : a.Match a' s c P g₀ c' P g₀ :=
  ⟨h.valid, h'.valid, h.time.trans h'.time.symm, h.dir.trans h'.dir.symm⟩

lemma agreement [TransferAPI] {c' a'} (h' : Rep P g₀ s b t e c' a') :
    ∃ o, a.Agreement a' s c P g₀ c' P g₀ o := by
  obtain ⟨o, tr⟩ := h.about.transfer h'.about.toPinned
    (h.about.center.trans h'.about.center.symm) 1 (by simp)
  exact ⟨o, tr.agreement (h.matchAddr h')⟩

lemma visible [TransferAPI] (hc : Clear P g₀ s b t e) : a.Visible c P g₀ s :=
  let ⟨_, _, h', hv⟩ := hc
  let ⟨_, ha⟩ := h.agreement h'
  ha.visible.mpr hv

omit h in
lemma late [EndAPI] (hp : Peeled g₀ s b t e) (hc : c.About P g₀ b) :
    ∀ᶠ j in s.towards, Rep P g₀ s b t e c (c.decode P g₀ s j t e) :=
  (hp.late_valid hc).mono fun _ h => ⟨hc, h.1, rfl, h.2⟩

lemma clock : c.win.onClock s 0 a.x.2.1 :=
  h.valid.onClock (left_mem_Icc.mpr h.about.valid.chart.bound.le)

variable [CellAPI]

lemma facts : a.Properties c P g₀ s :=
  h.about.valid.facts.good h.valid.good

lemma within {U : Set (V 4)} (hu : Through g₀ U t e (a.i * P)) : a.within c P g₀ s U := by
  have tr := hu.p_rev
  rw [← pRay_normed, ← h.dir, ← h.time, h.facts.seam] at tr
  exact tr

lemma echo (k : ℤ) : Rep P g₀ s b (t + k * P) e c (a.echo P k) := by
  obtain ⟨hg, hd, -⟩ := h.facts.echo h.about.per k
  exact ⟨h.about, ⟨hg, h.valid.sign⟩, h.time ▸ rfl, hd.trans h.dir⟩

omit h [CellAPI] in
lemma echo_value (k : ℤ) : (a.echo P k).value c P s 0 = a.value c P s 0 + k * P := by
  simp only [Address.echo, Address.value, Int.cast_add]
  ring

lemma echo_loaded (k : ℤ) :
    (a.echo P k).loaded c P g₀ s 0 = a.loaded c P g₀ s 0 :=
  (h.facts.echo h.about.per k).2.2.1 _

lemma move {u} (hl : Lives g₀ t e u) :
    Rep P g₀ s b u (ray g₀ t e u) c (a.atTime u) := by
  obtain ⟨hg, hd⟩ := h.facts.time (t := u) (by rwa [h.dir, h.time, lives_normed])
  rw [h.time, h.dir, pRay_normed] at hd
  exact ⟨h.about, ⟨hg, h.valid.sign⟩, rfl, hd⟩

lemma move_loaded {u} (hl : Lives g₀ t e u) :
    (a.atTime u).loaded c P g₀ s 0 = ray g₀ t (a.loaded c P g₀ s 0) u := by
  have h' := (h.facts.time_loaded h.clock (t := u) (by rwa [h.dir, h.time, lives_normed])).2
  rwa [h.time] at h'

lemma move_eq {u} (hl : Lives g₀ t e u) {σ : ℝ} (hp : 0 < σ) :
    rescale σ ((a.atTime u).loaded c P g₀ s 0) = ray g₀ t e u ↔
    rescale σ (a.loaded c P g₀ s 0) = e := by
  rw [h.move_loaded hl, ← ray_rescale hp]
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  have hl' : Lives g₀ t (rescale σ (a.loaded c P g₀ s 0)) u := by
    rwa [lives_rescale hp, ← lives_normed, h.facts.normed_loaded h.clock, h.dir, lives_normed]
  exact hl'.back.symm.trans (he.symm ▸ hl.back)

end Rep

/-- State (with momentum) is the cell load at speed `σ`. -/
def Loaded (P : ℝ) (g : Met) (s : End) (b : Phase)
    (t : ℝ) (e : Phase) (σ : ℝ) : Prop :=
  ∀ ⦃c a⦄, Rep P g s b t e c a → rescale σ (a.loaded c P g s 0) = e

/-! ## Centered phase germ -/

def CenterReads (P : ℝ) (g : Met) (s : End) (b : Phase)
    (t : ℝ) (e : Phase) (u : V 4 → ℝ) : Prop :=
  ∃ c a, Rep P g s b t e c a ∧ a.Reads c P g s 0 (fun z => u z + a.value c P s 0)

def centerPhase (P : ℝ) (g : Met) (s : End) (b : Phase)
    (t : ℝ) (e : Phase) : V 4 → ℝ :=
  Classical.epsilon (CenterReads P g s b t e)

lemma Rep.reads [TransferAPI] (h : Rep P g₀ s b t e c a) {u}
    (hu : CenterReads P g₀ s b t e u) :
    a.Reads c P g₀ s 0 (fun z => u z + a.value c P s 0) := by
  obtain ⟨_, _, h', hr⟩ := hu
  obtain ⟨_, ha⟩ := h'.agreement h
  simp only [ha.value, ← add_assoc]
  exact ha.reads.mp hr

lemma CenterReads.zero {u} (hu : CenterReads P g₀ s b t e u) : u (tx t e.1) = 0 := by
  obtain ⟨_, _, h, hr⟩ := hu
  simpa [h.event] using hr.eq

lemma Rep.normalize (h : Rep P g₀ s b t e c a) {u} (hr : a.Reads c P g₀ s 0 u) :
    CenterReads P g₀ s b t e (fun z => u z - u (tx t e.1)) :=
  ⟨_, _, h, by simpa only [← h.event, hr.eq, sub_add_cancel] using hr⟩

lemma Clear.reads [CellAPI] (hc : Clear P g₀ s b t e) :
    CenterReads P g₀ s b t e (centerPhase P g₀ s b t e) := by
  obtain ⟨c, a, h, hv⟩ := hc
  have hu : a.within c P g₀ s (interior univ) := by
    rw [interior_univ]; exact through_univ.mpr h.valid.good.lives
  have info := h.about.valid.facts
  obtain ⟨_, hp, -, ha⟩ := (info.visible hv).exists_reader hu
  have hr := (info.reader hp).reads 0
  rw [ha] at hr
  exact Classical.epsilon_spec (show ∃ u, CenterReads P g₀ s b t e u from ⟨_, h.normalize hr⟩)

lemma Clear.zero [CellAPI] (hc : Clear P g₀ s b t e) :
    centerPhase P g₀ s b t e (tx t e.1) = 0 := hc.reads.zero

lemma CenterReads.unique [CellAPI] [TransferAPI] {u} (hu : CenterReads P g₀ s b t e u) :
    u =ᶠ[𝓝 (tx t e.1)] centerPhase P g₀ s b t e := by
  obtain ⟨_, _, h, hr⟩ := hu
  have hc : Clear P g₀ s b t e := ⟨_, _, h, hr.visible⟩
  have eq := (h.about.valid.facts.visible hr.visible).equal hr (h.reads hc.reads)
  rw [← h.event]
  exact eq.mono fun _ he => add_right_cancel he

/-- Phase scaled and anchored. -/
def dialed (P : ℝ) (g : Met) (s : End) (b : Phase)
    (t : ℝ) (e : Phase) (σ anchor : ℝ) (z : V 4) :=
  σ * centerPhase P g s b t e z + anchor

lemma Clear.dialed_value [CellAPI] (hc : Clear P g₀ s b t e) (σ z : ℝ) :
    dialed P g₀ s b t e σ z (tx t e.1) = z := by
  rw [Weak.dialed, hc.zero, mul_zero, zero_add]

lemma Rep.grad [CellAPI] (h : Rep P g₀ s b t e c a) {u : V 4 → ℝ} {v σ : ℝ}
    (hp : 0 < σ) (hr : a.Reads c P g₀ s 0 (fun y => u y + v))
    (hl : Loaded P g₀ s b t e σ) (z : ℝ) :
    grad (fun y => σ * u y + z) (tx t e.1) = cov g₀ t e := by
  have eq := (h.about.valid.facts.visible hr.visible).grad
    (left_mem_Icc.mpr h.about.valid.chart.bound.le) hr
  rw [h.event, h.time] at eq
  have hc : cov g₀ t e = σ • cov g₀ t (a.loaded c P g₀ s 0) := by
    rw [← hl h]
    exact wav_smul _ _ hp.le
  rw [hc, ← eq]
  funext i
  simp only [Pi.smul_apply, SmoothBranching.grad, pd, fderiv_add_const]
  exact pd_const_smul σ

lemma Clear.grad_dialed [CellAPI] (hc : Clear P g₀ s b t e)
    {σ : ℝ} (hp : 0 < σ) (hl : Loaded P g₀ s b t e σ) (z : ℝ) :
    grad (Weak.dialed P g₀ s b t e σ z) (tx t e.1) = cov g₀ t e := by
  obtain ⟨_, _, h, hr⟩ := hc.reads
  exact h.grad hp hr hl z

/-! ## Realizing by a bundle of rays -/

lemma clear_family [TailAPI]
    {Y : V 3 → Phase} {x} (h : Rep P g₀ s b t (Y x) c a)
    (hb : Bundle P s (𝓝 x) (fun _ => g₀) (fun _ => t) Y b)
    (hd : DifferentiableAt ℝ Y x)
    (hs : Function.Surjective (fderiv ℝ (fun z => (Y z).1) x)) :
    Clear P g₀ s b t (Y x) :=
  ⟨_, _, h, h.about.visible_of_bundle h.valid
    (by rw [h.time, h.about.center]; exact hb) h.dir.symm hd hs⟩

lemma Clear.grad_family [CellAPI] [TailAPI]
    (hc : Clear P g₀ s b t e)
    {Y : ι → Phase} (hb : Bundle P s l (fun _ => g₀) (fun _ => t) Y b)
    (hy : Tendsto (fun i => normed (Y i)) l (𝓝 (normed e)))
    {σ : ℝ} (hp : 0 < σ) (hl : ∀ᶠ i in l, Loaded P g₀ s b t (Y i) σ) (z : ℝ) :
    ∀ᶠ i in l, grad (dialed P g₀ s b t e σ z) (tx t (Y i).1) = cov g₀ t (Y i) := by
  obtain ⟨c, a, h, hr⟩ := hc.reads
  obtain ⟨ta, ev⟩ := h.about.local_bundle h.valid (by rw [h.about.center]; exact hb)
    (by rw [h.time]; exact tendsto_const_nhds) (by rw [h.dir]; exact hy)
  filter_upwards [ev, hl,
    ta.eventually ((h.about.valid.facts.visible hr.visible).reads_near hr)] with i hi hl hr'
  have hi' : Rep P g₀ s b t (Y i) c (c.decode P g₀ s a.i t (Y i)) :=
    ⟨h.about, hi.1, rfl, hi.2⟩
  exact hi'.grad hp hr' hl z

/-! ## Convergent germs -/

/-- Allow choice of representatives on joint neighborhoods. -/
def TendsGerm (n : ℕ) (l : Filter ι) (z : ι → V 4) (z₀ : V 4)
    (u : ι → V 4 → ℝ) (u₀ : V 4 → ℝ) : Prop :=
  ∃ v v₀, TendsCAt n l v v₀ z₀ ∧ u₀ =ᶠ[𝓝 z₀] v₀ ∧ ∀ᶠ i in l, u i =ᶠ[𝓝 (z i)] v i

lemma beyond (hP : 0 < P) (s : End) (t : ℝ) :
    ∀ᶠ (j : ℤ) in s.towards, signed s t < signed s (j * P) :=
  ((s.tendsto_signed.atTop_mul_const hP).eventually
    (eventually_gt_atTop (signed s t))).mono fun j h => by
      cases s <;> simpa [signed] using h

variable {B E : ι → Phase} {T : ι → ℝ}

lemma Rep.persist [CellAPI] [TailAPI] {C : ι → Cell}
    (h : Rep P g₀ s b t e c a)
    (hC : ∀ᶠ i in l, (C i).About P (g i) (B i))
    (hg : Lite l g g₀ tube) (tc : TendsBox 1 l C c)
    (ht : Tendsto T l (𝓝 t)) (he : Tendsto E l (𝓝 e))
    (hb : Bundle P s l g T E b) (hm : Through g₀ tube t e (a.i * P)) :
    ∃ A, Tendsto A l (𝓝 a) ∧ ∀ᶠ i in l, (A i).i = a.i ∧
      Rep P (g i) s (B i) (T i) (E i) (C i) (A i) := by
  have hp : pRay g₀ t e (a.i * P) = a.start c s := by
    rw [← pRay_normed, ← h.dir, ← h.time, h.facts.seam]
  have hae : c.decode P g₀ s a.i t e = a := by
    simpa only [Cell.decode, h.time, h.dir, pRay_normed] using h.facts.decode
  have cr := lite_pRay hg hm ht he tendsto_const_nhds
  refine ⟨fun i => (C i).decode P (g i) s a.i (T i) (E i), ?_, ?_⟩
  · have cc := ((tc.convergence h.about.valid).coords (hp.symm ▸ h.facts.start)).tendsto_apply cr
    refine (congrArg (fun x => Tendsto _ l (𝓝 x)) hae).mp ?_
    apply Address.tendsto_iff.mpr
    have cs : Continuous (side s) := by cases s <;> unfold side <;> fun_prop
    exact ⟨.of_forall fun _ => rfl, ht.prodMk_nhds (cc.fst_nhds.fst_nhds.prodMk_nhds
      (cs.continuousAt.tendsto.comp cc))⟩
  · rw [hp] at cr
    have hl := (tendsto_id.prodMk (ht.prodMk_nhds (he.prodMk_nhds tendsto_const_nhds))).eventually
      (hg.lives _ hm)
    filter_upwards [hC, h.about.of_bundle h.valid.stays
      (hC.mono fun _ hi => hi.toPinned) tc (h.about.center.symm ▸ hb) hl cr] with i hi hx
    exact ⟨rfl, hi, hx.2.2 h.valid, rfl, hx.2.1⟩

def Covered (s : End) (g : Met) (t : ℝ) (e : Phase) : Prop :=
  ∀ ⦃u⦄, signed s t ≤ signed s u → Through g tube t e u

variable [Skill] [SkillAPI] [CellAPI] [BridgeAPI] [TransferAPI] [TailAPI] [EndAPI]

lemma Clear.tends (hc : Clear P g₀ s b t e) (cb : Center P g₀ b) (hm : Covered s g₀ t e)
    (hg : Smooth P (n+60) l g g₀) (hn : 1 ≤ n)
    (bb : Tendsto B l (𝓝 b)) (bc : ∀ᶠ i in l, Center P (g i) (B i))
    (ht : Tendsto T l (𝓝 t)) (he : Tendsto E l (𝓝 e)) (hb : Bundle P s l g T E b) :
    TendsGerm n l (fun i => tx (T i) (E i).1) (tx t e.1)
      (fun i => centerPhase P (g i) s (B i) (T i) (E i)) (centerPhase P g₀ s b t e) := by
  obtain ⟨k, ca, ev, pl⟩ := cb.plot hg bb bc
  let c := k.cell g₀
  obtain ⟨a, h, hm⟩ : ∃ a, Rep P g₀ s b t e c a ∧ Through g₀ tube t e (a.i * P) := by
    obtain ⟨_, _, h, -⟩ := hc
    obtain ⟨j, hj, hr⟩ := ((beyond ca.valid.pos s t).and (Rep.late h.peel ca)).exists
    exact ⟨_, hr, hm hj.le⟩
  obtain ⟨q, pq, qw, ae⟩ := (ca.valid.facts.visible (h.visible hc)).exists_reader
    (tube_open.interior_eq.symm ▸ h.within hm)
  rw [h.event] at pq ae
  have qi : a.i = q.i := congrArg Address.i ae.symm
  have qa := pq.near
  rw [ae] at qa
  have rp := pl.readerPlot hn ca.valid (U := tube)
    (fun z hz => (hg.dummy z hz).of_le (by push_cast; gcongr; norm_num)) pq
    (tube_open.interior_eq.symm ▸ qw)
  have ph := rp.phase tendsto_const_nhds (.of_forall fun _ => le_rfl) zero_lt_one
    (by rw [zero_mul]; exact left_mem_Icc.mpr ca.valid.chart.bound.le)
  let u (g : Met) := q.phase (k.cell g) P g s 0
  have tph : TendsCAt n l (fun i => u (g i)) (u g₀) (tx t e.1) := by
    simp only [zero_mul] at ph
    exact (tendsCAt_fixed.prodMk (tendsCAt_fixed.prodMk tendsCAt_id)).andThen ph
  have tz : Tendsto (fun i => tx (T i) (E i).1) l (𝓝 (tx t e.1)) :=
    (txCLE 3).continuous.continuousAt.tendsto.comp (ht.prodMk_nhds he.fst_nhds)
  refine ⟨_, _, tph.sub (tendsCAt_const (tph.tendsto_apply tz)), ?_, ?_⟩
  · have hr := (ca.valid.facts.reader pq).reads 0
    rw [ae] at hr
    exact (h.normalize hr).unique.symm
  · obtain ⟨A, ta, ra⟩ := h.persist ev (hg.lite (by omega)) (pl.boxAt.of_le hn) ht he hb hm
    have dx := (Address.tendsto_iff.mp ta).2.dist (tendsto_const_nhds (x := q.center))
    filter_upwards [ra, (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds tz)).eventually rp.pass,
      dx.eventually (eventually_lt_nhds qa)] with i ri pi di
    have hr := (ri.2.about.valid.facts.reader pi).reads 0
    erw [← pi.invert (ri.1.trans qi) di.le ri.2.event] at hr
    exact (ri.2.normalize hr).unique.symm

lemma Clear.tends_dialed (hc : Clear P g₀ s b t e) (cb : Center P g₀ b)
    (hm : Covered s g₀ t e) (hg : Smooth P (n+60) l g g₀) (hn : 1 ≤ n)
    (bb : Tendsto B l (𝓝 b)) (bc : ∀ᶠ i in l, Center P (g i) (B i))
    (ht : Tendsto T l (𝓝 t)) (he : Tendsto E l (𝓝 e)) (hb : Bundle P s l g T E b)
    {σ z : ι → ℝ} {σ₀ z₀} (hs : Tendsto σ l (𝓝 σ₀)) (hz : Tendsto z l (𝓝 z₀)) :
    TendsGerm n l (fun i => tx (T i) (E i).1) (tx t e.1)
      (fun i => dialed P (g i) s (B i) (T i) (E i) (σ i) (z i))
      (dialed P g₀ s b t e σ₀ z₀) := by
  obtain ⟨_, _, h, h₀, h'⟩ := hc.tends cb hm hg hn bb bc ht he hb
  exact ⟨_, _, ((tendsCAt_const hs).mul h).add (tendsCAt_const hz),
    ((EventuallyEq.refl _ _).mul h₀).add .rfl,
    h'.mono fun _ hi => ((EventuallyEq.refl _ _).mul hi).add .rfl⟩

lemma Clear.cd_dialed (hc : Clear P g₀ s b t e) (cb : Center P g₀ b)
    (hm : Covered s g₀ t e) (hg : Clean P (n+60) g₀) (hn : 1 ≤ n)
    (σ z : ℝ) :
    ContDiffAt ℝ n (dialed P g₀ s b t e σ z) (tx t e.1) := by
  obtain ⟨_, _, h, h₀, -⟩ := hc.tends_dialed cb hm (hg.smooth (⊥ : Filter Unit)) hn
    tendsto_const_nhds (.of_forall fun _ => cb) tendsto_const_nhds tendsto_const_nhds
    (fun _ _ => ⟨0, eventually_bot⟩) (tendsto_const_nhds (x := σ)) (tendsto_const_nhds (x := z))
  exact h.contDiffAt.congr_of_eventuallyEq h₀

end

section
open Hb hiding Phase
open Bichar _root_.Filter

/-! ## Tail bundle operations -/

variable {P : ℝ} {s : End} {b : Phase} {g₀ : Met}

lemma echo_shift (per : Function.Periodic g₀ (tx P 0)) (k : ℤ) :
    shift (k * P) g₀ = g₀ := by
  have h := per.zsmul k
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at h
  exact funext h

lemma echo_leg (per : Function.Periodic g₀ (tx P 0)) (k : ℤ)
    {u : ℝ} {e : Phase} (h : Lives g₀ 0 e u) :
    Lives g₀ (k * P) e (u + k * P) ∧
    pRay g₀ (k * P) e (u + k * P) = pRay g₀ 0 e u := by
  have hl : Lives (shift (k*P) g₀) 0 e u := by rwa [echo_shift per]
  have hx := (pRay_shift (k*P) g₀ 0 e u).symm
  rw [zero_add, echo_shift per] at hx
  rw [lives_shift, zero_add] at hl
  exact ⟨hl, hx⟩

section

variable {ι : Type} {l : Filter ι} {g : ι → Met} {t : ι → ℝ} {e : ι → Phase}

lemma bundle_move (h : Bundle P s l g t e b)
    {u} (hl : ∀ᶠ i in l, Lives (g i) (t i) (e i) (u i)) :
    Bundle P s l g u (fun i => ray (g i) (t i) (e i) (u i)) b := by
  intro U hU
  obtain ⟨r, hr⟩ := h U hU
  refine ⟨r, ?_⟩
  filter_upwards [hl, hr] with i hi hx j hj
  exact ⟨hi.changeStart (hx j hj).1, by
    rw [pRay, hi.comp (hx j hj).1]; exact (hx j hj).2⟩

lemma bundle_rescale (h : Bundle P s l g t e b)
    {σ : ι → ℝ} (hp : ∀ᶠ i in l, 0 < σ i) :
    Bundle P s l g t (fun i => rescale (σ i) (e i)) b := by
  intro U hU
  obtain ⟨r, hr⟩ := h U hU
  refine ⟨r, ?_⟩
  filter_upwards [hp, hr] with i hi hx j hj
  rw [lives_rescale hi, pRay_rescale hi]
  exact hx j hj

lemma bundle_echo (h : Bundle P s l g (fun _ => 0) e b)
    (per : ∀ᶠ i in l, Function.Periodic (g i) (tx P 0)) (k : ℤ) :
    Bundle P s l g (fun _ => k * P) e b := by
  intro U hU
  obtain ⟨r, hr⟩ := h U hU
  refine ⟨r + signed s k, ?_⟩
  filter_upwards [per, hr] with i hi hx j hj
  have hk : r ≤ signed s ↑(j-k) := by
    rw [Int.cast_sub]
    cases s <;> simp only [signed] at * <;> linarith
  rw [← show ↑(j-k) * P + k * P = j * P by rw [Int.cast_sub, sub_mul, sub_add_cancel]]
  have hy := echo_leg hi k (hx _ hk).1
  rw [hy.2]
  exact ⟨hy.1, (hx _ hk).2⟩

end

end

/-!
# Snapshots for reading the weak tests

We record just a state (including full momentum) and phase value per
socket. In the low tests they don't have to come from visible addresses.
Once the high tests start we'll have visibility, so we can read full
samples intrinsically. No choice-continuity issues with cells or offsets,
even for reading high rows in families.
-/
section
open Hb hiding Phase
open Bichar Code _root_.Filter _root_.Matrix
open scoped Matrix.Norms.Elementwise Topology

set_option genSizeOf false
set_option genInjectivity false

variable {ι : Type}

/-! ## Low tests from rough data -/

structure Rough where
  value : Socket → ℝ
  covector : Socket → V 4
  frame : Gate → Mat 4 4

namespace Rough

def axis (m : DKey 3) : Fin 3 := Classical.epsilon fun i => m = {i}

@[simp] lemma axis_singleton (i : Fin 3) : axis {i} = i :=
  Multiset.singleton_inj.mp
    (Classical.epsilon_spec (show ∃ k, ({i} : DKey 3) = {k} from ⟨i,rfl⟩)).symm

/-- Base readings (zero tilt). -/
def low (b : Rough) (d : Design) : Row → ℝ
  | .root e => b.value (.link e .stable)
  | .link e m => if m = 0
      then b.value (.link e .unstable) - b.value (.link e .stable)
      else sp (b.covector (.link e .unstable)) (axis m) -
        sp (b.covector (.link e .stable)) (axis m)
  | .phase a m => if m = 0
      then b.value (.arm a)
      else sp ((b.frame a.gate)ᵀ *ᵥ b.covector (.arm a)) (axis m) - sp (d.normal a) (axis m)
  | _ => 0

variable {j : Job} {b : Rough}

lemma tendsto_low {l : Filter ι} {f : ι → Rough}
    (hv : ∀ x ∈ j.c.sockets, Tendsto (fun i => (f i).value x) l (𝓝 (b.value x)))
    (hc : ∀ x ∈ j.c.sockets, Tendsto (fun i => (f i).covector x) l (𝓝 (b.covector x)))
    (hm : ∀ a ∈ j.c.gates, Tendsto (fun i => (f i).frame a) l (𝓝 (b.frame a)))
    {r} (hr : r ∈ j.base.rows) :
    Tendsto (fun i => (f i).low j.d r) l (𝓝 (b.low j.d r)) := by
  rw [mem_rows] at hr
  cases r with
  | rate | metric | write => exact tendsto_const_nhds
  | root e => exact hv _ (j.c.link_mem_sockets.mpr hr)
  | link e m =>
    have he (s) : .link e s ∈ j.c.sockets := j.c.link_mem_sockets.mpr hr.1
    simp only [low]
    split
    · exact (hv _ (he _)).sub (hv _ (he _))
    · exact (tendsto_pi_nhds.mp (hc _ (he _)) (axis m).succ).sub
        (tendsto_pi_nhds.mp (hc _ (he _)) (axis m).succ)
  | phase a m =>
    have hx : .arm a ∈ j.c.sockets := j.c.arm_mem_sockets.mpr hr.1
    simp only [low]
    split
    · exact hv _ hx
    · exact (tendsto_pi_nhds.mp
        ((hm _ (j.c.mem_arms.mp hr.1).1).matrix_transpose.matrix_mulVec (hc _ hx))
        (axis m).succ).sub tendsto_const_nhds

set_option backward.isDefEq.respectTransparency.types false in
lemma eval [ReadingAPI] {s : Sample} (hj : j.Good) (hs : s.Regular j.base)
    (hv : ∀ x ∈ j.c.sockets, b.value x = s.U x (s.event x.cord))
    (hc : ∀ x ∈ j.c.sockets, b.covector x = grad (s.U x) (s.event x.cord))
    (hm : b.frame = s.frame) {r} (hr : r ∈ j.base.rows) :
    b.low j.d r = s.eval j.d 0 r := by
  have alt {m : DKey 3} (h : m.card ≤ 1) : m = 0 ∨ ∃ i, m = {i} := by
    rw [← Multiset.card_eq_zero, ← Multiset.card_eq_one]
    omega
  rw [mem_rows] at hr
  cases r with
  | rate | metric | write => cases hr.1
  | root e =>
    rw [ReadingAPI.eval_root]
    exact hv _ (j.c.link_mem_sockets.mpr hr)
  | link e m =>
    have he (i) : .link e i ∈ j.c.sockets := j.c.link_mem_sockets.mpr hr.1
    rcases alt hr.2 with rfl | ⟨i,rfl⟩
    · rw [low, ite_eq_left rfl, hv _ (he _), hv _ (he _)]
      exact (ReadingAPI.eval_link_zero hj.base s hr.1).symm
    · rw [low, ite_eq_right (Multiset.singleton_ne_zero i), hc _ (he _), hc _ (he _), axis_singleton]
      exact (ReadingAPI.eval_link_grad hj.base hs hr.1 _).symm
  | phase a m =>
    have hx : .arm a ∈ j.c.sockets := j.c.arm_mem_sockets.mpr hr.1
    have h : m.card ≤ 1 := by simpa [phaseDepth,Job.base,depth] using hr.2
    rcases alt h with rfl | ⟨i,rfl⟩
    · rw [low, ite_eq_left rfl, hv _ hx]
      exact (ReadingAPI.eval_phase_zero s _ _ _).symm
    · rw [low, ite_eq_right (Multiset.singleton_ne_zero i), hc _ hx, hm, axis_singleton]
      exact (ReadingAPI.eval_phase_grad hj.base hs hr.1 _ _).symm

lemma tendsto_eval [ReadingAPI] {s : Sample} (hj : j.Good) (hs : s.Regular j.base)
    {l : Filter ι} {f : ι → Rough}
    (hv : ∀ x ∈ j.c.sockets,
      Tendsto (fun i => (f i).value x) l (𝓝 (s.U x (s.event x.cord))))
    (hc : ∀ x ∈ j.c.sockets,
      Tendsto (fun i => (f i).covector x) l (𝓝 (grad (s.U x) (s.event x.cord))))
    (hm : ∀ a ∈ j.c.gates, Tendsto (fun i => (f i).frame a) l (𝓝 (s.frame a)))
    {r} (hr : r ∈ j.base.rows) :
    Tendsto (fun i => (f i).low j.d r) l (𝓝 (s.eval j.d 0 r)) := by
  let b : Rough := ⟨fun x => s.U x (s.event x.cord),
    fun x => grad (s.U x) (s.event x.cord), s.frame⟩
  rw [← eval (b := b) hj hs (fun _ _ => rfl) (fun _ _ => rfl) rfl hr]
  exact tendsto_low hv hc hm hr

end Rough

/-! ## Snapshot -/

structure Snap where
  g : Met
  z : Knob → ℝ
  source : Phase
  bridge : Node → Phase
  state : Socket → Phase
  anchor : Socket → ℝ
  deriving Inhabited

namespace Snap

variable (b : Snap)

def gate := gateAt b.g b.z b.source

def scale := gateScale b.g b.z b.source

def frame := gateFrame b.g b.z b.source

/-- Intended event at gate or link. -/
def site := eventAt b.g b.z b.source

def time (x : Socket) := cordTime b.z x.cord

def point (x : Socket) := tx (b.time x) (b.state x).1

def miss (x : Socket) := (b.state x).1 - sp (b.site x.cord)

def speed (n : Node) := b.z (.speed n)

def covector (x : Socket) := cov b.g (b.time x) (b.state x)

def rough : Rough := ⟨b.anchor,b.covector,b.frame⟩

variable (j : Job)

/-- Low tests. -/
def low := b.rough.low j.d

def rate (n : Node) := growth j.P b.g (b.bridge n) / j.P

def sample : Sample where
  g := b.g
  z := b.z
  gate := b.gate
  scale := b.scale
  frame := b.frame
  U x := dialed j.P b.g x.side (b.bridge (x.bridge j.c)) (b.time x) (b.state x)
    (b.speed (x.bridge j.c)) (b.anchor x)
  v := writePhase j b.g b.z b.source
  rate := b.rate j

def program : Program where
  knob k := if k ∈ j.keys then b.z k else 0
  bridge n := if n ∈ j.c.nodes then b.bridge n else 0
  ray w := if w ∈ j.c.cords then normed (b.state w.socket) else 0
  source := b.source

structure Tidy : Prop where
  job : j.Good
  clean : Clean j.P j.loss b.g
  center : ∀ n ∈ j.c.nodes, Center j.P b.g (b.bridge n)
  speed : ∀ n ∈ j.c.nodes, 0 < b.speed n
  point : ∀ x ∈ j.c.sockets, b.point x ∈ tube
  ne : ∀ x ∈ j.c.sockets, (b.state x).2 ≠ 0

/-- State matches intended event. -/
def Joined : Prop := ∀ x ∈ j.c.sockets, b.point x = b.site x.cord

abbrev Represents (x : Socket) (c : Cell) (a : Address) :=
  Rep j.P b.g x.side (b.bridge (x.bridge j.c)) (b.time x) (b.state x) c a

/-- The phase values give consistent choices of clock offsets. -/
def Coherent : Prop :=
  ∀ n ∈ j.c.nodes, ∀ c : Cell, c.About j.P b.g (b.bridge n) → ∀ s,
    ∃ o, ∀ x ∈ j.c.sockets, x.bridge j.c = n → x.side = s → ∀ a : Address,
      b.Represents j x c a →
        b.anchor x = b.speed n * (a.value c j.P s 0 + j.P * o)

structure Valid : Prop extends b.Tidy j where
  red : ∃ rates, Frame.Red j.a j.P b.g b.source rates
  ray_reg : Frame.RayReg j.P b.g b.source j.loss
  frames : FramesOK j b.g b.z b.source
  joined : b.Joined j
  coherent : b.Coherent j
  clear : ∀ x ∈ j.c.sockets,
    Clear j.P b.g x.side (b.bridge (x.bridge j.c)) (b.time x) (b.state x)
  covered : ∀ x ∈ j.c.sockets, Covered x.side b.g (b.time x) (b.state x)
  loaded : ∀ x ∈ j.c.sockets,
    Loaded j.P b.g x.side (b.bridge (x.bridge j.c)) (b.time x) (b.state x)
      (b.speed (x.bridge j.c))

structure Success : Prop extends b.Valid j where
  margins : (b.sample j).Margins j
  rows : (b.sample j).ZeroRows j 0
  bridge : ∀ n ∈ j.c.nodes, ∃ v ∈ j.tests n, AtBridge j.P b.g (b.bridge n) v

lemma site_event (w) : (b.sample j).event w = b.site w := by cases w <;> rfl

lemma site_zero (w) : b.site w 0 = cordTime b.z w := by
  cases w with
  | arm a => change gateAt _ _ _ _ 0 = _; unfold gateAt; split <;> rfl
  | link => rfl

lemma join (h : ∀ x ∈ j.c.sockets, b.miss x = 0) : b.Joined j := by
  intro x hx
  rw [point, time, sub_eq_zero.mp (h x hx), ← site_zero]
  exact tx_sp _

variable {j}

lemma knob {k} (hk : k ∈ j.keys) : (b.program j).knob k = b.z k := ite_eq_left hk

lemma program_bridge {n} (hn : n ∈ j.c.nodes) :
    (b.program j).bridge n = b.bridge n := ite_eq_left hn

lemma program_ray {w} (hw : w ∈ j.c.cords) :
    (b.program j).ray w = normed (b.state w.socket) := ite_eq_left hw

lemma program_time {w} (hw : w ∈ j.c.cords) :
    (b.program j).time w = cordTime b.z w := by
  cases w with
  | arm =>
    exact b.knob (j.mem_keys.mpr (.inr (j.c.mem_arms.mp (j.c.arm_mem_cords.mp hw)).1))
  | link => exact b.knob (j.mem_keys.mpr (.inl (j.c.link_mem_cords.mp hw)))

lemma socket_mem {w} (hw : w ∈ j.c.cords) : w.socket ∈ j.c.sockets := by
  simpa only [j.c.mem_sockets,Cord.cord_socket] using hw

variable {b}

lemma Joined.event (h : b.Joined j) {x} (hx : x ∈ j.c.sockets) :
    (b.sample j).event x.cord = b.point x := (site_event ..).trans (h _ hx).symm

lemma Joined.program_event (h : b.Joined j) {w} (hw : w ∈ j.c.cords) :
    (b.program j).event w = b.site w := by
  have hs := h _ (socket_mem hw)
  rw [point, time, Cord.cord_socket] at hs
  rw [Program.event, b.program_time hw, b.program_ray hw]
  exact hs

lemma Tidy.event (h : b.Tidy j) (ha : b.Joined j) {w} (hw : w ∈ j.c.cords) :
    (b.sample j).event w ∈ tube :=
  by simpa only [← ha.event (socket_mem hw),Cord.cord_socket] using h.point _ (socket_mem hw)

variable {x : Socket}

lemma Valid.value [CellAPI] (h : b.Valid j) (hx : x ∈ j.c.sockets) :
    (b.sample j).U x ((b.sample j).event x.cord) = b.anchor x := by
  rw [h.joined.event hx]; exact (h.clear _ hx).dialed_value ..

lemma Valid.grad [CellAPI] (h : b.Valid j) (hx : x ∈ j.c.sockets) :
    grad ((b.sample j).U x) ((b.sample j).event x.cord) = b.covector x := by
  rw [h.joined.event hx]
  exact (h.clear _ hx).grad_dialed
    (h.speed _ (h.job.valid.socket_bridge hx)) (h.loaded _ hx) _

/-! ## Realization by an honest readout -/

private structure Realization (b : Snap) (j : Job) (r : Readout) (z : Knob → ℝ) : Prop where
  source : r.source = b.source
  about : ∀ n ∈ j.c.nodes, (r.cell n).About j.P b.g (b.bridge n)
  rep : ∀ x ∈ j.c.sockets, b.Represents j x (r.socketCell j x) (r.address x)
  basic : r.Basic j b.g z 0
  agrees : (r.sample j b.g z).Agrees (b.sample j) j

private def reset (z : Knob → ℝ) (o : Node → End → ℝ) : Knob → ℝ
  | .offset n s => o n s
  | k => z k

section

variable [Skill] [SkillAPI] [CellAPI] [BridgeAPI] [TransferAPI] [EndAPI]

private lemma Valid.realize (h : b.Valid j) : ∃ r z, Realization b j r z := by
  choose! c hc using fun n hn => (h.center n hn).about
    (h.clean.of_le (by have := j.loss_bound; omega))
  have hx {x} (hmem : x ∈ j.c.sockets) := hc _ (h.job.valid.socket_bridge hmem)
  have hr (x) (hmem : x ∈ j.c.sockets) :
      ∃ a, b.Represents j x (c (x.bridge j.c)) a := by
    obtain ⟨_, _, hr, -⟩ := h.clear x hmem
    obtain ⟨_, he⟩ := (Rep.late hr.peel (hx hmem)).exists
    exact ⟨_, he⟩
  choose! a ha using hr
  choose! o ho using fun n hn s => h.coherent n hn _ (hc n hn) s
  let r : Readout :=
    { source := b.source
      cell := c
      address := a
      raw := fun x y =>
        centerPhase j.P b.g x.side (b.bridge (x.bridge j.c)) (b.time x) (b.state x) y +
        (a x).value (c (x.bridge j.c)) j.P x.side 0 }
  let z := reset b.z o
  have he (w) : (r.sample j b.g z).event w = (b.sample j).event w := by cases w <;> rfl
  refine ⟨r, z, rfl, hc, ha, ⟨h.red, ?_, h.speed, fun n hn => (hc n hn).valid, ?_, ?_, ?_⟩,
    ?_⟩
  · exact ⟨h.frames.seed, h.frames.logic, h.frames.write⟩
  · intro n hn
    rw [InRange, opening_zero]
    exact ⟨le_rfl, by simp, (hc n hn).valid.chart.bound⟩
  · intro x hm
    rw [he, h.joined.event hm]
    exact (ha x hm).event
  · intro x hm
    rw [opening_zero]
    exact (ha x hm).reads (h.clear x hm).reads
  · refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl,
      ?_, fun _ _ _ => .rfl⟩
    · intro k _ hk
      cases k <;> first | rfl | exact (hk trivial).elim
    · intro n hn
      exact congrArg (· / j.P) (growth_about (hc n hn)).symm
    · intro x hm
      have hz := ho _ (h.job.valid.socket_bridge hm) _ x hm rfl rfl _ (ha x hm)
      apply Eventually.of_forall
      intro y
      change b.speed (x.bridge j.c) *
        ((centerPhase _ _ _ _ _ _ y + _) + j.P * o (x.bridge j.c) x.side) =
        b.speed (x.bridge j.c) * _ + b.anchor x
      rw [hz, add_assoc, mul_add]

variable [ReadingAPI] [MarkAPI]

lemma Valid.regular [TailAPI] (h : b.Valid j) : (b.sample j).Regular j := by
  obtain ⟨r,z,hr⟩ := h.realize
  apply ReadingAPI.agrees_regular hr.agrees
  have he := @ReadingAPI.agrees_event _ _ _ _ hr.agrees
  refine MarkAPI.regular h.job hr.basic ?_ ?_ (fun _ => hr.source.symm ▸ h.ray_reg)
  · intro w hw
    rw [he hw]
    exact (h.clean.of_le (by have := j.loss_bound; omega)).cd _ (h.event h.joined hw)
  · intro x hx
    apply ContDiffAt.congr_of_eventuallyEq _ (hr.agrees.U x hx)
    rw [he (j.c.mem_sockets.mp hx), h.joined.event hx]
    exact (h.clear x hx).cd_dialed
      (h.center _ (h.job.valid.socket_bridge hx)) (h.covered x hx)
      (h.clean.of_le (by have := j.loss_bound; omega)) h.job.depth _ _

lemma Valid.low [TailAPI] (h : b.Valid j) {r} (hr : r ∈ j.base.rows) :
    b.low j r = (b.sample j).eval j.d 0 r :=
  Rough.eval h.job (ReadingAPI.regular_base h.job h.regular)
    (fun _ hx => (h.value hx).symm) (fun _ hx => (h.grad hx).symm) rfl hr

lemma Success.marked (h : b.Success j) : IsMarked j b.g (b.program j) := by
  obtain ⟨r,z,hr⟩ := h.toValid.realize
  have hm := ReadingAPI.agrees_margins (ReadingAPI.agrees_symm hr.agrees) h.margins
  have hc : r.Calibrated j b.g z :=
    ⟨hr.basic.valid hm, fun n hn => (hr.about n hn).zero, fun row hrow =>
      (ReadingAPI.agrees_eval hr.agrees (fun _ _ => rfl) hrow).trans (h.rows row hrow)⟩
  have he : r.update j b.g z (b.program j) = b.program j := by
    refine Program.ext (funext fun k => ?_) (funext fun n => ?_)
      (funext fun w => ?_) hr.source
    · simp only [Readout.update]
      split
      · rename_i hk
        rw [b.knob hk.1]; exact hr.agrees.knob k hk.1 hk.2
      · rfl
    · simp only [Readout.update]
      split
      · rename_i hn
        rw [b.program_bridge hn]; exact (hr.about _ hn).center
      · rfl
    · simp only [Readout.update]
      split
      · rename_i hw
        rw [b.program_ray hw]; exact (hr.rep _ (socket_mem hw)).dir
      · rfl
  have hp := he ▸ MarkAPI.represents h.job hr.basic hc.rows (b.program j)
  refine ⟨h.job, ?_, z, r, hc, hp⟩
  intro n hn
  rw [b.program_bridge hn]
  exact h.bridge n hn

end

/-! ## Strong convergence within a perturbation family -/

structure Tracks (j : Job) (l : Filter ι) (f : ι → Snap) (b : Snap) : Prop where
  base : b.Tidy j
  ev : ∀ᶠ i in l, (f i).Tidy j
  g : TendsCOn j.loss l (fun i => (f i).g) b.g tube
  z : TendsKnobs j l (fun i => (f i).z) b.z
  source : Tendsto (fun i => (f i).source) l (𝓝 b.source)
  bridge : ∀ n ∈ j.c.nodes, Tendsto (fun i => (f i).bridge n) l (𝓝 (b.bridge n))
  state : ∀ x ∈ j.c.sockets, Tendsto (fun i => (f i).state x) l (𝓝 (b.state x))
  anchor : ∀ x ∈ j.c.sockets, Tendsto (fun i => (f i).anchor x) l (𝓝 (b.anchor x))
  gate : ∀ a ∈ j.c.gates, Tendsto (fun i => (f i).gate a) l (𝓝 (b.gate a))
  scale : ∀ a ∈ j.c.gates, Tendsto (fun i => (f i).scale a) l (𝓝 (b.scale a))
  frame : ∀ a ∈ j.c.gates, Tendsto (fun i => (f i).frame a) l (𝓝 (b.frame a))
  v : ∀ a ∈ j.c.writes, TendsCAt j.depth l (fun i => ((f i).sample j).v a)
    ((b.sample j).v a) (b.gate a)
  bundle : ∀ x ∈ j.c.sockets,
    Bundle j.P x.side l (fun i => (f i).g) (fun i => (f i).time x) (fun i => (f i).state x)
      (b.bridge (x.bridge j.c))

lemma tendsto_wav {l : Filter ι} {G : ι → Mat 4 4} {G₀} {p : ι → V 3} {p₀}
    (hG : Tendsto G l (𝓝 G₀)) (hp : Tendsto p l (𝓝 p₀))
    (hs : Sliced G₀) (hne : p₀ ≠ 0) :
    Tendsto (fun i => wav (G i) (p i)) l (𝓝 (wav G₀ p₀)) := by
  have hh := (cd_wav (n := 0) hs hne).continuousAt.tendsto.comp (hG.prodMk_nhds hp)
  exact hh

namespace Tracks

variable {l : Filter ι} {f : ι → Snap} (h : Tracks j l f b)
include h

lemma smooth : Smooth j.P j.loss l (fun i => (f i).g) b.g :=
  ⟨h.base.clean, h.ev.mono fun _ hi => hi.clean, h.g⟩

lemma speed {n} (hn : n ∈ j.c.nodes) :
    Tendsto (fun i => (f i).speed n) l (𝓝 (b.speed n)) :=
  h.z _ (j.mem_keys.mpr (.inl hn))

lemma site {w} (hw : w ∈ j.c.cords) :
    Tendsto (fun i => (f i).site w) l (𝓝 (b.site w)) := by
  cases w with
  | arm => exact h.gate _ (j.c.mem_arms.mp (j.c.arm_mem_cords.mp hw)).1
  | link e =>
    have he := j.c.link_mem_cords.mp hw
    exact (txCLE 3).continuous.continuousAt.tendsto.comp
      ((h.z (.linkTime e) (j.mem_keys.mpr (.inl he))).prodMk_nhds
        (tendsto_pi_nhds.mpr (fun k => h.z (.linkPos e k) (j.mem_keys.mpr (.inr he)))))

lemma time (hx : x ∈ j.c.sockets) : Tendsto (fun i => (f i).time x) l (𝓝 (b.time x)) := by
  simp only [Snap.time, ← site_zero]
  exact tendsto_pi_nhds.mp (h.site (j.c.mem_sockets.mp hx)) _

lemma point (hx : x ∈ j.c.sockets) : Tendsto (fun i => (f i).point x) l (𝓝 (b.point x)) :=
  (txCLE 3).continuous.continuousAt.tendsto.comp
    ((h.time hx).prodMk_nhds (h.state _ hx).fst_nhds)

lemma miss (hx : x ∈ j.c.sockets) : Tendsto (fun i => (f i).miss x) l (𝓝 (b.miss x)) :=
  (h.state _ hx).fst_nhds.sub ((spCLM 3).continuous.continuousAt.tendsto.comp
    (h.site (j.c.mem_sockets.mp hx)))

lemma covector (hx : x ∈ j.c.sockets) :
    Tendsto (fun i => (f i).covector x) l (𝓝 (b.covector x)) :=
  tendsto_wav ((h.g _ (h.base.point _ hx)).tendsto_apply (h.point hx))
    (h.state _ hx).snd_nhds
    (h.base.clean.reg _ (h.base.point _ hx)).sliced (h.base.ne _ hx)

lemma low {r} (hr : r ∈ j.base.rows) :
    Tendsto (fun i => (f i).low j r) l (𝓝 (b.low j r)) :=
  Rough.tendsto_low h.anchor (fun _ hx => h.covector hx) h.frame hr

lemma program : Tendsto (fun i => (f i).program j) l (𝓝 (b.program j)) := by
  refine Program.tendsto_iff.mpr ⟨fun k => ?_, fun n => ?_, fun w => ?_, h.source⟩
  all_goals
    simp only [Snap.program]
    split
    case isFalse => exact tendsto_const_nhds
    rename_i hi
  · exact h.z k hi
  · exact h.bridge n hi
  · exact (cd_normed (n := 0) (h.base.ne _ (socket_mem hi))).continuousAt.tendsto.comp
      (h.state _ (socket_mem hi))

lemma centers {n} (hn : n ∈ j.c.nodes) : ∀ᶠ i in l, Center j.P (f i).g ((f i).bridge n) :=
  h.ev.mono fun _ hi => hi.center n hn

variable [Skill] [SkillAPI] [CellAPI] [BridgeAPI]

lemma rate {n} (hn : n ∈ j.c.nodes) :
    Tendsto (fun i => (f i).rate j n) l (𝓝 (b.rate j n)) :=
  ((h.base.center n hn).tendsto_growth
    (h.smooth.of_le (by have := j.loss_bound; omega))
    (h.bridge n hn) (h.centers hn)).div_const j.P

variable [TransferAPI] [TailAPI] [EndAPI] (hv : b.Valid j)
include hv

lemma germ (hx : x ∈ j.c.sockets) :
    TendsGerm j.depth l (fun i => (f i).point x) (b.point x)
      (fun i => ((f i).sample j).U x) ((b.sample j).U x) :=
  let hn := h.base.job.valid.socket_bridge hx
  (hv.clear x hx).tends_dialed (h.base.center _ hn) (hv.covered x hx)
    (h.smooth.of_le (by have := j.loss_bound; omega)) h.base.job.depth
    (h.bridge _ hn) (h.centers hn) (h.time hx) (h.state _ hx)
    (h.bundle x hx) (h.speed hn) (h.anchor x hx)

variable [ReadingAPI] [MarkAPI]

lemma eval (hj : ∀ᶠ i in l, (f i).Joined j) {r} (hr : r ∈ j.rows) :
    Tendsto (fun i => ((f i).sample j).eval j.d 0 r) l (𝓝 ((b.sample j).eval j.d 0 r)) := by
  choose! v v₀ ht he₀ he using fun x hx => h.germ hv (x := x) hx
  let s (i) := {(f i).sample j with U := fun x => v x i}
  let s₀ := {b.sample j with U := v₀}
  have hevent (w) : s₀.event w = (b.sample j).event w := by cases w <;> rfl
  have td : TendsSampleAt j j.depth l (fun i _ => s i) (fun _ => s₀) (0 : ℝ) :=
    { knob := h.z.dummy _ _
      rate := fun n hn => tendsCAt_const (h.rate hn)
      gate := fun a ha => tendsCAt_const (h.gate a ha)
      scale := fun a ha => tendsCAt_const (h.scale a ha)
      frame := fun a ha => tendsCAt_const (h.frame a ha)
      g := fun w hw => by
        rw [hevent]
        exact ((h.smooth.of_le (by have := j.loss_bound; omega)).tends _
          (h.base.event hv.joined hw)).snd'
      U := fun x hx => by
        rw [hevent,hv.joined.event hx]
        exact (ht x hx).snd'
      v := fun _ a ha => (h.v a ha).snd' }
  have tr := ReadingAPI.tends td hv.job
    (fun a ha => (hv.regular.tetrad a ha).scale.ne')
  have ts : Tendsto (fun i => (s i).eval j.d 0 r) l (𝓝 (s₀.eval j.d 0 r)) :=
    (tr.eval (v := fun _ _ => 0) (v₀ := fun _ => 0) (fun _ _ => tendsCAt_fixed)
      (m := 0) (by omega) hr).tendsto_apply tendsto_const_nhds
  have eq {b : Snap} (hj' : b.Joined j) {v}
      (he : ∀ x ∈ j.c.sockets, (b.sample j).U x =ᶠ[𝓝 (b.point x)] v x) :
      (b.sample j).eval j.d 0 r = ({b.sample j with U := v} : Sample).eval j.d 0 r :=
    ReadingAPI.agrees_eval (s := b.sample j) (s' := {b.sample j with U := v})
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
       fun _ _ => .rfl, fun x hx => by rw [hj'.event hx]; exact he x hx, fun _ _ _ => .rfl⟩
      (fun _ _ => rfl) hr
  rw [eq hv.joined he₀]
  apply ts.congr'
  filter_upwards [hj,(j.c.sockets.eventually_all).mpr he] with i hi he
  exact (eq hi he).symm

end Tracks

end Snap

/-! ## Checking the link-coordinate margin -/

variable {l : Filter ι}

private lemma eventually_bijective
    {A : ι → V 3 →L[ℝ] V 3} {A₀ : V 3 →L[ℝ] V 3}
    (ht : ∀ y, Tendsto (fun i => A i y) l (𝓝 (A₀ y)))
    (h : Function.Bijective A₀) : ∀ᶠ i in l, Function.Bijective (A i) := by
  let M (f : V 3 →L[ℝ] V 3) := LinearMap.toMatrix' f.toLinearMap
  have tm : Tendsto (fun i => M (A i)) l (𝓝 (M A₀)) := by
    rw [tendsto_matrix]
    intro i j
    simp only [M,LinearMap.toMatrix'_apply]
    exact tendsto_pi_nhds.mp (ht _) _
  have iff (f : V 3 →L[ℝ] V 3) : Function.Bijective f ↔ (M f).det ≠ 0 := by
    unfold M
    rw [LinearMap.det_toMatrix',← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det]
    exact (Module.End.isUnit_iff f.toLinearMap).symm
  exact (tm.matrix_det.eventually_ne ((iff _).mp h)).mono fun i => (iff (A i)).mpr

lemma eventually_link [ReadingAPI] {j : Job} (hj : j.Good)
    {s₀ : Sample} (hr : s₀.Regular j.base) (hm : s₀.Margins j.base)
    {s : ι → Sample} (hs : ∀ᶠ i in l, (s i).Regular j)
    (hg : ∀ x ∈ j.c.sockets,
      Tendsto (fun i => grad ((s i).U x) ((s i).event x.cord)) l
        (𝓝 (grad (s₀.U x) (s₀.event x.cord))))
    (hz : ∀ e ∈ j.c.links, ∀ k m,
      Tendsto (fun i => (s i).z (.x e k {m})) l (𝓝 (s₀.z (.x e k {m})))) :
    ∀ᶠ i in l, ∀ e ∈ j.c.links, Function.Bijective (fderiv ℝ ((s i).linkCoords j.d e) 0) := by
  refine (j.c.links.eventually_all).mpr fun e he =>
    eventually_bijective (fun y => ?_) (hm.link _ he)
  let g (s : Sample) := sp (grad (s.U (.link e .stable)) (linkEvent s.z e))
  let z (s : Sample) := Matrix.of (fun k m => s.z (.x e k {m}))
  have tg : Tendsto (fun i => g (s i)) l (𝓝 (g s₀)) :=
    (spCLM 3).continuous.continuousAt.tendsto.comp
      (hg (.link e .stable) (j.c.link_mem_sockets.mpr he))
  have tz : Tendsto (fun i => z (s i)) l (𝓝 (z s₀)) :=
    tendsto_matrix.mpr (hz e he)
  have tt := (txCLE 2).continuous.continuousAt.tendsto.comp
    ((tg.dotProduct (tendsto_const_nhds (x := y))).prodMk_nhds
      (tz.matrix_mulVec (tendsto_const_nhds (x := y))))
  rw [ReadingAPI.fderiv_linkCoords hj.base hr he]
  exact tt.congr' (hs.mono fun _ hi => (ReadingAPI.fderiv_linkCoords hj hi he _).symm)

end

open Hb hiding Phase
open Bichar Code _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology

/-! ## Background pointing

The reference low tests come from background samples on a kit, and for
the launch we use the local branch pointed at a displaced event. We
collect properties at and near detuning zero.
-/

structure BG (k : MarkKit) (j : Job) where
  g : Met
  z : Knob → ℝ
  deriving Inhabited

namespace BG

variable {k : MarkKit} {j : Job} (u : BG k j)

def cell (n : Node) := (k.setting n).cell u.g

def bridge (n : Node) := (u.cell n).dir 0

def source := k.source j u.g

def sample := k.sample j u.g u.z 0

def time (x : Socket) := cordTime u.z x.cord

def speed (n : Node) := u.z (.speed n)

/-- Displace the endpoint. -/
def point (x : Socket) (y : V 3) : V 4 := u.sample.event x.cord + tx 0 y

def gradAt (x : Socket) (y : V 3) := grad (u.sample.U x) (u.point x y)

def state (x : Socket) (y : V 3) : Phase :=
  (sp (u.point x y), sp (u.gradAt x y))

def anchor (x : Socket) (y : V 3) := u.sample.U x (u.point x y)

def pick (x : Socket) (y : V 3) := k.pick j u.g x (u.point x y)

def Opens (x : Socket) (y : V 3) : Prop :=
  k.Active j u.g u.z 0 x (u.point x y)

structure Sound (U : Set (V 4)) : Prop where
  works : k.Works j 0
  accepts : k.Accepts j U u.g u.z 0
  metric : MetricOn j.loss (interior U) u.g

def Pinned : Prop := ∀ n ∈ j.c.nodes, k.detune j u.g n = 0

def Mounted (U : Set (V 4)) (p : Program) : Prop :=
  k.Mounted j U u.g u.z p

lemma point_zero (x) : u.point x 0 = u.sample.event x.cord := by
  rw [point, tx_zero_zero, add_zero]

lemma point_time (x y) : u.point x y 0 = u.time x := by
  rw [point,Pi.add_apply]
  change _ + 0 = _
  rw [add_zero, time]
  cases x.cord with
  | arm a => change gateAt _ _ _ _ 0 = _; unfold gateAt; split <;> rfl
  | link => rfl

lemma tx_state (x y) : tx (u.time x) (u.state x y).1 = u.point x y := by
  rw [← point_time _ x y]
  exact tx_sp _

variable {u} {U : Set (V 4)} {x : Socket} {y : V 3} {n : Node}

namespace Opens

variable (ho : u.Opens x y)
include ho

lemma pass :
    (k.reader x).Pass (u.cell (x.bridge j.c)) j.P u.g x.side (u.point x y) :=
  MarkKit.Active.pass ho

lemma time : (u.pick x y).x.1 = u.time x :=
  (congrArg (fun z => z 0) ho.pass.event).trans (u.point_time x y)

lemma direction :
    (u.pick x y).direction (u.cell (x.bridge j.c)) j.P u.g x.side = normed (u.state x y) :=
  MarkKit.Active.direction ho

lemma grad :
    u.gradAt x y = u.speed (x.bridge j.c) • cov u.g (u.time x)
      ((u.pick x y).loaded (u.cell (x.bridge j.c)) j.P u.g x.side 0) := by
  have hh := MarkKit.Active.grad_U ho
  rw [opening_zero, point_time] at hh
  exact hh

lemma load :
    rescale (u.speed (x.bridge j.c))
      ((u.pick x y).loaded (u.cell (x.bridge j.c)) j.P u.g x.side 0) = u.state x y := by
  apply Prod.ext
  · have := congrArg Prod.fst ho.direction
    exact this
  · symm
    change sp (u.gradAt x y) = _
    rw [ho.grad, sp_smul, cov, sp_wav]; rfl

end Opens

namespace Sound

variable (h : u.Sound U)
include h

lemma job : j.Good := h.works.job

lemma regular [MarkAPI] : u.sample.Regular j :=
  MarkAPI.regular_kit h.works h.accepts h.metric

lemma margins : u.sample.Margins j := h.accepts.valid.margins

lemma speed (hn : n ∈ j.c.nodes) : 0 < u.speed n := h.margins.speed n hn

lemma cell (hn : n ∈ j.c.nodes) : (u.cell n).Valid j.P u.g := h.accepts.valid.cell n hn

lemma about (hp : u.Pinned) (hn : n ∈ j.c.nodes) :
    (u.cell n).About j.P u.g (u.bridge n) :=
  ⟨⟨h.cell hn, hp n hn, h.accepts.periodic⟩, rfl⟩

variable (hx : x ∈ j.c.sockets) (ho : u.Opens x y)
include hx ho

lemma rep (hp : u.Pinned) :
    Rep j.P u.g x.side (u.bridge (x.bridge j.c))
      (u.time x) (u.state x y) (u.cell (x.bridge j.c)) (u.pick x y) :=
  ⟨h.about hp (h.job.valid.socket_bridge hx), ho.pass.visible.valid,
    ho.time, ho.direction⟩

lemma anchor [CellAPI] :
    u.anchor x y = u.speed (x.bridge j.c) *
      ((u.pick x y).value (u.cell (x.bridge j.c)) j.P x.side 0 +
        j.P * u.z (.offset (x.bridge j.c) x.side)) := by
  have hr := (((h.cell (h.job.valid.socket_bridge hx)).facts.reader ho.pass).reads
    (opening u.z 0 (x.bridge j.c))).eq
  rw [ho.pass.event] at hr
  change (k.scan j u.g u.z 0).raw x _ = _ at hr
  rw [opening_zero] at hr
  change _ * ((k.scan j u.g u.z 0).raw x _ + _) = _
  rw [hr]
  rfl

lemma covector : u.gradAt x y = cov u.g (u.time x) (u.state x y) := by
  rw [ho.grad, ← ho.load]
  exact (wav_smul _ _ (h.speed (h.job.valid.socket_bridge hx)).le).symm

end Sound

namespace Mounted

variable {p : Program} (h : u.Mounted U p)
include h

lemma repr : (k.scan j u.g u.z 0).Represents j u.g u.z p :=
  MarkKit.Mounted.represents h

lemma calib : (k.scan j u.g u.z 0).Calibrated j u.g u.z :=
  MarkKit.Mounted.calibrated h

lemma bridge (hn : n ∈ j.c.nodes) : u.bridge n = p.bridge n := h.repr.bridge n hn

lemma source : u.source = p.source := h.repr.source

variable [MarkAPI]

lemma event {w} (hw : w ∈ j.c.cords) : u.sample.event w = p.event w :=
  MarkAPI.event h.calib.basic h.repr hw

lemma time (hx : x ∈ j.c.sockets) : u.time x = p.time x.cord := by
  rw [← u.point_time x 0, point_zero,h.event (j.c.mem_sockets.mp hx)]
  rfl

lemma ray (hj : j.Good) (hx : x ∈ j.c.sockets) :
    normed (u.state x 0) = p.ray x.cord := by
  rw [← h.repr.ray x hx]
  refine Eq.trans ?_ ((MarkAPI.geometry hj h.calib.basic).direction _ hx).symm
  rw [state, gradAt, point_zero]
  rfl

end Mounted

/-! ## Background convergence -/

variable {ι : Type}

structure Tracks (U : Set (V 4)) (l : Filter ι) (F : ι → BG k j) (u : BG k j) : Prop where
  base : u.Sound U
  metric : TendsMetric j j.loss (interior U) l (fun i => (F i).g) u.g
  z : TendsKnobs j l (fun i => (F i).z) u.z

namespace Tracks

variable [MarkAPI]
variable {l : Filter ι} {F : ι → BG k j} (h : Tracks U l F u)
include h

lemma execution :
    k.Execution j 0 U l
      (fun i _ => (F i).g) (fun _ => u.g) (fun i _ => (F i).z) (fun _ => u.z)
      (fun _ => 0) 0 (0 : ℝ) :=
  MarkAPI.execute_dummy h.base.works h.base.accepts (h.metric.of_le (by omega))
    h.z (tendsSlip_zero j l)

lemma accepts : ∀ᶠ i in l, k.Accepts j U (F i).g (F i).z 0 :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually h.execution.eventually_accepts

lemma sample :
    TendsSampleAt j 0 l (fun i _ => (F i).sample) (fun _ => u.sample) (0 : ℝ) :=
  h.execution.sample

lemma source : Tendsto (fun i => (F i).source) l (𝓝 u.source) :=
  h.execution.source.tendsto_apply tendsto_const_nhds

lemma cell (hn : n ∈ j.c.nodes) :
    TendsCellAt 2 l (fun i _ => (F i).cell n) (fun _ => u.cell n) (0 : ℝ) :=
  (h.execution.detunePlot.cell n hn).of_le (by omega)

lemma dir [CellAPI] (hn : n ∈ j.c.nodes) :
    TendsCAt 2 l (fun i => ((F i).cell n).dir) (u.cell n).dir 0 :=
  let hc := h.base.cell hn
  ((h.cell hn).boxAt.convergence hc).dir
    (by rw [norm_zero]; exact (hc.chart.pos.trans hc.chart.larger).le)

lemma bridge [CellAPI] (hn : n ∈ j.c.nodes) :
    Tendsto (fun i => (F i).bridge n) l (𝓝 (u.bridge n)) :=
  (h.dir hn).tendsto_apply tendsto_const_nhds

variable [ReadingAPI]

lemma event {w} (hw : w ∈ j.c.cords) :
    Tendsto (fun i => (F i).sample.event w) l (𝓝 (u.sample.event w)) :=
  ((ReadingAPI.tends h.sample h.base.job
    (fun a ha => (h.base.regular.tetrad a ha).scale.ne')).event w hw).tendsto_apply
    tendsto_const_nhds

variable (hx : x ∈ j.c.sockets)
include hx

lemma time : Tendsto (fun i => (F i).time x) l (𝓝 (u.time x)) := by
  simp only [← point_time _ _ 0, point_zero]
  exact tendsto_pi_nhds.mp (h.event (j.c.mem_sockets.mp hx)) _

variable {Y : ι → V 3}

lemma point (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (F i).point x (Y i)) l (𝓝 (u.point x y)) :=
  (h.event (j.c.mem_sockets.mp hx)).add
    ((txCLE 3).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hy))

omit [ReadingAPI] in
lemma opens_zero : u.Opens x 0 := by
  rw [Opens, point_zero]
  exact (h.execution.active x hx).self_of_nhds

lemma opens (hy : Tendsto Y l (𝓝 0)) : ∀ᶠ i in l, (F i).Opens x (Y i) := by
  have hp := h.point hx hy
  rw [point_zero] at hp
  exact (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds hp)).eventually
    (h.execution.eventually_active x hx)

variable [CellAPI] (ho : u.Opens x y)
include ho

omit [ReadingAPI] in
lemma plot :
    (k.reader x).Plot x.side 2 l (fun i _ => (F i).cell (x.bridge j.c))
      (fun _ => u.cell (x.bridge j.c)) j.P (fun i _ => (F i).g) (fun _ => u.g)
      (0 : ℝ) (interior U) (u.point x y) := by
  have hn := h.base.job.valid.socket_bridge hx
  refine (h.cell hn).readerPlot (by decide) (h.base.cell hn) ?_ ho.pass ?_
  · have tl := (h.metric.of_le (n := 4) (by have := j.loss_bound; omega)).dummy (by decide)
      (0 : ℝ)
    exact tl.plot
  · rw [interior_interior]
    exact h.base.accepts.within x hx

omit [ReadingAPI] in
lemma phase : TendsCAt 2 l (fun i => (F i).sample.U x) (u.sample.U x) (u.point x y) := by
  have hn := h.base.job.valid.socket_bridge hx
  have hp := (h.plot hx ho).phase (tendsto_const_nhds (x := 0))
    (.of_forall fun _ => le_rfl) zero_lt_one
    (by rw [zero_mul]; exact left_mem_Icc.mpr (h.base.cell hn).chart.bound.le)
  have tr : TendsCAt 2 l (fun i => (k.scan j (F i).g (F i).z 0).raw x)
      ((k.scan j u.g u.z 0).raw x) (u.point x y) := by
    simp only [zero_mul] at hp
    simp only [MarkKit.scan,opening_zero]
    exact (tendsCAt_fixed.prodMk (tendsCAt_fixed.prodMk tendsCAt_id)).andThen hp
  have ts := h.z (.speed _) (j.mem_keys.mpr (.inl hn))
  have toff := h.z (.offset _ x.side) (j.mem_keys.mpr (.inr hn))
  exact (tendsCAt_const ts).mul (tr.add (tendsCAt_fixed.mul (tendsCAt_const toff)))

variable (hy : Tendsto Y l (𝓝 y))
include hy

lemma anchor : Tendsto (fun i => (F i).anchor x (Y i)) l (𝓝 (u.anchor x y)) :=
  (h.phase hx ho).tendsto_apply (h.point hx hy)

lemma grad : Tendsto (fun i => (F i).gradAt x (Y i)) l (𝓝 (u.gradAt x y)) :=
  tendsto_pi_nhds.mpr fun a =>
    (((h.phase hx ho).fderiv_right (m := 1) (by decide)).clm_apply
      (tendsCAt_fixed (c := Pi.single a 1))).tendsto_apply (h.point hx hy)

lemma state : Tendsto (fun i => (F i).state x (Y i)) l (𝓝 (u.state x y)) :=
  ((spCLM 3).continuous.continuousAt.tendsto.comp (h.point hx hy)).prodMk_nhds
    ((spCLM 3).continuous.continuousAt.tendsto.comp (h.grad hx ho hy))

lemma pick : Tendsto (fun i => (F i).pick x (Y i)) l (𝓝 (u.pick x y)) := by
  have hh := (h.plot hx ho).address.comp
    (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds (h.point hx hy)))
  exact hh

lemma bundle [TailAPI] (hp : u.Pinned)
    (he : ∀ᶠ i in l, (F i).Pinned ∧ (F i).Opens x (Y i)) :
    Bundle j.P x.side l (fun i => (F i).g) (fun i => (F i).time x)
      (fun i => (F i).state x (Y i)) (u.bridge (x.bridge j.c)) := by
  have hn := h.base.job.valid.socket_bridge hx
  have ev : ∀ᶠ i in l,
      ((F i).cell (x.bridge j.c)).Pinned j.P (F i).g ∧
      ((F i).pick x (Y i)).Stays ((F i).cell (x.bridge j.c)) j.P (F i).g x.side := by
    filter_upwards [he,h.accepts] with i he ha
    exact ⟨⟨ha.valid.cell _ hn, he.1 _ hn, ha.periodic⟩,
      he.2.pass.visible.valid.stays⟩
  have hb := (h.base.about hp hn).bundle ho.pass.visible.valid.stays ev
    ((h.cell hn).boxAt.of_le (by decide)) (h.pick hx ho hy)
  intro V hv
  obtain ⟨a, ha⟩ := hb V hv
  refine ⟨a, ?_⟩
  filter_upwards [ha,he] with i hi he
  simpa only [he.2.time, he.2.direction, lives_normed, pRay_normed] using hi

end Tracks

namespace Sound
variable (h : u.Sound U)
include h

lemma const (l : Filter ι) : Tracks U l (fun _ => u) u := by
  refine ⟨h, ⟨fun z hz => (h.metric z hz).2.tendsCAt, fun z hz => (h.metric z hz).1, ?_,
    h.accepts.periodic, .of_forall fun _ => h.accepts.periodic⟩, fun _ _ => tendsto_const_nhds⟩
  intro z hz
  filter_upwards [tendsto_snd.eventually (isOpen_interior.eventually_mem hz)] with _ hz
    using (h.metric _ hz).1.sliced

lemma opens [MarkAPI] (hx : x ∈ j.c.sockets) : u.Opens x 0 :=
  (h.const (⊥ : Filter Unit)).opens_zero hx

lemma cd_U [MarkAPI] [CellAPI] (hx : x ∈ j.c.sockets) :
    ContDiffAt ℝ 2 (u.sample.U x) (u.sample.event x.cord) := by
  rw [← point_zero]
  exact ((h.const (⊥ : Filter Unit)).phase hx (h.opens hx)).contDiffAt

end Sound

end BG

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak
