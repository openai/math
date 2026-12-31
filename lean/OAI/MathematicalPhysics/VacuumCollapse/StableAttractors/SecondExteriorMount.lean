module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Pipes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorSlow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.SecondExteriorTraining
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Response
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Escape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Mounting the loom at the exterior rim

Given pipes in the enlargement (optical tubes for the base metric), we get
the `Loom` geometry, cutting the pipes at logarithmic age. Base stability,
E theory and the channel properties furnish the linear solver and estimates
required for `Loom.Ready`. We can thus use our WKB theorem (`apply_weaves`).
Here we also extract packets from its output, translated into echo copies
as needed to cover a given time span, for use in the retarded estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

public section
noncomputable section

set_option autoImplicit false

namespace Surgery
open scoped Price Source.Config

open Set Filter
open scoped Topology

open Cyl ER Focus Robust.Train Weaving

open scoped Matrix.Norms.Elementwise

variable {c : Source.Config}

@[expose] section

/-- Assignment of pipes + WKB parameters (order and loss exponent). -/
structure Rack (j : Job c) where
  n : ℕ
  ε : ℝ
  rail : j.Id → Pipe

namespace Rack

variable {j : Job c} (d : Rack j)

def run (k : ℝ) := 2*d.n * Real.log k
def cut (k : ℝ) (i : j.Id) := (d.rail i).cut (d.run k)
open Classical in
def tiles (k : ℝ) := Finset.univ.image (d.cut k)
def cost (k : ℝ) := k^d.ε

structure Ready (r : Rim) : Prop where
  atlas : r.Atlas j.root
  big : 220 ≤ d.n
  early : d.n ≤ c.r / 4
  pos : 0 < d.ε
  small : d.ε * d.n ≤ 1
  pipes : Pipes d.n (2*d.n) d.ε j r d.rail

def loom (r : Rim) (k : ℝ) : Loom :=
  ⟨r.R, r.d, j.root.L, d.cost k, r.metric j.root.toCoreModel, r.law j.root.toBackground, d.tiles k⟩

lemma tiles_mem (k t) : t ∈ d.tiles k ↔ ∃ i, d.cut k i = t := by
  simp [tiles]

end Rack

end

/-! ### Base bounds and capped feedback -/

variable {K : Scale}

namespace Rim.Atlas
variable {s : Station c} {r : Rim} (a : r.Atlas s)
include a

local notation "gm" => (r.metric s.toCoreModel)
local notation "op" => (r.law s.toBackground)
local notation "CAP" => (r.par s.toBackground)
local notation "W" => (tailRoom 0 s.L (s.H Side.outer))

lemma nozzle : Contact CAP s.L W := Contact.cap a.cap a.pos

lemma ample : 1 < r.R-r.d := by price only [a.width, a.lo]
lemma fits : r.R+r.d ≤ r.B := by unfold B; price only [a.width]

lemma data_per {b} (hb : Periodic b s.L) : Periodic ((op).freeze b).data s.L := by
  have e := a.settingsPer.rep_link 0 a.pos
  exact congrFun ((e.freeze (fun _ _ => .of_forall hb)).data.shift_eq)

lemma data_reg (b) : COn ⊤ ((op).freeze b).data (tube r.B) := by
  obtain ⟨_, h⟩ := a.nozzle.seamed
  exact h.data_reg a.settingsPer (by simpa using a.settingsReg) b

lemma quiet (b) (x : X 4) (hx : 1 < rad x) :
    ((op).freeze b).data x = ((op).freeze gm).data x := by
  have hd : x ∉ repeatSet s.L W := fun h => by price only [a.small h, hx]
  exact (a.nozzle.data_bare hd b).trans (a.nozzle.data_bare hd gm).symm

/-! ### Slow right inverse -/

open Wave hiding tube

private lemma rewind (x : X 4) : ∃ i : ℤ, tick s.L i x ∈ strip s.L := slip_time a.pos (x 0)

private lemma solver_output
    {R A : ℝ} (hr : 1 ≤ R) (hp : 0 ≤ A) {m : ℕ} (hm : 2 ≤ m)
    {u f : TenF} (per : Periodic u s.L)
    (comm : Periodic ((op).linF gm u) s.L) (pf : Periodic f s.L)
    (off : ∀ x, R < rad x → f x = 0)
    (sup : ∀ x ∈ cyl (ball R)ᶜ 0 s.L, u x = 0)
    (jets : JetsBd m u (cyl (ball R) 0 s.L) A)
    (eqn : EqOn ((op).linF gm u) f (cyl (ball R) 0 s.L)) :
    (∀ x, R < rad x → u x = 0) ∧ (∀ x, Jets m u x A) ∧ (op).linF gm u = f := by
  have su x (hx : R < rad x) : u x = 0 := by
    obtain ⟨i, hi⟩ := a.rewind x
    rw [← per.int_mul i x]
    refine sup _ ⟨hi, ?_⟩
    change ¬ rad (tick s.L i x) ≤ R
    simpa [rad_tick]
  refine ⟨su, ?_⟩
  have here (x) (hx : x ∈ strip s.L) :
      Jets m u x A ∧ (op).linF gm u x = f x := by
    obtain hrx|hrx := le_or_gt (rad x) R
    · have hy : x ∈ cyl (ball R) 0 s.L := ⟨hx, hrx⟩
      exact ⟨⟨jets.smooth x hy, fun w hw => jets.bound w (by exact_mod_cast hw) x hy⟩, eqn hy⟩
    have e : u =ᶠ[𝓝 x] 0 := (continuous_rad.continuousAt.eventually (lt_mem_nhds hrx)).mono su
    have cat : CAt m u x := (CAt.const 0).congr e
    rw [a.lin_bare _ _ (by price only [hrx, hr] : 0.5 ≤ rad x), off _ hrx]
    refine ⟨⟨cat, fun w _ => ?_⟩, lin_zero a.pos (cat.lower (by exact_mod_cast hm)) hx
      (e.filter_mono nhdsWithin_le_nhds) _ _⟩
    rw [pds_congr _ e, show pds w (0:TenF) x = 0 from pds_zero w, norm_zero]; exact hp
  constructor
  · intro x
    obtain ⟨i, hi⟩ := a.rewind x
    have hj := (here _ hi).1
    refine ⟨?_, fun w hw => by rw [← (per_pds per w).int_mul i x]; exact hj.bound w hw⟩
    have ht : CAt m (tick s.L i) x := by unfold tick CAt; fun_prop
    exact CAt.congr (hj.smooth.comp x ht) (.of_forall fun y => (per.int_mul i y).symm)
  funext x
  obtain ⟨i, hi⟩ := a.rewind x
  rw [← comm.int_mul i x, ← pf.int_mul i x]; exact (here _ hi).2

variable [c.Ready]

/-- Solve periodically with support in an enlarged radius. Use transfer
of stability (`Escape`), HF decay on the enlargement, and E theory. -/
lemma solver {R : ℝ} (hr : 1 ≤ R) (hr' : R < r.B)
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ c.r / 4) :
    ∃ C > 0, ∀ (f : TenF) (A : ℝ), 0 ≤ A → Periodic f s.L →
      (∀ x, R < rad x → f x = 0) → (∀ x, Jets (m+20) f x A) →
      ∃ u, Periodic u s.L ∧ (∀ x, R < rad x → u x = 0) ∧
        (∀ x, Jets m u x (C*A)) ∧ (op).linF gm u = f := by
  have cr := a.cycle (le_trans (by norm_num) hr) hr'.le le_rfl
  have h := cr.piece.e (l := (↑(m+200 : ℕ):ℕ∞)) (by budget c [hm'])
  have hl : (m:ℕ∞) ≤ ↑(m+200 : ℕ) := by norm_cast; omega
  obtain ⟨C, hC, hp⟩ := h.valid.periodic (by omega) hm (by omega)
    (by simpa using a.stable hr hr' (m := m+10) (by omega) (by budget c [hm']))
    ⟨fun w hw => h.seam.eqn w (hw.trans hl),
      fun c hc w hw => h.seam.act c hc w (hw.trans hl)⟩
  rw [zero_add] at h hp
  refine ⟨C, hC, fun f A hA per off hj => ?_⟩
  have jb : JetsBd ((m:ℕ∞)+20) f (cyl (ball R) 0 s.L) A :=
    ⟨fun x _ => (hj x).smooth, fun w hw x _ => (hj x).bound w (by exact_mod_cast hw)⟩
  obtain ⟨u, hu, hj', eqn, pu⟩ := hp hA
    ⟨jb.smooth, fun _ x hx => off x (lt_of_not_ge hx.2)⟩ jb (by
      intro w _ x _
      rw [← per_pds per w (X.cons 0 x)]
      congr 1; ext i; cases i using Fin.cases <;> simp)
  rw [sub_zero] at pu
  refine ⟨u, pu, a.solver_output hr (by positivity) hm pu ?_ per off
    (hu.supported rfl) hj' ((h.resid (hu.smooth.lower (by exact_mod_cast hm))).symm.trans eqn)⟩
  have e := h.comm 1 u
  rw [Int.cast_one, one_mul, sub_zero, show shift s.L u = u from funext pu] at e
  exact congrFun e

end Rim.Atlas

/-! ### Cost absorbs fixed constants -/

abbrev Huge (H : ℋ ℝ) := ∀ a : ℝ, Ev (a ≤ H)

variable {H : ℋ ℝ}

lemma Huge.inv (h : Huge H) (a : ℝ) (ha : 0 < a) : Ev (H⁻¹ ≤ a) := by
  evt [h (a⁻¹)] with h
  exact (by simpa using one_div_le_one_div_of_le (inv_pos.mpr ha) h)

lemma Huge.norm {E : Type} [NormedAddCommGroup E] (h : Huge H) {x : ℋ E} (hx : ordinary.Dom x 1) :
    Ev (‖x‖ ≤ H) := by
  obtain ⟨a, ha⟩ := hx
  evt [ha, h (a*|1|)] with ha hh; exact ha.trans hh

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.PeriodCompact.jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (X 4)}
    {L : ℝ} (s : PeriodCompact L D) {n : ℕ} {f : X 4 → E} (hp : Periodic f L)
    (hf : COn n f D) (h : Huge H) : Ev (∀ x ∈ D, Jets n f x H) :=
  Ev.forall_imp.mpr fun _ hx => Ev.all Jets.mk ⊲ hx.mono (hf _) ⊲
    Ev.forall_words (fun w hw => h.norm (s.dom_pds hf w (by exact_mod_cast hw) hx (per_pds hp w)))

/-! ### Feedback estimates in Loom form (via the rig) -/

section
variable {b : Correct.Rig} (a : b.Sound)
include a

private lemma affine {u v : TenF}
    (hu : ContinuousOn u (b.box univ)) (hv : ContinuousOn v (b.box univ)) :
    (b.law.freeze u).data - (b.law.freeze v).data =
      (b.law.varFreeze b.g (u-v)).data := by
  rw [a.varData]
  exact funext fun _ => (a.data_sub (Or.inl rfl) trivial hv hu).eq_of_nhds

private lemma channel (h : Huge H) (n : ℕ) :
    Ev (∀ v A, ContinuousOn v (b.box univ) → 0 ≤ A → (∀ x ∈ b.box univ, ‖v x‖ ≤ A) →
      ∀ x, Jets n (b.law.varFreeze b.g v).data x (H*A)) := by
  refine Ev.forall_iff.mpr fun v => Ev.forall_imp.mpr fun A hv =>
    Ev.imp_iff.mpr fun hp => Ev.imp_iff.mpr fun hb => Ev.forall_iff.mpr fun x => ?_
  simp only [a.varData]
  have g := a.response_sym_of_le hv hb x n
  refine Ev.all Jets.mk ⊲ (g.uc n le_rfl) ⊲ Ev.forall_words (fun w hw => ?_)
  obtain ⟨c, hc⟩ := g.bound_one w (by exact_mod_cast hw)
  evt [hc, hp, h c] with hc hp hh
  exact hc.trans (by rw [abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_right hh hp)

end

namespace Rim.Atlas

variable [c.Ready] {s : Station c} {r : Rim} (a : r.Atlas s)
include a
local notation "gm" => (r.metric s.toCoreModel)

lemma safe (h : Huge H) : Ev (∀ x ∈ tube r.B, ∀ b, ‖b-gm x‖ ≤ H⁻¹ →
    Safe b H ∧ temporalSize (unpack b) ≤ H) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.forall_imp.mpr fun b hb => ?_
  obtain ⟨y, hy, hc⟩ :=
    (PeriodCompact.tube a.pos _).cv a.g_per (fun _ hy => (a.g_reg _ hy).continuousAt) hx
  have hz : Cv (b - gm x) 0 := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    change Ev _
    evt [hb, h.inv (ε/2) (by positivity)] with hb hh
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hb.trans hh) (by price only [he])
  have hc' : Cv b (gm y) := by simpa using hz.add hc
  have ht : Cv (unpack b) (tensor gm y) := hc'.post continuous_unpack.continuousAt
  have hu := a.g_temporal hy
  have hd := hu.isMetric.det
  have hi := hc'.post (invTen_cAt hd).continuousAt
  have hn := hc'.post (normalizer_cAt hd
    (left_ne_zero_of_mul_eq_one (mul_normalizer hu))).continuousAt
  evt [ht.ev hu.eventually, h.norm (ht.post hu.temporalSize_cont).dom,
    h.norm hi.dom, h.norm hn.dom] with ht hb hi hn
  exact ⟨⟨ht (unpack_symm _), hi, hn⟩, (le_abs_self _).trans hb⟩

end Rim.Atlas

/-! ### The rack gives a suitable loom -/

namespace Rack

variable {j : Job c} {d : Rack j} {r : Rim} {k : ℝ}

local notation "rl" => (d.loom r)
local notation "halo" => (j.root.H Side.outer)

/-- Adequate geometry at this particular frequency. -/
structure Deck (d : Rack j) (r : Rim) (k : ℝ) : Prop where
  board : (d.loom r k).Board
  short : ∀ i, Short d.n (d.cut k i) (d.cost k) halo

private lemma map_jets {f : X 4 → X 4} {x : X 4} {n : ℕ} {A : ℝ}
    (hn : 5 ≤ n) (h : Jets n f x A) : MapJets f x A :=
  have j := Loom.jets_mono h hn
  ⟨j.smooth, fun w _ hw => j.bound w hw⟩

namespace Ready

variable (h : d.Ready r) (K)
include h

lemma cost : Huge (d.cost K.val) := by
  unfold Rack.cost
  exact tendsto_atTop.mp ((tendsto_rpow_atTop h.pos).comp K.tendsto)

lemma run : Huge (d.run K.val) := by
  have hpos : 0 < 2*(d.n:ℝ) := by have := h.big; positivity
  exact tendsto_atTop.mp ((Real.tendsto_log_atTop.comp K.tendsto).const_mul_atTop hpos)

private lemma base_jets [c.Ready] : Ev (∀ x ∈ tube r.B, Jets d.n (rl K.val).g x (d.cost K.val)) :=
  (PeriodCompact.tube h.atlas.pos r.B).jets h.atlas.g_per
    (h.atlas.g_reg.lower (by budget c [h.early])) (h.cost K)

lemma tile [c.Ready] (i : j.Id) : Ev ((rl K.val).Tile (d.cut K.val i)) := by
  have hp := h.pipes.good i
  obtain ⟨δ, hδ, hpd⟩ := hp.inward
  have hw : Ev (∀ j, (d.cost K.val)⁻¹ ≤ (d.rail i).hi j - (d.rail i).lo j.succ) :=
    Ev.forall_finite.mpr fun j => (h.cost K).inv _ (sub_pos.mpr (hp.width j))
  evt [h.pipes.bounds K i, h.run K 1, (h.cost K).inv 1 zero_lt_one,
    (h.cost K).inv δ hδ, hw, h.cost K 1,
    h.base_jets K, h.atlas.safe (h.cost K)] with hb ht ho hδ' hw hc hj hs
  have sub : (d.cut K.val i).image ⊆ (d.rail i).image := Pipe.cut_sub _ _
  have long : 1 ≤ (d.cut K.val i).hi 0 - (d.cut K.val i).lo 0 := by
    simpa [Rack.cut, Pipe.cut]
  have wide (j) : (d.cost K.val)⁻¹ ≤ (d.cut K.val i).hi j - (d.cut K.val i).lo j := by
    cases j using Fin.cases with
    | zero => exact ho.trans long
    | succ j => simpa [Rack.cut, Pipe.cut] using hw j
  have left y (hy : y ∈ (d.cut K.val i).box) := hp.left y (Pipe.cut_box.mp hy).1
  have null x (hx : x ∈ (d.cut K.val i).image) := hp.null x (sub hx)
  have radius x (hx : x ∈ (d.cut K.val i).image) : rad x < r.R+r.d :=
    lt_of_le_of_lt (show rad x ≤ r.R+0.75*r.d from hp.radius (sub hx))
      (show _ < r.R+r.d by price only [h.atlas.width])

  refine ⟨?_, left, fun _ hx => hp.right _ (sub hx), null, hp.time, wide, ?_, radius, ?_⟩
  · have loc x hx : x ∈ tube r.B := (radius x hx).le.trans h.atlas.fits
    have hn : 5 ≤ d.n := le_trans (by decide) h.big
    have pos := inv_pos.mpr (zero_lt_one.trans_le hc)
    refine ⟨⟨fun j => sub_pos.mp (pos.trans_le (wide j)), hb.length,
      fun _ hy => map_jets hn (hb.pjets _ hy), fun _ hx => map_jets hn (hb.cjets _ hx),
      fun y _ => hp.time y, fun _ hy => (left _ hy).eq_of_nhds⟩,
      fun _ hx => Loom.jets_mono (hj _ (loc _ hx)) hn,
      fun _ hx => (hs _ (loc _ hx) _ ?_).1,
      fun _ hx => (null _ hx).self_of_nhds⟩
    simpa [loom] using pos.le
  · intro x hx e
    exact lt_trans (show r.R < r.R + 0.5*r.d by price only [h.atlas.width]) (hp.start x (sub hx) e)
  · intro y hy he
    change r.R - 0.2*r.d ≤ rad ((d.rail i).param y) at he
    exact (hpd _ (Pipe.cut_box.mp hy).1 (by price only [he, h.atlas.width])).trans (neg_le_neg hδ')

lemma deck [c.Ready] : Ev (d.Deck r K.val) := by
  have hs := Ev.forall_finite.mpr (h.pipes.bounds K)
  evt [hs, Ev.forall_finite.mpr (h.tile K), h.cost K 1,
    (h.cost K).inv r.d h.atlas.width] with hs ht ho hw
  refine ⟨⟨h.atlas.pos, ho, hw, h.atlas.ample,
    h.atlas.fits.trans (h.atlas.hi.le.trans (by norm_num)), ?_, ?_⟩, hs⟩
  · intro t hmem
    obtain ⟨i, rfl⟩ := (d.tiles_mem _ _).mp hmem
    exact ht i
  · intro t ht u hu x hx m hy
    obtain ⟨i, rfl⟩ := (d.tiles_mem _ _).mp ht
    obtain ⟨i', rfl⟩ := (d.tiles_mem _ _).mp hu
    obtain ⟨rfl, rfl⟩ := h.pipes.isolated i i' m x (Pipe.cut_sub _ _ hx) (Pipe.cut_sub _ _ hy)
    exact ⟨rfl, rfl⟩

lemma gap_tick (m) (x) : gap halo (tick j.root.L m x) = gap halo x :=
  (gap_periodic (h.atlas.bg.geometry.geo.horPeriodic _)).int_mul m x

lemma gap_lit (a : d.Deck r k) {x} (hx : x ∈ (rl k).lit) : (d.cost k)⁻¹ < gap halo x := by
  obtain ⟨⟨t, m⟩, ht, hy⟩ := hx
  obtain ⟨i, e⟩ := (d.tiles_mem _ _).mp ht
  dsimp at e; subst t
  rw [← h.gap_tick m]
  exact (a.short i).room _ hy

lemma blind (a : d.Deck r k) (f g) (he : EqOn f g (rl k).litᶜ) :
    (rl k).frozen f = (rl k).frozen g := by
  refine h.atlas.nozzle.freeze_eq ?_
  rintro _ ⟨m, x, hx, rfl⟩
  have hy : tick j.root.L m x ∉ (rl k).lit := by
    intro hmem
    have hp := h.gap_lit a hmem
    rw [h.gap_tick] at hp
    exact hx.2.not_ge ((inv_pos.mpr a.board.Hpos).le.trans hp.le)
  exact (a.board.near_dark hy).mono fun _ h => he h

lemma ball_sub : (rl k).ball ⊆ tube r.B := fun _ hx => le_trans hx h.atlas.fits

private lemma large : (r.rig j.root).box univ ⊆ (rl k).ball :=
  fun _ hx => le_trans hx.2 (le_add_of_nonneg_right h.atlas.width.le)

variable [c.Ready]

lemma std : Ev (rl K.val).Standard := by
  obtain ⟨C, hC⟩ := h.atlas.sharp
  evt [h.atlas.safe (h.cost K), h.deck K, h.cost K C] with hs a hc
  refine ⟨a.board, h.atlas.g_per, fun _ hx b hb =>
      (hs _ (h.ball_sub hx) b hb).imp_left Safe.temporal,
    fun _ hx => h.atlas.g_solves _ (h.ball_sub hx), fun _ hp => h.atlas.data_per hp,
    h.atlas.quiet, h.blind a,
    fun _ _ hf hg => affine h.atlas.sound (hf.mono h.large) (hg.mono h.large), ?_⟩
  intro u t ht e z stay
  refine (hC u t ht e z ⟨stay.1, stay.2.1, fun v hv =>
    le_trans (stay.2.2 v hv) h.atlas.fits⟩).trans ?_
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

private lemma solver (m : ℕ) (hm : m ≤ d.n) :
    Ev (2 ≤ m → ∀ f A, 0 ≤ A → (rl K.val).Supported f → (∀ x, Jets (m+20) f x A) →
      ∃ u, (rl K.val).Supported u ∧ (∀ x, Jets m u x ((rl K.val).H*A)) ∧
        EqOn ((rl K.val).law.linF (rl K.val).g u) f (rl K.val).ball) := by
  refine Ev.imp_iff.mpr fun hm' => ?_
  obtain ⟨C, _, hs⟩ := h.atlas.solver (R := r.R-0.2*r.d)
    (by price only [h.atlas.width, h.atlas.ample])
    (by unfold Rim.B; price only [h.atlas.width]) (Ev.const_iff.mp hm') (hm.trans h.early)
  evt [h.cost K C] with hc
  intro f A hp hf hj
  obtain ⟨u, hu, su, ju, e⟩ := hs f A hp hf.1 hf.2 hj
  exact ⟨u, ⟨hu, su⟩, fun x => Loom.jets_mono (ju x) le_rfl
    (mul_le_mul_of_nonneg_right hc hp), fun x _ => congrFun e x⟩

lemma loom_ready : Ev ((rl K.val).Ready K.val d.n) := by
  have spin := PeriodCompact.tube h.atlas.pos r.B
  evt [h.deck K, h.std K, channel h.atlas.sound (h.cost K) d.n,
    h.base_jets K,
    spin.jets (h.atlas.data_per h.atlas.g_per) ((h.atlas.data_reg _).lower
      (le_top (a := (d.n:ℕ∞)))) (h.cost K),
    (Ev.forall_mem_finite (Set.finite_Iic _)).mpr (h.solver K)] with a hs ch jg jd sol
  refine ⟨hs, fun _ hx => ⟨jg _ (h.ball_sub hx), jd _ (h.ball_sub hx)⟩, ?_, ?_, ?_,
    fun v A hv hp hb x _ => ch v A (hv.mono h.large) hp (fun y hy => hb y (h.large hy)) x,
    fun m hm he => sol m he hm⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := (d.tiles_mem _ _).mp ht
    exact (a.short i).pjets
  · intro t ht
    obtain ⟨i, rfl⟩ := (d.tiles_mem _ _).mp ht
    exact (a.short i).cjets
  · intro t ht
    obtain ⟨i, rfl⟩ := (d.tiles_mem _ _).mp ht
    simp only [cut, Pipe.cut, Rack.run, X.cons_zero]
    rw [show (_ - (_ + 2*↑d.n * Real.log K.val)) / 2 = - (↑d.n * Real.log K.val) by ring]
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log K.pos]

lemma apply_weaves {q : ℕ} (hw : Loom.Weaves d.n q) {s : ℋ Cloth}
    (hs : Ev ((rl K.val).Seed K.val d.n s)) :
    ∃ c : ℋ Cloth, Ev ((rl K.val).Final K.val q s c) := by
  apply Ev.exists_iff.mp
  evt [K.large d.n, h.loom_ready K, hs] with hn hr hs
  refine hw _ _ hn ?_ hr _ hs
  show d.cost K.val ^ d.n ≤ _
  unfold Rack.cost
  rw [← Real.rpow_mul_natCast K.pos.le]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le h.small) (Real.rpow_one _).le

end Ready
end Rack

/-! ### Echo copies of packets -/

namespace Copies
open StableAttractors.Extensions

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

lemma jets {n : ℕ} {A : ℝ} {g : E → F} (v : E) (h : Jets n f (x+v) A)
    (e : g =ᶠ[𝓝 x] fun x => f (x+v)) : Jets n g x A := by
  refine ⟨CAt.congr (h.smooth.comp x (by fun_prop)) e, fun w hw => ?_⟩
  rw [pds_congr _ e, pds_comp_add_right]
  exact h.bound w hw

end

lemma maps {f : X 4 → X 4} {x : X 4} {H H' : ℝ} (v : X 4)
    (h : MapJets f (x+v) H) (he : H ≤ H') : MapJets (fun x => f (x+v)-v) x H' := by
  have ha : CAt 5 (fun x => f (x+v)) x := h.smooth.comp x (by fun_prop)
  refine ⟨ha.sub (CAt.const _), fun w hw hl => ?_⟩
  rw [pds_sub _ (ha.lower (by exact_mod_cast hl)) (CAt.const _), pds_const_of_ne_nil w hw,
      sub_zero, pds_comp_add_right]
  exact (h.bound _ hw hl).trans he

def copy (p : Packet) (v : X 4) : Packet where
  lo := p.lo - v
  hi := p.hi - v
  param x := p.param (x+v)-v
  coord x := p.coord (x+v)-v
  slow x := p.slow (x+v)
  φ x := p.φ (x+v)
  V z := p.V (z+(v, 0))

variable {p : Packet} {x v : X 4} {H H' : ℝ}

lemma box : x ∈ (copy p v).box ↔ x + v ∈ p.box :=
  and_congr sub_le_iff_le_add le_sub_iff_add_le

lemma image : x ∈ (copy p v).image ↔ x + v ∈ p.image := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, box.mp hy, by simp [copy]⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y-v, box.mpr (by simpa), by simp [copy, e]⟩

lemma B (k) : (copy p v).B k = fun x => p.B k (x+v) := by
  ext
  simp [Packet.B, copy, pd_comp_add_right]

lemma input {s : Frozen} {g : TenF} (hd : Function.Periodic s.data v) (x) :
    s.input (fun x => g (x+v)) x = s.input g (x+v) := by
  unfold Frozen.input grad4 hes4
  simp only [hd x, pd_comp_add_right]

lemma linF {s : Frozen} {g : TenF} (hd : Function.Periodic s.data v)
    (hg : Function.Periodic g v) (k) :
    s.linF g ((copy p v).B k) x = s.linF g (p.B k) (x+v) := by
  have he := input (g := g) hd x
  rw [funext hg] at he
  unfold Frozen.linF Frozen.varF
  rw [he, B, input (by rw [Frozen.data_zero]; exact fun _ => rfl)]

lemma map (v) (hh : H ≤ H') (h : p.Maps H) : (copy p v).Maps H' := by
  refine ⟨fun i => sub_lt_sub_right (h.width i) _, ?_,
    fun _ hx => maps v (h.param _ (box.mp hx)) hh, fun _ hx => maps v (h.coord _ (image.mp hx)) hh,
    ?_, ?_⟩
  · simpa [copy] using h.length.trans hh
  · intro x hx; simp [copy, h.time _ (box.mp hx)]
  · intro x hx; simp [copy, h.left (box.mp hx)]

variable (t : ℝ) {b : TenF}
local notation "T" => (X.cons t 0)

lemma lab (i) : (copy p T).lab i = fun x => p.lab i (x+T) := by
  ext; simp [copy, Tube.lab]

lemma margin (hx : p.margin (x+T) H') (hh : H ≤ H') : (copy p T).margin x H := by
  intro i
  rw [lab]
  simp only [copy, Pi.sub_apply, X.cons_succ, Pi.zero_apply, sub_zero]
  exact Icc_subset_Icc (by gcongr) (by gcongr) (hx i)

lemma optical (hh : H ≤ H') (hb : Function.Periodic b T) (h : p.Optical H b) :
    (copy p T).Optical H' b := by
  refine ⟨map _ hh h.toMaps, fun _ hx =>
    jets T (Loom.jets_mono (h.ref _ (image.mp hx)) le_rfl hh)
      (.of_forall fun _ => (hb _).symm), ?_, ?_⟩
  · intro x hx
    rw [← hb x]
    obtain ⟨a, b, c⟩ := h.safe _ (image.mp hx)
    exact ⟨a, b.trans hh, c.trans hh⟩
  · intro x hx i
    rw [lab, lab]
    have e (f : ScalF) : grad4 (fun x => f (x+T)) x = grad4 f (x+T) :=
      funext fun i => congrFun (pd_comp_add_right i f T) x
    rw [e, e]
    simpa only [tensor, hb x] using h.null _ (image.mp hx) i

lemma models {k : ℝ} {s : Frozen} {g : TenF} {D U}
    (hh : H ≤ H') (hp : 0 < H)
    (hb : Function.Periodic b T) (hg : Function.Periodic g T) (hd : Function.Periodic s.data T)
    (hm : ∀ x ∈ D, x+T ∈ U) (h : p.Models k H b g s U) :
    (copy p T).Models k H' b g s D := by
  have tr {x} (hx : x ∈ D ∩ (copy p T).image) : x+T ∈ U ∩ p.image :=
    ⟨hm _ hx.1, image.mp hx.2⟩
  refine ⟨optical t hh hb h.optical, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact jets T (h.slow _ (image.mp hx)) (.of_forall fun x => by simp [copy, hb x])
  · intro x hx; rw [lab]; exact jets T (h.phase _ (image.mp hx)) .rfl
  · intro x hx z
    refine jets (f := p.V) (T, 0) ?_ .rfl
    simpa using h.small _ (tr hx) z
  · intro x hx hm z
    simpa [copy] using h.sides _ (tr hx) (fun he => hm (margin _ he (by gcongr))) z
  · intro x hx
    have e : grad4 (copy p T).φ x = grad4 p.φ (x+T) :=
      funext fun i => congrFun (pd_comp_add_right i p.φ T) x
    unfold Packet.eik
    rw [e]
    exact h.eik _ (tr hx)
  · intro x hx w hw
    have eq : (copy p T).wave k 0 = fun x => p.wave k 0 (x+T) := by
      ext; simp [copy, Packet.wave]
    rw [eq, pds_comp_add_right]
    exact (hg.pds w x).symm.trans (h.exact _ (tr hx) _ hw)
  · intro x hx; rw [linF hd hg]; exact h.resid _ (tr hx)

lemma rad_v (x) : rad (x+T) = rad x := by simp [rad]

lemma enters {R : ℝ} (hh : H ≤ H') (hp : 0 < H) (h : p.Enters H R) :
    (copy p T).Enters H' R := by
  constructor
  · intro x hx e
    rw [← rad_v t]
    exact h.outside _ (image.mp hx) (by simp [e, copy])
  · intro y hy he
    have e : rad ∘ (copy p T).param = fun y => (rad ∘ p.param) (y+T) := by
      funext y
      simpa [copy] using (rad_v t ((copy p T).param y)).symm
    have e' : rad (p.param (y+T)) = R := (congrFun e y).symm.trans he
    rw [e, pd_comp_add_right]
    exact (h.inward _ (box.mp hy) e').trans (by gcongr)
  · obtain ⟨r, hr, end_⟩ := h.ends
    refine ⟨r-t, by simpa [copy], fun x hx ht z => ?_⟩
    simpa [copy] using end_ _ (image.mp hx) (by simpa using sub_le_iff_le_add.mp ht) z

end Copies

namespace Rack

variable {j : Job c} {d : Rack j} {r : Rim} {k : ℝ} {seed u : Cloth} {q : ℕ}
local notation "rl" => (d.loom r)

lemma enters (h : d.Ready r) (a : d.Deck r k) (n : (rl k).Neat u)
    {t} (ht : t ∈ (rl k).tiles) :
    (u.packet t).Enters (d.cost k) r.R := by
  have ty := a.board.tile _ ht
  refine ⟨ty.start, fun y hy e => ty.inward y hy ?_,
    t.hi 0 - 0.25, sub_lt_self _ (by norm_num), fun x hx he =>
    (n.dark _ ht x hx (.inr (.inl he))).self_of_nhds⟩
  change rad (t.param y) = _ at e
  rw [e]
  exact sub_le_self _ (show 0 ≤ 0.2*r.d by price only [h.atlas.width])

/-- WKB output provides packet structure on any finite slab. -/
lemma packets (h : d.Ready r) (hk : 1 ≤ k) (a : d.Deck r k) (hq : 2 ≤ q)
    (f : (rl k).Final k q seed u) {H} (hh : d.cost k ≤ H) (T : ℝ) :
    (r.rig j.root).Packets k H T ((rl k).emit k u) := by
  classical
  have he := f.emit_per a.board k
  let cp (p : Tube × ℤ) := Copies.copy (u.packet p.1) (X.cons (p.2*j.root.L) 0)
  let ps := (a.board.finite_tiles 0 T).toFinset.image cp
  have of_mem {p} (hp : p ∈ ps) : ∃ t ∈ (rl k).tiles, ∃ m, p = cp (t, m) := by
    obtain ⟨⟨t, m⟩, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨x, _, ht, _⟩ := Set.Finite.mem_toFinset _ |>.mp ht
    exact ⟨t, ht, m, rfl⟩
  have image t (ht : t ∈ (rl k).tiles) m {x} (hx : x ∈ (cp (t, m)).image) :
      (rl k).HasTile x (t, m) := ⟨ht, Copies.image.mp hx⟩
  refine ⟨ps, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, ht, m, rfl⟩ := of_mem hp
    exact ⟨Copies.models _ hh a.board.Hpos (h.atlas.g_per.int_mul m) (he.int_mul m)
      ((h.atlas.data_per he).int_mul m)
      (fun x hx => by change rad _ ≤ r.R; rw [Copies.rad_v]; exact hx.2)
      (f.packet _ ht), Copies.enters _ hh a.board.Hpos (enters h a f.toNeat ht)⟩
  · intro p hp q hq ne
    obtain ⟨t, ht, m, rfl⟩ := of_mem hp
    obtain ⟨s, hs, n, rfl⟩ := of_mem hq
    refine disjoint_left.mpr fun x hx hy => ne ?_
    rw [a.board.unique (image t ht m hx) (image s hs n hy)]
  · intro x hx hd
    have hn : x ∉ (rl k).lit := by
      rintro ⟨p, hp⟩
      refine hd (cp p) (Finset.mem_image.mpr ⟨p, ?_, rfl⟩) (Copies.image.mpr hp.2)
      exact (Set.Finite.mem_toFinset _).mpr ⟨x, hx.1, hp⟩
    have e : ((rl k).emit k u - (r.rig j.root).g) =ᶠ[𝓝 x] (u.b - (rl k).g) :=
      ((rl k).emit_dark a.board hn _ _).sub .rfl
    have hb := f.slow x (le_trans hx.2 (show r.R ≤ r.R+r.d by price only [h.atlas.width]))
    refine ⟨(hb.smooth.lower (by exact_mod_cast hq)).congr e, fun w hw => ?_⟩
    rw [pds_congr _ e]
    exact (hb.bound _ (hw.trans hq)).trans (Real.rpow_le_rpow_of_exponent_le hk (by norm_num))
  · intro c hc x hx n p hp hy
    obtain ⟨t, ht, m, rfl⟩ := of_mem hp
    have hp := h.gap_lit a (x := tick j.root.L n x) ⟨_, image t ht m hy⟩
    rw [h.gap_tick] at hp
    obtain ⟨_, _, ha⟩ := h.atlas.cap.channels
    have hneg := ((ha.cap _ hc).sensorSupp hx).2
    exact hneg.not_ge ((inv_pos.mpr a.board.Hpos).le.trans hp.le)

end Rack
end Surgery

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
