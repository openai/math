module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Sides
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Aisle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHelpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportCovK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.LocalSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllCRTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Tie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TieRaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The session solver

See `SessionTheory` here: the session result guaranteed at any zoom, under
license. Applies both at dawn and across years. See ADS `rell`.

## Reading the stationary source

Backend to the Ell solver, for the station machine. We formulate standing bounds
on a source, valid even in late zooms, ensuring continued eligibility for the
solver. The secular book will be kept in raw norms: in particular a Y estimate
even for eventual use in late zooms. For the *increments*, if we have a pointwise
price on sources, we can convert it into Y, with loss controlled by the width of
the step.

* `Shop`: standing bounds at a world.
* `Reader`: reading a source at a width. The raw book needn't be canonical.
* `clear`, `warm`, `lip`, etc.: station estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith
section

open Ultra ZoomCalc

open Ell Cal EE.Spot
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

/-! ## Toolkit -/

section

open Cap
variable [Zoom] {g : Cloth K} {w : ℝ} {r : Probes}

theorem Warm.natural [AxK.Theory] [Cal.ZoomTheory] [EE.Theory]
    (hg : Warm w r g) : Canvas.NaturalΓ g := by
  intro a x B
  have div (y : KV 4) (M : KMat 4 4) : divDen g (fun _ => M) y = Γ g y M := by
    funext i
    simp [divDen, EE.divDen, dm, Γ, D_zoom]
  rw [← div, ← div, a.V_eq]
  have j := affine_jac (A := a.R) _ a.affine
  exact divDen_orthogonal (j x).1 (fun y => (j y).2) a.ortho (hg.metric _)
    (niceM_zoom.mpr (.const _)) (.of_forall (a.matrix hg.toKSymM)) (.of_forall fun _ => rfl)

variable [ArcTheory] [TransferTheory] [FilterTheory] [MoveTheory]

theorem Trackable.tracks {h : K} (hr : Trackable h r) : Tracks w r := by
  intro f hf i
  refine ⟨⟨?_, fun x => (hf.hol x).hol_difZ_const (.disc ..) _⟩, ?_⟩
  · exact (hf.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, hf.hol x⟩)).comp
      (f := fun x => (x, Pi.single i 1))
      (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)
  intro a ha
  obtain ⟨p,V,e⟩ := hr a ha
  exact e.by_moves (MoveTheory.deriv (le_max_left p w)
    (fun y _ => (hf.mono (le_max_right p w) (Set.Subset.refl r)).hol y)
    e.toSlide (e.moves hf.watches) i)

end

theorem rail_ok [ArcTheory] [TransferTheory] [FilterTheory] [MoveTheory]
    [AxK.Theory] [Cal.ZoomTheory] [EE.Theory] : RailTheory where
  tracks t := t.tracks
  sym hg hs := hs.toKSymM.divDen hg.toKSymM hs.toRegular.nice hg.toRegular.nice
    (fun x => (hg.metric x).det_ne)
  compact s := shell_shadow read_decimal s
  expand hx := widen_shell hx (by norm_num) (by rw [show (0.36:K)-0.30=0.06 by karith]; zprice [])
  avoid := avoid_shell

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.rail_ok

/-! ## Raw budget -/

/-- This secular account keeps us well inside the tight perturbation budget
even through an infinite renewal sequence. -/
abbrev reserveN : ℕ := 10 ^ 12
abbrev reserve (θ : ℝ) := θ ^ reserveN
abbrev tax (h : ℝ) := h ^ (-0.001 : ℝ)
abbrev margin (θ : ℝ) := θ ^ (5*tieLoss)

variable [Respond] [Threshold]

/-- Standing world estimates. The numerical inequalities are recorded directly
to simplify the late-zoom bookkeeping. -/
structure Backed (g : Ground ℝ) (θ : ℝ) : Prop extends g.Checked θ where
  fine : Fine g.h
  raw : RawOK g.h
  pos : 0 < θ
  tiny : θ ≤ g.h
  spin_cap : g.h ^ (0.05 : ℝ) < 0.5
  room : g.h ^ (0.05 : ℝ) + 2 * reserve θ ≤ g.h ^ (0.01 : ℝ) / 2
  margin : 4 * reserve θ ≤ θ ^ (10*tieLoss)
  protect : tax g.h * (2 * reserve θ) ≤ Station.margin θ
  cash : Room.Station.margin θ ≤ 1e-110

structure Book (g : Ground ℝ) (θ L : ℝ) (S : FieldM) : Prop extends Backed g θ where
  cosmo : |L| ≤ reserve θ
  source : SourceM S
  secular : Y 0.01 g.h (2 * reserve θ) (S - g.S)

namespace Backed
variable {g : Ground ℝ} {θ : ℝ} (h : Backed g θ)
include h

lemma spin : |g.a| < 0.5 := h.allowed.spin.trans_lt h.spin_cap

lemma budget : 0 < reserve θ := pow_pos h.pos _

lemma wider : θ ^ (10*tieLoss) ≤ Station.margin θ :=
  pow_le_pow_of_le_one h.pos.le (h.tiny.trans h.raw.lt_one.le) (by omega)

lemma ample : g.h ^ (0.05 : ℝ) + reserve θ ≤ g.h ^ (0.01 : ℝ) := by
  karith [h.room, h.budget, Real.rpow_pos_of_pos h.raw.pos 0.01]

lemma disk : Y 0.01 g.h (g.h ^ (0.05 : ℝ) + reserve θ) g.SD := by
  rw [← sub_sub_cancel g.S g.SD]
  exact h.allowed.boundS.sub h.small

lemma home : Book g θ 0 g.S :=
  ⟨h, by rw [abs_zero]; exact h.budget.le, h.allowed.sourceS,
    sub_self g.S ▸ Y.zero.mono (by karith [h.budget])⟩

end Backed

namespace Book
variable {g : Ground ℝ} {θ L : ℝ} {S : FieldM} (b : Book g θ L S)
include b

lemma half : Allowed 0.01 (g.h ^ (0.01 : ℝ) / 2) g.h g.a L S g.H := by
  have p := b.budget
  have h := b.room
  have u := Real.rpow_pos_of_pos b.raw.pos 0.05
  refine ⟨b.source,b.allowed.sourceH,?_,?_,?_,b.allowed.boundH.mono ?_⟩
  · karith [p, h, b.allowed.spin]
  · karith [p, h, b.cosmo, u]
  · simpa using (b.allowed.boundS.add b.secular).mono h
  · karith [p, h]

lemma safe : Safe g.h g.a L S g.H := b.half.mono (half_le_self (by
  exact Real.rpow_nonneg b.raw.pos.le _))

lemma solid : g.Solid L S := b.raw.sol b.safe

lemma perturb {L' C : ℝ} {T : FieldM} (b' : Book g θ L' T)
    (low : |L-L'| ≤ C) (edit : Y 0.01 g.h C (S-T)) :
    X 0.01 g.h (tax g.h * C) (g.cr L S - g.cr L' T) := by
  apply b.raw.lip b.safe b'.safe low edit
  rw [sub_self]
  exact Y1.zero.mono ((abs_nonneg _).trans low)

lemma close : X 0.01 g.h (margin θ) (g.cr L S - g.cr 0 g.S) :=
  (b.perturb b.home (by rw [sub_zero]; karith [b.cosmo, b.budget])
    b.secular).mono b.protect

lemma shade (x : V 4) : ‖g.mist L S x - g.venue x‖ ≤ 1e-110 := by
  rw [← Ground.mist_rest b.venue, ← Pi.sub_apply, Ground.mist_sub, norm_smul,
    Real.norm_of_nonneg (Ground.shutter_nonneg _)]
  by_cases hx : x ∈ rawShell 0.38
  · exact ((mul_le_of_le_one_left (norm_nonneg _) (Ground.shutter_le _)).trans
      (b.close.bound _ (raw_belt (raw_ring (raw_expand hx (by norm_num)))))).trans b.cash
  · rw [Ground.shutter_outer hx, zero_mul]; positivity

lemma disk_part {T : FieldM} (h : Y 0.01 g.h (reserve θ) (T - S)) :
    Y 0.01 g.h (margin θ) (T - g.SD) := by
  rw [← sub_add_sub_cancel T g.S, ← sub_add_sub_cancel T S g.S]
  exact ((h.add b.secular).add b.small).mono (by
    change reserve θ + _ + reserve θ ≤ _
    karith [b.margin.trans b.wider])

end Book

/-! ## World and reader -/

variable [Zoom]

structure World where
  ground : Hy (Ground ℝ)
  θ : Hy ℝ
  e : ℝ

namespace World
variable (W : World)

abbrev G := Ground.shadow W.ground
abbrev reserveFee := (reserveN : ℝ) * W.e
abbrev toll := (tieLoss : ℝ) * W.e

end World

structure Shop (W : World) : Prop extends Ground.Open W.ground W.e where
  backed : Ev (Backed W.ground W.θ)
  value : W.θ ≐[thin] stepR W.e
  early : 0 < W.e → High 0 W.G.h

/-- A reading. The raw source matches the zoom source and is kept within
budget. The zoom source has a specified width and compact support. -/
structure Reader (W : World) (w : ℝ) (Λ : K) (L : Hy ℝ)
    (S : KFieldM) (Sr : Hy FieldM) : Prop extends Shop W where
  book : Ev (Book W.ground W.θ L Sr)
  read : Reads Λ L
  matchS : MatchesM S Sr
  kept : Kept 0.35 S
  width : W.e ≤ w
  hol : ∀ x, Hol S (disc w x)

variable {W : World}

namespace Shop
variable (s : Shop W)
include s

lemma h : Reads W.G.h W.ground.h :=
  Moderate.reads (moderate_iff.mpr ⟨0,s.backed.mono fun b => by
    rw [stepR_zero, abs_of_pos b.raw.pos]; exact b.raw.lt_one.le⟩)

lemma a : Reads W.G.a W.ground.a :=
  Moderate.reads (moderate_iff.mpr ⟨0,s.backed.mono fun b => by
    rw [stepR_zero]; karith [b.spin]⟩)

lemma spin : |W.G.a| ≤ 0.5 :=
  s.a.abs.le read_decimal (s.backed.mono fun b => b.spin.le)

lemma money : Reads (K.of W.θ) W.θ := (Moderate.of_thin s.value.1).reads

lemma exactMoney : ExactPrice W.e (K.of W.θ) :=
  s.money.exactPrice_iff.mpr s.value

lemma size : BeltSize W.G.h W.e := by
  have l : Low W.e W.G.h :=
    s.h.low_iff.mpr (s.value.2.trans (.of_le (s.backed.mono fun b => b.pos.le)
      (s.backed.mono fun b => b.tiny)))
  exact ⟨lt_of_le_of_ne (s.h.nonneg (s.backed.mono fun b => b.raw.pos.le))
    (Ne.symm l.ne_zero), s.h.le .one (s.backed.mono fun b => b.raw.lt_one.le), l⟩

lemma bills (n : ℕ) : W.θ ^ n ≐[thin] stepR (n * W.e) :=
  (s.money.pow n).exactPrice_iff.mp (s.exactMoney.pow n)

lemma tax_bound : tax W.ground.h ≲[thin] stepR (-W.e) := by
  have h : Ev (0 ≤ tax W.ground.h ∧ tax W.ground.h ≤ W.θ⁻¹) :=
    s.backed.mono fun b => by
      refine ⟨Real.rpow_nonneg b.raw.pos.le _, ?_⟩
      refine le_trans ?_ (inv_anti₀ b.pos b.tiny)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge b.raw.pos b.raw.lt_one.le (by norm_num)
  exact (Budget.Bound.of_le h.left h.right).trans
    ((s.money.inv s.exactMoney.ne_zero).exactPrice_iff.mp s.exactMoney.inv).1

variable [TransferTheory]

lemma venue_models : ModelsOn W.G.venue W.ground.venue Set.univ :=
  s.venue.models_shadowZ

lemma matchGauge : MatchesV W.G.H W.ground.H :=
  ⟨s.backed.mono fun b => b.allowed.sourceH, s.gauge.tame.models_shadowZ, s.gauge.tame⟩

lemma matchHome : MatchesM W.G.S W.ground.S :=
  ⟨s.backed.mono fun b => b.allowed.sourceS, s.source.tame.models_shadowZ, s.source.tame⟩

lemma matchDisk : MatchesM W.G.SD W.ground.SD :=
  ⟨s.backed.mono fun b => b.separate, s.large.tame.models_shadowZ, s.large.tame⟩

end Shop

section Helpers
omit [Respond] [Threshold]

lemma support_shadow {E R : Type} [AddCommGroup E] [AddCommGroup R] [Reps E R] [RepsGroup E R]
    {f : KV 4 → E} {fr : Hy (V 4 → R)} {U : Hy (Set (V 4))}
    (m : ModelsOn f fr Set.univ) (g : Ev (Function.support fr ⊆ U)) :
    Function.support f ⊆ shadowSet U := by
  intro x hx
  refine ⟨_, .rep x, ?_⟩
  have n : Ev (fr (rep x) ≠ 0) :=
    ev_not.mpr fun h => hx (Reads.eq (m (Set.mem_univ x) (.rep x)) .zero h)
  exact (g.and n).mono fun ⟨a,b⟩ => a b

lemma support_shell [AxK.Theory] {E R : Type} [AddCommGroup E] [AddCommGroup R]
    [Reps E R] [RepsGroup E R]
    {f : KV 4 → E} {fr : Hy (V 4 → R)} {a : K} {c : Hy ℝ}
    (m : ModelsOn f fr Set.univ) (r : Reads a c)
    (g : Ev (Function.support fr ⊆ rawShell c)) :
    Function.support f ⊆ shell a :=
  (support_shadow m g).trans (shell_shadow r (.of_forall fun h => h))

variable {w v : ℝ}

lemma sourceM [CRToolsTheory] {S : KFieldM} {Sr : Hy FieldM} (m : MatchesM S Sr)
    (k : Kept 0.39 S) (hol : ∀ x, Hol S (disc w x)) : KSourceM w S :=
  ⟨m.models.symM (m.source.mono fun t => t.toSymM), m.models.lifts, hol,
    fun _ h => on_ring (k h)⟩

lemma sourceV [CRToolsTheory] {H : KFieldV} {Hr : Hy FieldV} (m : MatchesV H Hr)
    (k : Function.support H ⊆ shell 0.39) (hol : ∀ x, Hol H (disc w x)) : KSourceV w H :=
  ⟨m.models.symV (m.source.mono fun t => t.toSymV), m.models.lifts, hol,
    fun _ h => on_ring (k h)⟩

lemma hol_weaken {E : Type} [Arcs E] {f : KV 4 → E} (hf : ∀ x, Hol f (disc w x))
    (hw : w ≤ v) (x : KV 4) : Hol f (disc v x) :=
  (hf x).mono fun _ hy => High.mono hy hw

end Helpers

variable [TransferTheory] [AxK.Theory] {w : ℝ}

namespace Shop
variable (s : Shop W)
include s

lemma home : Reader W W.e 0 (fun [_] => 0) W.G.S W.ground.S where
  toShop := s
  book := s.backed.mono fun b => b.home
  read := .zero
  matchS := s.matchHome
  kept := (support_shell s.matchHome.models read_decimal
    (s.backed.mono fun b => b.source_support)).trans (shell_subset (by karith))
  width := le_rfl
  hol x := (s.source.mono (Set.subset_univ _)).hol_shadowZ

variable [CRToolsTheory]

lemma disk (hw : W.e ≤ w) : KSourceM w W.G.SD :=
  sourceM s.matchDisk ((support_shell s.matchDisk.models read_decimal
    (s.backed.mono fun b => b.large_support)).trans (shell_subset (by karith)))
    (hol_weaken (fun _ => (s.large.mono (Set.subset_univ _)).hol_shadowZ) hw)

lemma gauge_source (hw : W.e ≤ w) : KSourceV w W.G.H :=
  sourceV s.matchGauge ((support_shell s.matchGauge.models read_decimal
    (s.backed.mono fun b => b.gauge_support)).trans (shell_subset (by karith)))
    (hol_weaken (fun _ => (s.gauge.mono (Set.subset_univ _)).hol_shadowZ) hw)

end Shop

section
omit [TransferTheory]

omit [AxK.Theory] [Respond] [Threshold] in
lemma strict_bill {a b : Hy ℝ} {p q : ℝ} (ha : a ≲[thin] stepR p)
    (hb : stepR q ≲[thin] b) (h : Ev (0 ≤ b)) (lt : q < p) :
    Ev (a ≤ b) := by
  price [ha, hb, h, stepR_thin_strict_iff.mpr lt]

namespace Shop
variable (s : Shop W)
include s

lemma kY {E : Type} [Prices E] {f : KV 4 → E} {p : ℝ}
    (hp : Price p f) : KY W.G.h p f :=
  KY.of_price s.size.pos s.size.price (fun x _ => hp.apply x)

lemma global {E : Type} [Zero E] [Prices E] {f : KV 4 → E} {p : ℝ}
    (zero : Price (p - 0.45*W.e) (0 : E))
    (supp : Function.support f ⊆ kSourceAnn)
    (hf : KY W.G.h p f) : Price (p - 0.45*W.e) f := by
  intro x
  by_cases h : f x = 0
  · rw [h]; exact zero
  · apply hf.price s.size
    exact kSourceAnn_subset (supp h)

variable [BoxTheory] {p : ℝ}

lemma buyM {S : KFieldM} {Sr : Hy FieldM} (m : MatchesM S Sr)
    (hw : W.e ≤ w) (hol : ∀ x, Hol S (disc w x)) (hp : Price p S) :
    ∃ C : Hy ℝ, C ≲[thin] stepR (p - 0.01*w) ∧ Ev (Y 0.01 W.ground.h C Sr) :=
  (m.buy hol s.h s.size.pos s.size.le_one (s.size.low.mono hw)
    (by norm_num) (by norm_num)).y (s.kY hp)

lemma buyV {S : KFieldV} {Sr : Hy FieldV} (m : MatchesV S Sr)
    (hw : W.e ≤ w) (hol : ∀ x, Hol S (disc w x)) (hp : Price p S) :
    ∃ C : Hy ℝ, C ≲[thin] stepR (p - 0.01*w) ∧ Ev (Y 0.01 W.ground.h C Sr) :=
  (m.buy hol s.h s.size.pos s.size.le_one (s.size.low.mono hw)
    (by norm_num) (by norm_num)).y (s.kY hp)

lemma spend {S : KFieldM} {Sr : Hy FieldM} (m : MatchesM S Sr)
    (hw : W.e ≤ w) (hol : ∀ x, Hol S (disc w x)) (hp : Price p S)
    (gt : W.reserveFee < p - 0.01*w) :
    Ev (Y 0.01 W.ground.h (reserve W.θ) Sr) := by
  obtain ⟨C, cap, good⟩ := s.buyM m hw hol hp
  exact (good.and (strict_bill cap (s.bills reserveN).2
    (s.backed.mono fun b => b.budget.le) gt)).mono fun ⟨y,l⟩ => y.mono l

end Shop

end

section
omit [Threshold] [Respond] [TransferTheory]
variable [KRespond] {G : Ground K} {Λ : K} {S : KFieldM} {x : KV 4}

omit [KRespond] [AxK.Theory] in
lemma on_belt36 (hx : x ∈ shell 0.36) : x ∈ kBelt :=
  on_belt (shell_subset (by karith) hx)

lemma Ground.beside (hx : x ∈ shell 0.36) :
    G.kcr Λ S =ᶠ[hood x] G.kmist Λ S :=
  ⟨0,(Ground.kmist_in hx).symm⟩

lemma Ground.here (hx : x ∈ shell 0.36) :
    G.kmist Λ S x = G.kcr Λ S x := Ground.kmist_in hx mem_disc_self

lemma Ground.div_kmist [Cal.ZoomTheory] {B : KFieldM} (k : Kept 0.36 B)
    (m : ∀ x ∈ kBelt, IsMetricAt (G.kcr Λ S) x) :
    divDen (G.kmist Λ S) B = divDen (G.kcr Λ S) B := by
  funext x
  rw [← sub_eq_zero, div_change_at]
  funext i
  by_cases hx : x ∈ shell 0.36
  · unfold correction christ
    rw [← dm_congr (m x (on_belt36 hx)).nice (Ground.beside hx), Ground.here hx]
    simp
  · simp [correction, k.eq hx]

end

namespace Reader
variable {Λ : K} {L : Hy ℝ} {S : KFieldM} {Sr : Hy FieldM}
variable (r : Reader W w Λ L S Sr)
include r

section
omit [TransferTheory] [AxK.Theory]

lemma nonneg : 0 ≤ w := r.size.nonneg.trans r.width

lemma mono {v : ℝ} (h : w ≤ v) : Reader W v Λ L S Sr :=
  { r with width := r.width.trans h, hol := hol_weaken r.hol h }

lemma ksource [CRToolsTheory] : KSourceM w S :=
  sourceM r.matchS (r.kept.mono (by karith)) r.hol

end

variable [CRToolsTheory]

lemma hot : Hot w W.G.h W.G.a Λ S W.G.H W.ground.h W.ground.a L Sr W.ground.H :=
  ⟨⟨r.h, r.size.pos, r.book.mono (fun b => b.safe), r.backed.mono (fun b => b.fine)⟩,
    r.size.low.mono r.width, r.a, r.read, r.ksource, r.gauge_source r.width, r.matchS, r.matchGauge⟩

omit [TransferTheory] in
lemma cheap : Price (-W.e) S := by
  have h : KY W.G.h 0 S := by
    apply r.matchS.sell.y r.size.pos r.h (C := stepR 0) (.refl _)
    simp only [stepR_zero]
    exact r.book.mono fun b => b.safe.boundS.mono
      (Real.rpow_le_one b.raw.pos.le b.raw.lt_one.le (by norm_num))
  exact (r.global .zero r.ksource.support h).mono (by karith [r.size.nonneg])

variable [KRespond] [HotTheory]

local notation "core" => W.G.kcr Λ S
local notation "fog" => W.G.kmist Λ S
local notation "actual" => W.ground.mist L Sr

lemma light (he : 0 < W.e) : Light w W.G.h W.G.a Λ S W.G.H :=
  r.hot.light (r.early he)

lemma steam : Steam w W.G.a Λ S W.G.H core (W.ground.cr L Sr) :=
  r.hot.steam

lemma sell : Sell core (W.ground.cr L Sr) :=
  fun _ hx => r.steam.models.drawsAt r.steam.rate.tame (⟨0,kBelt_disc hx⟩)

lemma lip [BoxTheory] {Λ' : K} {L' : Hy ℝ} {T : KFieldM} {Tr : Hy FieldM}
    (r' : Reader W w Λ' L' T Tr) {p}
    (gap : Price p (Λ - Λ')) (change : Price p (S - T)) :
    Price (p - 2*w) (fog - W.G.kmist Λ' T) := by
  obtain ⟨C, cap, good⟩ := r.buyM (r.matchS.sub r'.matchS) r.width
    (fun x => (r.hol x).sub (r'.hol x)) change
  let k := -W.e + (p - 0.01*w)
  have a : |L-L'| ≲[thin] stepR (p - 0.01*w) :=
    (r.read.sub r'.read).abs.price_iff.mp (gap.abs.mono (by karith [r.nonneg]))
  have fee : tax W.ground.h * (C + |L-L'|) ≲[thin] stepR k := by
    simp only [k, stepR_add]
    exact r.tax_bound.mul (cap.add a)
  have both : Sell (core - W.G.kcr Λ' T)
      (W.ground.cr L Sr - W.ground.cr L' Tr) :=
    fun x hx => (r.sell x hx).sub (r'.sell x hx)
  have paid := both.x r.size.pos r.h fee
    (((r.book.and r'.book).and good).mono fun ⟨⟨a,b⟩,y⟩ =>
      a.perturb b (le_add_of_nonneg_left y.nonneg) (y.mono (le_add_of_nonneg_right (abs_nonneg _))))
  apply Ground.kmist_diff fun x hx =>
    (paid.bound x (on_belt (shell_subset (by karith) hx))).mono
      (by unfold k; karith [r.width, r.nonneg])

/-! ### The blend -/

open Ground
variable {x : KV 4}

section
omit r [TransferTheory] [CRToolsTheory] [Threshold] [Respond] [HotTheory]

omit [KRespond] in
private lemma out (hx : x ∉ shell 0.39) {y : KV 4} (hy : y ∈ disc 0 x) :
    y ∉ shell 0.38 :=
  fun h => hx (widen_shell (p := 0) h (by karith)
    (by rw [show (0.39:K)-0.38=0.01 by karith]; zprice []) (by rw [disc_eq hy]; exact mem_disc_self))

private lemma dark (hx : x ∉ shell 0.39) :
    Set.EqOn fog W.G.venue (disc 0 x) :=
  fun _ hy => kmist_dark (lt_of_not_ge (out hx hy)).le

end

lemma draws (x : KV 4) : DrawsAt fog actual x := by
  have base := r.venue_models.drawsAt r.venue
    (a := x) ⟨0,Set.subset_univ _⟩
  by_cases hx : x ∈ shell 0.39
  · have c := model_curtain.drawsAt shutter_folded.tame
      (a := x) ⟨0,Set.subset_univ _⟩
    exact base.add (c.smul ((r.sell _ (on_belt hx)).sub base))
  · refine (base.congr ⟨0,dark hx⟩).congr_raw ?_
    intro y hy
    have n : Ev (y ∉ rawShell 0.38) :=
      ev_not.mpr fun e => out hx mem_disc_self (read_shell hy read_decimal e)
    exact n.mono fun h => mist_dark h

lemma models : Models fog actual := modelsOn_of_drawsAt fun x _ => r.draws x

lemma tame : TameZ actual (Set.univ : Set (KV 4)) :=
  tameZ_of_drawsAt fun x _ => r.draws x

lemma shade (x : KV 4) (i j : Fin 4) :
    |fog x i j - W.G.venue x i j| ≤ 1e-100 :=
  (((r.models (Set.mem_univ x) (.rep x)).entry i j).sub
    ((r.venue_models (Set.mem_univ x) (.rep x)).entry i j)).abs.le read_decimal
      (r.book.mono fun b => by
        change ‖(W.ground.mist L Sr (rep x) - W.ground.venue (rep x)) i j‖ ≤ _
        exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
          ((b.shade _).trans (by norm_num)))

lemma symm [Cal.ZoomTheory] (x) : (fog x).IsSymm := by
  by_cases hx : x ∈ shell 0.39
  · exact (r.warm.symm x).add (((r.steam.metric x (on_belt hx)).isSymm.sub
      (r.warm.symm x)).smul _)
  · rw [dark hx mem_disc_self]
    exact r.warm.symm x

open Cap Cap.Action in
lemma sym [Cal.ZoomTheory] : KSymM fog := by
  refine toSym r.symm ?_
  intro a x
  have rad : AxK.srad (a.pt x) = AxK.srad x := by
    cases a <;> simp [pt, AxK.srad_rot, AxK.srad_rev, AxK.srad_shiftT]
  rw [kmist, kmist, map_add, a.matrix r.warm.toKSymM, rad]
  by_cases hx : x ∈ shell 0.39
  · have b := on_belt hx
    have e : core (a.pt x) = a.M (core x) := by
      cases a
      · rw [pt,M_eq,R,(r.steam.toric x b).time,one_mul,Matrix.transpose_one,mul_one]
      · exact (r.steam.toric x b).axial _
      · rw [pt,M_eq,R,AxK.transpose_revM]
        exact r.steam.rev x b
    rw [e, map_smul, map_sub]
  · have e : kshutter (AxK.srad x) = 0 := dark_curtain (out hx mem_disc_self)
    simp [e]

lemma bound : Price 0 fog := by
  intro x
  have v := r.warm.bound.apply x
  by_cases hx : x ∈ shell 0.39
  · unfold kmist
    apply v.add
    simpa using (price_curtain.apply x).smul ((r.steam.bound x (on_belt hx)).sub v)
  · rw [dark hx mem_disc_self]; exact v

variable [ElemTheory]

lemma regular : UniformZ w fog := by
  refine ⟨r.models.lifts, fun x => ?_⟩
  have v := hol_weaken r.warm.hol r.width x
  by_cases hx : x ∈ shell 0.39
  · exact v.add ((hol_weaken hol_curtain r.nonneg x).smul
      ((r.steam.hol x (on_belt hx)).sub v))
  · exact v.congr fun _ hy => (dark hx (High.mono hy r.nonneg)).symm

variable [Cal.ZoomTheory] [ArcTheory]

lemma dm_bound : Price 0 (dm fog) := by
  intro x i j k
  have v := r.warm.toRegular.nice x j k
  have dv := ((r.warm.dm_bound.apply x).apply i).entry j k
  by_cases hx : x ∈ shell 0.39
  · have b := on_belt hx
    have g := (r.steam.metric x b).nice j k
    have u := g.sub v
    have c : nice curtain x := nice_zoom.mpr ⟨0,hol_curtain x⟩
    have dc : Price 0 (D i curtain x) := by
      rw [D_zoom]
      simpa using (hol_curtain x).price_difZ_disc (fun y _ => price_curtain.apply y)
        mem_disc_self (price_coord i)
    change Price 0 (D i (fun x => W.G.venue x j k + curtain x *
      (core x j k - W.G.venue x j k)) x)
    rw [D_add v (c.mul u), D_mul c u, D_sub g v]
    apply dv.add
    apply Price.add
    · simpa using dc.mul (((r.steam.bound x b).sub (r.warm.bound.apply x)).entry j k)
    · simpa using! (price_curtain.apply x).mul
        ((((r.steam.dm_bound x b).apply i).entry j k).sub dv)
  · have e : (fun y => W.G.venue y j k) =ᶠ[hood x] (fun y => fog y j k) :=
      ⟨0, fun y hy => congrArg (fun A : KMat 4 4 => A j k) (dark hx hy).symm⟩
    change Price 0 (D i (fun y => fog y j k) x)
    rw [← D_congr v e]
    exact dv

lemma warm_plain [Silo.Warden.LowTheory] : Warm w ∅ fog := by
  have det (x : KV 4) : (fog x).det ≤ -1e-7 :=
    (Silo.Warden.LowTheory.stable (r.wholesome x) (r.symm x) (r.shade x)).det
  exact ⟨⟨r.regular, by simp⟩, r.sym, r.bound, r.dm_bound,
    fun x => by karith [det x],
    fun x => by
      have l := det x
      exact ⟨by simpa using (r.bound.apply x).detZ, by zprice +sign [l]⟩⟩

lemma warm_probed [Silo.Warden.LowTheory] [SlideTheory] {p : Probes}
    (trk : Trackable W.G.h p)
    (watches : Watches p W.G S)
    (none : W.e = 0 → p = ∅) :
    Warm w p fog := by
  rcases r.size.nonneg.eq_or_lt with e|h
  · rw [none e.symm]
    exact r.warm_plain
  refine { r.warm_plain with watches := fun a ha => ?_ }
  obtain ⟨q,V,v⟩ := trk a ha
  have base := watches.venue a ha
  have mem (t) (ht : t ∈ delta) : (a t).2 ∈ disc 0 (a 0).2 :=
    High.mono (v.mem_disc ht) v.nonneg
  by_cases hx : (a 0).2 ∈ shell 0.39
  · have y := on_belt hx
    have c := SlideTheory.glides (r.light h) v.nonneg y (v.patch y) v.toSlide
      (v.moves watches.source) (v.moves watches.gauge)
    exact base.add (((hol_curtain _).arc v.arc (fun _ ht => mem _ ht)).smul
      ((v.by_moves c.moves).sub base))
  · exact base.congr fun t ht => (dark hx (mem _ ht)).symm

/-! ### Constraint and gauge -/

omit [ElemTheory]

omit [ArcTheory] in
lemma div : divDen fog S = divDen core S :=
  Ground.div_kmist (r.kept.mono (by karith)) r.steam.metric

lemma clear [KerrK.Theory] {p : ℝ} (hp : Price p (divDen fog S)) :
    Clear W.G Λ S fog (p - 0.01*w) := by
  have est := r.hot.gauge (r.kY (r.div ▸ hp))
  refine ⟨hp.mono (by karith [r.nonneg]), fun x hx => ?_, fun x hx => ?_⟩
  · unfold DeT.w christ
    rw [← dm_congr (r.steam.metric x (on_belt36 hx)).nice (beside hx), here hx]
    exact est.bound x (on_belt36 hx)
  · have b := on_belt36 hx
    have g := r.steam.metric x b
    unfold ein density vol
    rw [← ddm_congr g.nice (beside hx), ← dm_congr g.nice (beside hx), here hx]
    refine r.steam.solves.density_price b (r.steam.bound x b) (r.steam.det_low x b)
      (r.steam.dm_bound x b) ?_ est
    have outer : (W.G.a,x) ∈ KerrK.outer :=
      ⟨by karith [r.spin], (KerrK.rplus_le _).trans_lt
        ((by karith : (2:K) < 2.6).trans (Black.radial hx).1)⟩
    have m := KerrK.metric_bl outer
    exact (holAt_w (niceM_zoom.mp g.nice) g.det_ne
      (niceM_zoom.mp m.nice) m.det_ne).sub ⟨w,r.hot.sourceH.hol x⟩

lemma anchor [LightTheory] [KerrK.Theory] (he : 0 < W.e)
    (war : Warm w ∅ fog) : Anchor fog := by
  have l := r.light he
  obtain ⟨p,hp,c⟩ := l.small
  obtain ⟨q,hq,s⟩ := l.spin
  apply Neighbor.anchor (lt_min hp hq) war (s.mono (min_le_right p q))
  refine Neighbor.mono (p := p) ⟨?_,?_⟩ (min_le_left p q)
  · intro x hx
    rw [here hx]
    exact c.bound _ (on_belt36 hx)
  intro x hx
  have m := r.steam.metric _ (on_belt36 hx)
  have outer : (W.G.a,x) ∈ KerrK.outer :=
    ⟨by karith [r.spin], (KerrK.rplus_le _).trans_lt
      ((by karith : (2:K) < 2.6).trans (Black.radial hx).1)⟩
  have n := KerrK.metric_bl outer
  rw [← dm_congr m.nice (beside hx), ← dm_linear.sub m.nice n.nice]
  let f := fun y => core y - KerrK.bl W.G.a y
  have a : niceM f x := niceM_zoom.mpr ((niceM_zoom.mp m.nice).sub (niceM_zoom.mp n.nice))
  change Price p (dm f x)
  intro i
  rw [show dm f x i = D i f x from Matrix.ext fun _ _ => (a.difZ_D ..).symm]
  exact (c.der i).bound x (on_belt36 hx)

omit [ArcTheory] in
lemma constraint :
    MatchesV (divDen fog S) (divDen (W.ground.cr L Sr) Sr) := by
  rw [r.div]; exact r.steam.div r.matchS

end Reader

variable [KRespond] [CRToolsTheory] [HotTheory]

lemma Shop.rest (s : Shop W) : W.G.kmist 0 W.G.S = W.G.venue := by
  funext x
  exact (s.home.models (Set.mem_univ x) (.rep x)).eq
    (s.venue_models (Set.mem_univ x) (.rep x))
    (s.backed.mono fun b => congrFun (Ground.mist_rest b.venue) _)

lemma Shop.small_disk (s : Shop W) (he : 0 < W.e) :
    ∃ p > 0, KY W.G.h p W.G.SD := by
  obtain ⟨p,hp,c⟩ := (s.home.light he).highS
  have y := (s.matchHome.sub s.matchDisk).sell.y s.size.pos s.h
    (s.bills reserveN).1 (s.backed.mono fun b => b.small)
  refine ⟨min p ((reserveN:ℝ) * W.e),lt_min hp (mul_pos (by unfold reserveN; positivity) he),?_⟩
  rw [← sub_sub_cancel W.G.S W.G.SD]
  exact (c.mono (min_le_left ..)).sub (y.mono (min_le_right ..))

lemma Reader.close {Λ : K} {L : Hy ℝ} {S : KFieldM} {Sr : Hy FieldM}
    (r : Reader W w Λ L S Sr) :
    KX W.G.h (5 * tieLoss * W.e) (W.G.kcr Λ S - W.G.kcr 0 W.G.S) :=
  Sell.x (fun x hx => (r.sell x hx).sub (r.home.sell x hx)) r.size.pos r.h
    (by simpa using (r.bills (5*tieLoss)).1)
    (r.book.mono fun b => b.close)

end

/-!
## Waste-basin repair and running the session

This finishes the adapter from Ell. We now have a session solver over an arbitrary
zoom; the next step will be to actually use it over the years.

For the waste-basin repair, `Pond` packages one request. We lift and check the
tight raw perturbation budget in *all* cases. Then:
* If the world cost is zero, use the raw Tie and transfer the equation and
  regularity. No conormal tests here.
* Otherwise use the K Tie, also transferring regularity along all conormal
  probes.
-/

open Ultra ZoomCalc

open Ell Cal EE.Spot
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

variable [Zoom]

/-! ## The Tie adapter -/

structure Pond where
  world : World
  L : Hy ℝ
  Λ : K
  W : Hy (Set (V 4))
  D : Hy (Set (V 4))
  w : ℝ
  probes : Probes
  T : KFieldM
  σ : KFieldM
  f : KFieldV
  p : ℝ

namespace Pond
variable (P : Pond)

abbrev G := P.world.G
abbrev e := P.world.e
abbrev ground : Hy (Ground ℝ) := P.world.ground

section Low
variable [Respond] [Threshold]

structure Sound (Tr : Hy FieldM) : Prop extends Reader P.world P.w P.Λ P.L P.T Tr where
  toll : tieLoss * P.e ≤ P.w
  basin : Ev (Basin P.ground.h P.world.θ P.W P.D)
  disk_in : Ev (Function.support P.ground.SD ⊆ P.D)
  compact : hull P.W ⊆ shell 0.36
  σ_good : Stress P.w P.probes P.σ
  σ_in : Ell.Clear (Function.support P.σ) P.W
  f_good : Pull P.w P.probes P.f
  f_in : Ell.Clear (Function.support P.f) P.W
  track : TrackBasin P.G.h P.probes (tieLoss * P.e) (hull P.W) (hull P.D)
  moves : Watches P.probes P.G P.T
  late : P.e = 0 → P.probes = ∅
  edit : Price (P.world.reserveFee + P.w) (P.σ - P.T)
  paid : Price P.p P.f
  ample : P.world.reserveFee + P.w < P.p
  pos : 0 < P.w

end Low

variable [KRespond]

structure Goal (B : KFieldM) : Prop extends Stress P.w P.probes B where
  price : Price (P.p - 2*P.w) B
  support : Function.support B ⊆ hull P.W
  tied : divDen (P.G.kmist P.Λ (P.T+B)) B =
    P.f - correction (P.G.kmist P.Λ (P.T+B)) (P.G.kmist P.Λ P.T) P.σ

def early : KTie.Data :=
  ⟨P.G.h, P.G.a, P.Λ, P.T, P.G.H, P.w, P.e, P.W, P.D,
   P.G.kcr 0 P.G.S, P.σ-P.G.SD, P.G.SD, P.f, P.p⟩

variable [Respond]

def raw (Tr σr : Hy FieldM) (fr : Hy FieldV) : Hy Tie.Data :=
  ⟨P.ground.h, P.ground.a, P.L, Tr, P.ground.H, P.world.θ, P.W, P.D,
    P.ground.cr 0 P.ground.S, σr-P.ground.SD, P.ground.SD, fr⟩

variable [Threshold]

structure Fed (Tr σr : Hy FieldM) (fr : Hy FieldV) : Prop extends P.Sound Tr where
  carry : MatchesM P.σ σr
  force : MatchesV P.f fr
  valid : Ev (Tie.Valid (P.raw Tr σr fr))

variable {P} {Tr σr : Hy FieldM} {fr : Hy FieldV}

namespace Sound
omit [KRespond]

omit [Respond] [Threshold] in
private lemma into {Z} (g : Ell.Clear Z P.W) : Z ⊆ hull P.W := by
  obtain ⟨q,c⟩ := g
  exact fun x hx => by
    by_contra n
    exact Set.disjoint_left.mp (c x (miss_shadow n)) mem_disc_self hx

variable (s : P.Sound Tr)
include s

lemma σ_keep : Kept 0.36 P.σ := (into s.σ_in).trans s.compact

lemma σ_source : KSourceM P.w P.σ :=
  ⟨s.σ_good.toKSymM,s.σ_good.lifts,s.σ_good.hol,
    fun _ h => on_ring (shell_subset (by karith) (s.σ_keep h))⟩

lemma f_source : KSourceV P.w P.f :=
  ⟨s.f_good.toKSymV,s.f_good.lifts,s.f_good.hol,
    fun _ h => on_ring (shell_subset (by karith) (s.compact (into s.f_in h)))⟩

lemma margin_pos : 0 ≤ P.world.reserveFee :=
  mul_nonneg (Nat.cast_nonneg _) s.size.nonneg

lemma plenty : 10 * tieLoss * P.e ≤ P.p :=
  le_trans (mul_le_mul_of_nonneg_right
    (by norm_num [tieLoss, reserveN] : (10:ℝ)*tieLoss ≤ reserveN) s.size.nonneg)
    (by change P.world.reserveFee ≤ _; karith [s.pos,s.ample])

variable [AxK.Theory] [BoxTheory]

lemma feed : ∃ σr fr, P.Fed Tr σr fr := by
  have w := s.basin.mono fun b => b.toRegion
  obtain ⟨σr,c,d⟩ := BoxTheory.makeM_clear s.σ_source w s.σ_in
  obtain ⟨fr,h,i⟩ := BoxTheory.makeV_clear s.f_source w s.f_in
  refine ⟨σr,fr,s,c,h,?_⟩
  have edit := s.spend (c.sub s.matchS) s.width
    (fun x => (s.σ_good.hol x).sub (s.hol x)) s.edit (by karith [s.pos])
  obtain ⟨C,cap,force⟩ := s.buyV h s.width s.f_good.hol s.paid
  have limit := strict_bill cap (s.bills reserveN).2
    (s.backed.mono fun b => b.budget.le)
    (by change P.world.reserveFee < _; karith [s.ample,s.pos])
  filter_upwards [s.book,s.basin,s.disk_in,c.source,d,h.source,i,edit,force,limit]
    with _ b basin disk c d h i edit force limit
  exact ⟨b.fine,b.half,basin,b.nominal,b.close,c.sub b.separate,b.separate,h,
    (Function.support_sub _ _).trans (Set.union_subset d (disk.trans basin.sub)),
    disk,i,b.disk_part edit,b.disk.mono b.ample,force.mono (limit.trans (by
      change reserve _ ≤ P.world.θ ^ (10*tieLoss)
      karith [b.margin,b.budget]))⟩

end Sound

namespace Sound
variable [AxK.Theory] [TransferTheory] [CRToolsTheory] [HotTheory] [Cal.ZoomTheory]

lemma solve {B} (s : P.Sound Tr)
    (m : ∀ x ∈ kBelt, IsMetricAt (P.G.kcr P.Λ (P.T+B)) x)
    (src : KSourceM P.w B)
    (pay : KY P.G.h (P.p - P.w) B)
    (supp : Function.support B ⊆ hull P.W)
    (eq : divDen (P.G.kcr P.Λ (P.T+B)) B =
      P.f - kDiffConn (P.G.kcr P.Λ (P.T+B)) (P.G.kcr P.Λ P.T) P.σ)
    (watch : ∀ a ∈ P.probes, Arc (fun t => B (a t).2)) :
    P.Goal B where
  toKSymM := src.toKSymM
  toRegular := ⟨⟨src.lifts, src.hol⟩, watch⟩
  price := (s.global .zero src.support pay).mono (by karith [s.pos, s.width])
  support := supp
  tied := by
    rw [← div_change, Ground.div_kmist (supp.trans s.compact) m,
      Ground.div_kmist s.σ_keep m, Ground.div_kmist s.σ_keep s.steam.metric]
    exact eq

end Sound

variable [AxK.Theory] [TransferTheory] [CRToolsTheory]

namespace Fed
variable (s : P.Fed Tr σr fr)
include s

omit [KRespond] [AxK.Theory] [CRToolsTheory] in
lemma pad : MatchesM (P.σ-P.G.SD) (σr-P.ground.SD) :=
  s.carry.sub s.matchDisk

omit [KRespond] [CRToolsTheory] in
lemma pad_small : KY P.G.h (5*tieLoss*P.e) (P.σ-P.G.SD) :=
  s.pad.sell.y s.size.pos s.h (by simpa using! (s.bills (5*tieLoss)).1)
    (s.valid.mono fun b => b.smallP)

variable [HotTheory]

lemma early_valid (he : 0 < P.e) : KTie.Valid P.early where
  anchor := s.light he
  zone := ⟨he,s.size.pos,s.early he,_,_,_,_,s.h,s.a,⟨_,s.money,s.exactMoney⟩,
    s.basin.and (s.backed.mono fun b => b.nominal), s.home.steam.models,s.home.steam.rate⟩
  close := s.close
  sourceP := s.σ_source.sub (s.disk s.width)
  sourceVt := s.disk s.width
  sourceF := s.f_source
  supportP := support_shadow s.pad.models (s.valid.mono fun b => b.supportP)
  supportVt := support_shadow s.matchDisk.models s.disk_in
  supportF := support_shadow s.force.models (s.valid.mono fun b => b.supportF)
  width := s.toll
  smallP := s.pad_small
  smallVt := s.small_disk he
  smallF := s.kY s.paid
  enough := s.plenty

end Fed

namespace Sound

omit [CRToolsTheory] in
lemma early_watch [ArcTheory] (s : P.Sound Tr) (he : 0 < P.e)
    {B} (b : KTie.Goal P.early B) (a) (ha : a ∈ P.probes) :
    Arc (fun t => B (a t).2) := by
  obtain ⟨p,V,v,d⟩ := s.track a ha
  by_cases hit : ∃ x ∈ disc p (a 0).2, x ∈ hull P.W
  · obtain ⟨x,hx,hW⟩ := hit
    obtain ⟨toll,away,margin⟩ :=
      d.resolve_left fun h => Set.disjoint_left.mp h hx hW
    have belt : (a 0).2 ∈ kBelt :=
      kBelt_disc (on_belt36 (s.compact hW))
        (by rw [disc_eq (show x ∈ disc 0 (a 0).2 from High.mono hx v.nonneg)]
            exact mem_disc_self)
    refine v.by_moves (b.motion belt toll away v.toSlide margin
      (v.moves s.moves.source) (v.moves s.moves.gauge) ?_ (v.moves s.f_good.watches))
    have fee : 0 < tieLoss * P.e := mul_pos (by norm_num [tieLoss]) he
    intro y hy
    change Arc (fun t => P.σ _ - P.G.SD _)
    refine (v.moves s.σ_good.watches y hy).congr fun t ht => ?_
    have h : y + V t y ∈ disc p (a 0).2 := by
      rw [← disc_eq hy, disc, Set.mem_ofPred, add_sub_cancel_left]
      exact ⟨_,lt_add_of_pos_right _ fee,margin _ ht y hy⟩
    exact (sub_eq_self.mpr (not_ne_iff.mp fun n =>
      Set.disjoint_left.mp away h (support_shadow s.matchDisk.models s.disk_in n))).symm
  · exact (Arc.const 0).congr fun t ht =>
      (not_ne_iff.mp fun n => hit ⟨_,v.mem_disc ht,b.support n⟩).symm

lemma solve_early [ArcTheory] [Cal.ZoomTheory]
    [HotTheory] [LightTheory] [BoxTheory] [TieTheory]
    (s : P.Sound Tr) (he : 0 < P.e) : ∃ B, P.Goal B := by
  obtain ⟨_,_,h⟩ := s.feed
  obtain ⟨B,b⟩ := TieTheory.tie _ (h.early_valid he)
  refine ⟨B,s.solve (LightTheory.sol b.light).metric b.source
    (b.bound.mono (sub_le_sub_left s.toll _)) b.support ?_ (s.early_watch he b)⟩
  have g := b.equation
  rw [show P.early.P + P.early.Vt = P.σ from sub_add_cancel ..] at g
  exact g

end Sound

/-! ### Late years -/

section
omit [KRespond] [Respond] [Threshold] [AxK.Theory] [CRToolsTheory]

private lemma rate
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    {w : ℝ} {f : KV 4 → A} {fr : Hy (V 4 → R)}
    (models : Models f fr)
    (tame : TameZ fr (Set.univ : Set (KV 4)))
    (hol : ∀ x, Hol f (disc w x)) (zero : Price 0 f) :
    RateZ fr (Set.univ : Set (KV 4)) 0 w :=
  fun x _ => ((models.mono (Set.subset_univ _)).rate_of_hol
    (tame.mono (Set.subset_univ _)) (hol x) (fun y _ => zero.apply y)) mem_disc_self

end

variable [HotTheory]

namespace Fed
variable (s : P.Fed Tr σr fr)
include s

lemma call [TieRawTheory] (he : P.e = 0) :
    ∃ Br : Hy FieldM, Ev (Tie.Goal (P.raw Tr σr fr) Br) ∧
      RateZ Br (Set.univ : Set (KV 4)) 0 P.w := by
  obtain ⟨solve,b⟩ := TieRawTheory.raw
  have zero : 0 ≤ -P.world.e := by change 0 ≤ -P.e; rw [he, neg_zero]
  have pad := s.σ_source.sub (s.disk s.width)
  refine ⟨_,s.valid.mono (fun h => b.goal _ h),
    b.rate _ _ s.valid ⟨_,s.money,?_⟩
      (s.home.steam.rate.weaken le_rfl he.le) s.nonneg
      (rate s.matchS.models s.matchS.tame s.hol (s.cheap.mono zero))
      (s.gauge.weaken zero s.width)
      (rate s.pad.models s.pad.tame pad.hol ?_)
      (s.large.weaken zero s.width)
      (rate s.force.models s.force.tame s.f_source.hol (s.paid.mono
        (by karith [s.margin_pos, s.pos, s.ample])))⟩
  · exact he ▸ s.exactMoney
  · apply (s.global .zero pad.support s.pad_small).mono
    change 0 ≤ 5*tieLoss*P.e - 0.45*P.e
    rw [he]; simp

variable {B : KFieldM} {Br : Hy FieldM}

omit [KRespond] [TransferTheory] [CRToolsTheory] [HotTheory] in
lemma price [BoxTheory] (he : P.e = 0) (m : MatchesM B Br)
    (b : Ev (Tie.Goal (P.raw Tr σr fr) Br)) : KY P.G.h (P.p-P.w) B := by
  obtain ⟨C,cap,good⟩ := s.buyV s.force s.width s.f_source.hol s.paid
  have unit : (P.world.θ ^ tieLoss)⁻¹ ≲[thin] 1 := by
    have e : P.world.θ ^ tieLoss ≐[thin] 1 := by
      simpa [show P.world.e = 0 from he] using s.bills tieLoss
    price [e]
  have k : C / P.world.θ ^ tieLoss ≲[thin] stepR (P.p-0.01*P.w) := by
    simpa [div_eq_mul_inv] using cap.mul unit
  exact (m.sell.y s.size.pos s.h k
    ((b.and good).mono fun ⟨b,g⟩ => b.bound g)).mono (by karith [s.pos])

variable [BoxTheory] [Cal.ZoomTheory]

lemma certify (he : P.e = 0) (m : MatchesM B Br)
    (hol : ∀ x, Hol B (disc P.w x))
    (b : Ev (Tie.Goal (P.raw Tr σr fr) Br)) : P.Goal B := by
  have supp := support_shadow m.models (b.mono fun t => t.support)
  have src := sourceM m ((supp.trans s.compact).trans (shell_subset (by karith))) hol
  have hot : Hot _ _ _ _ (P.T+B) _ _ _ _ _ _ :=
    { s.hot with sourceS := s.ksource.add src
                 matchS := s.matchS.add m
                 safe := b.mono fun t => t.safe }
  refine s.solve hot.steam.metric src (s.price he m b) supp ?_ (by rw [s.late he]; simp)
  have lhs := hot.steam.div m
  have rhs := s.force.sub ((hot.steam.div s.carry).sub (s.steam.div s.carry))
  funext x
  refine Reads.eq (lhs.models (Set.mem_univ x) (.rep x))
    (rhs.models (Set.mem_univ x) (.rep x)) (b.mono ?_)
  intro _ t
  have e := t.equation
  rw [show (P.raw Tr σr fr).P + (P.raw Tr σr fr).Vt = σr from sub_add_cancel ..] at e
  exact congrFun e _

end Fed

lemma Sound.solve_any [ArcTheory] [Cal.ZoomTheory]
    [LightTheory] [BoxTheory] [TieTheory] [TieRawTheory]
    (s : P.Sound Tr) : ∃ B, P.Goal B := by
  rcases s.size.nonneg.eq_or_lt with he|he
  · obtain ⟨_,_,fed⟩ := s.feed
    obtain ⟨Br,b,rate⟩ := fed.call he.symm
    exact ⟨_,fed.certify he.symm
      ⟨b.mono (fun t => t.source),rate.tame.models_shadowZ,rate.tame⟩
      (fun x => (rate.mono (Set.subset_univ _)).hol_shadowZ) b⟩
  · exact s.solve_early he

end Pond

/-! ## Running the session -/

variable [Request] [Design] [Forecast]

structure Console extends dial : Dial, Program where
  world : World
  L : Hy ℝ
  Λ : K
  S : KFieldM
  Sr : Hy FieldM

namespace Console

variable [KRespond] (c : Console)

abbrev G := c.world.G
abbrev seed := c.G.kmist c.Λ c.S
abbrev reader (w : ℝ) [Respond] [Threshold] :=
  Reader c.world w c.Λ c.L

def booth : Booth :=
  ⟨c.dial, c.arena, c.reserve, c.world.ground, c.world.θ, c.world.e, c.Λ,
    c.S, c.G.kmist c.Λ, c.load⟩

variable [Respond] [Threshold]

abbrev booking := Booking c.dial c.toProgram c.world.ground c.world.θ c.world.e c.seed c.Λ c.S

structure Licensed : Prop extends c.dial.Armed, c.booking where
  start_reader : c.reader c.first c.S c.Sr
  start_book : Ev (Y 0.01 c.world.ground.h (Station.reserve c.world.θ) (c.Sr - c.world.ground.S))
  budget : c.world.reserveFee ≤ c.first
  fixed : Price c.start (divDen c.seed c.S)
  reserved : Reserved c.dial c.arena c.seed c.reserve
  late : c.world.e = 0 → c.arena.probe 0 = ∅ ∧ c.goal ≤ c.reserve.fee

namespace Licensed

variable {c} (l : c.Licensed) {i : ℕ}
include l

lemma budget' : tieLoss * c.world.e ≤ c.first :=
  (mul_le_mul_of_nonneg_right
    (by norm_num [tieLoss,reserveN] : (tieLoss:ℝ) ≤ reserveN)
    l.start_reader.size.nonneg).trans l.budget

lemma covers (hi : i ≤ c.N) :
    0 < c.width i ∧ 100*c.width i ≤ c.booth.loss ∧ c.world.reserveFee ≤ c.width i ∧
      c.booth.loss = c.gain/10 ∧ 10^6*c.gain < c.start := by
  have k : 1000 ≤ (Design.c 200 : ℝ) := by eprice []
  have g := (mul_le_mul_of_nonneg_left k (l.width_pos i).le).trans
    (l.gain_covers (i := i) (by omega)).le
  exact ⟨l.width_pos _,by change _ ≤ c.gain/10; karith [g],
    l.budget.trans (c.first_le_width i),rfl,l.gain_start⟩

lemma income (i : ℕ) : c.reader (c.width i) c.S c.Sr :=
  l.start_reader.mono (c.first_le_width i)

lemma watches_at (hi : i ≤ c.N) {T} (m : c.booth.Candidate i T) :
    Watches (c.arena.probe i) c.G T :=
  let move := l.terrain.probe (Nat.zero_le i) (by omega)
  ⟨m.watches, fun a ha => l.watches.gauge a (move ha),
    fun a ha => l.watches.venue a (move ha)⟩

lemma quiet (hi : i ≤ c.N) (he : c.world.e = 0) : c.arena.probe i = ∅ :=
  Set.subset_empty_iff.mp ((l.late he).1 ▸ l.terrain.probe (Nat.zero_le i) (by omega))

variable [AxK.Theory] [BoxTheory]

lemma read (hi : i ≤ c.N) {T} {Tr : Hy FieldM}
    (m : c.booth.Candidate i T) (y : MatchesM T Tr) :
    c.reader (c.width i) T Tr := by
  have r := l.income i
  have p : Price (c.start - 5*c.booth.loss) (T-c.S) := m.change
  have edit := r.spend (y.sub r.matchS) r.width (fun x => (m.hol x).sub (r.hol x))
    p (by karith [l.covers hi])
  refine ⟨r.toShop, ?_,r.read,y,m.kept,r.width,m.hol⟩
  filter_upwards [r.book,l.start_book,y.source,edit] with _ b h src e
  refine ⟨b.toBacked,b.cosmo,src,?_⟩
  simpa only [two_mul, sub_add_sub_cancel] using e.add h

lemma exists_reader (hi : i ≤ c.N) {T} (m : c.booth.Candidate i T) :
    ∃ Tr, c.reader (c.width i) T Tr := by
  have src : KSourceM (c.width i) T :=
    ⟨m.toKSymM,m.lifts,m.hol,fun _ h => on_ring (shell_subset (by karith) (m.kept h))⟩
  obtain ⟨_,y⟩ := BoxTheory.makeM src
  exact ⟨_,l.read hi m y⟩

variable [TransferTheory] [CRToolsTheory] [HotTheory]
variable [ArcTheory] [Cal.ZoomTheory]

lemma repair [LightTheory] [TieTheory] [TieRawTheory]
    {C : c.booth.channel i} {T σ f} (hi : i < c.N) (h : c.booth.Repair C T σ f) :
    ∃ B, c.booth.Repaired C T σ f B := by
  let P : Pond :=
    ⟨c.world,c.L,c.Λ,C.W,C.D,c.width (i+1),c.arena.probe (i+1),T,σ,f,
      c.ask i - 4*c.booth.loss⟩
  obtain ⟨Tr,r⟩ := l.exists_reader hi h.source
  have cv := l.covers (i := i+1) hi
  have s : P.Sound Tr := by
    refine ⟨r,l.budget'.trans (c.first_le_width _), C.basin,C.disk,?_,
      h.stress,?_,h.pulls,?_,C.track,l.watches_at hi h.source,l.quiet hi,
      h.edit.mono ?_,h.amount,?_,cv.1⟩
    · exact (shell_shadow read_decimal C.compact).trans (shell_subset (by karith))
    · exact ⟨_,fun x hx => Set.disjoint_left.mpr fun y hy n => n (h.inside x hx y hy)⟩
    · exact ⟨_,fun x hx => Set.disjoint_left.mpr fun y hy n => n (h.pulls_inside x hx y hy)⟩
    · change c.world.reserveFee + c.width (i+1) ≤ 20*c.gain
      karith [cv]
    · change c.world.reserveFee + c.width (i+1) < c.ask i - _
      karith [cv,l.start_le_ask i]
  obtain ⟨B,b⟩ := s.solve_any
  refine ⟨B,b.toStress,b.price.mono ?_,b.support,b.tied⟩
  change c.ask i - _ ≤ c.ask i - _ - 2*c.width (i+1)
  karith [cv]

variable [ElemTheory] [SlideTheory] [Silo.Warden.LowTheory]

lemma ready (hi : i ≤ c.N) {T} (m : c.booth.Candidate i T) :
    c.booth.eligible i (c.booth.g T) := by
  obtain ⟨_,r⟩ := l.exists_reader hi m
  refine ⟨r.warm_probed (l.terrain.track i (by omega)) (l.watches_at hi m) (l.quiet hi),
    (r.lip (l.income i) (by rw [sub_self]; exact .zero) m.change).mono ?_⟩
  change c.start - c.gain ≤ c.start - _ - _
  karith [l.covers hi]

variable [LightTheory] [TieTheory] [TieRawTheory] [EE.Theory] [KerrK.Theory]
variable [GenericTheory] [IntegrationTheory] [SolveTheory] [RailTheory]

lemma engine : c.booth.Engine where
  toArmed := l.toArmed
  rules := l.rules
  terrain := l.terrain
  reserved := l.reserved
  begin := by
    have r := l.income 0
    exact ⟨⟨⟨⟨r.matchS.models.lifts,r.hol⟩,l.watches.source⟩,
      r.ksource.toKSymM⟩, r.kept, by rw [sub_self]; exact .zero⟩
  cheap := (l.start_reader.cheap).mono
    (by karith [l.covers (Nat.zero_le _), (l.income 0).width])
  fixed := l.fixed
  entry := l.entry
  ready hi := l.ready hi
  lip := by
    intro i S T q hi s t h
    obtain ⟨_,r⟩ := l.exists_reader hi s
    obtain ⟨_,r'⟩ := l.exists_reader hi t
    exact (r.lip r' (by rw [sub_self]; exact .zero) h).mono (by karith [l.covers hi])
  clear := by
    intro i S hi s h
    obtain ⟨_,r⟩ := l.exists_reader hi s
    exact (r.clear h).mono (by karith [l.covers hi])
  repair := l.repair
  relief := by
    intro i S hi late m
    obtain ⟨_,r⟩ := l.exists_reader hi.le m
    have early : 0 < c.world.e := by
      apply lt_of_le_of_ne r.size.nonneg
      intro e
      change c.reserve.fee + 10*c.gain < c.ask i at late
      karith [late,(l.late e.symm).2,c.ask_le i,c.gain_pos]
    intro p f pull price
    exact Booth.relief l.toArmed l.terrain l.reserved hi late (l.ready hi.le m)
      r.warm_plain.natural (r.anchor early r.warm_plain) pull price

end Licensed

structure Output (S : KFieldM) : Prop where
  candidate : c.booth.Candidate c.N S
  support : Kept 0.34 S
  result : Session c.dial c.arena c.seed c.G c.Λ c.load c.reserve S (c.G.kmist c.Λ S)

end Console

/-! ## Toolkit assembled -/

class SessionTheory [KRespond] [Respond] [Threshold] : Prop where
  run [Zoom] [Request] [Design] [Forecast] {c : Console} : c.Licensed → ∃ S, c.Output S

omit [Zoom] [Request] [Design] [Forecast]
variable [KRespond] [Respond] [Threshold]
variable [AxK.Theory] [BoxTheory] [TransferTheory] [CRToolsTheory] [HotTheory]
variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [SlideTheory] [Silo.Warden.LowTheory]
variable [LightTheory] [TieTheory] [TieRawTheory] [EE.Theory] [KerrK.Theory]
variable [GenericTheory] [IntegrationTheory] [SolveTheory] [RailTheory]

theorem session_ok : SessionTheory where
  run l := by
    obtain ⟨S,m,h,s⟩ := l.engine.finish
    exact ⟨S,m,h,s⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.session_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
