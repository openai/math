module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Law
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Exterior linear chains

An auxiliary chain argument transfers the low-frequency stability
condition both ways through a rim enlargement. Support gives the easy
direction. For the converse, backward propagation of a nonzero solution
in the added annulus goes at strictly positive radial speed; only an
initial segment of the chain can see nonzero fields there.

Indeed, clean chain representatives to make them regular through the whole slab,
then in each block find an initial support point minimizing a tilted clock.
Track that bound through all blocks in `chain_escape`. (Not about generic escaping rays.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER
open Wave hiding tube

variable {x : X 4}

/-! ## Cleaning up chain solutions -/

section

variable {L R : ℝ}

def strip (L : ℝ) := {x : X 4 | x 0 ∈ Icc 0 L}

lemma strip_closed : IsClosed (strip L) := isClosed_Icc.preimage (continuous_apply _)

/-- At endpoints, the field may have arbitrary extension outside the slab
(and thus no regularity at endpoint times outside the ball). Choose a cutoff
to erase such bad points, not changing anything in the slab due to support. -/
lemma clean_block {F} {u : TenF} (hu : ClassicalSol F 30 .supp (ball R) 0 L u) :
    ∃ v : TenF, (∀ x ∈ tube R, v =ᶠ[𝓝 x] u) ∧ COn 30 v (strip L) ∧
      EqOn v u (strip L) := by
  let good := {x | CAt 30 u x}
  have ho : IsOpen good := isOpen_iff_mem_nhds.mpr fun _ hx => CAt.ev hx (by simp)
  obtain ⟨f, hf, hs, hg, _⟩ := cutoff_closed (tube_closed R)
    ((strip_closed (L := L)).sdiff ho).isOpen_compl (fun _ ht h => h.2 (hu.reg _ ⟨h.1, ht⟩))
  let v : TenF := fun x => f x • u x
  have hok : ∀ x ∈ tube R, v =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [hg x hx] with y hy
    simp [v, hy]
  refine ⟨v, hok, fun x hx => ?_, fun x hx => ?_⟩
  · exact contDiffAt_smul_of_tsupport (CAt.lower hf.contDiffAt le_top)
      (fun h => by_contra fun hn => hs h ⟨hx, hn⟩)
  · by_cases h : x ∈ tube R
    · exact (hok _ h).eq_of_nhds
    · simp [v, hu.supported rfl x ⟨hx, h⟩]

lemma pzero (hp : 0 < L) {u : TenF} (hu : CAt 1 u x) (hx : x ∈ strip L)
    (hz : u =ᶠ[𝓝[strip L] x] 0) (i) : pd i u x = 0 := by
  rw [pd_eq_boundary (slab_Icc_thick hp hx) hz i hu (CAt.const 0)]
  exact pd_const _ _

lemma lin_zero (hp : 0 < L) {u : TenF} (hu : CAt 2 u x) (hx : x ∈ strip L)
    (hz : u =ᶠ[𝓝[strip L] x] 0) (q : Frozen) (g) : q.linF g u x = 0 := by
  have e : (0 : Frozen).input u x = (0 : Frozen).input 0 x :=
    Frozen.input_eq_of_jets
      (fun w hw => pds_eq_boundary (slab_Icc_thick hp hx) hz w (hu.lower hw) (CAt.const _)) rfl
  unfold Frozen.linF Frozen.varF
  rw [e, Frozen.input_zero]
  exact (Inp.linF_linear _ _ _).map_zero

/-- A representative on the whole slab. -/
structure Clean (F : TenF → TenF) (R L : ℝ) (v : ℕ → TenF) : Prop where
  reg : ∀ n, COn 30 (v n) (strip L)
  zero : ∀ n, ∀ x ∈ strip L, R < rad x → v n x = 0
  sol : ∀ n, ∀ x ∈ cyl (ball R) 0 L, F (v n) x = 0
  seam : ∀ n y, v n (X.cons L y) = v (n+1) (X.cons 0 y)
  vel : ∀ n y, pd 0 (v n) (X.cons L y) = pd 0 (v (n+1)) (X.cons 0 y)

lemma clean {F} {u : ℕ → TenF} (hu : ClassicalChain F 30 .supp (ball R) 0 L u)
    (hp : 0 < L)
    (hl : ∀ v w, Match (tube R) 0 v w → EqOn (F v) (F w) (tube R)) :
    ∃ v, Clean F R L v ∧ ∀ n, EqOn (v n) (u n) (strip L) := by
  choose v hv hr he using (fun n => clean_block (hu.sol n))
  have hz (n) (x) (hx : x ∈ strip L) (hs : R < rad x) : v n x = 0 :=
    (he n hx).trans ((hu.sol n).supported rfl x ⟨hx, hs.not_ge⟩)
  have ht y : X.cons L y ∈ strip L := by simp [strip, hp.le]
  have hb y : X.cons 0 y ∈ strip L := by simp [strip, hp.le]
  refine ⟨v, ⟨hr, hz, ?_, ?_, ?_⟩, he⟩
  · intro n x hx
    rw [hl _ _ (Match.at0_iff.mpr (hv n)) hx.2]
    exact (hu.sol n).solves x hx
  · intro n y
    rcases le_or_gt (len y) R with h | h
    · rw [he _ (ht y), he _ (hb y), hu.seam _ _ h]
    · rw [hz _ _ (ht y), hz _ _ (hb y)] <;> simpa
  · have hd n x (hx : x ∈ strip L) (hs : R < rad x) : pd 0 (v n) x = 0 := by
      refine pzero hp ((hr n _ hx).lower (by decide)) hx ?_ _
      filter_upwards [self_mem_nhdsWithin, (continuous_rad.continuousAt.eventually
        (lt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds]
      exact hz n
    intro n y
    rcases le_or_gt (len y) R with h | h
    · have h' t : X.cons t y ∈ tube R := tube_mem_cons.mpr h
      rw [pd_congr _ (hv n _ (h' L)), pd_congr _ (hv _ _ (h' 0)), hu.seam_vel _ _ h]
    · rw [hd _ _ (ht y), hd _ _ (hb y)] <;> simpa

lemma Clean.jet_seam {F} {u : ℕ → TenF} (c : Clean F R L u) (hp : 0 < L) (n : ℕ) (y) :
    jet (u n) (pd 0 (u n)) (X.cons L y) =
    jet (u (n+1)) (pd 0 (u (n+1))) (X.cons 0 y) := by
  have hd m t (ht : t ∈ Icc 0 L) := (c.reg m (X.cons t y)
    (by simpa [strip])).diff (by decide)
  funext j
  cases j with
  | none => exact c.seam n y
  | some i =>
    refine Fin.cases (c.vel n y) (fun j => ?_) i
    simp [jet, ← Wave.pd_slice _ (hd n L ⟨hp.le, le_rfl⟩),
      ← Wave.pd_slice _ (hd (n+1) 0 ⟨le_rfl, hp.le⟩),
      show slice (u n) L = slice (u (n+1)) 0 from funext (c.seam n)]

lemma jet_not_bad {u : TenF} (hp : 0 < L) (hu : CAt 1 u x) (hx : x ∈ strip L)
    (hz : x ∉ bad u (strip L)) : jet u (pd 0 u) x = 0 := by
  funext j
  cases j with
  | none => exact zero_not_bad hx hz
  | some i =>
    have h := pzero hp hu hx (not_bad.mp hz)
    cases i using Fin.cases <;> simp [jet, h]

public lemma cyl_compact (R a b : ℝ) : IsCompact (cyl (ball R) a b) := by
  have h := (isCompact_Icc (a := a) (b := b)).prod (ball_compact R)
  exact (X.consEquiv 3).symm.toHomeomorph.isCompact_preimage.mpr h

end

/-! ## Escape of chains in an entering annulus -/

@[expose] public def test (q : ℝ) (x : X 4) : ℝ := -rad x - q * x 0

section

variable {F : TenF → TenF} {u : ℕ → TenF} {R L q B : ℝ} {g : TenF}

/-- In one block: from a support point in the annulus, slide back to an
initial support point without increasing the tilted clock; radius thus
grows at least with speed q. -/
lemma slide {v : TenF} (hq : 0 < q) (hr : R < B)
    (hin : bad v (strip L) ⊆ cyl (ball R) 0 L)
    (hh : HomOn g v (strip L ∩ Rim.ann 0.5 B))
    (ht : ∀ x ∈ strip L ∩ Rim.ann 0.5 B, ClockAt (tensor g x) (test q) x)
    (hx : x ∈ bad v (strip L)) (hx' : 0.5 < rad x) :
    ∃ y ∈ bad v (strip L), y 0 = 0 ∧ rad x ≤ rad y ∧ test q y ≤ test q x ∧
      strip L ∩ Rim.ann 0.5 B ∈ 𝓝[strip L] y := by
  have hf : Continuous (test q) := by unfold test; fun_prop
  have hm := (cyl_compact ..).of_isClosed_subset bad_closed hin
  obtain ⟨y, ⟨hy, hy'⟩, min⟩ :=
    (hm.inter_right (isClosed_le (continuous_const (y := rad x)) continuous_rad)).exists_isMinOn
      ⟨x, hx, le_refl (rad x)⟩ hf.continuousOn
  change rad x ≤ rad y at hy'
  have hys : y ∈ strip L := (hin hy).1
  have hlo := hx'.trans_le hy'
  have hhi : rad y < B := lt_of_le_of_lt (hin hy).2 hr
  have nb : strip L ∩ Rim.ann 0.5 B ∈ 𝓝[strip L] y :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (continuous_rad.continuousAt (Icc_mem_nhds hlo hhi)))
  refine ⟨y, hy, ?_, hy', min ⟨hx, le_refl (rad x)⟩, nb⟩

  -- Otherwise the support descends locally, contradicting minimality.
  by_contra he
  have hpos := lt_of_le_of_ne hys.1 (Ne.symm he)
  have ha := mem_of_mem_nhdsWithin hys nb
  have hpast : PastFace (tensor g y) (strip L) y := by
    apply past_single (time_clock (hh.temporal _ ha)) L
    filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hpos)] with z hz
    exact ⟨fun h => h.2, fun h => ⟨hz.le, h⟩⟩
  apply hh.descends_local hys hy nb hpast {test q} (by simpa using ht _ ha)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rintro ⟨hzt, h⟩
  have hlt := h (test q) (by simp)
  refine hlt.not_ge (min ⟨hz, hy'.trans ?_⟩)
  unfold test at hlt
  linarith only [hlt, mul_lt_mul_of_pos_left hzt hq]

/-- A bottom point in support is also in support (as top point) in the
previous block; else we'd have zero Cauchy jet on a slice neighborhood. -/
lemma Clean.previous (c : Clean F R L u) (hp : 0 < L) {S} {n : ℕ}
    (hx : x ∈ strip L) (h0 : x 0 = 0) (hb : x ∈ bad (u (n+1)) (strip L))
    (nb : S ∈ 𝓝[strip L] x) (hh : HomOn g (u (n+1)) S) :
    X.cons L x.tail ∈ bad (u n) (strip L) := by
  by_contra he
  refine hh.bottom_local hx nb ?_ ?_ hb
  · refine ⟨univ, PastFace.of_mem (by simp), ?_⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds
      (show x 0 < L by rwa [h0]))] with z hz
    simp [strip, h0, hz.le]
  · have ct : ContinuousAt (fun z : X 4 => X.cons L z.tail) x := by fun_prop
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ct (bad_closed.isOpen_compl.mem_nhds he)] with z hz
    intro hz0
    rw [← show X.cons 0 z.tail = z by rw [← hz0.trans h0, X.cons_tail], ← c.jet_seam hp]
    have ht : X.cons L z.tail ∈ strip L := by simp [strip, hp.le]
    exact jet_not_bad hp ((c.reg _ _ ht).lower (by decide)) ht hz

end

lemma chain_escape {F} {u : ℕ → TenF} {R L q B : ℝ} (c : Clean F R L u)
    (hp : 0 < L) (hq : 0 < q) (hr : R < B) (g : TenF)
    (hh : ∀ n, HomOn g (u n) (strip L ∩ Rim.ann 0.5 B))
    (ht : ∀ x ∈ strip L ∩ Rim.ann 0.5 B, ClockAt (tensor g x) (test q) x) :
    ∀ᶠ n in atTop, ∀ x ∈ strip L, 0.5 < rad x → u n x = 0 := by
  let M n := bad (u n) (strip L)
  have hin n : M n ⊆ cyl (ball R) 0 L :=
    closure_minimal (fun x hx => ⟨hx.1, le_of_not_gt (fun h => hx.2 (c.zero n x hx.1 h))⟩)
      (cyl_compact ..).isClosed
  suffices hs : ∀ n : ℕ, ∀ x ∈ M n, 0.5 < rad x → n * (q * L) - R ≤ test q x by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (R / (q*L)))] with n hn
    intro x hx hx'
    refine zero_not_bad hx fun h => ?_
    have := hs n x h hx'
    unfold test at this
    linarith only [this, hx', (div_le_iff₀ (by positivity)).mp hn,
      mul_nonneg hq.le hx.1]
  intro n
  induction n with
  | zero =>
    intro x hx hx'
    obtain ⟨y, hy, hy0, _, he, _⟩ := slide hq hr (hin 0) (hh 0) ht hx hx'
    apply le_trans _ he
    simp only [test, hy0, mul_zero, sub_zero, Nat.cast_zero, zero_mul, zero_sub]
    exact neg_le_neg (hin _ hy).2
  | succ n ih =>
    intro x hx hx'
    obtain ⟨y, hy, hy0, hg, he, nb⟩ := slide hq hr (hin _) (hh _) ht hx hx'
    have hb := c.previous hp (hin _ hy).1 hy0 hy nb (hh _)
    have r : rad (X.cons L y.tail) = rad y := rad_cons _ _
    have prev := ih _ hb (r.symm ▸ hx'.trans_le hg)
    rw [test, r, X.cons_zero] at prev
    apply le_trans _ he
    rw [test, hy0, Nat.cast_succ]
    linarith only [prev]

/-! ## Strict radial tilt -/

public lemma test_at {A : Mat 4} {q : ℝ} (hx : 0 < rad x)
    (ht : IsTime A dtCov (-grad4 rad x - q • dtCov)) :
    ClockAt A (test q) x := by
  have ct : CAt 1 (fun y : X 4 => y 0) x := by unfold CAt; fun_prop
  have cs : CAt 1 (fun y : X 4 => q * y 0) x := (CAt.const q).mul ct
  have cr : CAt 1 (fun y => -rad y) x := (rad_cAt hx).neg
  refine ⟨cr.sub cs, ?_⟩
  convert ht using 1
  funext i
  unfold test
  rw [pd_sub _ cr.diff1 cs.diff1, pd_neg, pd_mul _ (differentiableAt_const q) ct.diff1]
  rw [pd_apply i (f := fun y => y) differentiableAt_id 0, pd_id, axis_pi]
  simp [grad4, dtCov, Pi.single_apply, eq_comm]

namespace Rim.Atlas
open scoped Source.Config

variable {c : Source.Config} {s : Station c} {r : Rim} (h : r.Atlas s)
include h

local notation "GM" => (r.metric s.toCoreModel)
local notation "OP" => (r.law s.toBackground)
local notation "OLD" => (s.law Side.outer)

omit h in
/-- Given periodic temporal radial clock, a linear radial tilt is still temporal. -/
public lemma tilt_any {B Δ : ℝ} {f : TenF}
    (hpL : 0 < Δ) (hper : Periodic f Δ)
    (hreg : COn 1 f (tube B))
    (htime : ∀ x ∈ ann 0.5 B, IsTime (tensor f x) dtCov (-grad4 rad x)) :
    ∃ q > 0, ∀ x ∈ ann 0.5 B, ClockAt (tensor f x) (test q) x := by
  let P (p : ℝ × X 4) := IsTime (tensor f p.2) dtCov (-grad4 rad p.2 - p.1 • dtCov)
  have hmain (x : X 4) (hx : x ∈ ann 0.5 B) : ∀ᶠ p in 𝓝 (0, x), P p := by
    have ht : P (0, x) := by simpa [P] using htime _ hx
    have ca := (hreg _ hx.2).tensor.continuousAt
    have cr : ContinuousAt (grad4 rad) x := by
      have cr' : CAt 1 rad x := rad_cAt (lt_of_lt_of_le (by norm_num) hx.1)
      exact continuousAt_pi.mpr fun i => (cr'.pd (l := 0) i (by simp)).continuousAt
    unfold P at ht
    let f' (p : ℝ × X 4) := (tensor f p.2, (dtCov : X 4),
      -grad4 rad p.2 - p.1 • dtCov)
    have cf : ContinuousAt f' (0, x) := by
      refine .prodMk ?_ (.prodMk continuousAt_const ?_)
      · exact ContinuousAt.comp (g := tensor f) (f := Prod.snd) ca continuousAt_snd
      · have hd := ContinuousAt.comp (x := ((0:ℝ), x)) (g := grad4 rad) (f := Prod.snd)
          cr continuousAt_snd
        exact hd.neg.sub (continuousAt_fst.smul continuousAt_const)
    exact cf.eventually ht.eventually
  let D := cyl (ball B) 0 Δ ∩ {x | 0.5 ≤ rad x}
  have hD : IsCompact D :=
    (cyl_compact ..).inter_right (isClosed_le continuous_const continuous_rad)
  have hev : ∀ᶠ q in 𝓝 0, ∀ x ∈ D, P (q, x) :=
    hD.eventually_forall_of_forall_eventually fun x hx => hmain x ⟨hx.2, hx.1.2⟩
  have pos : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q := self_mem_nhdsWithin
  obtain ⟨q, hq, hp⟩ := (pos.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨q, hq, fun x hx => test_at (lt_of_lt_of_le (by norm_num) hx.1) ?_⟩
  obtain ⟨n, y, hy, rfl⟩ := exists_base 0 hpL x
  rw [zero_add] at hy
  have rr : shift (n*Δ) rad = rad := funext (rad_echo .inner _)
  have hg : shift (n*Δ) (grad4 rad) = grad4 rad := by rw [← grad4_shift, rr]
  have hyb : y ∈ D := by
    have hall : rad y ≤ B ∧ 0.5 ≤ rad y := by
      rw [← congrFun rr y]
      exact ⟨hx.2, hx.1⟩
    exact ⟨⟨⟨hy.1, hy.2.le⟩, hall.1⟩, hall.2⟩
  unfold tensor
  rw [hper.int_mul n y, show grad4 rad _ = _ from congrFun hg y]
  exact hp y hyb

public lemma tilted [c.Ready] :
    ∃ q > 0, ∀ x ∈ r.backSet, ClockAt (tensor GM x) (test q) x := by
  rw [show r.backSet = ann 0.5 r.B by ext; exact and_comm]
  exact tilt_any h.pos h.g_per (h.g_reg.lower (by budget c []))
    (fun _ hx => h.g_radial ⟨hx.2, hx.1⟩)

/-! ## Comparing supported chains -/

lemma clean_op {g R} {u : ℕ → TenF} (hr : 1 ≤ R)
    (hu : ClassicalChain ((OP).linF g) 30 .supp (ball R) 0 s.L u) :
    ∃ v, Clean ((OP).linF g) R s.L v ∧ ∀ n, EqOn (v n) (u n) (strip s.L) := by
  obtain ⟨_, hs⟩ := (Contact.cap h.cap h.pos).seamed
  have ll := hs.localize (D := tube R) fun _ _ _ hx =>
    (h.small hx.1).le.trans ((show (0.26 : ℝ) ≤ 1 from by norm_num).trans hr)
  exact clean hu h.pos (fun _ _ hv => (ll.linF (Match.refl _) hv).eqOn)

lemma sol_large {g R} {u : ℕ → TenF} (hr : 1 ≤ R)
    (hu : Clean ((OP).linF g) R s.L u) (n) (x) (hx : x ∈ strip s.L) :
    (OP).linF g (u n) x = 0 := by
  rcases le_or_gt (rad x) R with h' | h'
  · exact hu.sol n x ⟨hx, h'⟩
  rw [h.lin_bare _ _ (by linarith only [h', hr])]
  refine lin_zero h.pos ((hu.reg n x hx).lower (by decide)) hx ?_ _ _
  filter_upwards [self_mem_nhdsWithin, (continuous_rad.continuousAt.eventually
    (lt_mem_nhds h')).filter_mono nhdsWithin_le_nhds]
  exact hu.zero n

public lemma dies_old {g g'} (hg : COn 2 g (tube 1)) (hg' : COn 2 g' (tube 1))
    (he : EqOn g g' (tube 1)) :
    Dies ((OP).linF g) 30 .supp (ball 1) 0 s.L ↔
    Dies ((OLD).linF g') 30 .supp (ball 1) 0 s.L := by
  have aux {P Q : TenF → TenF} (hq : ∀ u, EqOn (P u) (Q u) (tube 1))
      (hp : Dies P 30 .supp (ball 1) 0 s.L) : Dies Q 30 .supp (ball 1) 0 s.L :=
    fun u hu => hp u { hu with sol := fun n =>
      { hu.sol n with solves := fun x hx => (hq _ hx.2).trans ((hu.sol n).solves x hx) } }
  exact ⟨aux (h.lin_old hg hg' he), aux (fun _ => (h.lin_old hg hg' he _).symm)⟩

/-- The supported stability restricts to the original cylinder. -/
public lemma dies_restrict {g R} (hr : 1 ≤ R)
    (hd : Dies ((OP).linF g) 30 .supp (ball R) 0 s.L) :
    Dies ((OP).linF g) 30 .supp (ball 1) 0 s.L := by
  intro u hu x hx
  obtain ⟨v, hv, he⟩ := h.clean_op le_rfl hu
  have hh : ClassicalChain ((OP).linF g) 30 .supp (ball R) 0 s.L v := by
    refine ⟨fun n => ⟨fun _ hy => hv.reg n _ hy.1, ?_, ?_⟩,
      fun n y _ => hv.seam n y, fun n y _ => hv.vel n y⟩
    · exact fun _ y hy => hv.zero n y hy.1 (hr.trans_lt (not_le.mp hy.2))
    · exact fun y hy => h.sol_large le_rfl hv n y hy.1
  exact (hd v hh x ⟨hx.1, (show rad x ≤ 1 from hx.2).trans hr⟩).congr fun n => he n hx.1

variable [c.Ready]

lemma frozen_reg : ((OP).freeze GM).RegOn GM (tube r.B) := by
  obtain ⟨_, hs⟩ := (Contact.cap h.cap h.pos).seamed
  refine ⟨fun _ hx => h.g_temporal hx, h.g_reg.lower (by budget c []),
    (h.aux_reg GM).lower le_top, ?_, (hs.f_reg h.settingsReg _).lower le_top⟩
  rw [h.settingsPer.rep_lam]
  exact fun _ _ => CAt.const 0

/-- Base-cylinder supported stability transfers to any enlargement
(strictly shy of the final buffer). -/
public lemma dies {R} (hr : 1 ≤ R) (hb : R < r.B) :
    Dies ((OP).linF GM) 30 .supp (ball R) 0 s.L := by
  have hg : COn 2 GM (tube 1) :=
    fun _ hy => (h.g_reg _ (h.tube_sub hy)).lower (by budget c [])
  have hd := (h.dies_old hg
    ((h.bg.geometry.metric _).lower (by budget c [])) h.g_old).mpr h.bg.outer
  intro u hu x hx
  obtain ⟨v, hv, he⟩ := h.clean_op hr hu
  obtain ⟨q, hq, ht⟩ := h.tilted
  have hevent := chain_escape hv h.pos hq hb GM (fun n => by
    refine (h.frozen_reg.mono (fun _ hy => hy.2.2)).lin_hom
      (fun _ hy => (hv.reg n _ hy.1).lower (by decide)) ?_
    intro y hy
    rw [← h.lin_bare _ _ hy.2.1, h.sol_large hr hv n _ hy.1])
    (fun y hy => ht y ⟨hy.2.2, hy.2.1⟩)
  suffices Tendsto (v · x) atTop (𝓝 0) from this.congr (fun n => he n hx.1)
  rcases lt_or_ge 1 (rad x) with hr' | hr'
  · exact tendsto_const_nhds.congr' (hevent.mono fun n hn =>
      (hn x hx.1 (lt_trans (by norm_num) hr')).symm)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let v' (n : ℕ) := v (n+N)
  refine (tendsto_add_atTop_iff_nat N).mp (hd v' ?_ x ⟨hx.1, hr'⟩)
  refine ⟨fun n => ⟨fun y hy => hv.reg _ _ hy.1, ?_,
    fun y hy => h.sol_large hr hv _ _ hy.1⟩,
    fun n y _ => ?_, fun n y _ => ?_⟩
  · intro _ y hy
    exact hN (n+N) (by omega) y hy.1
      (lt_trans (by norm_num) (show (1:ℝ) < rad y from not_le.mp hy.2))
  · unfold v'
    rw [hv.seam, add_right_comm n N 1]
  · unfold v'
    rw [hv.vel, add_right_comm n N 1]

end Rim.Atlas

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
