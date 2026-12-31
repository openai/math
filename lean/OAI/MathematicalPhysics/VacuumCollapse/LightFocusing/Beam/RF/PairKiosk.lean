module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairPrism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAdmissible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Packed covariance calculus

## Marking and diagonal rules for rapid pairs

We instantiate the `Rf.Venue` contract. Use:

* the **core** disk radius for operators that need to commute
  with markers (marker coherence through radius `reach`);
* the wide radius to allow unpackings.

Even at the wide radius rapid operators have the desired smooth
diagonal. This is by sandwiching to cut out off-diagonal transfers.

We set up the corresponding sheet for valid systems.

## Local principal symbol

The same calculation serves for

* packing noise for the initial data,
* reading the local spectrum for optical statistics,
* mean stress.

The central object is
`glue p χ ∘ Q ∘ glue χ r`,
for a rapid quantization Q with compatible principal symbol q.
Here χ is the packing cutoff and p,r other masks (possibly just χ).
As viewed through spatial windows excluding off-diagonal jumps,
this has principal symbol p·r·q. We set up `Shows`, the corresponding
bookkeeping (stable under composition with operators having *global*
principal symbols), and prove the calculation in `sample`.

Also a few rules for perturbations and for exact identities, in
particular annihilating symbols zero where χ ≠ 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Stat.Freq (N)

variable {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]

namespace PairPacking
open SmoothBranching.Stat.Rf.Streak

/-! ## Spatial localization -/

variable {a b : V 3 → ℝ}

/-- Regular scalar window. -/
public structure Tint (a : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ a
  per : TPer a

/-- Spatial windows for which no jumping transfer is visible. -/
public def Split (Y : Mfd 3) [Pack Y] (a b : V 3 → ℝ) : Prop :=
  ∀ ⦃i j : Disk Y⦄ ⦃x⦄, Overlap i j Rad.wide x →
    x ∈ tsupport a → Pack.move i j x ∈ tsupport b → i = j

public theorem Tint.lead [DecidableEq I] (h : Tint a) :
    Leading sharp 0 (byField (I := I) a) (fun z => (a z.1 : ℂ) • 1) :=
  leading_byField h.cd h.per

public theorem Tint.mul (ha : Tint a) (hb : Tint b) : Tint (a*b) :=
  ⟨ha.cd.mul hb.cd, fun x k => congrArg₂ (·*·) (ha.per x k) (hb.per x k)⟩

theorem Tint.ink [FIO.API] (ha : Tint a) :
    InkOp (paint Y .wide) sharp 0 (byField (I := I) a) := by
  classical
  exact .of_std ha.lead.std

public theorem Split.disk {p q : PM Y}
    (hp : PMask 1 p) (hq : PMask 1 q) (k : Disk Y) :
    Split Y (p k) (q k) := by
  intro i j x h ha hb
  have e := Rad.wide.lt_one.le
  exact (orbit_unique_of_le e le_rfl h.1 (hp.supp k ha)).trans
    (orbit_unique_of_le e le_rfl h.2 (hq.supp k hb)).symm

public theorem Split.zero (Y : Mfd 3) [Pack Y] : Split Y 0 0 := by
  intro _ _ _ _ h
  simp at h

variable {m n : ℝ} {T : Hy (FOp 3 I J)}

theorem Split.sandwich [FIO.API]
    (hs : Split Y a b) (ht : FIO Y .wide sharp m T) (ha : Tint a) (hb : Tint b) :
    StdOp sharp m (byField a ∘ₗ T ∘ₗ byField b) := by
  simpa only [zero_add, add_zero] using (ht.sandwich (zone_byField ha.cd ha.per)
    (zone_byField hb.cd hb.per) fun i j hne => .of_forall fun z ho hx hy =>
      hne (hs ho.rev hy (by rw [Pack.move_inv]; exact hx))).std

/-! ## Diagonal -/

theorem byField_marker (a : V 3 → ℝ) :
    byField (I := I) a = marker (analyze (fun x => (a x : ℂ))) := by
  classical
  rw [byField_eq, marker_analyze]

theorem field_one : byField (I := I) 1 = LinearMap.id := by
  rw [byField_marker, show (fun x : V 3 => ((1: V 3 → ℝ) x : ℂ)) = osc 0 by ext; simp, analyze_osc]
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [marker_unit_apply, LinearMap.id_apply]
  simp [Streak.move]

theorem byField_join (Y : Mfd 3) [Pack Y] (p : PM Y) :
    byField (I := I) (1 - joined p) + ∑ i, byField (p i) = LinearMap.id := by
  classical
  have e : byField (I := I) (1 - joined p) + ∑ i, byField (p i) = byField 1 := by
    simp only [byField_eq, ← map_sum, ← map_add]
    congr 1
    funext x
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, joined, ← Finset.sum_smul,
      Complex.ofReal_sub, Complex.ofReal_sum, sub_smul, sub_add_cancel]
  rw [e, field_one]

theorem Tint.comp (ha : Tint a) (hb : Tint b) {x : FSeq 3 I} {s} (hx : Fits (vsob s) x) :
    byField a (byField b x) = byField (a*b) x := by
  refine eq_of_cont ((byField_maps ha.cd ha.per s).comp (byField_maps hb.cd hb.per s))
    (byField_maps (ha.mul hb).cd (ha.mul hb).per s) hx fun f hc _ => ?_
  rw [LinearMap.comp_apply, byField_vanalyze' hb.cd.continuous hc,
    byField_vanalyze' ha.cd.continuous (hb.cd.continuous.smul hc),
    byField_vanalyze' (ha.mul hb).cd.continuous hc, mul_smul]

section

variable [Freq] [QTAPI] [FIO.API]
local notation "P" => paint Y Rad.wide

theorem diag_summable (h : RapidInk P m T) : Ev (Summable (toPair T)) :=
  (Weighs.pair (a := .strong) h.cost).summable

/-- A multiplication passes from right to left on the normalized
spatial diagonal. -/
theorem cycle (h : RapidInk P m T) (ha : Tint a) :
    Ev (pairDiag N (toPair (T ∘ₗ byField a)) = pairDiag N (toPair (byField a ∘ₗ T))) := by
  have g : Summable (analyze (fun x => (a x : ℂ))) :=
    summable_analyze (fun x k => by rw [ha.per x k]) (k := 2)
      ((Complex.ofRealCLM.contDiff.comp ha.cd).of_le (WithTop.coe_le_coe.mpr le_top)) (by norm_num)
  filter_upwards [diag_summable h, diag_summable (h.left ha.ink),
    ev_toPair_right h.ink.ord (ha.ink (Y := Y)).ord (.of_forall (byField_real _))] with _ s l r
  have e : toPair (T ∘ₗ byField a) = toPair (T ∘ₗ adj (byField a)) := by
    funext k
    simp only [toPair_apply, mat, LinearMap.comp_apply,
      adj_byField ha.cd ha.per (ball_unit (vsob 0) _).fits]
  rw [e, r]
  simp only [toPair_comp, byField_marker] at l ⊢
  rw [pairDiag_marker_right s g, pairDiag_marker_left s g l]

theorem left_diag (h : RapidInk P m T) (ha : Tint a) (hb : Tint b)
    (hs : Split Y a b) (he : b*a = a)
    (g : RapidInk P n (byField a ∘ₗ T ∘ₗ byField b)) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N (toPair (byField a ∘ₗ T))) (N ^ n) := by
  have p : RapidInk .std n (byField a ∘ₗ T ∘ₗ byField b) := by
    intro d
    have e := hs.sandwich (h d) ha hb
    simp only [LinearMap.smul_comp, LinearMap.comp_smul] at e
    exact FIO.to_std (g d) e
  refine (Venue.std.diag p.pearl s).congr ?_
  filter_upwards [cycle (h.left ha.ink) hb, (h.maps 0 0).maps] with _ c ht
  rw [← LinearMap.comp_assoc, c]
  congr 1
  funext k
  rw [toPair_apply, toPair_apply, mat, mat, LinearMap.comp_apply, LinearMap.comp_apply,
    hb.comp ha (ht.ap (ball_unit _ _).fits), he]

/-- Diagonal Sobolev bound from localized orders.
Partition the torus by (large-disk) pads and their complement.
For each piece a use a companion b, one on that piece: the
diagonal sees aT and aTb as identical, so we can reap any
gain that holds for all split localizations. -/
theorem diag (h : RapidInk P m T)
    (g : ∀ {a b}, Tint a → Tint b → Split Y a b →
      RapidInk P n (byField a ∘ₗ T ∘ₗ byField b)) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N (toPair T)) (N ^ n) := by
  let p := pad Y Rad.wide Rad.buffer
  have hp : PMask Rad.buffer p := pmask_pad Y Rad.wide_lt_buffer Rad.buffer.lt_one.le
  have hmain {a b} (ha : Tint a) (hb : Tint b) (hs : Split Y a b) (he : b*a = a) :=
    left_diag h ha hb hs he (g ha hb hs) s
  have ht : Tint (1 - joined p) :=
    ⟨contDiff_const.sub hp.joined_cd, fun x k => by simp [hp.joined_per x k]⟩
  have hs : Split Y (1 - joined p) 1 := by
    intro i j x ho hx
    exfalso
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    exact (Filter.eventually_mem_set.mpr ((orbit_open _ _).mem_nhds ho.1)).mono fun y hy =>
      sub_eq_zero.mpr (joined_pad_eq Rad.wide_lt_buffer Rad.buffer.lt_one.le hy).symm
  have he := hmain ht ⟨contDiff_const, fun _ _ => rfl⟩ hs (one_mul _)
  have hd (i) :
      OBall sharp (vsob s) (pairDiag N (toPair (byField (p i) ∘ₗ T))) (N ^ n) := by
    have hq := pmask_pad Y Rad.buffer.lt_one le_rfl
    refine hmain ⟨hp.cd i, hp.per i⟩ ⟨hq.cd i, hq.per i⟩
      (.disk (hp.mono Rad.buffer.lt_one.le) hq i) ?_
    funext x
    rw [Pi.mul_apply]
    by_cases h : p i x = 0
    · rw [h, mul_zero]
    · rw [pad_eq Rad.buffer.lt_one le_rfl (hp.mem h), one_mul]
  refine (he.add (.sum (t := Finset.univ) fun i _ => hd i)).congr (.of_forall ?_)
  intro
  simp only [← map_sum, ← map_add]
  refine congrArg (pairDiag N) (congrArg toPair (LinearMap.ext fun x => ?_))
  simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.id_apply] using DFunLike.congr_fun (byField_join Y p) (T x)

public theorem diag_pearl {Z : Hy (FPair I J)} (h : Pearl P m Z) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N Z) (N ^ m) := by
  obtain ⟨_, ht, he⟩ := h
  refine (diag ht ?_ s).congr (he.mono (congrArg _))
  exact fun ha hb _ => ((ht.right hb.ink).left ha.ink).cong_order (by simp)

end

/-! ## Pulling through narrow operators -/

public def Coherent (Y : Mfd 3) [Pack Y] (f : Arr (Λ 3)) : Prop :=
  ∀ ⦃i j : Disk Y⦄ ⦃x⦄, Overlap i j Rad.reach x →
    synth f (Pack.move i j x) = synth f x

theorem Tint.synth (ha : Tint a) {u : FSeq 3 I} (hu : Fits (vsob 2) u) (x) :
    vsynth (byField a u) x = a x • vsynth u x := by
  have g := ha.cd.continuous.smul (continuous_vsynth (summable_two hu))
  have h := byField_vanalyze' ha.cd.continuous (continuous_vsynth (summable_two hu))
  rw [exact₂ hu] at h
  rw [h, vsynth_vanalyze _ g]
  · rfl
  · rw [← h]
    exact summable_two ((byField_maps ha.cd ha.per _).ap hu)
  · exact fun x k => congrArg₂ (· • ·) (ha.per x k) (tper_vsynth u x k)

variable [DeliveryAPI] {p : PM Y}

theorem via_comm {f : Arr (Λ 3)}
    (hp : PMask Rad.reach p) (hf : Fits (sob 2) f) (hc : Coherent Y f)
    (i j) {u : FSeq 3 I} (hu : Fits (vsob 2) u) :
    FIO.via p i j (marker f u) = marker f (FIO.via p i j u) := by
  have t k : Tint (p k) := ⟨hp.cd k, hp.per k⟩
  have g k := byField_maps (I := I) (t k).cd (t k).per 2
  have d := deliver_maps (I := I) i j 2
  have v := (g i).comp (d.comp (g j))
  have e {u : FSeq 3 I} (h : Fits (vsob 2) u) (x) :
      vsynth (FIO.via p i j u) x =
        p i x • p j (Pack.move i j x) • vsynth u (Pack.move i j x) := by
    rw [FIO.via, LinearMap.comp_apply, LinearMap.comp_apply,
      (t i).synth (d.ap ((g j).ap h)), vsynth_deliver _ _ ((g j).ap h),
      Function.comp_apply, (t j).synth h]
  have hm := fits_marker hf hu
  change Maps _ _ (FIO.via p i j) at v
  rw [← exact₂ (v.ap hm), ← exact₂ (fits_marker hf (v.ap hu))]
  refine congrArg _ (funext fun x => ?_)
  rw [e hm, synth_marker hf hu, synth_marker hf (v.ap hu), e hu,
    smul_comm (synth f x), smul_comm (synth f x)]
  by_cases a : p i x = 0
  · simp [a]
  by_cases b : p j (Pack.move i j x) = 0
  · simp [b]
  rw [hc ⟨hp.mem a, hp.mem b⟩]

variable [Freq] [FIO.API] [QTAPI]
  {f : Hy (Arr (Λ 3))} {C : Hy ℝ} (a : Tier)

omit [QTAPI] in
theorem strike_via (hp : PMask Rad.reach p) (hf : Thin (a.s+1) f C)
    (hc : Ev (Coherent Y f)) (i j) (D : Hy ℝ) :
    Acts a (strike (FIO.via (I := I) p i j) f) D := by
  have r := (acts_ord (FIO.of_via (I := I) hp i j).ord).reg
  refine Carries.acts ⟨(r.comp hf.reg).sub (hf.reg.comp r), fun d =>
    ⟨0, Charge.zero.congr ?_⟩⟩
  filter_upwards [hf.fits 2, hc] with _ hf hc
  funext k
  rw [strike, toPair_apply, mat, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, via_comm hp hf hc _ _ (ball_unit ..).fits, sub_self]
  rfl

/-- Narrow operators. Decompose into a standard part and
transfers of standard parts. Use the standard gain, and then
through a transfer a coherent marker strikes with zero cost
(the marker commutes exactly on regular tests). -/
public theorem pull (h : FIO Y .core sharp m T) (hf : Thin (a.s+1) f C)
    (hc : Ev (Coherent Y f)) :
    Acts a (strike T f) (N ^ (m-1) * C) := by
  let p := pad Y Rad.core Rad.reach
  have hpad := pad_spec Y Rad.core_lt_reach Rad.reach.lt_one.le
  have hp : PMask Rad.reach p := hpad.1
  have hp' := hp.mono Rad.reach.lt_one.le
  have g := (hf.strike_std (h.trunk_std hp' hpad.2) a.sob).acts (a := a)
  have b (i j) :
      Acts a (strike (FIO.via p i j ∘ₗ FIO.branch p i j T) f) (N ^ (m-1) * C) := by
    have t := (h.branch_zone hp' i j).std
    have y := (acts_ord (FIO.of_via hp i j).ord).comp
      ((hf.strike_std t a.sob).acts (a := a)) .left
    have z := (strike_via a hp hf hc i j (N⁻¹ * C)).comp (acts_ord t.ord) .right
    simp only [strike, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
      Real.rpow_zero, one_mul] at y z ⊢
    exact y.sub_trans (z.trans (by fgrow [Freq.huge.pos]))
  refine (g.add (Acts.sum (r := Finset.univ) fun i _ =>
    Acts.sum (r := Finset.univ) fun j _ => b i j)).congr (.of_forall ?_)
  intro
  conv => rhs; rw [FIO.decompose p T]
  refine LinearMap.ext fun x => ?_
  simp only [strike, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_add, map_sum, Finset.sum_sub_distrib, add_sub_add_comm]

end PairPacking

/-! ## The venue and sheet -/

section
open PairPacking

variable [FIO.API]

public instance {r : Rad} : (paint Y r).Mirror where
  adj := FIO.adj

variable [DeliveryAPI]

public abbrev venue (Y : Mfd 3) [Pack Y] : Venue where
  narrow := paint Y .core
  wide := paint Y .wide
  coherent f := Ev (Coherent Y f)
  narrowLaw := inferInstance
  wideLaw := inferInstance
  mirror := inferInstance
  widen h := FIO.mono_rad h Rad.core_lt_wide.le
  diag h := diag_pearl h
  pull := PairPacking.pull

variable {X : Indices}

@[expose] public def StageSetup.sheet (p : StageSetup Y I X) :
    PairSheet I X (dup X) :=
  ⟨p.sys, p.base, p.sys.L, p.free, rfl, p.H, p.rawQ, p.rawT⟩

public theorem Valid.sheet [QTAPI] [Freq] {p : StageSetup Y I X} (h : Valid p) :
    PairSheet.Valid (venue Y) p.sheet where
  base := h.coat_base
  L := h.coat.L
  U := h.free
  coh t x k := Freq.huge.one_lt.mono fun hn _ _ _ ho =>
    congrFun (h.L_sync t (((capped_lpLow hn.le x).finSupp (finite_cap _)).fits _) ho) k

end

namespace PairPacking

variable {K L : Type} [Fintype K] [Fintype L]
variable {F : PBun Y I} {p r : PM Y}
variable {a b : V 3 → ℝ} {m n : ℝ}

local notation "P" => paint Y Rad.wide
local notation "Op" => FIO Y Rad.wide sharp
local notation "Top" => FTop Y Rad.wide sharp
local notation "χ" => pcut Y

/-! ## Local principal symbols -/

structure Vis (Y : Mfd 3) [Pack Y] (a b : V 3 → ℝ) (m : ℝ)
    (T : Hy (FOp 3 I J)) (q : Hy (MSym 3 I J)) : Prop where
  fio : FIO Y .wide sharp m T
  sym : Symb sharp 1 0 m q
  window (ha : Tint a) (hb : Tint b) :
    FTop Y .wide sharp m (byField a ∘ₗ T ∘ₗ byField b)
      (fun z => (a z.1 * b z.1) • q z)

variable {T U : Hy (FOp 3 I J)} {q q' : Hy (MSym 3 I J)}
  [FIO.API]

theorem Tint.top [DecidableEq I] (ha : Tint a) :
    Top 0 (byField (I := I) a) (fun z => a z.1 • 1) :=
  (Lead.of_leading ha.lead).congr_sym (.of_forall (by intros; simp only [Complex.coe_smul]))

theorem Tint.comm [QTAPI] (ha : Tint a) (h : Top m T q) :
    Op (m-1) (byField a ∘ₗ T - T ∘ₗ byField a) := by
  classical
  exact (h.comm ha.lead ha.lead).cong_order (by abel)

namespace Vis

theorem perturb (h : Vis Y a b m T q) (e : Op (m-1) (U-T)) :
    Vis Y a b m U q :=
  ⟨h.fio.of_sub (e.mono_order (sub_le_self _ zero_le_one)), h.sym, fun ha hb => by
    refine (h.window ha hb).perturb ?_
    simpa only [LinearMap.sub_comp, LinearMap.comp_sub, add_zero, zero_add] using
      (FIO.comp ha.ink (e.comp hb.ink))⟩

theorem congr_sym (h : Vis Y a b m T q) (e : Ev (q = q')) :
    Vis Y a b m T q' :=
  ⟨h.fio, h.sym.congr e, fun ha hb => (h.window ha hb).congr_sym
    (e.mono fun e => by rw [e])⟩

variable [QTAPI]

theorem full (h : Top m T q) :
    Vis Y a b m T q := by
  classical
  refine ⟨h.fio, h.sym, fun ha hb => ?_⟩
  simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, mul_comm, add_zero, zero_add] using ha.top.comp (h.comp hb.top)

theorem left (h : Vis Y a b m T q)
    {S : Hy (FOp 3 J K)} {v} (g : Top n S v) :
    Vis Y a b (n+m) (S ∘ₗ T) (fun z => v z * q z) :=
  ⟨g.fio.comp h.fio, g.sym.mat_mul h.sym, fun ha hb => by
    have f := g.comp (h.window ha hb)
    simp only [Matrix.mul_smul] at f
    refine f.perturb ?_
    have e := (ha.comm g).comp (h.fio.comp hb.ink)
    simpa only [LinearMap.sub_comp, LinearMap.comp_assoc] using
      (e.cong_order (show _ = n+m-1 by abel))⟩

theorem right (h : Vis Y a b m T q)
    {S : Hy (FOp 3 K I)} {v} (g : Top n S v) :
    Vis Y a b (m+n) (T ∘ₗ S) (fun z => q z * v z) :=
  ⟨h.fio.comp g.fio, h.sym.mat_mul g.sym, fun ha hb => by
    have f := (h.window ha hb).comp g
    simp only [Matrix.smul_mul] at f
    refine f.perturb ?_
    have e := FIO.comp ha.ink (h.fio.comp (hb.comm g).sub_symm)
    simpa only [LinearMap.comp_sub, LinearMap.comp_assoc] using
      (e.cong_order (show _ = m+n-1 by abel))⟩

end Vis

omit [FIO.API] in
theorem tint_one : Tint 1 :=
  ⟨contDiff_const, fun _ _ => rfl⟩

omit [FIO.API] in
public theorem tint_joined (hp : PMask Rad.wide p) : Tint (joined p) :=
  ⟨hp.joined_cd, hp.joined_per⟩

@[expose] public def Separated (p r : PM Y) (a b : V 3 → ℝ) : Prop :=
  ∀ i j x, p i x ≠ 0 → r j (Pack.move i j x) ≠ 0 →
    a x ≠ 0 → b (Pack.move i j x) ≠ 0 → i = j

omit [FIO.API] in
public theorem Split.sep (h : Split Y a b) (hp : PMask Rad.wide p) (hr : PMask Rad.wide r) :
    Separated p r a b :=
  fun _ _ _ hx hy ha hb => h ⟨hp.mem hx, hr.mem hy⟩ (subset_closure ha) (subset_closure hb)

omit [FIO.API] in
theorem wide_ok (hp : PMask Rad.wide p) : PMask 0.9 p :=
  hp.mono Rad.wide_ok

theorem Vis.glue [DeliveryAPI] [DecidableEq I] (F : PBun Y I)
    (hp : PMask Rad.wide p) (hr : PMask Rad.wide r)
    (hs : Separated p r a b) :
    Vis Y a b 0 (F.glue p r) (fun z => (joined p z.1 * joined r z.1) • 1) := by
  have h := tint_joined hp
  have k := tint_joined hr
  refine ⟨.glue F hp hr, ((h.mul k).top (Y := Y)).sym, fun ha hb => ?_⟩
  refine ((((ha.mul h).mul k).mul hb).top.congr_fits (fun _ => .of_forall fun _ hx =>
    (F.glue_localized (wide_ok hp) (wide_ok hr) ha.cd ha.per hb.cd hb.per hs hx).symm)).congr_sym
      (.of_forall ?_)
  intro; funext z
  simp only [Pi.mul_apply, smul_smul]
  congr 1
  ring

/-! ## Rapid versions -/

variable [Freq]

/-- The packed spectrum as seen through a pair of windows. -/
public def Shows (Y : Mfd 3) [Pack Y] (a b : V 3 → ℝ) (m : ℝ)
    (T : Hy (FOp 3 I J)) (q : Hy (MSym 3 I J)) : Prop :=
  ∀ d : ℝ, Vis Y a b (m+d) ((N^d:ℝ) • T) ((N^d:ℝ) • q)

namespace Shows

variable (h : Shows Y a b m T q)
include h

omit [FIO.API] in
theorem ink : RapidInk P m T := fun d => (h d).fio

omit [FIO.API] in
public theorem rapid : RapidSym m q := fun d => (h d).sym

public theorem congr_sym (e : Ev (q = q')) : Shows Y a b m T q' :=
  fun d => (h d).congr_sym (e.mono fun g => by beta_reduce; rw [g])

public theorem perturb (e : RapidInk P (m-1) (U-T)) : Shows Y a b m U q :=
  fun d => (h d).perturb (by
    simpa only [sub_add_eq_add_sub, smul_sub] using (e d))

public theorem error (ha : Tint a) (hb : Tint b) :
    RapidInk P (m-1) ((byField a ∘ₗ T ∘ₗ byField b) -
      qt 0 (fun z => (a z.1 * b z.1) • q z)) := by
  intro d
  have f := (h d).window ha hb
  simp only [LinearMap.smul_comp, LinearMap.comp_smul] at f
  simp only [smul_sub, ← LinearMap.map_smul_of_tower, sub_add_eq_add_sub]
  exact (f.congr_sym (.of_forall fun [_] => funext fun z => by
    simp only [Pi.smul_apply]; exact smul_comm ..)).sub_qt

variable [QTAPI]

public theorem left {S : Hy (FOp 3 J K)} {v} (g : Top n S v) :
    Shows Y a b (n+m) (S ∘ₗ T) (fun z => v z * q z) := by
  intro d
  rw [add_assoc]
  simp only [← LinearMap.comp_smul]
  exact ((h d).left g).congr_sym (.of_forall fun [_] => funext fun z => by
    simp only [Pi.smul_apply, Matrix.mul_smul])

public theorem right {S : Hy (FOp 3 K I)} {v} (g : Top n S v) :
    Shows Y a b (m+n) (T ∘ₗ S) (fun z => q z * v z) := by
  intro d
  rw [add_right_comm]
  simp only [← LinearMap.smul_comp]
  exact ((h d).right g).congr_sym (.of_forall fun [_] => funext fun z => by
    simp only [Pi.smul_apply, Matrix.smul_mul])

omit h

public theorem exact (hr : RapidSym m q) :
    Shows Y a b m (qt 0 q) q :=
  fun d => by
    simpa only [LinearMap.map_smul_of_tower] using
      Vis.full (Y := Y) (a := a) (b := b) (.of_qt (hr d))

omit [QTAPI] in
public theorem global_error (h : Shows Y 1 1 m T q) :
    RapidInk P (m-1) (T - qt 0 q) := by
  simpa [field_one] using h.error tint_one tint_one

public theorem diagonal
    (h : ∀ a b, Split Y a b → Shows Y a b m T q) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N (toPair (T - qt 0 q))) (N^(m-1)) := by
  have g := h _ _ (Split.zero Y)
  refine diag (g.ink.sub g.rapid.ink) (fun ha hb hs => ?_) s
  simp only [LinearMap.sub_comp, LinearMap.comp_sub]
  exact ((h _ _ hs).error ha hb).sub_trans ((Shows.exact g.rapid).error ha hb).sub_symm

end Shows

/-! ## The packed sample -/

public structure Intrinsic (F : PBun Y I) (q : Hy (MSym 3 I I)) : Prop where
  rapid : RapidSym 0 q
  sync : Ev (Synced Rad.wide F F q)

namespace Intrinsic

variable {q : Hy (MSym 3 I I)}

public theorem commute (h : Intrinsic F q) (hp : PMask Rad.wide p) (hr : PMask Rad.wide r) :
    RapidInk P (-1) ((qt 0 q ∘ₗ F.glue p r) - (F.glue p r ∘ₗ qt 0 q)) := by
  intro d
  have g : SyncedHigh Rad.wide sharp F F ((N^d:ℝ) • q) := by
    intro i j z hz ho
    filter_upwards [h.sync, ho, ne_zero_of_high hz] with _ hs ho hn
    rw [Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, hs ho hn]
  have e := (Lead.of_qt (h.rapid d)).comm_glue g hp hr
  simp only [LinearMap.map_smul_of_tower, LinearMap.smul_comp, LinearMap.comp_smul] at e
  simp only [smul_sub]
  exact e.cong_order (by abel)

variable [QTAPI] [DeliveryAPI]

/-- Pack the symbol between arbitrary masks. Taking both masks
to be χ gives the principal symbol χ² q when viewed through
a split pair. We use the flexibility in the stress calculation:
there the product of the two masks is only χ, as one of the
inputs to the quadratic has been unpacked. -/
public theorem sample (h : Intrinsic F q) (hp : PMask Rad.wide p) (hr : PMask Rad.wide r)
    (hs : Separated p r a b) :
    Shows Y a b 0 (F.glue p χ ∘ₗ qt 0 q ∘ₗ F.glue χ r)
      (fun z => (joined p z.1 * joined r z.1) • q z) := by
  have g := pmask_pcut_wide Y
  have e : Op (-1) ((F.glue p χ ∘ₗ F.glue χ r) - F.glue p r) :=
    .of_smoothing fun _ => .diff_fits fun _ => .of_forall fun _ hx =>
      F.glue_glue (wide_ok hp) (wide_ok hr) hx
  have c := (h.commute g hr).left (FIO.glue F hp g)
  have d := (h.rapid.ink (p := P)).left e
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc,
    add_zero, zero_add] at c d
  refine Shows.perturb ?_ ((c.sub_trans d).cong_order (zero_sub _).symm)
  classical
  intro k
  rw [← show 0+(0+k) = 0+k by simp]
  simp only [← LinearMap.comp_smul, ← LinearMap.map_smul_of_tower]
  exact ((Vis.glue F hp hr hs).right (.of_qt (h.rapid k))).congr_sym
    (.of_forall fun [_] => funext fun z => by
      rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul, Matrix.one_mul, smul_comm])

end Intrinsic

/-- Unclipped packed covariance. -/
public abbrev packed (F : PBun Y I) (q : MSym 3 I I) : FOp 3 I I :=
  F.proj ∘ₗ qt 0 q ∘ₗ F.proj

omit [FIO.API] [Freq] in
public theorem back_glue [DeliveryAPI] (F : PBun Y I)
    (hp : PMask Rad.wide p) (hr : PMask Rad.wide r) :
    Backs (F.glue p r) (F.glue r p) :=
  ⟨⟨_, F.glue_ord hp hr⟩,
    fun _ => .of_forall fun _ hx => F.adj_glue (wide_ok hp) (wide_ok hr) hx⟩

omit [FIO.API] [Freq] in
public theorem back [DeliveryAPI] (F : PBun Y I) : Backs F.proj F.proj :=
  back_glue F (pmask_pcut_wide Y) (pmask_pcut_wide Y)

omit [Freq] in
public theorem proj (F : PBun Y I) : InkOp P sharp 0 F.proj :=
  (FIO.proj F).mono_rad Rad.core_lt_wide.le

variable [QTAPI]

public theorem rapid_packed (F : PBun Y I) {q : Hy (MSym 3 I I)} (h : RapidSym 0 q) :
    RapidInk P 0 (packed F q) :=
  ((h.ink.right (proj F)).left (proj F)).cong_order (by simp)

/-! ## Stability, clipping -/

/-- Perturb two actions. -/
public theorem shake
    {A B : Hy (FOp 3 J K)} {C D : Hy (FOp 3 L I)}
    (h : RapidInk P 0 T)
    (ha : InkOp P sharp m A) (hd : InkOp P sharp n D)
    (hl : InkOp P sharp (m-1) (A-B))
    (hr : InkOp P sharp (n-1) (C-D)) :
    RapidInk P (m+n-1) ((A ∘ₗ T ∘ₗ C) - (B ∘ₗ T ∘ₗ D)) := by
  have e := (h.right hr).left ha
  have f := (h.right hd).left hl
  simp only [LinearMap.comp_sub, LinearMap.sub_comp] at e f
  exact (e.cong_order (by abel)).sub_trans (f.cong_order (by abel))

theorem of_pearl (h : Pearl P m (toPair T)) (g : OrdOp sharp n T) :
    RapidInk P m T := by
  obtain ⟨U, hu, he⟩ := h
  have e : Ev (mat U = mat T) := by
    filter_upwards [he] with _ he
    funext j i
    simpa only [toPair_apply, revFreq, neg_neg] using congrFun he (j, revFreq i)
  intro d
  refine FIO.congr_fits (hu d) fun s => ?_
  filter_upwards [hu.ink.ord.eq_of_mat g.byRows e s] with _ he
  intro x hx
  rw [LinearMap.smul_apply, LinearMap.smul_apply, he x hx]

open SmoothBranching.Stat.Rf.Hoist

section
variable {S : Hy (FOp 3 I I)}

public theorem clip (h : RapidInk P m S) :
    RapidInk P m (galCut N S) :=
  ((h.right .cap).left .cap).cong_order (by simp)

public theorem clip_err (h : RapidInk P m S) (l : ℝ) :
    RapidInk P l (galCut N S - S) := by
  refine of_pearl ?_ ((clip h).ink.ord.sub h.ink.ord)
  simpa only [galCut, map_sub, ← clipPair_toPair] using h.pearl.clip_err l

end

/-! ## Exact extinction -/

variable [DeliveryAPI]

omit [Freq] [QTAPI] [FIO.API] in
theorem extinguish {q : MSym 3 I I} (F : PBun Y I) (hc : Continuous q)
    (hp : ∀ y, TPer (fun x => q (x,y))) (hz : ∀ z, joined χ z.1 ≠ 0 → q z = 0) :
    toPair (F.proj ∘ₗ qt 0 q) = 0 := by
  suffices e : ∀ k i, F.proj (qt 0 q (unit (k,i))) = 0 by
    funext z
    rw [toPair_apply, mat, LinearMap.comp_apply, revFreq, e]
    rfl
  intro k i
  let f := fun x j => osc k x * q (x,freq k) j i
  have col : qt 0 q (unit (k,i)) = vanalyze f := by
    funext ⟨l,j⟩
    change mat (qt 0 q) (l,j) (k,i) = _
    rw [mat_qt, qtCenter_zero, vanalyze_apply, analyze_osc_mul]
    rfl
  have cf : Continuous f := continuous_pi fun j =>
    (continuous_osc k).mul ((hc.matrix_elem j i).comp (continuous_id.prodMk continuous_const))
  have pf : TPer f := fun x l => by
    funext j
    simp only [f, tper_osc k x l, hp _ x l]
  have g : ∀ j x, χ j x ≠ 0 → f x = 0 := by
    intro j x hx
    have h := pmask_pcut Y
    have le := Rad.core.lt_one.le
    funext i'
    unfold f
    rw [hz _ (by rw [h.joined_eq le (orbit_mono le (h.mem hx))]; exact hx)]
    simp only [Matrix.zero_apply, mul_zero, Pi.zero_apply]
  rw [col, F.proj_vanalyze cf pf, F.glueView_congr (g := 0) _ g,
    ← F.proj_vanalyze continuous_zero (fun _ _ => rfl), map_zero, map_zero]

public theorem packed_zero {q : Hy (MSym 3 I I)} (F : PBun Y I)
    (h : RapidSym 0 q) (hz : Ev (∀ z, joined χ z.1 ≠ 0 → q z = 0)) :
    Ev (toPair (packed F q) = 0) := by
  have e := (back F).toPair (h.ink.left (proj F)).ink.ord (.of_forall F.proj_real)
  filter_upwards [h.basic.cd (j := 0) le_top, h.per, hz, e] with _ hc hp hz e
  rw [packed, ← LinearMap.comp_assoc, e, extinguish F hc.continuous hp hz, map_zero]

end PairPacking

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
