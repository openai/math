module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Boulder

/-!
# Proof of oscillator-block Hessian structure (FanTheory)

Here we compress the field estimates obtained in Boulder onto the
local oscillator slots. Exact radius price classes are preserved on all
narrower slots, and beyond the narrowest class we have a negative form
with gap, a local matrix surrogate, and decay of the anti-linear response.
These give the modification and cutoff criteria for tracking. Together
with the exact field identities and the estimate on the orthogonal tail
this completes the fan block analysis, given the oscillator basis construction
(separate: FixtureTheory).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

/-!
## Exact oscillator radius localization

No leakage on narrower perches. We use coherent support on the ruling plane,
with the axial and flip symmetries.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}
variable [KGeom] [KSphCalc]

private theorem sees_seed {Z C : Zond} {c : Hel} (n : eye (fun z => seed Z z • c) C ≠ 0) :
    Price 0 (Z-C) := by
  have k : eye (seed Z) C ≠ 0 := by
    intro e
    apply n
    funext j
    rw [eye_apply]
    simp only [Pi.smul_apply,smul_eq_mul,mul_comm _ (c j)]
    change eye (c j • seed Z) C = 0
    rw [eye_smul, Pi.smul_apply,e,smul_zero]
  rw [eye_scalar,seed,softZ_kVac.kwin_weylShift_right softZ_kVac] at k
  simpa using ((band_kVac.kwin band_kVac).support _ (right_ne_zero_of_mul k)).sub_symm

theorem slim_order (hx : Bird s i x) (hy : Bird s j y) (hv : Bird s j v) (L) :
    Slim s i (afOrder L x y v) := by
  intro Z n
  rw [face] at n
  obtain ⟨c,h⟩ : ∃ c : Hel, kip c (eye (afOrder L x y v) Z) ≠ 0 := by
    by_contra! no
    exact n (kip_right_ext fun c => by rw [no,kip_zero_right])
  rw [← kip_conj_symm,← seed_lab,kip2_conj_symm] at h
  obtain ⟨C,g,p,d⟩ := quill_eye (L := L) hx hy ((soft_seed Z).smul_const c) hv
    (smul_ne_zero (pow_ne_zero _ plank_pos.ne') h)
  refine ⟨p.landed ((sees_seed g).mono (by karith [p_bounds.1])),d.landed ?_⟩
  rw [← (free_defect i).sub]
  exact (free_defect i).price ((sees_seed g).mono (neg_nonpos.mpr hx.lower))

theorem Fit.relax (hx : Fit s i k b x) (le : s ≤ t) : Fit t i k b x :=
  ⟨hx.tube.mono (by gcongr), hx.axial, hx.parity⟩

theorem Fit.rawFlip (hx : Fit s i k b x) : Fit s i k b (rflip x) := by
  rw [hx.flip]
  exact (hx.smul _).scale _

private theorem fit_add (hx : Fit s i k b x) (hy : Fit s i k b y) : Fit s i k b (x+y) where
  tube := hx.tube.add hy.tube
  parity := by rw [rf_add,hx.parity,hy.parity,smul_add]
  axial t := by
    change _ • (rspin _ x + rspin _ y) = _
    rw [smul_add,hx.axial,hy.axial]

private theorem fit_zero : Fit s i k b 0 :=
  ⟨Tube.zero, fun _ => smul_zero _,(smul_zero _).symm⟩

private theorem fit_sum {f : Fleet} (hf : ∀ j, Fit s i k b (f j)) :
    Fit s i k b (∑ j, f j) :=
  Finset.sum_induction f _ (fun _ _ => fit_add) fit_zero (fun j _ => hf j)

variable (lo : 0 ≤ s) (hi : s ≤ 0.95) (hk : GoodK k)
include lo hi hk

private theorem fit_order {k₁ k₂ k₃} (h₁ : GoodK k₁) (h₂ : GoodK k₂) (h₃ : GoodK k₃)
    {b₁ b₂ b₃} (hx : Fit s i k₁ b₁ x) (hy : Fit s j k₂ b₂ y) (hv : Fit s j k₃ b₃ v)
    (offset : k = k₁ + k₂ - k₃) (spin : shade b = shade b₁ * shade b₂ * shade b₃)
    (L) : Fit s i k b (afOrder L x y v) := by
  have a := hx.bird lo hi h₁
  have d := hy.bird lo hi h₂
  have c := hv.bird lo hi h₃
  have law := AFTheory.afOrder_laws
  refine FixtureTheory.fit_of_slim lo hi hk (law.ess a.nice d.nice c.soft _) ?_ ?_
    (slim_order a d c _)
  · intro t
    rw [← law.rspin a.soft d.soft c.soft,hx.spin,hy.spin,hv.spin,afOrder_smul_fst,
      afOrder_smul_snd,afOrder_smul_thd,KC.conj_phase]
    simp only [smul_smul, ← KC.phase_add]
    convert one_smul KC _ using 2
    rw [offset, ← KC.phase_zero]
    congr 1
    unfold freq
    ring
  · rw [rf, ← law.rflip a.soft d.soft c.soft,
      ← law.rspin hx.rawFlip.ess.1 hy.rawFlip.ess.1 hv.rawFlip.ess.1, ← rf, ← rf, ← rf,
      hx.parity,hy.parity,hv.parity,order_k1,order_k2,order_k3,smul_smul,smul_smul,spin]

private theorem fit_kin (hx : Fit s i k b x) (L) : Fit s i k b (kin L i x) := by
  rw [kin_eq,sub_eq_add_neg,←neg_smul]
  refine fit_add ?_ (hx.scale _)
  have n := (hx.bird lo hi hk).nice
  have even : (fun n => pot L (-n)) = pot L := by
    funext n; rw [pot,pot,PrimeLaws.pot.even]
  have ax (t) : (pot L ∘ KS2.rotate (KS3.az t)⁻¹) = pot L := by
    funext n; rw [Function.comp_apply,pot,pot,← KS3.az_neg,PrimeLaws.axial_pot]
  have sm := (reg_pot L).smoothZ
  constructor
  · rw [wind_eq]
    exact MomentTheory.dens_laws.act_tube (FixtureTheory.tuned lo hi i hk).row
      ((reg_pot L).ofK.weaken (by karith [lo])) hx.tube
  · intro t
    rw [← wind_spin sm n,ax,← map_smul,hx.axial]
  · rw [rf, ← wind_flip sm n,even,
      ← wind_spin sm (hx.rawFlip.bird lo hi hk).nice,ax,← rf,hx.parity]
    exact LinearMap.map_smul_of_tower ..

theorem fit_act {f : Fleet} (hf : ∀ i, Fit s i k b (f i)) (L i) :
    Fit s i k b (act L f i) := by
  have c j := (carrier j).relax lo
  unfold act
  refine (fit_add (fit_kin lo hi hk (hf i) _) (fit_sum fun j => fit_add
    (fit_order lo hi hk hk .zero .zero (hf i) (c j) (c j) ?_ ?_ _)
    (fit_order lo hi hk .zero hk .zero (c i) (hf j) (c j) ?_ ?_ _))).scale _
  all_goals simp [shade]

theorem fit_anti {f : Fleet} (hf : ∀ i, Fit s i (-k) b (f i)) (L i) :
    Fit s i k b (anti L f i) := by
  have c j := (carrier j).relax lo
  unfold anti
  refine (fit_sum fun j =>
    fit_order lo hi hk .zero .zero hk.neg (c i) (c j) (hf j) ?_ ?_ _).scale _
  all_goals simp [shade]

omit lo hi hk

open FixtureTheory Pins

variable {a : pins.V}

theorem sharp_slot (a : pins.V) (j) :
    ∃ j', sharp a j = conj (a j') ∧ sizeAt j = sizeAt j' ∧ tail j = tail j' := by
  obtain ⟨j',g,s,t⟩ := sharp_basis j
  refine ⟨_,?_,s,t⟩
  rw [← V.e_ip, ← V.e_ip, ← g, ← ip_sharp, sharp_sharp]

private theorem sharp_range (P : K → KC → Prop) :
    Supported (fun j => P (sizeAt j) (tail j)) (sharp a) ↔
    Supported (fun j => P (sizeAt j) (tail j)) a := by
  suffices ∀ (a : pins.V), Supported (fun j => P (sizeAt j) (tail j)) a →
      Supported (fun j => P (sizeAt j) (tail j)) (sharp a) from
    ⟨fun h => sharp_sharp a ▸ this _ h, this _⟩
  intro v h j n
  obtain ⟨j',g,s,t⟩ := sharp_slot v j
  rw [s,t]
  exact h j' fun e => n (by rw [g,e,map_zero])

theorem sharp_low : LowVec r (sharp a) ↔ LowVec r a := sharp_range (fun x _ => Price _ x)
theorem sharp_tall : TallVec r (sharp a) ↔ TallVec r a := sharp_range (fun x _ => Low _ x)
theorem sharp_core : Core (sharp a) ↔ Core a := by
  rw [Core.iff,Core.iff]; exact sharp_range (fun _ t => t ≠ 1)
theorem sharp_thin : Thin (sharp a) ↔ Thin a := sharp_range (fun x _ => Price _ x)

theorem top_low (a : pins.V) (le : 0.95 ≤ t) : LowVec t a :=
  fun j _ => (size_price j).mono (neg_le_neg le)

theorem core_low (h : Core a) : LowVec 0.94 a :=
  fun j n => core_size ((tail_bool j).resolve_right (Core.iff.mp h j n))

theorem thin_low : Thin a ↔ LowVec 0 a := by rw [LowVec,neg_zero]

theorem thin_core (h : Thin a) : Core a := by
  refine Core.iff.mpr fun j n t => ?_
  zprice [h j n,tail_low t]

include lo hi hk in
theorem fit_send (ha : LowVec s a) (L b i) : Fit s i k b (send L k b a i) :=
  fit_add (fit_act lo hi hk (emit_low lo hi hk b ha) L i)
    (fit_anti lo hi hk (emit_low lo hi hk.neg b (sharp_low.mpr ha)) L i)

include hk

theorem send_calm (L b a) : Quiet (send L k b a) :=
  fun i => (fit_send (by norm_num) le_rfl hk (top_low _ le_rfl) L b i).ess.1

include lo in
theorem low_H (lt : s < 0.95) (ha : LowVec s a) (L b) :
    LowVec s (H L k b a) ∧ emit k b (H L k b a) = send L k b a ∧
      echo k b (H L k b a) = send L (-k) b (sharp a) :=
  recv_low lo lt hk (fit_send lo lt.le hk ha _ _) (fit_send lo lt.le hk.neg (sharp_low.mpr ha) _ _)

theorem core_H (ha : Core a) (L b) :
    emit k b (H L k b a) = send L k b a ∧
      echo k b (H L k b a) = send L (-k) b (sharp a) :=
  (low_H (by norm_num) hk (by norm_num) (core_low ha) L b).2

end

/-!
## Compressions of the scalar responses to oscillator coordinates
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool}
variable [KGeom] [KSphCalc]

open FixtureTheory Pins
variable {v w : pins.V}

namespace Radio

abbrev Param := K × pins.V
abbrev U : Set Param := {p | GoodK p.1}

structure Ping (x : Param → Rad) : Prop where
  range (p) : p ∈ U → RadBand 20 (x p)
  lifts : LiftPacket x U

local notation "rate" => (100*20 : ℝ)

structure Pong (x : Param → Rad) : Prop where
  range (p) : p ∈ U → Band rate (x p)
  lifts : LiftPacket x U

variable {x y z : Param → Rad}

theorem Pong.add (hx : Pong x) (hy : Pong y) : Pong (fun p => x p + y p) :=
  ⟨fun _ h => (hx.range _ h).add (hy.range _ h), hx.lifts.add hy.lifts⟩

theorem Pong.sub (hx : Pong x) (hy : Pong y) : Pong (fun p => x p - y p) :=
  ⟨fun _ h => (hx.range _ h).sub (hy.range _ h), hx.lifts.sub hy.lifts⟩

theorem Pong.scale (hx : Pong x) (c : K) : Pong (fun p => c • x p) :=
  ⟨fun _ h => (hx.range _ h).const_smul c, (LiftsOn.const c).smul hx.lifts⟩

theorem pool {w : Side → Param → Rad} (hw : ∀ i, Pong (w i)) :
    Pong (fun p => ∑ i, w i p) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction w Pong (fun _ _ => Pong.add)
    ⟨fun _ _ => PhaseBand.zero,LiftsOn.const _⟩ (fun i _ => hw i)

theorem fixed {x} (h : RadBand 20 x) : Ping (fun _ => x) :=
  ⟨fun _ _ => h,h.band.lifts.comp (.snd .id) (fun _ _ => Set.mem_univ _)⟩

theorem Ping.band (hx : Ping x) (p) (h : p ∈ U) : Band 20 (x p) := (hx.range p h).band

theorem feather_rate {t : ℝ} {x : Rad} (hx : Band t x) (le : t ≤ rate) :
    Band rate x := hx.mono le le

theorem Ping.weaken (hx : Ping x) : Pong x :=
  ⟨fun _ h => feather_rate (hx.band _ h) (by norm_num), hx.lifts⟩

theorem ord (hx : Ping x) (hy : Ping y) (hz : Ping z) (L) :
    Pong (fun p => afOrder L (x p) (y p) (z p)) where
  range p h := AFTheory.afOrder_laws.band (by norm_num)
    (hx.range p h) (hy.range p h) (hz.band p h) L
  lifts := AFTheory.afOrder_laws.lifts hx.band hy.band hz.band (.const L)
    hx.lifts hy.lifts hz.lifts

theorem wide (hx : Ping x) (hy : Ping y) (hz : Ping z) (t) :
    Pong (fun p => wide_order (mon t) (x p) (y p) (z p)) where
  range p h := feather_rate ((DispatchTheory.wideLaws (mon_pos t)).band (by norm_num)
    (hx.band p h) (hy.band p h) (hz.band p h)) (by norm_num)
  lifts := (DispatchTheory.wideLaws (mon_pos t)).lifts hx.lifts hy.lifts hz.lifts hz.band

theorem kinetic (hx : Ping x) (L i) : Pong (fun p => kin L i (x p)) := by
  simp only [kin_eq]
  refine Pong.sub ⟨fun p h => feather_rate (wind_band (by norm_num)
    ((reg_pot L).weaken (by karith [p_bounds.2])) (hx.range p h)).band (by norm_num), ?_⟩
    (hx.weaken.scale _)
  exact ((lifts_factor (reg_pot L).liftsOn).comp (.snd .id) (by simp)).smul hx.lifts

def Broadcast (f : Param → Fleet) := ∀ i, Ping (fun p => f p i)

def Heard (f : Param → Fleet) := ∀ i, Pong (fun p => f p i)

variable {f g : Param → Fleet}

theorem Heard.quiet (hf : Heard f) (hk : GoodK k) (v) : Quiet (f (k,v)) :=
  fun i => ((hf i).range _ hk).softZ

theorem Heard.recv (hf : Heard f) (hg : Heard g) (b) :
    LiftsOn (fun p => Rotor.recv p.1 b (f p) (g p)) U :=
  recv_lifts (.fst .id) (fun _ h => h) b (fun i => (hf i).lifts) (fun i => (hg i).lifts)
    (fun _ h i => (hf i).range _ h) (fun _ h i => (hg i).range _ h)

theorem Broadcast.anti (hf : Broadcast f) (L) : Heard (fun p => anti L (f p)) :=
  fun i => (pool fun j => ord (fixed (band_X i)) (fixed (band_X j)) (hf j) L).scale _

theorem Broadcast.act (hf : Broadcast f) (L) : Heard (fun p => act L (f p)) :=
  fun i => ((kinetic (hf i) L i).add (pool fun j =>
    (ord (hf i) (fixed (band_X j)) (fixed (band_X j)) L).add
      (ord (fixed (band_X i)) (hf j) (fixed (band_X j)) L))).scale _

theorem Broadcast.lee (hf : Broadcast f) (r L) : Heard (fun p => lee r L (f p)) := by
  intro i
  simp only [Fan.lee,direct,drift_eq]
  exact (((kinetic (hf i) L i).scale _).add ((pool fun j =>
    ord (hf i) (fixed (band_X j)) (fixed (band_X j)) L).scale _)).sub
    (pool fun j => (wide (hf i) (fixed (wingBand j)) (fixed (wingBand j)) _).scale _)

theorem port (b) : Broadcast (fun p => emit p.1 b p.2) :=
  fun i => ⟨fun _ h => (perched h b _ i).band (by norm_num) le_rfl h, emit_lifts b i⟩

theorem starboard (b) : Broadcast (fun p => echo p.1 b p.2) := by
  intro i
  exact ⟨fun p h => (port b i).range (-p.1,sharp p.2) (GoodK.neg h),
    (emit_lifts b i).comp (((LiftsOn.id.fst.fst).neg.pair
      (sharp_lifts.comp LiftsOn.id.fst.snd (by simp))).pair LiftsOn.id.snd)
      (fun _ h => GoodK.neg h)⟩

end Radio

open Radio

theorem Heard_add {f g : Param → Fleet} (hf : Heard f) (hg : Heard g) :
    Heard (fun p => f p + g p) := fun i => (hf i).add (hg i)

private theorem echo_rev (k b v) : echo (-k) b (sharp v) = emit k b v := by
  rw [echo,neg_neg,sharp_sharp]

theorem H_eq (L k b v) :
    H L k b v = recv k b (act L (emit k b v) + anti L (echo k b v))
      (act L (echo k b v) + anti L (emit k b v)) := by
  unfold H send; rw [echo_rev]; rfl

theorem H_lifted (L b) : LiftsOn (fun p => H L p.1 b p.2) U := by
  simp only [H_eq]
  exact (Heard_add ((port b).act L) ((starboard b).anti L)).recv
    (Heard_add ((starboard b).act L) ((port b).anti L)) b

theorem adjoint (hk : GoodK k) {f g} (hf : Quiet f) (hg : Quiet g) (b v) :
    V.ip v (recv k b f g) =
      brushIP (emit k b v) f + conj (brushIP (echo k b v) g) := by
  rw [ip_recv hk b v hf hg,brushIP,brushIP,map_sum,Finset.sum_add_distrib]

theorem H_rev (L) (hk : GoodK k) (b v) :
    sharp (H L k b v) = H L (-k) b (sharp v) := by
  apply V.ext_ip
  suffices ∀ w, V.ip (sharp w) _ = V.ip (sharp w) _ from
    fun w => sharp_sharp w ▸ this (sharp w)
  intro w
  simp only [ip_sharp, H,sharp_sharp,neg_neg]
  have a := send_calm hk L b v
  have d := send_calm hk.neg L b (sharp v)
  rw [adjoint hk a d,adjoint hk.neg d a,echo_rev,map_add,starRingEnd_self_apply,add_comm]
  rfl

structure Brace where
  L : K
  k : K
  b : Bool
  u : K
  hL : Price 0 L
  hk : GoodK k
  hu : Price (-2) u

namespace Brace

variable (c : Brace)

abbrev track := band c.L c.u c.k c.b

abbrev E := emit c.k c.b

abbrev D := echo c.k c.b

def A (v : pins.V) := recv c.k c.b (act c.L (c.E v)) (act c.L (c.D v))

def B (v : pins.V) := recv c.k c.b (anti c.L (c.D v)) (anti c.L (c.E v))

def N (r) (v : pins.V) := recv c.k c.b (lee r c.L (c.E v)) (lee r c.L (c.D v))

theorem calmE (v) : Quiet (c.E v) := fun i => (perched c.hk c.b v i).ess.1

theorem calmD (v) : Quiet (c.D v) := fun i => (perched c.hk.neg c.b _ i).ess.1

theorem ip (v w) : V.ip v w = brushIP (c.E v) (c.E w) + conj (brushIP (c.D v) (c.D w)) := by
  simpa only [E,D,recv_emit c.hk] using adjoint c.hk (c.calmE w) (c.calmD w) c.b v

theorem herm {f g} (hf : Heard f) (hg : Heard g)
    {T} (eqn : T = fun v => recv c.k c.b (f (c.k,v)) (g (c.k,v)))
    (h : ∀ v w, conj (V.ip w (T v)) = v.ip (T w)) :
    Herm T := by
  have l : Lifts T := eqn ▸
    (hf.recv hg c.b).comp ((LiftsOn.const c.k).pair .id) (fun _ _ => c.hk)
  exact ⟨l,l,fun v w => by rw [← h,V.conj_ip]⟩

theorem ip_A (v w) : V.ip v (c.A w) =
    brushIP (c.E v) (act c.L (c.E w)) + conj (brushIP (c.D v) (act c.L (c.D w))) :=
  adjoint c.hk (((port c.b).act _).quiet c.hk w)
    (((starboard c.b).act _).quiet c.hk w) _ _

theorem ip_B (v w) : V.ip v (c.B w) =
    brushIP (c.E v) (anti c.L (c.D w)) + conj (brushIP (c.D v) (anti c.L (c.E w))) :=
  adjoint c.hk (((starboard c.b).anti _).quiet c.hk w)
    (((port c.b).anti _).quiet c.hk w) _ _

theorem ip_N (r v w) : V.ip v (c.N r w) =
    brushIP (c.E v) (lee r c.L (c.E w)) + conj (brushIP (c.D v) (lee r c.L (c.D w))) :=
  adjoint c.hk (((port c.b).lee _ _).quiet c.hk w)
    (((starboard c.b).lee _ _).quiet c.hk w) _ _

theorem hermA : Herm c.A :=
  c.herm ((port c.b).act _) ((starboard c.b).act _) rfl fun v w => by
    rw [ip_A,ip_A,map_add,act_symm (c.calmE v) (c.calmE w),act_symm (c.calmD v) (c.calmD w)]

theorem hermB : Herm c.B :=
  c.herm ((starboard c.b).anti _) ((port c.b).anti _) rfl fun v w => by
    rw [ip_B,ip_B,map_add,starRingEnd_self_apply,anti_symm (c.calmD v) (c.calmE w),
      anti_symm (c.calmE v) (c.calmD w),add_comm]

theorem hermN (r) : Herm (c.N r) :=
  c.herm ((port c.b).lee _ _) ((starboard c.b).lee _ _) rfl fun v w => by
    rw [ip_N,ip_N,map_add,lee_symm (c.calmE v) (c.calmE w),lee_symm (c.calmD v) (c.calmD w)]

private theorem add_brush (f g h) :
    brushIP f (g+h) = brushIP f g + brushIP f h := by
  simp only [brushIP,Pi.add_apply,kip2_add_right,Finset.sum_add_distrib]

theorem split : c.track.g = c.A + c.B := by
  funext w
  apply V.ext_ip; intro v
  rw [Pi.add_apply,V.ip_add,ip_A,ip_B]
  change v.ip (H _ _ _ _) = _
  rw [H,adjoint c.hk (send_calm c.hk _ _ _) (send_calm c.hk.neg _ _ _)]
  unfold send
  rw [echo_rev]
  rw [add_add_add_comm _ (conj _), ← map_add, ← add_brush, ← add_brush]
  rfl

theorem hermJ : Herm J := by
  refine .diag_herm fun i => ?_
  rcases FixtureTheory.sign i with h | h <;> simp [h]

theorem EJ (v) : c.E (J v) = c.E v := emit_J c.hk ..

theorem DJ (v) : c.D (J v) = -c.D v := by
  unfold D echo
  rw [sharp_J, ← neg_one_smul KC (J _), emit_smul c.hk.neg,emit_J c.hk.neg,neg_one_smul]

private theorem neg_brush (f g) : brushIP (-f) g = -brushIP f g := by
  simp only [brushIP,Pi.neg_apply,kip2_neg_left,Finset.sum_neg_distrib]

private theorem J_A (v w) :
    V.ip (J v) (c.A w) =
    brushIP (c.E v) (act c.L (c.E w)) - conj (brushIP (c.D v) (act c.L (c.D w))) := by
  rw [ip_A,EJ,DJ,neg_brush,map_neg,sub_eq_add_neg]

theorem commute (v) : c.A (J v) = J (c.A v) := by
  apply V.ext_ip
  intro w
  rw [← hermJ.ip, ← c.hermA.conj_ip,J_A,J_A,map_sub,
    act_symm (c.calmE w) (c.calmE v),act_symm (c.calmD w) (c.calmD v)]

theorem A_low (lo : 0 ≤ s) (hv : LowVec s v) : LowVec s (c.A v) := by
  rcases lt_or_ge s 0.95 with hi|hi
  · have e := emit_low lo hi.le c.hk c.b hv
    have d := emit_low lo hi.le c.hk.neg c.b (sharp_low.mpr hv)
    exact (recv_low lo hi c.hk
      (fit_act lo hi.le c.hk e _) (fit_act lo hi.le c.hk.neg d _)).1
  · exact top_low _ hi

theorem B_low (lo : 0 ≤ s) (hv : LowVec s v) : LowVec s (c.B v) := by
  rcases lt_or_ge s 0.95 with hi|hi
  · rw [← add_sub_cancel_left (c.A v) (c.B v),← Pi.add_apply,← c.split]
    exact (low_H lo c.hk hi hv c.L c.b).1.sub (c.A_low lo hv)
  · exact top_low _ hi

/-! ## Bounds on the compressions -/

private theorem budget {f g} (hf : Quiet f) (hg : Quiet g)
    (p : Price 0 ((brushIP f f).re + (brushIP g g).re)) (i) :
    Bill 0 (f i) := by
  simp only [brushIP,(hf _).integrableZ.kip2_self,(hg _).integrableZ.kip2_self,
    KC.re_sum,KC.ofK_re] at p
  have s : Price 0 (knorm2 (f i) ^ 2) :=
    p.of_le (sq_nonneg _) ((Finset.single_le_sum (f := fun j => knorm2 (f j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  exact ⟨hf i, by zprice [s]⟩

private theorem total (p : Price 0 v) :
    Price 0 ((brushIP (c.E v) (c.E v)).re + (brushIP (c.D v) (c.D v)).re) := by
  simpa only [c.ip v v,KC.add_re,KC.conj_re,add_zero] using (p.ip p).re

theorem upE (p : Price 0 v) : Aloft (c.E v) :=
  ⟨emit_bird c.hk c.b v, budget (c.calmE v) (c.calmD v) (c.total p)⟩

theorem upD (p : Price 0 v) : Aloft (c.D v) :=
  ⟨emit_bird c.hk.neg c.b _, budget (c.calmD v) (c.calmE v) (by rw [add_comm]; exact c.total p)⟩

theorem highE (hr : Height r) (hi : TallVec r v) : Lofty r (c.E v) :=
  fun i _ n => defect_low hr.1 hi c.hk (i := i) (b := c.b) (by rw [face]; exact n)

theorem highD (hr : Height r) (hi : TallVec r v) : Lofty r (c.D v) :=
  fun i _ n => defect_low hr.1 (sharp_tall.mpr hi) c.hk.neg
    (i := i) (b := c.b) (by rw [face]; exact n)

private theorem fee (h : ∀ w : pins.V, Price 0 w → Price s (w.ip v)) : Price s v :=
  V.price_of_ip fun w e => by rw [← V.conj_ip]; exact (h w (V.price_of_unit e)).conj

theorem costA : OpBound 0 c.A := fun v p => fee fun w q => by
  rw [ip_A]; exact (act_bound (c.upE p) (c.upE q) c.hL).add
    (act_bound (c.upD p) (c.upD q) c.hL).conj

theorem costB : OpBound 0 c.B := fun v p => fee fun w q => by
  rw [ip_B]; exact (anti_bound (c.upD p) (c.upE q) c.hL).add
    (anti_bound (c.upE p) (c.upD q) c.hL).conj

theorem costN (r) : OpBound 0 (c.N r) := fun v p => fee fun w q => by
  rw [ip_N]; exact (lee_bound (c.upE p) (c.upE q) c.hL _).add
    (lee_bound (c.upD p) (c.upD q) c.hL _).conj

theorem tallB (hr : Height r) (p : Price 0 v) (hi : TallVec r v) :
    Price (r/500) (c.B v) := fee fun w q => by
  rw [ip_B]; exact (anti_gain (c.upD p) (c.upE q) hr (c.highD hr hi) _).add
    (anti_gain (c.upE p) (c.upD q) hr (c.highE hr hi) _).conj

theorem veryB (p : Price 0 v) (hi : TallVec 0.92 v) :
    Price 2.06 (c.B v) := fee fun w q => by
  have h : Height 0.92 := by norm_num [Height]
  rw [ip_B]; exact (anti_very (c.upD p) (c.upE q) (c.highD h hi) _).add
    (anti_very (c.upE p) (c.upD q) (c.highE h hi) _).conj

theorem tallAN (hr : Height r) (p : Price 0 v) (hi : TallVec r v) :
    Price (r/500) (c.A v - c.N r v) := fee fun w q => by
  rw [V.ip_sub, ip_A, ip_N, add_sub_add_comm, ← map_sub]
  exact (lee_gain (c.upE p) (c.upE q) hr (c.highE hr hi) _).add
    (lee_gain (c.upD p) (c.upD q) hr (c.highD hr hi) _).conj

theorem gap (hr : Height r) (p : Price 0 v) (hi : TallVec r v) (hs : 0 < s) :
    Net (r/500) ((v.ip (c.A v)).re + mon s * (v.ip v).re) := by
  simp only [ip_A,c.ip v v,KC.add_re,KC.conj_re,mul_add]
  rw [add_add_add_comm]
  exact (act_gap (c.upE p) hr (c.highE hr hi) c.hL hs).add
    (act_gap (c.upD p) hr (c.highD hr hi) c.hL hs)

private theorem spots (hk : GoodK k) (hr : Height r) {j j'}
    (h : brushIP (emit k b (pins.e j)) (lee r L (emit k b (pins.e j'))) ≠ 0) :
    Price 0 (sizeAt j - sizeAt j') := by
  obtain ⟨i,Z,W,n,m,d⟩ := lee_shine (emit_bird hk b _)
    (fun i => (emit_bird hk b _ i).soft) hr h
  rw [← face] at n m
  rw [neg_zero] at d
  exact close_size hk m n d.sub_symm

theorem near (hr : Height r) {j j'} (h : c.N r (pins.e j') j ≠ 0) :
    Price 0 (sizeAt j - sizeAt j') := by
  rw [← V.e_ip,ip_N] at h
  by_cases e : brushIP (c.E (pins.e j)) (lee r c.L (c.E (pins.e j'))) = 0
  · obtain ⟨a,ha,sa,-⟩ := sharp_basis j
    obtain ⟨d,hd,sd,-⟩ := sharp_basis j'
    rw [e,zero_add,D,echo,echo,ha,hd] at h
    rw [sa,sd]
    exact spots c.hk.neg hr (by simpa using h)
  exact spots c.hk hr e

end Brace

end

/-!
## Radial cutoffs and tail-safe modification of a fan brace
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool}
variable [KGeom] [KSphCalc]

open FixtureTheory Pins
variable {v w : pins.V}

namespace Brace
variable (c : Brace)
variable {d : ℝ}

theorem offLow (h : c.track.OffFar d v) : LowVec d v :=
  fun j n => (Price.mon _).of_le (size_nonneg j) (not_le.mp (fun g => n (h j g))).le

theorem farTall (h : c.track.Far d v) (le : r ≤ d) : TallVec r v :=
  fun j n => ((ExactPrice.mon (-d)).low.of_abs_le
    ((abs_of_pos (mon_pos _)).le.trans ((h j n).trans (le_abs_self _)))).mono (neg_le_neg le)

theorem veryTail : c.track.Far 0.935 c.track.tail := by
  intro j n
  have h := tail_low ((tail_bool j).resolve_left n)
  change _ ≤ sizeAt j
  zprice +sign [h,size_nonneg j]

def veil (t : ℝ) (j : pins.Pin) : K := min 1 (max 0 (mon t * sizeAt j - 1))

def mask (t : ℝ) : pins.V :=
  ⟨fun j => veil t j, ((LiftsOn.const 1).min ((LiftsOn.const 0).max
    (((LiftsOn.const _).mul size_lifts).sub (.const _)))).ofK⟩

theorem mask_at (t j) : mask t j = veil t j := rfl

theorem clear (t j) : conj (mask t j) = mask t j := KC.conj_ofK _

theorem dim (t j) : Price 0 (mask t j) :=
  (Price.one.of_le (le_min zero_le_one (le_max_left ..)) (min_le_left ..)).ofK

theorem mask_zero {j} (h : sizeAt j ≤ mon (-t)) : mask t j = 0 := by
  have a : mon t * sizeAt j ≤ 1 := (mul_le_mul_of_nonneg_left h (mon_pos _).le).trans
    (by rw [← mon_add,add_neg_cancel,mon_zero])
  rw [mask_at,veil,max_eq_left (sub_nonpos.mpr a),min_eq_right zero_le_one,KC.ofK_zero]

theorem mask_one (lt : t < d) {j} (h : mon (-d) ≤ sizeAt j) : mask t j = 1 := by
  have a : 1+1 ≤ mon t * sizeAt j :=
    le_trans (by rw [← mon_add]; zprice +sign [lt,mon_pos (t + -d)])
      (mul_le_mul_of_nonneg_left h (mon_pos t).le)
  rw [mask_at,veil,min_eq_left ((le_sub_iff_add_le.mpr a).trans (le_max_right ..)),KC.ofK_one]

theorem mask_far (t) : c.track.Far t (mask t) :=
  fun _ n => (not_le.mp fun h => n (mask_zero h)).le

theorem mask_lip {i j} (h : Price 0 (sizeAt i - sizeAt j)) (t) :
    Price t (mask t i - mask t j) := by
  rw [mask_at,mask_at, ← KC.ofK_sub]
  refine Price.ofK (Price.of_abs_le (b := mon t * (sizeAt i - sizeAt j)) (by zprice [h])
    ((abs_min_sub_min_le_max ..).trans (max_le (by rw [sub_self,abs_zero]; exact abs_nonneg _) ?_)))
  exact (abs_max_sub_max_le_max ..).trans (max_le (by rw [sub_self,abs_zero]; exact abs_nonneg _) (by rw [
    sub_sub_sub_cancel_right,mul_sub]))

def cover (t) := pins.diag (mask t)

theorem clean (t) : Herm (cover t) := .diag_herm (clear t)
theorem cheap (t) : OpBound 0 (cover t) := .diag (dim t)

theorem shaded (lt : d < t) (h : LowVec d v) : cover t v = 0 := by
  apply V.ext
  intro j
  rw [cover,diag_apply,V.zero_apply,mul_eq_zero]
  by_cases n : v j = 0
  · exact .inr n
  exact .inl (mask_zero (by zprice +sign [lt,mon_pos (-t), h j n]))

include c in
theorem highCover (v) (le : r ≤ t) : TallVec r (cover t v) :=
  c.farTall ((c.mask_far t).mask v) le

/-! ## Modification -/

def edge (v) := v - cover 0.92 v

theorem edge_clean : Herm edge := (CoOp.id _).sub (clean _)

theorem edge_cheap : OpBound 0 edge := (OpBound.id _).sub (cheap _)

theorem fringe (v) : c.track.OffFar 0.93 (edge v) := by
  intro j h
  rw [edge,V.sub_apply,cover,diag_apply,mask_one (by norm_num : (0.92:ℝ) < 0.93) h,
    one_mul,sub_self]

theorem edge_domain {P} (h : Supported P v) : Supported P (edge v) :=
  h.sub (h.diag _)

def M (v) := c.A v + edge (c.B (edge v))

theorem hermM : Herm c.M :=
  c.hermA.add (edge_clean.comp (c.hermB.comp edge_clean))

theorem costM : OpBound 0 c.M := fun _ p =>
  (c.costA _ p).add (edge_cheap _ (c.costB _ (edge_cheap _ p)))

theorem lowM (pos : 0 ≤ d) (h : LowVec d v) : LowVec d (c.M v) :=
  (c.A_low pos h).add (edge_domain (c.B_low pos (edge_domain h)))

theorem graded (v) :
    c.track.OffFar 0.93 (J (c.M v) - c.M (J v)) := by
  rw [M,M,hermJ.map_add,c.commute,add_sub_add_left_eq_sub]
  exact ((c.fringe _).diag _).sub (c.fringe _)

theorem hermH : Herm c.track.g := c.split ▸ c.hermA.add c.hermB
theorem costH : OpBound 0 c.track.g := c.split ▸ c.costA.add c.costB

theorem small : OpBound 2.06 (fun v => c.track.g v - c.M v) := by
  have f : OpBound 2.06 (fun v => c.B (cover 0.92 v)) := fun v p =>
    c.veryB (cheap _ _ p) (c.highCover _ le_rfl)
  have g := f.adjoint (c.hermB.comp (clean _))
  intro v p
  change Price _ (c.track.g v - c.M v)
  rw [c.split,M,Pi.add_apply,add_sub_add_left_eq_sub,edge,sub_sub_eq_add_sub,
    add_sub_right_comm, ← c.hermB.map_sub]
  have : v - edge v = cover 0.92 v := sub_sub_cancel ..
  rw [this]
  exact (f v p).add (g _ (edge_cheap _ p))

theorem unchanged (h : LowVec 0.91 v) : c.M v = c.track.g v := by
  rw [c.split,M]
  have d {x} (hx : LowVec 0.91 x) : edge x = x := by
    rw [edge,shaded (by norm_num) hx,sub_zero]
  rw [d h,d (c.B_low (by norm_num) h)]; rfl

theorem changed (v) : c.track.Far 0.91 (c.track.g v - c.M v) := by
  intro j n
  by_contra! low
  have p := c.offLow (d := 0.91) (v := pins.e j) fun i hi => by
    have : i ≠ j := by rintro rfl; exact low.not_ge hi
    simp [this]
  apply n
  rw [← V.e_ip,V.ip_sub, ← c.hermM.ip, c.unchanged p, c.hermH.ip,sub_self]

theorem miss (hr : Height r) (p : Price 0 v) (hi : TallVec r v) :
    Price (r/500) (c.M v - c.A v) := by
  rw [M,add_sub_cancel_left]
  exact edge_cheap.keep edge_clean (c.tallB hr (edge_cheap _ p) (edge_domain hi))

theorem tallMN (hr : Height r) (p : Price 0 v) (hi : TallVec r v) :
    Price (r/500) (c.M v - c.N r v) := by
  rw [← sub_add_sub_cancel (c.M v) (c.A v)]
  exact (c.miss hr p hi).add (c.tallAN hr p hi)

theorem hits (hr : Height r) (p : Price 0 v) (hi : TallVec r v) (hs : 0 < s) :
    Net (r/500) ((v.ip (c.M v)).re + mon s * (v.ip v).re) := by
  have f := (p.ip (c.miss hr p hi)).re
  rw [V.ip_sub,KC.sub_re,zero_add] at f
  have := (Net.of f).add (c.gap hr p hi hs)
  rwa [← add_assoc,sub_add_cancel] at this

private theorem negative_net {x : K} (pos : 0 < r) (hv : ExactPrice 0 v)
    (h : ∀ q, 0 < q → Net r (x + mon q * (v.ip v).re)) :
    x < 0 ∧ Low 0 x := by
  have a : ExactPrice 0 v.size := by zprice [hv]
  simp only [v.ip_self, ← KC.ofK_pow, KC.ofK_re] at h
  constructor
  · obtain ⟨q,p,l⟩ := exists_between pos
    obtain ⟨e,s,d⟩ := h q p
    have : e < mon q * v.size^2 := by zprice +sign [l,s,a,mon_pos q,sq_nonneg v.size]
    karith [d,this]
  · rintro ⟨t,g,l⟩
    obtain ⟨q,p,k⟩ := exists_between (lt_min pos g)
    obtain ⟨kr,kt⟩ := lt_min_iff.mp k
    obtain ⟨e,s,d⟩ := h q p
    have : e - x < mon q * v.size^2 := by
      zprice +sign [kr,kt,s,l,a,mon_pos q,sq_nonneg v.size]
    karith [d,this]

private theorem shortened (p : 0 < s) : Height (min s 0.95) :=
  ⟨lt_min p (by norm_num),min_le_right ..⟩

theorem negative (hs : 0 < s) (h : c.track.Far s v) (p : ExactPrice 0 v) :
    TrackBand.Negative c.M v :=
  negative_net (div_pos (shortened hs).1 (by norm_num)) p fun _ =>
    c.hits (shortened hs) p.price (c.farTall h (min_le_left ..))

variable [Pins.ExpansionTheory]

theorem commutator (hr : Height r) (le : r ≤ t) :
    OpBound (r/500) (fun v => cover t (c.M v) - c.M (cover t v)) := by
  have f : OpBound (r/500) (fun v => c.M (cover t v) - c.N r (cover t v)) :=
    fun v p => c.tallMN hr (cheap t v p) (c.highCover v le)
  have g := f.adjoint ((c.hermM.sub (c.hermN r)).comp (clean t))
  have m := (c.hermN r).comm (c.costN r) (clear t)
    fun _ _ n => mask_lip (c.near hr n) t
  intro v p
  have h := ((g v p).add ((m v p).mono (by karith [le,hr.1]))).sub (f v p)
  simp only [show pins.diag (mask t) = cover t from rfl] at h
  rw [(clean t).map_sub,sub_add_sub_cancel,sub_sub_sub_cancel_right] at h
  exact h

theorem cutoff (hr : Height r) (le : r ≤ d) (sep : d < s) :
    ∃ χ, c.track.Cutoff c.M (r/500) d s χ := by
  obtain ⟨t,a,b⟩ := exists_between sep
  refine ⟨mask t,(c.mask_far _).mono a.le,fun _ => mask_one b,
    c.commutator hr (le.trans a.le),?_⟩
  intro v h
  have p := c.offLow h
  change cover t _ = c.M (cover t _)
  rw [shaded a (c.lowM (hr.1.le.trans le) p), shaded a p,c.hermM.map_zero]

theorem mod : c.track.Modified c.M where
  herm := c.hermM
  bound := c.costM
  gap _ p _ := c.negative p
  cutoff _ p :=
    ⟨_,div_pos (shortened p).1 (by norm_num : (0:ℝ)<500),fun _ _ lt =>
      c.cutoff (shortened p) ((min_le_left ..).trans lt.le)⟩
  commutes := ⟨0.93,0.935,by norm_num,by norm_num,c.graded,c.veryTail⟩
  small := ⟨0.06,by norm_num,c.small.mono (by norm_num),
    (c.small.ksmul c.hu).mono (by norm_num)⟩
  change_far := ⟨0.91,by norm_num,c.changed⟩

theorem good : c.track.Good :=
  ⟨FixtureTheory.sign,tail_bool,size_nonneg,c.hermH,c.costH,
    c.hu.mono (by norm_num),_,c.mod⟩

end Brace

end

/-!
## Supplying the fan contract
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool}
variable [KGeom] [KSphCalc]

open FixtureTheory Pins
variable {v w : pins.V}

theorem arch [ExpansionTheory] : FanTheory where
  fit_X := carrier
  size_X := X_size
  equilibrium := equilibrium
  pack_equilibrium L _ h := equilibrium_pack h L
  tuned := tuned
  fit_iff := fit_iff
  kip2_wrap := kip2_wrap
  wrap_split := wrap_split
  sharp_lifts := sharp_lifts
  sharp_add := sharp_add
  sharp_smul := sharp_smul
  ip_sharp := ip_sharp
  sharp_sharp := sharp_sharp
  sharp_J := sharp_J
  core_sharp := sharp_core
  thin_sharp := sharp_thin
  core_of_thin := thin_core
  emit_add := emit_add
  emit_smul := emit_smul
  emit_J := emit_J
  emit_lifts := emit_lifts
  emit_fit := perched
  emit_band h b v i := (perched h b v i).band (by norm_num) le_rfl h
  rflip_emit h b v i := (perched h b v i).flip
  kip2_ortho := kip2_ortho
  ip_recv := ip_recv
  recv_lifts := recv_lifts
  recv_emit := recv_emit
  fit_thin h b _ t := emit_low le_rfl (by norm_num) h b (thin_low.mp t)
  recv_fit h _ _ _ f g :=
    let a := recv_low le_rfl (by norm_num) h f g
    ⟨thin_low.mpr a.1,a.2⟩
  good h u k b := Brace.good ⟨_,_,b,_,h,k,u⟩
  H_lifts := H_lifted
  sharp_H L _ h := H_rev L h
  send_softZ L _ h := send_calm h L
  send_detune L k _ := detune L k
  H_detune L _ h := H_fixed L h
  emit_H L _ h b _ v := (core_H h v L b).1
  thin_H L _ h b _ v := thin_low.mpr (low_H le_rfl h (by norm_num) (thin_low.mp v) L b).1
  respects L _ b :=
    ⟨sharp_sharp,fun _ _ => by rw [ip_sharp,V.conj_ip], sharp_J,
      fun v => by simpa only [band,neg_zero] using H_rev L GoodK.zero b v⟩
  join_H L _ h b _ t _ v :=
    respond t h L b _ _ (core_H h v L b).1 (core_H h v L b).2
  outer {L} _ _ h _ _ := outer_leak L h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Fan.arch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan
