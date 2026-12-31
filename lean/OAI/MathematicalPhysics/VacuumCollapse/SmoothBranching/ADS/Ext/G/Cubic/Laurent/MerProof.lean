module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.MerBianchi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.MerWall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.EdgeStamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Opal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Pool

/-!
# Laurent: realization

Continuation for Einstein in the bulk, then assembly on actual apertures.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

/-!
# Laurent: Continuation in the bulk

We use the same mode estimates both to put the pure
metric legs into meromorphic form, and to recover
their Bianchi smallness (vanishing near the wall).
The metric waves are gauge-augmented in the interior;
the exterior variable `u` subtracts a symmetric wall stencil
and includes the gauge vector. We use wide width for the
disk family, narrow width for uniqueness when the gauge
is sampled; for Bianchi recovery, only narrow width (and
local patches) are needed.
-/

section
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix
open scoped FastAdd

namespace BulkMer
open Probe WAction Tint Lift Mono
open Bianchi (sea Large Fund Account Receipt)
open WallMer (gain tag tagged tags lamp lamp_tag tone sample)

variable [Zoom] {d : Day} (p : Packet d)

abbrev wide := Mesh.wall p.rate (sea d)
abbrev narrow (_p : Packet d) := Mesh.wall Band.solo.rate (sea d)
abbrev layer := Foam (1/4)
abbrev lit (s) := lamp p s \ layer

abbrev op (d : Day) := Waves.Aug (phys omega (wash d.g)) (wash d.booth.T)

structure Keys : Prop where
  dual (i b s) : Dual (wide p) (narrow p) (lit p s)
    (fun t => Phased (sea d) (tone p (tag i b s) t) (op d))
  slice (i b s) :
    let D := desk (narrow p) (lit p s)
    D.Lined ∧ ∃ μ θ, Mode D (tone p (tag i b s)) μ θ ∧ Slice D θ (fun _ => d.booth.T)

include p in
theorem large : Large d := ⟨p.sound, by exact_mod_cast p.ready.big⟩

theorem quarter : Price 0 (1/4 : K) := Price.one.of_abs_le (by norm_num)

theorem le : (wide p).pad ≤ p.ice.pad :=
  Mesh.pad_mono (Mesh.cord_mono le_rfl le_rfl sea_subset_ice)

section
variable [Catalyst.Theory]

theorem sub : narrow p ≤ wide p :=
  Mesh.cord_mono p.rate_solo le_rfl .rfl

variable [SpoolTheory]

theorem belt : Belt p.rate wallFee (sea d) :=
  belt_sea p.sound.ground.ticks p.sound.ground.frugal p.rate_mem p.ret_mem

/-- Glue the wide sea order to zero in foam using identity
on the overlap (tested only at samples). -/
theorem glue [ArcTheory] {m} {f : K → KV 4 → Sq 4 KC}
    (a : Order p.S (wide p).pad m f)
    (e : ∀ j ∈ p.S.set, ∀ x ∈ p.ice.s, x ∈ layer → f j x = 0) :
    Order p.S p.ice.pad m f := by
  classical
  obtain ⟨q,F,v⟩ := a.extend
  refine Extends.order (p := q) (F := fun t x => if x ∈ layer then 0 else F t x)
    ⟨.glue_foam (by norm_num) quarter .right
      (.congr .zero fun _ hx => (ite_eq_left hx.2).symm) ?_, ?_⟩
  · refine (v.fringe.restrict ?_).congr ?_
    · exact fun _ h => ⟨h.plot,fun _ ht => ⟨(h.maps ht).1.1,(h.maps ht).2⟩⟩
    rintro ⟨t,x⟩ hx
    change F t x = if x ∈ layer then 0 else F t x
    split
    · exact v.vanish hx.2 (fun _ hj => e _ hj _ hx.1.2 ‹_›) hx.1.1
    · rfl
  · intro j hj x hx
    split
    · rw [smul_zero]
      exact e _ hj _ hx ‹_›
    · exact v.sample hj ((Bianchi.sea_or_foam hx).resolve_right ‹_›)

end

/-! ## The out-field is supported in the designated lamp away from the wall -/

abbrev metric (w j) := (p.reply w j).g
abbrev stencil (w j) := Drift.stencil p.χ (p.reply w j)
abbrev fixup (w j) := Drift.fixup p.χ (p.reply w j)
abbrev u (w j) := Drift.out p.χ (p.reply w j)

abbrev tail (w j x) := metric p w j x - fixup p w j x

theorem foam {j} (hj : j ∈ p.S.set) (w) {x} (hx : x ∈ p.ice.s) (hf : x ∈ layer) :
    tail p w j x = 0 := by
  obtain ⟨e,_,_⟩ := (p.decent hj w).foam _ hx hf
  unfold tail metric fixup Drift.fixup Drift.stencil
  rw [p.coat.one _ hx (foam_mono (by norm_num) hf), one_smul, ← e,
    Drift.sym_eq ((p.decent hj w).symm _ hx).1, sub_self]

theorem dark_stencil {j} (hj : j ∈ p.S.set) {w x} (hx : x ∈ p.ice.s) (hn : ¬ p.lit w x) :
    stencil p w j x = 0 := by
  unfold stencil Drift.stencil Reply.m
  by_cases h : x ∈ Yard
  · rw [p.dark_wall hj h hn, Prod.snd_zero, smul_zero]
  · rw [p.coat.zero _ hx h, zero_smul]

theorem vanish {j} (hj : j ∈ p.S.set) (i b) {s x} (hx : x ∈ p.ice.s) (hn : x ∉ lit p s) :
    u p (tag i b s) j x = 0 := by
  let w := tag i b s
  suffices tail p w j x = 0 ∧ (p.reply w j).ξ x = 0 from Prod.ext
    (show (omega x ^ 2)⁻¹ • tail p w j x = 0 by rw [this.1, smul_zero]) this.2
  by_cases hf : x ∈ layer
  · exact ⟨foam p hj w hx hf, ((p.decent hj w).foam _ hx hf).2.2⟩
  have dark : ¬ p.lit w x := fun h => hn ⟨lamp_tag p h, hf⟩
  have e := p.dark_ice hj hx dark
  refine ⟨?_, congrArg (Prod.snd ∘ Prod.snd) e⟩
  change ((p.reply w j).2.1 x).1 - Waves.sym (stencil p w j x) = 0
  rw [dark_stencil p hj hx dark, Drift.sym_eq Matrix.isSymm_zero, sub_zero, e]
  rfl

/-! ## The stencil is already continued; hence the sampled unknown
has narrow-width regularity -/

structure Kit : Prop extends Studio p, Keys p where
  collar (w) : Sings p.S p.yard.pad (gain w) (p.phase w) (fun j => (p.reply w j).m)

namespace Kit
variable {p} (k : Kit p)
include k

variable [Catalyst.Theory] [SpoolTheory]

theorem songs (w) : Sings p.S p.ice.pad (gain w) (p.phase w) (stencil p w) :=
  (k.collar w).coat

theorem fixed (w) : Sings p.S p.ice.pad (gain w) (p.phase w) (fixup p w) := by
  rw [← zero_add (gain w)]
  exact ((k.songs w).add (.matrix fun i j => (k.songs w).entry j i)).smul_order (.const _)

omit k in
theorem inverse (p : Packet d) [ArcTheory] [ElemTheory] :
    Fringe (wide p).pad (-wallFee + -wallFee) (fun x => (omega x ^ 2)⁻¹) :=
  have a := (belt p).fringe_omega_inv_sea
  (a.mul a).congr fun _ _ => by rw [pow_two,mul_inv]

variable [Clef] [ArcTheory] [ElemTheory]

theorem regular {j} (hj : j ∈ p.S.set) (w) :
    ∃ q, Fringe (narrow p).pad q (amp (p.fold w) (u p w) j) := by
  have s : (narrow p).pad ≤ (Band.solo.space p.ice.s).pad :=
    Mesh.pad_mono (Mesh.cord_mono le_rfl le_rfl sea_subset_ice)
  have e := (p.strip_fold hj w).ice.restrict s
  have l := Mesh.pad_mono (sub p)
  obtain ⟨_,f⟩ := (((k.fixed w).retune (p.phase_vs_fold w)).order.restrict
    (l.trans (le p))).fringe hj
  have g := ((inverse p).restrict l).smul ((e.fst.mono (min_le_left ..)).sub
    (f.mono (min_le_right ..)))
  refine ⟨_, ((g.mono (min_le_left ..)).pair (e.snd.snd.mono (min_le_right ..))).congr ?_⟩
  intro x _
  refine Prod.ext ?_ rfl
  let c := KC.wave (-p.fold w j x)
  change _ • (c • metric p w j x - c • fixup p w j x) =
    c • (omega x ^ 2)⁻¹ • tail p w j x
  rw [← smul_sub, smul_comm]

theorem thin (i b s) : Thin p.S (narrow p) (lit p s)
    (amp (p.fold (tag i b s)) (u p (tag i b s))) := by
  intro j hj
  obtain ⟨_,v⟩ := k.regular hj (tag i b s)
  exact ⟨_,v,fun hx hn => by rw [amp, vanish p hj _ _ hx.1 hn, smul_zero]⟩

/-! ## Forcing the augmented solve -/

variable [PorchTheory] [Cal.ZoomTheory] [WAction.Theory]
variable {m : ℤ}

theorem source (w : Word) (hw : w.Pure) (pay : m + 4 ≤ gain w)
    (a : Sings p.S p.ice.pad m (p.phase w) (rest p d.g Tune.ein Reply.g w)) :
    Sings p.S (wide p).pad m (p.phase w) (fun j => op d (u p w j)) := by
  have h : Bond p.S p.ice m (p.phase w) (fixup p w) :=
    ⟨p.phase_order w,(k.fixed w).mono pay⟩
  have debt := (a.add (k.ein.one h)).neg
  have v := Sings.zero_phase.mpr (Order.fixed (S := p.S) p.fringe_T).wash
  have gauge := ((k.songs w).sub (k.fixed w)).mulVec v
  have both := (debt.pair ((gauge.mono (by omega)).phase
    (fun _ _ _ _ => add_zero _))).restrict (le p)
  rw [← zero_add m]
  refine (both.real_smul (.fixed (inverse p))).congr fun j hj _ hx =>
    (Drift.aug (f := rest p d.g Tune.ein Reply.g w j) (large p) hx (p.decent hj w) (p.single hj w hw) ?_
      (h.reg p.wideIce.cozy hj hx.1)).symm
  exact (add_sub_cancel ..).trans ((p.rows hj w).ein _ hx.1)

theorem propagate (w : Word) (hw : w.Pure) (pay : m + 4 ≤ gain w)
    (a : Sings p.S p.ice.pad m (p.phase w) (rest p d.g Tune.ein Reply.g w)) :
    Sings p.S p.ice.pad m (p.phase w) (metric p w) := by
  have high : Sings p.S (wide p).pad m (p.phase w) (u p w) := by
    have src := (k.source w hw pay a).retune ((p.phase_vs_fold w).restrict (le p))
    obtain ⟨i,b,s,rfl⟩ := tags hw
    exact ((k.dual i b s).solve (sample p _) (Lift.aug ..) (k.thin i b s) src).retune
      ((p.fold_vs_phase _).restrict (le p))
  have v : Sings p.S (wide p).pad m (p.phase w) (tail p w) := by
    rw [← zero_add m]
    exact (high.fst.real_smul (.fixed ((belt p).fringe_omega.pow 2))).congr
      fun _ _ _ hx => smul_inv_smul₀ (pow_ne_zero _ (omega_pos_sea hx).ne') _
  have ext : Sings p.S p.ice.pad m (p.phase w) (tail p w) :=
    glue p v.order (fun _ hj _ hx hf => by rw [amp, foam p hj w hx hf, smul_zero])
  exact (ext.add ((k.fixed w).mono (by omega))).congr fun _ _ _ _ => sub_add_cancel ..

theorem leg (i s) :
    Bond p.S p.ice (-22) (p.phase (.leg i s)) (metric p (.leg i s)) :=
  ⟨p.phase_order _, k.propagate _ trivial (by simp [gain])
    (Sings.zero.congr fun _ _ _ _ => (sub_self _).symm)⟩

theorem pair (i s) :
    Sings p.S p.ice.pad (-44) (p.phase (.pair i s s)) (metric p (.pair i s s)) :=
  k.propagate _ (Eq.refl s) (by simp [gain])
    ((k.ein.two (k.leg (i+1) s) (k.leg (i+2) s)).congr
      fun _ _ _ _ => (add_sub_cancel_left ..).symm)

theorem sings_g (w : Word) (hw : w.Pure ∨ w = .soft) :
    Sings p.S p.ice.pad (-100) (p.phase w) (metric p w) := by
  rcases hw with h|rfl
  · obtain ⟨i,b,s,rfl⟩ := tags h
    cases b
    · exact (k.pair i s).mono (by decide)
    · exact (k.leg i s).value.mono (by decide)
  · exact ((k.songs .soft).mono (by decide)).congr fun _ hj _ hx =>
      ((p.book _ hj).calm.stencil _ hx).symm

/-! ## Bianchi receipts -/

variable [Mono.Theory] {j : K} {x : KV 4}

section
omit [WAction.Theory]

theorem receipt (hj : j ∈ p.S.set) (i b s) (hx : x ∈ p.ice.s) :
    Receipt d x (p.reply (tag i b s) j) := by
  refine (large p).receipt (p.decent hj _) (p.single hj _ (tagged ..)) ?_ ?_ hx
  · have hd : (0:ℝ) ≤ d.k := Nat.cast_nonneg _
    cases b <;> simp only [tag, Bool.false_eq_true, ↓reduceIte, Packet.price, Day.tickCost,
      Bianchi.wage] <;> rarith [hd]
  obtain ⟨lin,_,_,mode,slice⟩ := k.slice i b s
  obtain ⟨q,h⟩ := k.thin i b s _ hj
  have hr : Band.solo.rate ∈ Set.Icc σG (3*σG) :=
    ⟨by rw [Band.rate]; rarith, le_refl _⟩
  refine Bianchi.liquid (p := q) ((large p).abroad_ready hr) rfl lin mode slice (reg hj) ?_
  rw [sample]
  exact h.snd

theorem account (hj : j ∈ p.S.set) (s) {q} (f : Fund d x q) :
    Account d x q (fun i => (p.r j).leg i s) (fun i => (p.r j).pair i s s) :=
  have hx : x ∈ p.ice.s := f.cover mem_disc_self
  ⟨f, fun i => k.receipt hj i true s hx, fun i => k.receipt hj i false s hx,
    fun i => p.rows hj (.leg i s), fun i => p.rows hj (.pair i s s)⟩

end

theorem E_zero (hj : j ∈ p.S.set) (w : Word) (hw : w.Pure) (hx : x ∈ Yard) :
    (p.reply w j).E x = 0 := by
  refine zero_of_price fun q => ?_
  rw [← add_sub_cancel_right q (32*Bianchi.wage d)]
  obtain ⟨i,b,s,rfl⟩ := tags hw
  cases b
  · exact (k.account hj s ((large p).fund_yard hx)).pair i
  · exact (k.account hj s ((large p).fund_yard hx)).single i

theorem div_zero (hj : j ∈ p.S.set) (s) (hx : x ∈ Yard) :
    p.divergence s j x = 0 := by
  refine zero_of_price fun q => ?_
  rw [← add_sub_cancel_right q (32*Bianchi.wage d)]
  exact (k.account hj s ((large p).fund_yard hx)).cubic

theorem div_price [Letter.Theory] (hj : j ∈ p.S.set) (s) (hx : x ∈ p.ice.s) :
    Price (0.85 * (d.k : ℝ)) (p.divergence s j x) :=
  (k.account hj s ((large p).fund hx)).cubic.mono (by
    unfold Bianchi.wage; linarith only [(large p).high])

end Kit
end BulkMer

/-- Assembly of the conclusions given the linearized keys,
background and measure estimates. -/
theorem mer_of [Zoom] [Catalyst.Theory] [SpoolTheory] [Clef]
    [ArcTheory] [ElemTheory] [PorchTheory] [Cal.ZoomTheory] [WAction.Theory]
    [Mono.Theory] [Letter.Theory]
    {d : Day} {p : Packet d} {l V}
    (wall : WallMer.Kit p l)
    (opt : OptMer.Kit p V)
    (bulk : BulkMer.Keys p) : p.Mer :=
  have k : BulkMer.Kit p := ⟨wall.toStudio, bulk, wall.metric⟩
  { sings_y := wall.sings_y
    sings_m := wall.sings_m
    sings_g := k.sings_g
    E_zero hj w hw _ hx := k.E_zero hj w hw hx
    div_zero hj s _ hx := k.div_zero hj s hx
    div_price hj s _ hx := k.div_price hj s hx
    optical r _ hx := opt.optical r hx }

end

/-!
# Laurent: Geometry for meromorphic propagation

Assembly at ordinary apertures, width `p.rate` and `3σG`.
-/

section
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

namespace Green
open Letter Probe
variable {d : Day} (p : Packet d)

include p in
theorem stamps [Letter.Theory] : Stamps d :=
  stamp p.sound (BulkMer.large p).high

section
variable [ArcTheory] [ElemTheory] [Clef] [Letter.Theory]
  [SpoolTheory] [PorchTheory] [Catalyst.Theory]

theorem studio : Studio p := by
  have l := p.rate_bounds.1
  have cord S := Mesh.pad_mono (Mesh.cord_mono l (le_refl wallFee) (Set.Subset.refl S))
  have y := p.wideYard.cozy
  have g := p.wideIce.cozy
  have opt := p.reelCozy
  have h := stamps p
  have a {x} (hx : x ∈ p.yard.pad.s) := p.fringe_y.holAt g (yard_subset_ice hx)
  constructor
  · have f {x} (hx : x ∈ p.yard.pad.s) :=
      h.yy_factorsAt hx (a hx) mem_disc_self
    exact Lyre.of_tube (h.yy.restrict (cord _)) bundle (fun x u => HolAt u x)
      (fun b => b.bundle y) (fun b => b.reg y)
      (fun hx => (f hx).var1_bundle) (fun hx => (f hx).var2_bundle)
      (fun hx => (f hx).var3_bundle)
  · have f {x} (hx : x ∈ p.yard.pad.s) :=
      fabric_factorsAt d.toStage (a hx)
    exact Lyre.of_tube (h.fabric.restrict (cord _)) bundle (fun x u => HolAt u x)
      (fun b => b.bundle y) (fun b => b.reg y)
      (fun hx => (f hx).var1_bundle) (fun hx => (f hx).var2_bundle)
      (fun hx => (f hx).var3_bundle)
  · have f {x} (hx : x ∈ p.ice.pad.s) :=
      ein_factorsAt (p.fringe_g.holAt g hx)
    exact Lyre.of_tube (h.ein.restrict (cord _)) bundle (fun x u => HolAt u x)
      (fun b => b.bundle g) (fun b => b.reg g)
      (fun hx => (f hx).var1_bundle) (fun hx => (f hx).var2_bundle)
      (fun hx => (f hx).var3_bundle)
  · have f {x} (hx : x ∈ p.reel.pad.s) :=
      opt_factorsAt d.toStage d.seed.loft (y := (d.g,d.seed.a)) (p.sound.optics.holAt_a hx)
    exact Lyre.of_tube (h.opt_seed.restrict (Mesh.pad_mono (Mesh.disc_mono l .rfl)))
      (bundleOpt _) (fun x u => HolAt u.2 x)
      (fun b => b.bundle opt) (fun b => b.reg opt)
      (fun hx => (f hx).var1_bundleOpt) (fun hx => (f hx).var2_bundleOpt)
      (fun hx => (f hx).var3_bundleOpt)

end

/-! ## The phase words are signed letters and duets -/

open Mono Lift WallMer Day
open Bell (signed)

abbrev tune (i b s t x) := signed b (p.note i s (dilate t) x)

abbrev speed (i b t) := signed b (crestμ i (dilate t))

abbrev alive := { t | dilate t ≠ 0 }

theorem notes (w : Word) (hw : ¬ w.Pure) (hn : w ≠ .soft) :
    ∃ i b j c, tone p w = fun t x => tune p i b true t x + tune p j c false t x := by
  cases w with
  | leg => exact (hw trivial).elim
  | pair i s v =>
    cases s <;> cases v
    · exact (hw (Eq.refl false)).elim
    · exact ⟨i+2,true,i+1,true, by funext; exact add_comm _ _⟩
    · exact ⟨i+1,true,i+2,true,rfl⟩
    · exact (hw (Eq.refl true)).elim
  | mixed i s =>
    cases s
    · exact ⟨i,false,i,true, by funext; exact (sub_eq_neg_add ..)⟩
    · exact ⟨i,true,i,false, by funext; exact sub_eq_add_neg _ _⟩
  | soft => exact (hn rfl).elim

theorem speed_order (i b) : PointOrder p.S 2 (fun j => speed i b (p.S.t j)) := by
  let c := (2*K.pi * lambda i)⁻¹
  refine ((Order.const (signed b c)).scale 2).congr fun _ _ _ _ => ?_
  dsimp only
  rw [zpow_ofNat,smul_eq_mul,speed,crestμ,p.S.dilate_t,div_eq_mul_inv]
  cases b
  · exact mul_neg _ _
  · rfl

section
variable [Bell.Theory]

theorem song : CrestSong d p.m :=
  (Bell.Theory.crests p.sound).song p.eligible.slot p.eligible.even p.eligible.mirror

omit [Bell.Theory] in
private theorem color : Fringe disk 0.30 dilate :=
  fringe_dilate.mono (by norm_num)

theorem carol (i b) : Carol d disk alive (fun _ => p.m.chord) p.tilt
    (fun s => tone p (tag i b s)) (speed i b) := by
  have e : (fun s => tone p (tag i b s)) = tune p i b := by
    cases b
    · funext s t; exact tone_no ..
    · rfl
  rw [e]
  exact (song p).carol color i (p.J i) (p.eligible.clock i) b

theorem duet (w : Word) (hw : ¬ w.Pure) (hn : w ≠ .soft) :
    ∃ μ ρ, Duet d disk alive (fun _ => p.m.chord) (tone p w) μ ρ := by
  obtain ⟨i,b,j,c,e⟩ := notes p w hw hn
  rw [e]
  exact ⟨_,_,(song p).duet color i (p.J i) (p.eligible.clock i) b
    j (p.J j) (p.eligible.clock j) c⟩

end

/-! ## Working rates -/

abbrev Good (r : ℝ) := r ∈ Set.Icc σG (3*σG)

omit [Zoom] in
theorem solo : Good Band.solo.rate :=
  ⟨by rw [Band.rate]; rarith, le_refl _⟩

theorem rate [Catalyst.Theory] : Good p.rate := ⟨p.rate_bounds.1,p.rate_solo⟩

omit [Zoom] in
theorem wages {r} (hr : Good r) : r ∈ Set.Ioo 0 wallFee :=
  ⟨by rarith [hr.1], by unfold wallFee; rarith [hr.2]⟩

theorem wall_sub {r} (hr : Good r) {S} (h : S ⊆ d.soloIce.s) :
    Mesh.wall r S ≤ d.soloIce :=
  Mesh.cord_le_disc.trans (Mesh.disc_mono hr.1 h)

/-! ## The windows -/

variable [Bell.WindowTheory]

theorem listen {s x} (h : x ∈ lamp p s) : d.listening s p.m.chord x :=
  p.sound.ground.windows.opal_mono (by norm_num : (0.45 : K) ≤ _) h

variable [PorchTheory]

theorem sat {r} (hr : Good r) (s U) : (Mesh.wall r U).Sat (lamp p s) :=
  p.sound.ground.opal_sat_wall (by rarith [hr.1]) _ _ _ Tilt.flat s

variable [SpoolTheory]

theorem tilt {x} (hx : x ∈ Yard) (s) : x ∈ lamp p s ↔ x ∈ lamp p true :=
  p.sound.ground.opal_wall _ _ Tilt.flat _ _ hx

theorem wall {x} (hx : x ∈ Yard) : atWall x ∈ lamp p true → x ∈ lamp p true :=
  (p.sound.ground.opal_atWall _ _ Tilt.flat _ hx).mp

/-! ## Interior Einstein solves -/

namespace Interior
open Bianchi BulkMer

abbrev wideMesh (d : Day) (r : ℝ) := Mesh.wall r (sea d)

theorem satLit {r} (hr : Good r) (s) : (wideMesh d r).Sat (lit p s) := by
  intro x y hx hy
  refine and_congr (sat p hr s (sea d) hx hy) (not_congr ?_)
  exact sat_foam quarter hx hy

variable [Catalyst.Theory] [Bell.Theory] [Mono.Theory]

theorem solve {r} (hr : Good r) (i b s) :
    let D := desk (wideMesh d r) (lit p s)
    let φ := tone p (tag i b s)
    Key D (fun t => Phased (sea d) (φ t) (op d)) ∧
    D.Lined ∧ ∃ μ θ, Mode D φ μ θ ∧ Slice D θ (fun _ => d.booth.T) := by
  intro D φ
  obtain ⟨θ,_,pure,slice,near⟩ := (carol p i b).solo (D := D) s le_rfl (fun _ h => h.2)
    (wall_sub hr sea_subset_ice) (fun _ _ _ _ h => listen p h.1)
  have lin : D.Lined := .snd (satLit p hr s)
  refine ⟨?_,lin,_,_,pure.toMode,slice⟩
  have ready := (large p).abroad_ready hr
  have chord := (mem_gridBoxZ_set_k.mp p.slot.chord).1
  have curtain : Curtain D (abroad d r) p.tilt s := ready.opal_curtain _ _ chord
    (by norm_num : (0.45 : K) ≤ _) (v := 1/4) ⟨by norm_num, by norm_num⟩
    (fun _ _ _ _ => Iff.rfl)
  have k := (Mono.Theory.exterior ready lin).pure rfl pure slice curtain near
  rw [abroad_phys, washV] at k
  exact k

theorem keys : BulkMer.Keys p where
  dual i b s := ⟨⟨BulkMer.sub p,.rfl,(BulkMer.belt p).cozy,satLit p (rate p) s⟩,
    (solve p (rate p) i b s).1, (solve p solo i b s).1⟩
  slice i b s := (solve p solo i b s).2

end Interior

/-! ## Collar keys -/
namespace Collar
open Respond

abbrev mesh (r : ℝ) := Mesh.wall r Yard

structure At (r : ℝ) (l : H) : Prop where
  soft : Key (desk (mesh r) Set.univ) (fun _ => SoftWall Yard l)
  pair (i b) : Key (desk (mesh r) (lamp p true))
    (fun t => PureWall Yard l (fun s => tone p (tag i b s) t))
  mixed (w : Word) (hw : ¬ w.Pure) (hn : w ≠ .soft) :
    Key (desk (mesh r) (lamp p true)) (fun t => Phased Yard (tone p w t) l.yy)

variable [Bell.Theory] [Mono.Theory] {l : H}

theorem keysAt (a : Toll d l) {r} (hr : Good r) : At p r l := by
  let D := desk (mesh r) (lamp p true)
  have col : Mono.Collar D r wallFee :=
    ⟨rfl,.snd (sat p hr ..),wages hr,le_rfl⟩
  have hear s : D.On (fun _ => d.listening s p.m.chord) :=
    fun _ _ _ hx h => listen p ((tilt p hx s).mpr h)
  have sub : D.M ≤ d.soloIce := wall_sub hr yard_subset_ice
  have keys := Mono.Theory.collar D (fun _ => l)
  have bound := (a.bounds D hr rfl).1
  constructor
  · let U := desk (mesh r) Set.univ
    have use : Mono.Collar U r wallFee := ⟨rfl,.univ,wages hr,le_rfl⟩
    have wick : Wick U wallFee := fun _ _ _ _ _ _ => Iff.rfl
    obtain ⟨b,n⟩ := a.bounds U hr rfl
    exact (Mono.Theory.collar ..).soft use wick (wages solo) b n

  · intro i b
    have wick : Wick D wallFee := fun _ _ _ _ hx hy =>
      p.sound.ground.opal_setZ _ _ Tilt.flat true hx (price_z_yard hy)
    obtain ⟨θ,Δ,k⟩ := (carol p i b).bounce (D := D) le_rfl (fun _ h => h.2) sub hear
    have cg : d.soloG = l.g := a.g.symm
    rw [cg] at k
    exact keys.pure col wick bound k
  · intro w hw hn
    obtain ⟨_,_,e⟩ := duet p w hw hn
    obtain ⟨_,_,k,_⟩ := e (D := D) le_rfl (fun _ h => h.2) sub hear
    have cg : d.soloG = l.g := a.g.symm
    rw [cg] at k
    exact keys.mixed col bound k

variable [Catalyst.Theory]

theorem keys (a : Toll d l) : Keys p l :=
  have lo := keysAt p a (rate p)
  have hi := keysAt p a solo
  have lane : Lane p.yard narrow (lamp p true) :=
    ⟨p.solo_yard_le,.rfl,p.wideYard.cozy,sat p (rate p) _ _⟩
  { soft := ⟨⟨p.solo_yard_le,.rfl,p.wideYard.cozy,fun _ _ _ _ => Iff.rfl⟩,lo.soft,hi.soft⟩
    pair i b := ⟨lane,lo.pair i b,hi.pair i b⟩
    mixed w hw hn := ⟨lane,lo.mixed w hw hn,hi.mixed w hw hn⟩
    lamp_eq hx := tilt p hx
    lamp_wall hx := wall p hx }

theorem kit [SurfPool] [StressTheory] (s : Studio p) : ∃ l, WallMer.Kit p l := by
  obtain ⟨l,a⟩ := SurfPool.toll p.sound
  refine ⟨l,s,keys p a,?_,fun i => StressTheory.initial p i true⟩
  intro j hj w x hx
  refine a.lin_c hx (p.hol_y hj w hx) ?_
  filter_upwards [disc_mem_nhdsZ (x := x) wallFee] with y hy
  exact (p.decent hj w).skew y (Bianchi.yard_cover hx hy)

end Collar

/-! ## Optical solves -/

namespace Optical
open OptMer

section
omit [Bell.WindowTheory] [PorchTheory] [SpoolTheory]

private theorem sat_disc {r} {U T : Set (TS K)}
    (c : (Mesh.disc r U).Cozy) (s : (Mesh.disc r U).pad.Still T) :
    (Mesh.disc r U).Sat T := by
  intro x y hx hy
  obtain ⟨q,hq,h⟩ := mem_disc.mp hy
  have t : mon (q-r) ∈ delta := mem_delta.mpr ((Price.mon _).high (by rarith [hq]))
  have v : Price r (mon (-(q-r)) • (y-x)) :=
    ((Price.mon _).smul h).mono (by rarith)
  have z := s (c.path hx (.line ..) (mapsTo_line_disc x v)) t
  rwa [mon_neg, smul_inv_smul₀ (mon_pos _).ne', zero_smul, add_zero,
    add_sub_cancel ..] at z

abbrev shelf (r) := Mesh.disc r p.reel.s

variable [Clef]

theorem cozy {r} (hr : p.rate ≤ r) : (shelf p r).Cozy :=
  Mesh.cozy_disc fun _ hx => (disc_anti hr).trans (p.reelCozy.sub hx)

theorem hol_a [Catalyst.Theory] {j} (hj : j ∈ p.S.set) (w) {x} (hx : x ∈ p.reel.s) :
    HolAt (a p w j) x :=
  (p.decent hj w).raw.reel.fst.holAt (cozy p (p.rate_solo.trans (by
    norm_num [Band.rate]))) hx
end

omit [Bell.WindowTheory] [SpoolTheory] in
theorem away {x} (hx : x ∈ p.reel.s) : d.booth.seat x ∉ Yard := by
  have o := p.sound.optics
  intro h
  have n := ((price_z_yard h).high (show 0 < _ by norm_num [wallFee])).abs_lt_mon
  rw [mon_zero] at n
  exact (o.plain.seat_z o.abs_le hx).not_ge ((le_abs_self _).trans n.le)

variable [Catalyst.Theory]

section
variable [Clef]
omit [SpoolTheory]

theorem satLight {r} (hr : p.rate ≤ r) (s) : (shelf p r).Sat (light p s) :=
  sat_disc (cozy p hr) (((sat p (rate p) s _).still.preimage p.map_seat).mono
    (Mesh.pad_mono (Mesh.disc_mono hr .rfl)))

abbrev Shelf (r s) := desk (shelf p r) (light p s)

variable [Bell.Theory]

omit [PorchTheory] [Catalyst.Theory] [Clef] in
theorem cert {r} (h : Good r) (i b s) : ∃ δ, Mono.Optical (Shelf p r s)
    (fun _ => d.soloV) (Φ p (tag i b s)) (speed i b) δ :=
  (carol p i b).optical s le_rfl (fun _ k => k.2) (Mesh.disc_mono h.1 .rfl)
    (fun _ _ _ _ h => listen p h)

theorem keys [Mono.Theory] (i b s) :
    Dual p.reel (small p) (light p s)
      (fun t => Phased p.reel.s (Φ p (tag i b s) t) (Opt d.soloV)) := by
  have k {r} (h : Good r) (hr : p.rate ≤ r) :=
    Mono.Theory.optical (.snd (satLight p hr _)) (cozy p hr)
      (wages h).2.le (cert p h i b s).choose_spec
  exact ⟨⟨p.solo_reel_le,.rfl,p.reelCozy,satLight p le_rfl _⟩,
    k (rate p) le_rfl, k solo p.rate_solo⟩
end

variable [ArcTheory] [ElemTheory]

section
omit [Bell.WindowTheory] [SpoolTheory] [Catalyst.Theory]

include p
theorem pure_line {x} (hx : x ∈ p.reel.s) {a} (ha : HolAt a x) :
    OptMer.line d x (0,a) = Opt d.soloV a x := by
  have real (L : KC →ₗ[K] K) :
      difZ (Tune.opt d x) (d.g,d.seed.a) (0, L ∘ a) = L (difZ a x (d.soloV x)) := by
    rw [← ha.difZ_linear]
    refine HasDifZ.difZ (((p.sound.optics.edge hx).hasDifZ_pkl (ha.linear L)).congr_line ?_)
    exact .of_forall fun t => by
      change _ = d.booth.kl (d.g + t • 0) _ _ _
      rw [smul_zero, add_zero]
      rfl
  rw [OptMer.line, var1, tint, Mono.opt_eq ha]
  apply Tint.ext
  · rw [Tint.re_pack]
    change difZ (Tune.opt d x) (d.g,d.seed.a)
      (Tint.re (0 : KV 4 → Sq 4 KC), Tint.re a) = _
    rw [Tint.re_zero]
    exact real ((LinearMap.fst ..).comp (Tint.axes K KC).toLinearMap)
  · rw [Tint.im_pack]
    change difZ (Tune.opt d x) (d.g,d.seed.a)
      (Tint.im (0 : KV 4 → Sq 4 KC), Tint.im a) = _
    rw [Tint.im_zero]
    exact real ((LinearMap.snd ..).comp (Tint.axes K KC).toLinearMap)

omit [ElemTheory] in
theorem line_add [Letter.Theory] {x} (hx : x ∈ p.reel.s)
    {u v : OptFields KC} (a : HolAt u.2 x) (b : HolAt v.2 x) :
    OptMer.line d x (u+v) = OptMer.line d x u + OptMer.line d x v := by
  have f := opt_factorsAt d.toStage d.seed.loft (y := (d.g,d.seed.a))
    (p.sound.optics.holAt_a hx)
  rw [show OptMer.line d x = var1 (fun v : OptFields K =>
    d.booth.kl v.1 v.2 (clean d.seed.loft) x) (d.g,d.seed.a) from rfl]
  rw [f.var1_bundleOpt (u := u+v) (a.add b), f.var1_bundleOpt a, f.var1_bundleOpt b,
    bundleOpt_add _ a b]
  exact ((stamps p).opt_seed.sleeve hx).holAt.var1_linear.map_add _ _

end

omit [SpoolTheory] in
theorem kit [Clef] [Letter.Theory] [Bell.Theory] [Mono.Theory] (s : Studio p) :
    OptMer.Kit p d.soloV where
  toStudio := s
  dual := keys p
  cert i b s :=
    let ⟨_,h⟩ := cert p (rate p) i b s
    ⟨_,_,h,speed_order p i b⟩
  linear {j} hj w {x} hx := by
    have ha := hol_a p hj w hx
    rw [← pure_line p hx ha, ← line_add p hx ha (.const _)]
    exact congrArg _ (Prod.ext (zero_add _).symm (add_zero _).symm)
  away := away p

end Optical

omit [Zoom] in
theorem mer [Catalyst.Theory] [ArcTheory] [ElemTheory] [Letter.Theory] [Clef]
    [Bell.Theory] [Mono.Theory] [Respond.SurfPool] [WAction.Theory] [Cal.ZoomTheory]
    [StressTheory] : MerTheory := by
  constructor
  intro _ _ p
  have s := studio p
  obtain ⟨_,k⟩ := Collar.kit p s
  exact mer_of k (Optical.kit p s) (Interior.keys p)

end Green
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Laurent.Green.mer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
