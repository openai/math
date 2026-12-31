module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.CorePatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.MomentConservationLaws
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets

/-!
# Reports from physical fields; construction of the active bundle

Recover the outputs directly in physical fields and show `CastLaw`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ElasticDrive.Casting

open Analysis.AsymptoticField Packet Ride Set
open scoped FastPack
open Wake.Perturb
open PhysQ (sumQ)

variable [Scale] [Base]

section

variable (b : Bank) (x : Kit PhysQ) (y : Run PhysQ)

structure Reports (P : PhysQ → Prop) : Prop where
  n : P (n b x y)
  j : P (j b x y)
  push : P (push x y)

/-- Good geometry for reading reports. -/
structure Reads (w : Width) : Prop where
  mild : Mild x
  train : Reports b x y (Train w)

/-- Silence of the answers. -/
abbrev Muted := Reports b x y fun f => Silent (sumQ f)

end

variable {w : Width} {b : Bank} {x x' : Kit PhysQ} {y y' : Run PhysQ}

/-! ## Reading direct solutions -/

section

omit [Base] in
theorem read {f : Qpkt} (hf : CompactSym w f) {g} (e : playQ f = g) :
    Train w g ∧ sumQ g = intQ f := by
  cases e
  exact ⟨hf.train, PhysQ.sumQ_eq hf.intQ.t (playY_intQ f)⟩

variable [Challenge] [KPop] [DPop] [BaseLaw]
  [GratingSpectrum] [Solver] [Vacuum] [Elastic] [ActiveLaw] {μ : Bool} {d : Drive}

/-- In the single-phase class `CompactSym`, physical reporting gives
precisely the direct report. -/
theorem leg_bundle [GrateGood] (hm : Direct μ w) (hd : d.Equipped μ w) (b : Bank) :
    Reads b (d.wakeKit b) (leg μ b d) w ∧
    Muted b (d.wakeKit b) (leg μ b d) ∧
    finish b (d.wakeKit b) (leg μ b d) =
      playBundle b (d.kit b) (solve μ (d.kit b)) := by
  have ok := ActiveLaw.valid hm hd b
  let a := d.kit b
  let r := solve μ a
  have h : Ride.Good _ _ _ a r := ok.good
  let x := Kit.play a
  let y := Run.play r
  change Reads b x y w ∧ Muted b x y ∧ finish b x y = playBundle b a r
  have m := h.compact_m
  have u := h.compact_u
  have f := BaseLaw.m_compact (w := w) b
  have v := a.play_rr r (near_unit h.ready.near)
  have mn := read (g := n b x y) (m.sub f) (by rw [Kit.playQ_sub, Kit.play_m]; rfl)
  have mj := read (g := j b x y) ((m.mul u).sub (f.mul Compact.compact_speed)) (by
    rw [Kit.playQ_sub, Kit.playQ_mul, Kit.play_m, Kit.play_u]; rfl)
  have ma := read (g := push x y) (m.mul h.rr_sym).neg (by
    rw [deckQ.play.map_neg, Kit.playQ_mul, Kit.play_m, v]; rfl)
  rw [intQ.map_neg] at ma
  refine ⟨⟨play_mild h.ready, mn.1, mj.1, ma.1⟩, ?_, ?_⟩
  · exact ⟨mn.2.symm ▸ ok.out_good.n.silent, mj.2.symm ▸ ok.out_good.j.silent,
      ma.2.symm ▸ ok.good_raw.silent⟩
  apply Prod.ext
  · exact Prod.ext (Prod.ext (a.play_u r).symm (a.play_v r).symm)
      (Prod.ext (a.play_w r).symm (a.play_m r).symm)
  · exact Prod.ext v.symm (Prod.ext
      (Prod.ext mn.2 (Prod.ext mj.2 ((congrArg red ma.2).trans (red.map_neg _)))) ma.2)

end

/-! ## Compatibility from agreement of kits and runs -/

theorem match_front (h : Reads b x y w) (h' : Reads b x' y' w)
    (hx : RelKit Wake.Agrees x x') (hy : LinkedRun y y') :
    (finish b x y).Match (finish b x' y') := by
  have g := front_respects
  have k := g.result hx hy h.mild h'.mild
  have yn := h.train.n.sumQ_column h'.train.n (g.sub k.m (eqOn_refl ..))
  have yj := h.train.j.sumQ_column h'.train.j (g.sub (g.mul k.m k.u) (eqOn_refl ..))
  have ya := h.train.push.sumQ_column h'.train.push
    (fun _ hp => congrArg Neg.neg (g.mul k.m k.rr hp))
  exact ⟨k.u, k.v, k.w, k.m, ya, yn, yj, ya.red stable_front.column⟩

/-- Comparing a bundle run to a second run for the same kit: even if the two
do not agree everywhere (we use the direct masked run), silence transfers. -/
theorem muted (h : Reads b x y w) (h' : Reads b x y' w)
    (hy : y.All TrigonometricField.Silent) (hy' : y'.All TrigonometricField.Silent)
    (hm : Muted b x y') : Muted b x y := by
  let S := {x : QSite | Early (Frame.t x)}
  have g := here (S := S) (isOpen_early.preimage Frame.t.continuous)
  have r {f f'} (hf : TrigonometricField.Silent f)
    (hf' : TrigonometricField.Silent f') : Here S f f' :=
    fun _ hx => (hf _ hx.1 hx.2).trans (hf' _ hx.1 hx.2).symm
  have k := g.result (by constructor <;> exact eqOn_refl ..)
    ⟨r hy.du hy'.du, r hy.dv hy'.dv, r hy.dm hy'.dm⟩ h.mild h'.mild
  exact
    ⟨h.train.n.sumQ_silent h'.train.n (g.sub k.m (eqOn_refl ..)) hm.n,
     h.train.j.sumQ_silent h'.train.j (g.sub (g.mul k.m k.u) (eqOn_refl ..)) hm.j,
     h.train.push.sumQ_silent h'.train.push
       (fun _ hp => congrArg Neg.neg (g.mul k.m k.rr hp)) hm.push⟩

/-! ## Analyticity -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [IsUltrametricDist E] {X : E → Kit PhysQ} {Y : E → Run PhysQ} {S : Set E}

theorem rig (hx : RigOn X S) (hy : RigOn Y S)
    (h : ∀ e ∈ S, Reads b (X e) (Y e) w) :
    RigOn (fun e => finish b (X e) (Y e)) S := by
  have m := Kit.rig_m hx hy
  have u := Kit.rig_u hx hy
  have r := Kit.rig_rr hx hy (fun e he => (h e he).mild.area)
  have report {fn : E → PhysQ} (hr : RigOn fn S) (ht : ∀ e ∈ S, Train w (fn e)) :
      RigOn (fun e => sumQ (fn e)) S :=
    (Train.rig_sumQ w).comp hr ht
  have mass := report (fn := fun e => n b (X e) (Y e)) (m.sub (.const _))
    (fun e he => (h e he).train.n)
  have flux := report (fn := fun e => j b (X e) (Y e)) ((m.mul u).sub (.const _))
    (fun e he => (h e he).train.j)
  have raw := report (fn := fun e => push (X e) (Y e)) (m.mul r).neg
    (fun e he => (h e he).train.push)
  exact (Wake.rig_motion hx hy).prodMk
    (r.prodMk ((mass.prodMk (flux.prodMk (Asymptotic.RigOn.pmap raw red))).prodMk raw))

end

/-! ## Physics and estimates -/

variable [GratingSpectrum] {d : Drive}

/-- Data fed to the played equations. -/
structure Inlet (b : Bank) (d : Drive) (x : Kit PhysQ) : Prop extends Free x where
  m : x.m₀ = playQ (Base.m b + d.injection b)
  cont : x.cont₀ = 0
  area : x.Y = TrigonometricField.fst (d.Y b)
  delta : x.Z = TrigonometricField.fst d.Z
  fz : x.fz = -TrigonometricField.fst d.pz
  fa : x.fa = -TrigonometricField.fst d.pa

theorem inlet [GrateGood] [Challenge] [KPop] [DPop] [BaseLaw]
    (b : Bank) (d : Drive) : Inlet b d (d.wakeKit b) := by
  have z := playQ.map_zero
  have fr : Free (d.wakeKit b) := ⟨z, z, z, z⟩
  refine ⟨fr, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Kit.play_cont₀ _).symm.trans (by rw [Tick.kit_cont _ _ (BaseLaw.m_free _)]; exact z)
  · rw [Drive.Y, ← playQ_liftQ, liftQ.map_add, Kit.playQ_add]
    rfl
  · rw [fr.Z_eq, Drive.Z, ← playQ_liftQ]
    rfl
  · rw [Drive.pz, ← playQ_liftQ, vert_liftQ.gz]
    exact playQ.map_neg _
  · rw [Drive.pa, ← playQ_liftQ, vert_liftQ.da]
    exact playQ.map_neg _

namespace Inlet

variable (h : Inlet b d x)
include h

theorem physics (hy : x.residual y = 0) :
    Bundle.Physics (Wake.motion x y) (x.rr y)
      (TrigonometricField.fst (d.Y b)) (TrigonometricField.fst d.Z)
        (TrigonometricField.fst d.pz) (TrigonometricField.fst d.pa) := by
  rw [← h.area, ← h.delta]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · exact eq_sub_of_add_eq ((h.horizontal hy).trans h.fz)
  · exact eq_sub_of_add_eq ((h.azimuthal hy).trans h.fa)
  · exact (h.cont_eq hy).trans h.cont
  · change x.w y = Grid.damp * (x.u y - Grid.speed + _ * x.v y)
    rw [h.u_eq, h.v_eq, add_sub_cancel_left]
    rfl

variable (hy : y.All TrigonometricField.Silent) (p : QSite)
  (hp : p ∈ physQ.dom) (he : Early (Frame.t p))
include hy hp he

theorem early_u : x.u y p = Grid.speed (R := PhysQ) p := by
  rw [h.u_eq, TrigonometricField.add_apply, hy.du _ hp he, add_zero]

theorem early_v : x.v y p = 0 := by
  rw [h.v_eq, hy.dv _ hp he]

omit h [Base] [GratingSpectrum] in
theorem early_w : x.w y p = 0 :=
  (hy.du.add (hy.dv.mul_left _)).mul_left _ p hp he

theorem early_m : x.m y p = playQ (Base.m b + d.injection b) p := by
  rw [Kit.m, h.m, TrigonometricField.add_apply, hy.dm _ hp he, add_zero]

end Inlet

section

variable [Challenge] {r : Wake.Reference}

theorem trains (h : Inlet b d x)
    (hr : r.Good) (hx : Wake.Near w r x) (hy : Wake.Success w r x y) :
    (finish b x y).Trains w := by
  have u := Wake.Facts.speed w
  have a := hx.estimates hr
  refine ⟨?_, ?_, hy.drift, a.m₀.add_same hy.bound.dm, hy.rr⟩
  · change Wake.Bound w 1 (x.u y)
    rw [h.u_eq]
    exact u.add_same hy.bound.du
  · change Wake.Bound w 1 (x.v y)
    rw [h.v_eq]
    exact hy.bound.dv

end

section

omit [GratingSpectrum]

variable [Challenge] [KPop] [DPop] [BaseLaw]
  (ht : (finish b x y).Trains w)
include ht

theorem reports : Reports b x y (Wake.Bound w 1) := by
  have m : Wake.Bound w 1 (m₀ b) :=
    (BaseLaw.m_compact b).trainBound
      (EquippedProof.sole (BaseLaw.m_base b).toBase.sole
        (Cost.const_nonneg zero_le_one) (fun _ _ _ =>
          (norm_at_le ..).trans ((BaseLaw.m_norm b).trans (show _ ≤ 1 by tfast))))
  have j : Wake.Bound w 1 (j₀ b) := by
    rw [j₀, Kit.playQ_mul]
    exact (m.mul (Wake.Facts.speed w)).mono (by simp)
  exact ⟨ht.m.sub_same m,
    ((ht.m.mul ht.u).mono (by simp)).sub_same j,
    (ht.m.mul ht.rr).neg.mono (by simp)⟩

theorem reads (hm : Mild x) : Reads b x y w :=
  have p := reports ht
  ⟨hm, p.n.train, p.j.train, p.push.train⟩

theorem norm_bound : ‖finish b x y‖ ≤ 1 := by
  have p := reports ht
  have a := p.push.sumQ
  have g := a.red p.push.train.sumQ.z
  exact max_le
    (max_le (max_le ht.u.norm ht.v.norm) (max_le ht.w_drift.norm ht.m.norm))
    (max_le ht.rr.norm (max_le
      (max_le p.n.sumQ.norm_const (max_le p.j.sumQ.norm_const g.norm_const))
      a.norm_const))

end

variable [Challenge] [KPop] [DPop] [BaseLaw]
  [Vacuum] [Reference]

theorem good (h : Inlet b d x) (hd : d.OK w b)
    (hy : star (Wake.motion x y) = Wake.motion x y ∧ star (x.rr y) = x.rr y)
    (hm : Mild x) (hs : y.All TrigonometricField.Silent) (he : x.residual y = 0)
    (ht : (finish b x y).Trains w)
    (p : Muted b x y) :
    Bundle.Good w b d (finish b x y) := by
  have u := congrArg Motion.u hy.1
  have m := congrArg Motion.m hy.1
  have mf : Wake.Conj (m₀ b) (m₀ b) := Wake.play_star (BaseLaw.m_base b).real
  have jf : Wake.Conj (j₀ b) (j₀ b) := by
    rw [j₀, Kit.playQ_mul]
    exact conj.mul mf conj.speed
  have t := (reads ht hm).train
  have n : Packet.Good w (sumQ (n b x y)) :=
    ⟨t.n.sumQ, p.n, t.n.sumQ_real (conj.sub m mf)⟩
  have j : Packet.Good w (sumQ (j b x y)) :=
    ⟨t.j.sumQ, p.j, t.j.sumQ_real (conj.sub (conj.mul m u) jf)⟩
  have a : Packet.Good w (raw x y) :=
    ⟨t.push.sumQ, p.push, t.push.sumQ_real (IsSelfAdjoint.neg (conj.mul m hy.2))⟩
  exact
    { input := hd
      physics := h.physics he
      real := hy.1
      norm := norm_bound ht
      early_u := h.early_u hs
      early_v := h.early_v hs
      early_w := Inlet.early_w (x := x) hs
      trains := ht
      output := ⟨n, j, a.red⟩
      raw := a
      n := t.n.playY_sumQ
      j := t.j.playY_sumQ
      raw_eq := t.push.playY_sumQ.trans (qBand.total.map_neg _)
      g := rfl }

end HarmonicTransfer.ElasticDrive.Casting

/-! ## Solution -/

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Ride
open scoped FastPack

namespace Casting

open Wake.Perturb

variable [Scale] [Challenge] [Base] [GratingSpectrum] [Vacuum] [Solver] [Reference]
  [Wake.Factory] [Admission] [Wake.Law] {b : Bank} {d : Drive}

theorem success (w : World) (h : d.OK w.width b) :
    Wake.Success w.width (wakeRef b) (d.wakeKit b) (d.wakeRun b) :=
  Wake.Law.solves w (Admission.ref b) (Admission.near h)

variable [KPop] [DPop] [BaseLaw] [GrateGood]

theorem train (w : World) (h : d.OK w.width b) : (bundle b d).Trains w.width :=
  trains (inlet _ _) (Admission.ref _) (Admission.near h) (success w h)

theorem canRead (w : World) (h : d.OK w.width b) :
    Reads b (d.wakeKit b) (d.wakeRun b) w.width :=
  reads (train w h) (mild (Admission.ref b) (Admission.near h))

theorem rig_bundle (w : World) (b : Bank) :
    RigOn (bundle b) {d | d.OK w.width b} := by
  let s := {d : Drive | d.OK w.width b}
  have k := Drive.rig_kit (s := s) b
  have a : RigOn (fun d => d.wakeKit b) s := k.cmap Kit.play
  have r : RigOn (fun d => d.wakeRun b) s :=
    (Wake.Law.rig w (Admission.ref b)).comp a (fun _ => Admission.near)
  exact rig a r (fun _ => canRead w)

variable [SolverLaw] [Elastic] [ActiveLaw]

omit [SolverLaw] in
theorem bundle_good (w : World) (h : d.OK w.width b) :
    Bundle.Good w.width b d (bundle b d) := by
  have g := success w h
  have c := canRead w h
  have u := Admission.equipped h true
  have a := direct_mask w.width
  have v := ActiveLaw.valid a u b
  have rr : (d.kit b).All IsReal := v.kit_real
  have hy := Wake.Law.real w (Admission.ref b) (Admission.near h)
    ⟨Wake.play_star rr.b₀, Wake.play_star rr.v₀, Wake.play_star rr.m₀,
     Wake.play_star rr.Y₀, Wake.play_star rr.Z₀, Wake.play_star rr.dY,
     Wake.play_star rr.fz, Wake.play_star rr.fa, Wake.play_star rr.fm⟩
  have z := calm v.good
  have s : (leg true b d).All TrigonometricField.Silent :=
    ⟨z.du.2, z.dv.2, z.dm.2⟩
  obtain ⟨readLeg, q, -⟩ := leg_bundle a u b
  exact good (inlet b d) h hy c.mild g.silent g.equation (train w h)
    (muted c readLeg g.silent s q)

theorem law : CastLaw where
  eq_play {b d} h := by
    change finish _ _ _ = _
    rw [leg_narrow h]
    exact (leg_bundle (fun _ => rfl) (Admission.equipped h false) b).2.2
  mixed w {d d' b} h h' hg hy hp := by
    obtain ⟨a, -, e⟩ := leg_bundle (direct_mask _) h' b
    rw [← e]
    have f : Kit.Rel AtFront AtFront (d.kit b) (d'.kit b) := Drive.rel_front hg hy hp b
    exact (match_front (canRead w h) a (play_front f) (leg_mixed w h h' f)).output
  good w _ _ h := bundle_good w h
  early_m w _ _ h := (inlet _ _).early_m (success w h).silent
  rig := rig_bundle
  front w {b d d'} h h' hg hy hp :=
    have f : Kit.Rel AtFront AtFront (d.kit b) (d'.kit b) := Drive.rel_front hg hy hp b
    match_front (canRead w h) (canRead w h') (play_front f) (wake_front w h h' f)

end Casting

public theorem buildCast :
    WStep (Admission SolverLaw ActiveLaw GrateGood
      BaseLaw Wake.Law)
      (: CastLaw) := by
  filter_upwards
  intros
  exact Casting.law

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
