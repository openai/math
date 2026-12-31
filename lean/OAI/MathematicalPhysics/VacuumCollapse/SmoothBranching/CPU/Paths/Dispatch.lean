module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Tour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Cable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Dispatch

For packet pairs at gates with appropriate frequency and stamps,
resolution into contributions by the individual routes. `WireAPI`: transmission estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow Ultra.LocalTools Ultra.UPar

section
open Ultra Param Pass Geo Code Stab Cal Ch Set

local notation "ly" => Budget.level YY

/-! ## Follow at both ends

Conclusion on sign: to pair substantially with a **positively**
oriented receiver packet, travel must use the positive sign in the
short-step expansion, and the emitting packet must have positive
orientation too.
-/

def Faces (k q : Hy (V 4)) : Prop := Dust.fine.Has (dirErr k q)

namespace Faces

variable {k q r : Hy (V 4)}

theorem symm (h : Faces k q) : Faces q k :=
  Close.symm h

theorem trans (h : Faces k q) (g : Faces q r) : Faces k r :=
  Close.trans h g

theorem no_neg (h : Faces k q) (nk : Ev (k ≠ 0)) : ¬ Faces (-k) q := by
  intro g
  have t := h.trans g.symm
  have e : Ev (dirErr k (-k) = 2) := nk.mono fun n => by
    rw [dirErr,norm_neg,smul_neg,sub_neg_eq_add,← two_smul ℝ,norm_smul,
      norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)]
    norm_num
  change dirErr k (-k) ≺[ly] 1 at t
  exact t (by ugrow [e])

theorem polar {b : Hy Beam} (h : Faces b.k q) (nk : Ev (b.k ≠ 0))
    {v : Bool} (g : Faces (b.polar v).k q) : v = true := by
  cases v
  · exact (h.no_neg nk g).elim
  · rfl

end Faces

variable [Scale]

section
variable [Clock] [Drum]
  {B : Hy Beam} {σ u s : Hy ℝ} {f : Hy Track} (m : Match B σ u f s)
include m

theorem Match.tracks :
    Close (.fare m.tiny) B.x (f.beam g₀ s).x ∧ Like (.fare m.tiny) B.k (f.beam g₀ s).k := by
  have h := m.diff
  unfold Beam.diff Beam.freq at h
  refine ⟨?_,m.ne,?_⟩
  · change ‖B.x - _‖ ≲[sub] _
    ugrow [h]
  · change _ / _ ≲[sub] _
    ugrow [h]

theorem Match.tracks_weaker {a : Hy ℝ} (ok : Scale.Ok)
    (c : hh ^ a ≺[sub] 1) (le : Ev (a ≤ matchRate σ u)) :
    Close (.fare c) B.x (f.beam g₀ s).x ∧ Like (.fare c) B.k (f.beam g₀ s).k :=
  ⟨Budget.Bound.trans m.tracks.1 (ok.rpow_le le),
   m.ne,Budget.Bound.trans m.tracks.2.2 (ok.rpow_le le)⟩

theorem Match.faces : Faces B.k (f.beam g₀ s).k :=
  m.tracks.2.dirErr.tiny

theorem Match.glint : Glint .fine B (f.beam g₀ s) := m.small
end

variable [Device] [Annual] [Built] [Ribbons]

structure Addressed (c : Hy Cable) (b b' : Hy Beam) : Prop where
  emits : StampOn .logic c.g c.i
  receives : Stamp c.t.gate c.j
  src : Glint .fine b c.left.stamp
  dst : Glint .fine b' c.right.stamp

/-- Packet configuration. Apertures broad enough for both wire
pricing and exact scheduled matching. -/
@[upar_def] def lip : Hy ℝ := 0.67*σ0

structure AtGates (c : Hy Cable) (b b' : Hy Beam) : Prop extends Addressed c b b' where
  left : Mic lip c.left.center b.x
  right : Mic (0.90*σ0) c.right.center b'.x
  direction : Faces b'.k c.right.stamp.k

namespace Addressed
variable {c : Hy Cable} {b b' : Hy Beam} (a : Addressed c b b')
include a

theorem neg : Addressed c b.neg b'.neg := by
  refine ⟨a.emits,a.receives,?_,?_⟩
  · simpa only [Glint,Beam.gap_neg_left] using a.src
  · simpa only [Glint,Beam.gap_neg_left] using a.dst

variable [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK]
    [Bench] [Stock] [Colors] [RibbonsOK]

theorem leftCue : Cue c.src c.i := .left a.emits
theorem rightCue : Cue c.dst c.j := .right a.receives

theorem here {s : Hy ℝ} (t : Close .fine s b.time) :
    Here s c.τ :=
  ⟨c.i,(NearTime.of_lim a.emits.ok (t.trans a.src.time).symm.real.lim).trans a.leftCue.near.symm,
    .of_forall rfl⟩

variable [Drum] [Badges] [Geo.WireAPI]

theorem connect {s t : Hy ℝ} {f : Hy Track} (tr : Travels g₀ s t f)
    (src : Glint .fine b (f.beam g₀ s)) (dst : Glint .fine b' (f.beam g₀ t)) :
    Connected c.τ s t f c.g c.t c.i c.j :=
  Geo.WireAPI.connect a.emits a.receives tr (a.here src.time.symm)
    (src.symm.trans a.src) (dst.symm.trans a.dst)

theorem apart : ¬ Glint .fine b b' :=
  fun g => Geo.WireAPI.apart a.emits a.receives (a.src.symm.trans (g.trans a.dst))

end Addressed

theorem glint_of_polar {b c : Hy Beam} (p : Close .fine b.x c.x)
    {v : Bool} (f : Faces (b.polar v).k c.k) :
    Glint .fine b c := by
  refine .mk p ?_
  have h := Dust.Has.axisErr f
  cases v
  · change Dust.fine.Has (axisErr (-b.k) c.k) at h
    simpa only [axisErr_neg_left] using h
  · exact h

theorem atGates {c : Hy Cable} {b b' : Hy Beam}
    (s : StampOn .logic c.g c.i) (t : Stamp c.t.gate c.j)
    (l : Mic lip c.left.center b.x) (r : Mic (0.90*σ0) c.right.center b'.x)
    {v : Bool} (d : Faces (b.polar v).k c.left.stamp.k)
    (d' : Faces b'.k c.right.stamp.k) :
    AtGates c b b' :=
  ⟨⟨s,t,glint_of_polar l.tiny d,glint_of_polar r.tiny (v := true) d'⟩,l,r,d'⟩

theorem negligible_steps {E : Type} [SeminormedAddCommGroup E] {x y z : Hy E}
    (h : ‖x-y‖ ≺[powb] 1) (g : ‖y-z‖ ≺[powb] 1) :
    ‖x-z‖ ≺[powb] 1 := by
  have b : Ev (‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [b,h,g]

variable [Gait] [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK]
    [Bench] [Stock] [Colors] [RibbonsOK] [Drum] [Badges] [Geo.WireAPI]
    {D : Hy Shot} {T : Hy Trace} {c : Hy Cable}

namespace Viable

variable (v : Viable D T) (a : Addressed c D.b D.b')
include v a

theorem connect : Connected c.τ T.s T.t T.f c.g c.t c.i c.j :=
  a.connect v.travels v.src.glint v.tgt.glint

theorem oriented : Faces D.b.k c.left.stamp.k ∧ Faces D.b'.k c.right.stamp.k :=
  ⟨v.src.faces.trans (v.connect a).left.2,v.tgt.faces.trans (v.connect a).right.2⟩

variable [TravelAPI] [PermitAPI] [GatePermitAPI]

theorem equal_rate : Ev (D.u = D.u') := by
  by_contra ne
  have lt : Ev (-D.u < -D.u') := filter_all _ =>
    neg_lt_neg (lt_of_le_of_ne ¡v.mono (Ne.symm ¡(ev_not.mpr ne)))
  refine GatePermitAPI.out_nonred a.emits (v.connect a).left.1
    (PermitAPI.drop v.alive v.travels ?_)
  ugrow [v.src.rate,v.tgt.rate,
    (v.ok.rpow_lt_rpow (v.tgt.std.map (-·)) (v.src.std.map (-·))).mpr lt]

end Viable

namespace BothSigns

variable [Green] {n : Hy Fld} (h : BothSigns D n) (a : AtGates c D.b D.b')
include h a

theorem negligible_neg : ‖D.neg.read 1‖ ≺[powb] 1 := by
  intro nn
  obtain ⟨_,v,_⟩ := h.neg.viable .one nn
  have g := (v.oriented a.toAddressed.neg).2
  apply g.no_neg v.tgt.ne
  simpa only [Shot.neg,Beam.neg_k,neg_neg] using a.direction

theorem positive : ‖D.wPair n - D.read 1‖ ≺[powb] 1 := by
  refine negligible_steps h.sum ?_
  simpa using h.negligible_neg a

theorem travels (nn : 1 ≲[powb] ‖D.wPair n‖) : ∃ T : Hy Trace, Viable D T := by
  rcases w_branch nn h.sum with g|g
  · obtain ⟨_,v,_⟩ := h.pos.viable .one g.2
    exact ⟨_,v⟩
  exact (h.negligible_neg a g.2).elim

end BothSigns
end

section
open Ultra Param Pass Geo Code Stab Cal Ch Set

local notation "ly" => Budget.level YY

/-! ## Keeping the same frequency ratios

The rough packet connection has a common stamp-relative amplitude K.
For a viable trace, routing gives locking with a common amplitude q;
we show q/K is near 1 and get the transmission estimates in frequency.
-/

def ratio (f : Face) (b : Beam) := b.freq * ‖f.stamp.k‖⁻¹

section
variable {d : Dust} {k q : Hy ℝ} {f : Hy Face} {b : Hy Beam}

theorem like_slope (h : SharpFace f) {x y : Hy (V 4)} (l : Close d x y)
    (p : Close .fine x f.center) :
    Like d (f.slope x) (f.slope y) :=
  .of_close ((Slope.freq h).halo p).2.2
    (l.val.down (Slope.lip h p ((show Close .fine _ _ from l.tiny).symm.trans p)))

theorem like_congr {E : Type} [NormedAddCommGroup E] {x y z : Hy E}
    (h : Like d x y) (e : Ev (y = z)) : Like d x z :=
  h.trans (.of_eq h.ne e)

theorem stamp_freq (h : SharpFace f) : ‖f.stamp.k‖ ≐[ly] 1 :=
  (Slope.freq h).center.2

theorem stamp_nz (h : SharpFace f) : Ev (f.stamp.k ≠ 0) :=
  nz_iff.mpr (by ugrow [stamp_freq h])

theorem ratio_like (h : SharpFace f) (p : Ev (0 < q))
    (c : Like d b.k (q • f.stamp.k)) :
    Like d (ratio f b) q := by
  refine like_congr (c.norm.mul (Like.inv (Like.refl (nz_iff.mp (stamp_nz h))))) ?_
  filter_upwards [p,nz_iff.mp (stamp_nz h)] with _ p n
  rw [norm_smul,Real.norm_of_nonneg p.le,mul_assoc,mul_inv_cancel₀ n,mul_one]

variable [Scale] [Fact Scale.Ok]

def coarseDust : Dust :=
  .fare (a := e) ((Fact.out : Scale.Ok).strict_rpow (by upar) (by upar))

theorem onBand_iff (h : SharpFace f) (p : Ev (0 < q)) :
    OnBand q f b ↔ Like coarseDust b.k (q⁻¹ • f.stamp.k) := by
  change Close coarseDust (q • b.k) f.stamp.k ↔ _
  constructor
  · intro c
    have n := p.mono ne_of_gt
    exact (like_congr ((Like.of_close (stamp_freq h).2 c.symm).smul_same
      (n.mono inv_ne_zero)) (n.mono (inv_smul_smul₀ · _))).symm
  · intro c
    exact ((like_congr (c.smul_same (p.mono ne_of_gt))
      (p.mono (fun p => smul_inv_smul₀ p.ne' _))).symm.close (stamp_freq h).1).symm

theorem band_iff (h : SharpFace f) (p : Ev (0 < q)) (k₀ : Ev (0 < k))
    (c : Like coarseDust b.k (k • f.stamp.k)) :
    OnBand q f b ↔ Like coarseDust k q⁻¹ :=
  (onBand_iff h p).trans ⟨fun g =>
    (ratio_like h k₀ c).symm.trans (ratio_like h (p.mono inv_pos.mpr) g),
    fun l => c.trans (l.smul_of_same (stamp_nz h))⟩

end

variable [Scale] [Fact Scale.Ok]

theorem valid_scale : Scale.Ok := Fact.out

section

variable {k q : Hy ℝ} {f : Hy Face} {b w : Hy Beam}

theorem lock_stamp (h : SharpFace f) (l : Locked w f q) (p : Close .fine w.x f.center)
    {d : Dust} (x : Close d w.x f.center)
    (weak : ∀ z : Hy ℝ, z ≲[sub] hh ^ (0.4*σ0) → d.Has z) :
    Like d w.k (q • f.stamp.k) := by
  have s := like_slope h x p
  refine Like.trans ?_ (s.smul_same (l.pos.mono ne_of_gt))
  apply Like.symm
  refine ⟨filter_all _ => smul_ne_zero (¡l.pos).ne' ¡s.1,weak _ ?_⟩
  have g := l.cov
  simp only [norm_smul, norm_sub_rev, Real.norm_eq_abs] at g ⊢
  ugrow [g,l.pos,((Slope.freq h).halo p).2,level_le_sub]

theorem lock_fine (h : SharpFace f) (l : Locked w f q) (p : Close .fine w.x f.center) :
    Like .fine w.k (q • f.stamp.k) :=
  lock_stamp h l p p fun _ h => by
    have tiny : hh^(0.4*σ0) ≺[sub] 1 := valid_scale.strict_rpow (by upar) (by upar)
    change _ ≺[ly] 1
    ugrow [h,tiny,level_le_sub]

def grain : Dust :=
  .fare (a := 0.32) (valid_scale.strict_rpow (by upar) (by upar))

structure LockedEnd (b w : Hy Beam) (f : Hy Face) (q : Hy ℝ) : Prop where
  phase : Locked w f q
  sharp : SharpFace f
  near : Mic (0.65*σ0) f.center w.x
  pos : Close grain w.x b.x
  freq : Like grain b.k w.k

namespace LockedEnd

variable (l : LockedEnd b w f q)
include l

theorem like {a : Hy ℝ} (p : hh ^ a ≺[sub] 1) (e : Ev (a ≤ 0.4*σ0)) :
    Like (.fare p) b.k (q • f.stamp.k) :=
  Like.trans (y := w.k) ⟨l.freq.1,Budget.Bound.trans l.freq.2
    (valid_scale.rpow_le (by upar [e]))⟩
    (lock_stamp l.sharp l.phase l.near.tiny
      (l.near.bound.trans (valid_scale.rpow_le (by upar [e])))
      fun _ h => h.trans (valid_scale.rpow_le e))

theorem band (p : Ev (0 < k)) :
    OnBand k f b ↔ Like coarseDust q k⁻¹ :=
  band_iff l.sharp p l.phase.pos (l.like _ (by upar))

theorem ratio_fine : Like .fine (ratio f b) q :=
  let v : Like coarseDust _ _ := ratio_like l.sharp l.phase.pos (l.like _ (by upar))
  ⟨v.1,v.2.tiny⟩

theorem angle : dirErr b.k f.stamp.k ≲[sub] hh ^ (0.20*σ0) := by
  uswap (show _ ≲[sub] hh ^ (0.20*σ0) from
    (l.like (valid_scale.strict_rpow (a := 0.20*σ0) (by upar) (by upar)) (by upar)).dirErr)
  exact l.phase.pos.mono fun p => dirErr_smul_right _ _ p

theorem align : dirErr b.k (f.slope b.x) ≲[sub] hh ^ (0.2:ℝ) :=
  have bl : grain.Has (dirErr b.k (f.slope b.x)) :=
    Close.trans l.freq.dirErr (Close.trans
      (show grain.Has (dirErr w.k (f.slope w.x)) from l.phase.dir)
      (like_slope l.sharp l.pos l.near.tiny).dirErr)
  Budget.Bound.trans bl (valid_scale.rpow_le (by upar))

end LockedEnd
end

variable [Device] [Annual] [Built] [Ribbons] [Drum] [Gait]

structure Sent (c : Hy Cable) (D : Hy Shot) : Prop extends AtGates c D.b D.b' where
  high : Ev (0.99 ≤ D.u ∧ 0.99 ≤ D.u' ∧ D.σ = 1/3 ∧ D.σ' = 1/3)
  slip : Ev (c.τ.N c.bank = c.N)

structure Dispatch (c : Hy Cable) (D : Hy Shot) (T : Hy Trace)
    (p : Hy Route) (q : Hy ℝ) : Prop extends Viable D T where
  along : Along c p
  left : LockedEnd D.b (T.f.beam g₀ T.s) c.left q
  right : LockedEnd D.b' (T.f.beam g₀ T.t) c.right q
  srcTouch : Touch T.f T.s c.left
  dstTouch : Touch T.f T.t c.right
  stop {r : Hy ℕ} : Ev (r < tip p) →
    Visit T.s T.t T.f (c.spark p r) ∧ NarrowAt T.f (c.spark p r) q c.Q

variable [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK]
    [Bench] [Stock] [Colors] [RibbonsOK] [Badges] [Geo.WireAPI] [TravelAPI]

theorem Viable.dispatch {c : Hy Cable} {D : Hy Shot} {T : Hy Trace}
    (v : Viable D T) (a : Sent c D) :
    ∃ p q, Dispatch c D T p q := by
  have g := v.connect a.toAddressed
  obtain ⟨p,r⟩ := g.via _ a.slip
  obtain ⟨s,x⟩ := v.src.tracks_weaker v.ok
    (v.ok.strict_rpow (a := 0.32) (by upar) (by upar))
    (NarrowWhenHigh.rate (fun _ => a.high.right.right.left) a.high.left)
  obtain ⟨t,y⟩ := v.tgt.tracks_weaker v.ok
    (v.ok.strict_rpow (a := 0.32) (by upar) (by upar))
    (NarrowWhenHigh.rate (fun _ => a.high.right.right.right) a.high.right.left)
  have sl : Mic (0.65*σ0) c.left.center (T.f.beam g₀ T.s).x :=
    (a.left.mono (by upar)).trans ((show Mic 0.32 _ _ from
      ⟨s.symm.tiny,s.symm⟩).mono (by upar))
  have tr : Mic (0.65*σ0) c.right.center (T.f.beam g₀ T.t).x :=
    (a.right.mono (by upar)).trans ((show Mic 0.32 _ _ from
      ⟨t.symm.tiny,t.symm⟩).mono (by upar))
  obtain ⟨q,l,d,n⟩ := r.narrow (v.fast.of_le v.ok (by upar [a.high.right.left])) sl.bound
  exact ⟨p,q,v,r.path.mono (fun u => Finset.mem_filter.mpr u),
    ⟨l,a.leftCue.soft.sharp,sl,s.symm,x⟩,⟨d,a.rightCue.soft.sharp,tr,t.symm,y⟩,
    g.left,g.right,fun k => ⟨r.visit (tip_iff.mp k),n _ (tip_iff.mp k)⟩⟩

end

section
open Ultra Param Pass Geo Code Stab Cal Ch Set

local notation "ly" => Budget.level YY

/-! ## Scheduling on a manifest

The trims of the dispatched route are clear; those of
other routes wouldn't pass (spark resolution). Shade
apertures are on the plateau on narrow visits.
-/

variable [Scale] [Device] [Drum] [Fact Scale.Ok]

structure Call (T : Hy Trace) (f : Hy Face) (t q : Hy ℝ) : Prop where
  glint : Glint .fine (T.f.beam g₀ t) f.stamp
  lock : Locked (T.f.beam g₀ t) f q

namespace Call

variable {T : Hy Trace} {f g : Hy Face} {t s q : Hy ℝ} (h : Call T f t q)
include h

theorem congr (e : Ev (f = g)) (time : Ev (t = s)) :
    Call T g s q := by
  obtain ⟨a,⟨p,b,c,d⟩⟩ := h
  refine ⟨?_,p,?_,?_,?_⟩
  · change _ ≺[ly] 1
    uswap a.tiny
    exact filter_all _ => by rw [¡e,¡time]
  · uswap b
    exact filter_all _ => by rw [¡e,¡time]
  · uswap c
    exact filter_all _ => by rw [¡e,¡time]
  · uswap d
    exact filter_all _ => by rw [¡e,¡time]

theorem k {M K : Hy ℝ} (f₀ : SharpFace f)
    (m : Ev (0 < M ∧ Factor M ‖sp f.stamp.k‖ 1))
    (p : Ev (0 < K)) (qk : Like .fine q K) :
    Ev (Factor (2*M) (T.f.freq t) K) := by
  have l : Like .fine (K • f.stamp.k) (T.f.beam g₀ t).k :=
    ((lock_fine f₀ h.lock h.glint.pos).trans (qk.smul_of_same (stamp_nz f₀))).symm
  have e : ‖K • f.stamp.k‖ ≲[ly] ‖sp (K • f.stamp.k)‖ := by
    have b : ‖f.stamp.k‖ ≲[ly] ‖sp f.stamp.k‖ :=
      (stamp_freq f₀).1.trans (Slope.freq f₀).center.1.2
    simp only [sp_smul,norm_smul]
    ugrow [b]
  have ls := l.sp e
  have tt := factor_two (show ‖sp (T.f.beam g₀ t).k - sp (K • f.stamp.k)‖ ≺[ly] _
    from by simpa only [norm_sub_rev] using ls.tiny)
  filter_upwards [tt,m,p] with _ e m p
  rw [beam_k,sp_cov,sp_smul,norm_smul,Real.norm_of_nonneg p.le] at e
  refine e.join ?_ zero_le_two m.1.le
  constructor
  · rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (m.2.1.trans_eq (mul_one _)) p.le
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right p.le m.2.2

end Call

section

private theorem mirror {v w : Hy (V 2)}
    (gap : ‖w - v‖ ≲[sub] hh ^ (0.32 : ℝ))
    (y : ‖v‖ ^ D ≲[sub] hh ^ (0.32 : ℝ)) :
    ‖w‖ ^ D ≲[sub] hh ^ (0.32 : ℝ) := by
  by_cases g : ‖w‖ ≲[sub] ‖v‖
  · exact (g.pow_of_closed (sub_powers (by upar))).trans y
  have b : Ev (‖w‖ ≤ ‖v‖ + ‖w-v‖) := .of_forall (norm_le_insert' w v)
  have s : ‖v‖ ≺[sub] ‖w‖ := g
  have h : ‖w‖ ≲[sub] hh ^ (0.32 : ℝ) := by ugrow [b,s,gap]
  exact (pow_h _ (by upar) h).trans (valid_scale.rpow_le (by upar))

/-- Transfer the narrow-aperture conditions to the actual read. -/
theorem Reading.shade {f : Hy Face} {x : Hy (V 4)} {z : Hy (V 3)}
    {d Q h : Hy ℝ} {w : Hy Focus}
    (r : Reading f x z d) (ds : d ≲[sub] hh ^ (0.32 : ℝ))
    (phase : f.phase x ≲[sub] hh ^ (0.65*σ0))
    (y : ‖f.side (sp x)‖ ^ D ≲[sub] hh ^ (0.32 : ℝ))
    (q : Q * ‖f.side (sp x)‖ ^ 2 ≲[sub] hh ^ (0.32 : ℝ))
    (gap : w.defocus - Q ≺[powb] 1) (s : Q ≲[sub] 1)
    (wave : Wave h) : Ev (shade h w z = 1) := by
  have near := r.side.trans ds
  refine wave.plateau ?_ (mirror near y) ?_
  · have e := r.phase.trans (ds.trans (valid_scale.rpow_le (b := 0.65*σ0) (by upar)))
    ugrow [e,phase]
  · have b : Ev (‖sp z‖ ≤ ‖f.side (sp x)‖ + ‖sp z-f.side (sp x)‖ ∧ ‖sp z‖ ≤ ‖z‖) :=
      .of_forall ⟨norm_le_insert' _ _, norm_sp_le _⟩
    have e : w.defocus - Q ≲[sub] hh ^ (0.32 : ℝ) := by
      ugrow [gap,valid_scale.powb_rpow (.const 0.32),sub_le_powb]
    ugrow [e,s,q,b,r.small,near,level_le_sub]

end

theorem at_spatial {b : Hy Beam} {u : Hy ℝ} {f : Hy Face} (sf : SharpFace f)
    (g : Freq b.k u) (hi : Ev (0.99 ≤ u)) (dir : Faces b.k f.stamp.k) :
    Freq (sp b.k) u := by
  refine .of_norm valid_scale g.std (by upar [hi]) ?_
  have c : Close .fine (‖b.k‖⁻¹ • b.k) (‖f.stamp.k‖⁻¹ • f.stamp.k) := dir
  have e := c.sp.norm.real
  simp only [sp_smul,norm_smul,norm_inv,norm_norm] at e
  have h : ‖sp f.stamp.k‖ ≐[ly] 1 := (Slope.freq sf).center.1
  change _ ≺[ly] 1 at e
  ugrow [stamp_freq sf,h,e,g.same_norm valid_scale (by upar [hi]),level_le_sub]

theorem high_focus [BoxChartAPI] {l r u : Hy ℝ} {b : Hy Beam} {X : Hy CFld}
    (h : WTest l r b u X) (hi : Ev (0.99 ≤ u)) :
    Focused (1/3) u b X := by
  rcases h.packet with ⟨low,_⟩|⟨_,g⟩
  · exact (ev_not.mp (show Ev (¬ u ≤ 0.40) by upar [hi]) low).elim
  · exact ⟨.const _, by upar, hi.mono (fun h => .inr (lt_of_lt_of_le (by norm_num) h)),
      h.freq,g.boxTest h.center⟩

/-- Both orders high; width fixed to 1/3. -/
structure Pairing where
  b : Beam
  b' : Beam
  u : ℝ
  u' : ℝ
  Y : CFld
  X : CFld

def SetUp.shot (S : SetUp) (p : Pairing) : Shot :=
  ⟨S.l,S.r,S.F,S.G,p.b,p.b',p.u,p.u',1/3,1/3,p.Y,p.X⟩

variable [Annual] [Built] [Ribbons] [Rain] [Ruler] [Gait] [Ink] [Graphite] [Green]

structure Wired (c : Hy Cable) (S : Hy SetUp) (m : Hy Manifest) (P : Hy Pairing) : Prop where
  booked : Booked c S m
  sent : Sent c (S.shot P)
  both : BothSigns (S.shot P) S.n
  pitch : Like .fine (ratio c.left P.b) S.K

variable [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK]
    [Bench] [Stock] [Colors] [RibbonsOK] [Scope]
    [Master] [Tempo] [EngineTheory] [SketchAPI] [BowAPI] [RulerOK] [RulerColors] [TestAPI]
    {c : Hy Cable} {S : Hy SetUp} {m : Hy Manifest} {P : Hy Pairing}

theorem Booked.wired [Latency] [Act3] [BoxChartAPI] (h : Booked c S m)
    (a : AtGates c P.b P.b')
    (w : WPair S.n S.l S.r P.b P.b' P.u P.u' P.Y P.X)
    (hx : Ev (0.99 ≤ P.u)) (hy : Ev (0.99 ≤ P.u'))
    (k : Like .fine (ratio c.left P.b) S.K) :
    Wired c S m P :=
  have t : Timed (S.shot P) :=
    ⟨h.mesh,
     (snug_time a.left).trans (Snug.of_eq (h.taut.mono fun t => t.left.symm)),
     (snug_time a.right).trans (Snug.of_eq (h.taut.mono fun t => t.right.symm))⟩
  ⟨h,⟨a,hx.and (hy.and (.of_forall ⟨rfl,rfl⟩)),h.slip⟩,
    bothSigns h.sketch t w
      (at_spatial h.right.soft.sharp w.tgt.freq hy a.direction) (h.inside a.right.tiny)
      (high_focus w.src hx) (high_focus w.tgt hy),k⟩

namespace Wired
open scoped Ultra.LocalTactic

variable {p : Hy Route} {T : Hy Trace} {q : Hy ℝ} {r : Hy ℕ}
    (h : Wired c S m P)
include h

local notation "R" => m.rail c S p

theorem stitch : Stitch (S.shot P) 1 := ⟨h.both.toTimed,h.both.pos,.one⟩

section
variable (a : Along c p)
include a

theorem line : InLine (S.shot P) 1 (R).line :=
  ⟨a.road.end_std,fun hr =>
    let ⟨_,_,cl⟩ := h.booked.broad a hr
    (h.booked.runway a hr).placed cl⟩

theorem mask : Allows (S.shot P).C (R).mask S.G :=
  (h.line a).allows (h.booked.train a).draped valid_scale

theorem slot (v : Viable (S.shot P) T) (hr : Ev (r < tip p)) :
    Slot (S.shot P) ((R).cut (r+1)) ∧
    Ev ((c.spark p r).time = T.g.time ((R).cut (r+1)) ∧
      (c.spark p r).time ∈ Icc T.s T.t) := by
  have before := ((h.line a).placed (hr.mono le_of_lt)).slot
  have after := ((h.line a).placed hr).slot
  have s : Slot (S.shot P) ((R).cut (r+1)) :=
    filter_all _ =>
      ⟨lt_of_le_of_lt (¡before).piece.1 (¡before).piece.2.1,
       (¡after).piece.2.1.trans_le (¡after).piece.2.2⟩
  exact ⟨s,filter_all _ => by
    rw [¡(v.inner s), Spark.time, (¡(h.booked.junction a hr)).2]
    rw [show ((R).via (r+1)).src.center 0 = (S.shot P).G.time ((R).cut (r+1)) from
      (¡after).start]
    exact ⟨rfl, ¡(v.slot s)⟩⟩

/-- Cannot pass the masks unless we resolve every spark. -/
theorem resolves (v : Viable (S.shot P) T) (g : Ev (T.passes (R).mask))
    (hr : Ev (r < tip p)) :
    Ev ((c.spark p r).time ∈ Icc T.s T.t ∧ (c.spark p r).gap T.f ≤ m.resolution) := by
  obtain ⟨_,_,cl⟩ := h.booked.broad a hr
  obtain ⟨si,t⟩ := h.slot a v hr
  have res := v.resolved ((h.line a).placed hr).slot h.both.toTimed cl
    ((h.line a).admitted v g hr) (si.mono fun s => s.1)
  exact t.right.and (filter_all _ => by
    rw [Spark.gap,(¡t).1,(¡(h.booked.junction a hr)).2]
    exact ¡res)

theorem unique {p' : Hy Route} (a' : Along c p')
    (v : Viable (S.shot P) T) (g : Ev (T.passes (R).mask))
    (g' : Ev (T.passes (m.rail c S p').mask)) : Ev (p = p') := by
  have links : Ev (∀ r, r+1 < layout.len p.wire → layout.link p r = layout.link p' r) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    have hr' : Ev (r+1 < layout.len p'.wire) :=
      filter_all _ => lt_of_lt_of_eq ¡hr ((¡BuiltOK.valid).len_eq ¡a.road.wire ¡a'.road.wire
        ((¡a.src).trans (¡a'.src).symm) ((¡a.dst).trans (¡a'.dst).symm))
    have s := h.resolves a v g (tip_iff.mpr hr)
    have s' := h.resolves a' v g' (tip_iff.mpr hr')
    have e : Ev (c.spark p r = c.spark p' r) :=
      h.booked.exclusive.2 v.alive v.travels (filter_all _ =>
        ⟨¡(h.booked.site a (tip_iff.mpr hr)).valid,¡(h.booked.site a' (tip_iff.mpr hr')).valid,
          rfl,(¡s).1,(¡s').1⟩) (s.right.and s'.right)
    exact e.mono (congrArg Spark.link)
  exact filter_all _ => (¡BuiltOK.valid).route_unique ¡a.road ¡links

end

variable (d : Dispatch c (S.shot P) T p q)
include d

theorem depart (hr : Ev (r ≤ tip p)) :
    Call T ((R).via r).src (T.g.time ((R).cut r)) q := by
  by_cases z : Ev (r = 0)
  · exact (show Call T c.left T.s q from ⟨d.srcTouch.1,d.left.phase⟩).congr
      (filter_all _ => by rw [¡z,¡(h.booked.src d.along)])
      (filter_all _ => by
        rw [¡z,¡(h.booked.cut_zero d.along)]
        change T.g.time T.g.lo = T.g.time (S.shot P).G.lo
        rw [¡d.lo])
  let i : Hy ℕ := r-1
  have s : Ev (i+1 = r) := (ev_not.mpr z).mono fun h => Nat.sub_add_cancel (by omega)
  have hi : Ev (i < tip p) := filter_all _ => (¡s).trans_le ¡hr
  have w : Call T (c.spark p i).face (c.spark p i).time q :=
    ⟨(d.stop hi).1.2.1.1,(d.stop hi).2.1⟩
  refine w.congr ?_ ?_
  · exact filter_all _ => by rw [(¡(h.booked.junction d.along hi)).2,¡s]
  · exact filter_all _ => by rw [(¡(h.slot d.along d.toViable hi).2).1,¡s]

theorem arrive (hr : Ev (r ≤ tip p)) :
    Call T ((R).via r).dst (T.g.time ((R).cut (r+1))) q := by
  rcases ev_or.mp (hr.mono LE.le.eq_or_lt) with z | lt
  · exact (show Call T c.right T.t q from ⟨d.dstTouch.1,d.right.phase⟩).congr
      (filter_all _ => by rw [¡z,¡(h.booked.dst d.along)])
      (filter_all _ => by
        rw [¡z,¡(h.booked.cut_end d.along)]
        change T.g.time T.g.hi = T.g.time (S.shot P).G.hi
        rw [¡d.hi])
  have w : Call T (farFace (c.spark p r)) (c.spark p r).time q :=
    ⟨(d.stop lt).1.2.2.1,(d.stop lt).2.2.1⟩
  exact w.congr (h.booked.junction d.along lt).left
    (h.slot d.along d.toViable lt).2.left

theorem cleared (hr : Ev (r ≤ tip p)) :
    Ev (T.cleared ((R).via r)) := by
  obtain ⟨_,e,cl⟩ := h.booked.broad d.along hr
  have w := h.depart d hr
  exact d.cleared ((h.line d.along).placed hr).slot h.both.toTimed cl
    w.glint (h.arrive d hr).glint
    (w.k (h.booked.runway d.along hr).left.sharp e h.booked.pitch.pos
      (d.left.ratio_fine.symm.trans h.pitch))

variable [TravelAPI]

theorem lit_slot (hr : Ev (r < tip p)) :
    Ev (((R).panels r).clip (T.hit ((R).via r)) = 1) := by
  have w := h.depart d hr
  have j := (h.booked.junction d.along hr).right
  have t := (h.slot d.along d.toViable hr).2.left
  have t' : Ev (T.g.time ((R).cut (r+1)) = ((R).via (r+1)).src.center 0) :=
    filter_all _ => by rw [← ¡t,← ¡j]; rfl
  have sam := d.depart ((h.line d.along).placed (hr.mono le_of_lt)).slot
  have read := sam.read d.toViable (h.booked.runway d.along hr).left.sharp
    (h.booked.port d.along hr) w.glint t'
  refine read.shade (valid_scale.rpow_le (by upar [h.sent.high.right.left]))
    w.lock.phase ?_ ?_ (h.booked.defocus d.along hr)
    ((h.booked.live.defocus c.bank).bound.mono level_le_sub) h.booked.wave
  · uswap (d.stop hr).2.2.2.1
    exact filter_all _ => by dsimp only; rw [¡t,¡j]; rfl
  · uswap (d.stop hr).2.2.2.2
    exact filter_all _ => by dsimp only; rw [¡t,¡j]; rfl

theorem plateau : Ev (T.plateau (R).mask) :=
  (h.line d.along).plateau (fun _ => h.cleared d) (fun _ => h.lit_slot d)

omit d

variable [Badges] [Geo.WireAPI]

theorem partition :
    Partition (S.shot P) c.paths (fun x => (m.rail c S x).mask) 1 := by
  intro X v _
  obtain ⟨x,_,d⟩ := v.dispatch h.sent
  have pl := h.plateau d
  refine ev_exists.mpr ⟨x, d.along.and (pl.and (ev_forall.mpr fun y =>
    ev_imp.mpr fun a => ev_imp.mpr fun g => h.unique a d.along v g ?_))⟩
  exact pl.mono fun b i hi => (b i hi).trans_ne one_ne_zero

/-- Exact decomposition of the actual pairing into route-mask pairings. -/
theorem routes :
    ‖(S.shot P).wPair S.n -
      ∑ x ∈ c.paths, (S.shot P).read (1 * (m.rail c S x).mask)‖ ≺[powb] 1 :=
  negligible_steps (h.both.positive h.sent.toAtGates)
    (h.both.pos.partition (by show_local) (h.booked.std.map Finset.card)
      (fun _ => h.mask) .one h.partition)

/-- Model representation by the unnormalized message. -/
theorem receives (a : Along c p) :
    Receives (S.shot P) (1 * (R).mask) c.right ((R).full P.Y) := by
  have t := h.booked.train a
  have z : Ev (0 ≤ tip p) := .of_forall (Nat.zero_le _)
  have e : Ev (tip p ≤ tip p) := .of_forall le_rfl
  have b := h.booked.src a
  have d := h.booked.dst a
  refine ((h.line a).wire t.draped t.fare h.stitch
    (h.booked.cut_zero a) (h.booked.cut_end a) t.entry (t.port z)
    ⟨⟨(h.booked.runway a z).left.sharp,?zero⟩,?spot,?_⟩
    (t.port e).toRadius (h.booked.runway a e).right.sharp ?_).congr d (.of_forall rfl)
  case zero =>
    exact filter_all _ => by rw [show ((R).line.via 0).src = _ from ¡b]; exact ¡h.booked.left.phase
  case spot =>
    uswap h.sent.left.mono (q := 0.6*σ0) (by upar)
    exact b.mono fun e => congrArg _ e.symm
  · change Ev (0.6*σ0 ≤ 1/3)
    upar
  · uswap h.sent.right.tiny
    exact d.mono fun e => congrArg (fun f : Face => ‖(S.shot P).b'.x - f.center‖) e.symm

end Wired

end

/-! ## Wire transmit costs -/

section
open Ultra Param Pass Geo Code Stab Cal Ch Set

local notation "ly" => Budget.level YY

variable [Scale]

structure Coupon [Built] (t : Hy Terminal) (v d : Hy ℝ) : Prop where
  std : Std YY d
  cap : Ev (d ≤ 0.02 * (S : ℝ))
  claim : Ev (d = 0) ∨
    ∃ u : Hy ℝ, Tall u ∧ hh^u ≲[sub] |v| ∧ Ev (d ≤ reward t u)

omit [Scale] in
theorem target_spec (t : Hy Terminal) :
    Std YY (volts.target t) ∧ Ev (volts.target t ≤ aW) := by
  by_cases h : Ev (volts.target t = aW)
  · exact ⟨(show Std YY aW by upar).congr (h.mono Eq.symm),h.mono le_of_eq⟩
  have e : Ev (volts.target t = a) := (ev_not.mpr h).mono fun n => by
    unfold Levels.target volts at *
    split at * <;> simp_all
  exact ⟨(show Std YY a by upar).congr (e.mono Eq.symm),by upar [e]⟩

variable [Built]

namespace Coupon
variable {t : Hy Terminal} {v d : Hy ℝ}

theorem zero_of (e : Ev (d = 0)) : Coupon t v d :=
  ⟨(Std.const 0).congr (e.mono Eq.symm),by upar [e],.inl e⟩

theorem zero : Coupon t v 0 := zero_of (.of_forall rfl)

variable [BuiltOK] (m : Ev (t ∈ layout.terms)) (wr : Ev (t.gate.kind = .write))
include m wr

theorem tail (k : Ev (t.slot ≠ 0)) (b : hh ^ (0.69 * δ) ≲[sub] |v|) :
    Coupon t v (0.01 * (S : ℝ)) :=
  ⟨by upar,by upar,.inr ⟨_,⟨by upar,by upar,by upar⟩, b,reward_F m wr k⟩⟩

theorem env {i : Fin 4} (k : Ev (t.slot = i)) (e : EnvTag i v d) : Coupon t v d := by
  rcases e with z|⟨rfl,c,sc,q,b,e⟩
  · exact zero_of z
  have s : Std YY ((σE-c)*S) :=
    ((show Std YY σE by upar).map₂ sc (·-·)).map₂ (show Std YY S by upar) fun x y => x*y
  refine ⟨s.congr (e.mono Eq.symm),by upar [q.left,e],
    .inr ⟨_,⟨sc,q.left,q.right⟩,b,?_⟩⟩
  exact filter_all _ => (¡e).trans_le ¡(reward_E m wr k q.right)

end Coupon

variable [Fact Scale.Ok]

theorem phase_mic {f : Hy Face} {e : Hy ℝ} (sf : SharpFace f) {x y : Hy (V 4)}
    (p : Close .fine x f.center) (near : Mic e x y) : Mic e (f.phase x) (f.phase y) :=
  near.smaller (halo_lipschitz (fun _ h => (sf.phase.halo h).of_le (by upar))
    (Close.trans (show Close .fine _ _ from near.tiny) p) p)

variable {t : Hy Terminal} {v d : Hy ℝ}

theorem Coupon.near (h : Coupon t v d) {w : Hy ℝ} (m : Mic (1/3) v w) :
    Coupon t w d := by
  refine ⟨h.std,h.cap,h.claim.imp_right ?_⟩
  rintro ⟨u,t,b,e⟩
  refine ⟨u,t,?_,e⟩
  have gap := (valid_scale.rpow_lt_rpow (.const (1/3)) t.std).mpr (by upar [t.cap])
  have val := m.bound
  simp only [Real.norm_eq_abs] at val
  ugrow [b,val,gap]

abbrev wireSticker (t : Hy Terminal) (d : Hy ℝ) : Hy ℝ :=
  volts.target t - 4*a - wireFee + d

omit [Fact Scale.Ok] [Scale] [Built] in
theorem wireSticker_std (t : Hy Terminal) (s : Std YY d) : Std YY (wireSticker t d) :=
  ((target_spec t).1.map₂ (show Std YY (4*a + wireFee) by upar) (·-·)).map₂ s
    (· + ·) |>.congr (.of_forall (by intro; rw [sub_add_eq_sub_sub]))

theorem cheap_price {z : Hy ℝ} (h : z ≲[sub] hh ^ (-priceFee)) (t : Hy Terminal)
    (cap : Ev (d ≤ 0.02 * (S : ℝ))) :
    WirePrice t z d :=
  h.trans (valid_scale.rpow_le (by upar [cap,(target_spec t).2]))

theorem Train.coupon [BuiltOK] [TestAPI] {R : Hy Rail} (tr : Train R)
    (e : Ev (R.p.wire.dst = t)) {σ : Hy ℝ} {b : Hy Beam} {Y : Hy CFld} (test : BoxTest σ b Y)
    (g : Coupon t v d) (x : Hy (V 3)) :
    WirePrice t ‖R.full Y v x‖ d := by
  have cf := test.smooth.mono fun f => f.continuous
  have bd (z : Hy (V 4)) : ‖Y z‖ ≲[sub] hh ^ (0:ℝ) := by simpa using test.value z
  have fee : Ev (2 ≤ wireFee) := by upar
  rcases g.claim with zero|⟨u,hu,b,d⟩
  · refine ((tr.full (.const 0) cf bd).val v x).trans (valid_scale.rpow_le ?_)
    filter_upwards [e,zero,fee] with _ e z fee
    rw [z,e,zero_add,add_zero]
    exact sub_le_sub le_rfl fee
  refine (tr.earns (.const 0) cf bd hu v b x).val.trans (valid_scale.rpow_le ?_)
  filter_upwards [e,d,fee] with _ e d fee
  rw [e,zero_add]
  exact add_le_add (sub_le_sub le_rfl fee) d

variable [Device] [Annual] [Ribbons] [Drum] [Gait] [Green] [Rain] [Ruler] [Ink] [Graphite]
    [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK]
    [Bench] [Stock] [Colors] [RibbonsOK] [Scope]
    [Master] [Tempo] [EngineTheory] [SketchAPI] [BowAPI] [RulerOK] [RulerColors] [TestAPI]
    [Badges] [Geo.WireAPI] [TravelAPI]

theorem Wired.price {c : Hy Cable} {S : Hy SetUp} {m : Hy Manifest} {P : Hy Pairing}
    (h : Wired c S m P) (g : Coupon c.t (c.right.phase P.b'.x) d) :
    WirePrice c.t ‖(S.shot P).wPair S.n‖ d := by
  have st := wireSticker_std c.t g.std
  have cheap : ‖∑ p ∈ c.paths, (S.shot P).read (1 * (m.rail c S p).mask)‖ ≲[sub]
      hh ^ wireSticker c.t d :=
    Budget.Bound.norm_sum_of_card
      ((h.booked.std.map (fun s => (s.card:ℝ))).level_bound.mono level_le_sub)
      fun _ a => (h.receives a).cost h.both.pos.tgt.test (valid_scale.powb_rpow st).2
        fun _ hx => (h.booked.train a).coupon (Along.dst a) h.both.pos.src.test
          (g.near (phase_mic h.booked.right.soft.sharp h.sent.right.tiny hx))
  have err := valid_scale.negl_iff.mp h.routes _ st
  exact Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_insert' ..)))
    (cheap.add err)

end

/-! ## Wire API -/

open Ultra Param Pass Geo Code Stab Cal Ch Set

local notation "ly" => Budget.level YY

variable [Device] [Built] [Annual] [Ribbons] [Drum] [Gait] [Green]

def Pairing.size [UIdx] (P : Pairing) (n : Fld) (l : ℝ) := ‖pair P.X (Ch.w n l P.Y)‖

section
variable [Scale]

structure Beacon (c : Hy Cable) (P : Hy Pairing) (n : Hy Fld) (l r : Hy ℝ) : Prop
    extends AtGates c P.b P.b' where
  tests : WPair n l r P.b P.b' P.u P.u' P.Y P.X
  srcHigh : Ev (0.995 ≤ P.u)
  dstHigh : Ev (0.995 ≤ P.u')
  large : 1 ≲[powb] P.size n l
  whole : Ev (∀ m : ℕ, c.τ.N c.bank = m → m = c.N)

/-- Making the connection. -/
structure Answer [Schedule] (c : Hy Cable) (P : Hy Pairing) (z : Hy ℝ) : Prop where
  price {d : Hy ℝ} : Coupon c.t (c.right.phase P.b'.x) d → WirePrice c.t z d
  live {y : Hy ℕ} : Ev (emit c.g c.i = some y) →
    Ev ((routes c.g c.i c.t c.j y).Nonempty) ∧
    (OnBand (cal.h (c.year y)) c.left P.b →
      OnBand (gateH c.t.gate c.j) c.right P.b') ∧
    dirErr P.b'.k c.right.stamp.k ≲[sub] hh ^ (0.20*σ0)
  aligned : dirErr P.b'.k (c.right.slope P.b'.x) ≲[sub] hh ^ (0.2:ℝ) ∨
    WirePrice c.t z (0.01 * (S : ℝ))

variable [Fact Scale.Ok]

theorem on_glint {a : Hy ℝ} {b b' : Hy Beam} (h : OnBeam a b b') (s : Std YY a)
    (p : Ev (0 < a)) : Glint .fine b b' := by
  change _ ≺[ly] 1
  ugrow [h.2,valid_scale.strict_rpow s p,level_le_sub]

theorem close_half {v w : Hy ℝ} (h : Close .fine v w) :
    Ev (v-w ≤ 0.5) := by
  have e : v-w ≺[ly] 1 := h.real
  ugrow [e]

variable [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK]
    [Bench] [Stock] [Colors] [RibbonsOK]
    [Badges] [Geo.WireAPI]

namespace Beacon

variable {c : Hy Cable} {P : Hy Pairing} {n : Hy Fld} {l r : Hy ℝ}
    (h : Beacon c P n l r)
include h

theorem event {m : Hy ℕ} (e : Ev (c.τ.N c.bank = m)) :
    Ev (c.τ.N c.bank = c.N) :=
  filter_all _ => (¡e).trans (congrArg _ ((¡h.whole) _ ¡e))

/-- Nonintegral slip cannot access pins. -/
theorem caught {v : Hy ℝ} (g : Catch 0.31 v P.b) :
    Ev (c.τ.N c.bank = c.N) := by
  obtain ⟨s,t,f,⟨tr,_,b,p,d,bl,bp,pd,dt,_,hit,_,el,_⟩,left⟩ := g
  have long : Huge YY (p.time-s) :=
    bl.mono (bp.pos.mono fun x => sub_le_sub ((sub_pos.mp x).le) le_rfl)
  have end_le : Ev (p.time ≤ t) := filter_all _ =>
    ((sub_pos.mp ¡pd.pos).trans (sub_pos.mp ¡dt.pos)).le
  have on := (on_glint left (by upar) (by upar)).symm.trans h.src
  have bank := Geo.WireAPI.hit_bank h.emits tr on hit end_le long
  have near : NearTime (c.left.center 0) p.time :=
    (NearTime.of_lim valid_scale on.time.real.lim).trans (tr.dur tr.left
      ((long.pos.mono fun x => (sub_pos.mp x).le).and end_le))
  have here : Here p.time c.τ := ⟨c.i,(h.leftCue.near.trans near).symm,.of_forall rfl⟩
  obtain ⟨m,e⟩ :=
    ev_exists.mp ((Geo.WireAPI.badge hit.1 (near.alive h.leftCue.alive) here).1 el.left)
  exact h.event (m := m) (filter_all _ => by rw [Cable.bank,¡bank]; exact ¡e)

theorem hi : Ev (0.99 ≤ P.u) := by upar [h.srcHigh]
theorem hi' : Ev (0.99 ≤ P.u') := by upar [h.dstHigh]

theorem spatial : Freq (sp P.b'.k) P.u' :=
  at_spatial h.rightCue.soft.sharp h.tests.tgt.freq h.hi' h.direction

theorem room :
    Ev (l+0.5 ≤ c.left.center 0 ∧ c.right.center 0 ≤ r-0.5) := by
  have e : Close .fine P.b.time (c.left.center 0) := h.src.time
  have e' : Close .fine (c.right.center 0) P.b'.time := h.dst.time.symm
  filter_upwards [close_half e,close_half e',h.tests.src.time.left,h.tests.tgt.time.right] with
    _ e e' a b
  constructor
  · linarith only [a,e]
  · linarith only [b,e']

theorem pitch : Pitch P.u (ratio c.left P.b) := by
  have freq := h.tests.src.freq
  have s : ‖c.left.stamp.k‖ ≐[ly] 1 := stamp_freq h.leftCue.soft.sharp
  have x : ‖P.b.k‖ ≐[sub] hh ^ (-P.u) := freq.same_norm valid_scale (by upar [h.hi])
  refine ⟨freq.std,by upar [h.hi],h.tests.src.range.right,?_,?_⟩
  · have norm : Ev (0 ≤ ‖P.b.k‖ ∧ 0 ≤ ‖c.left.stamp.k‖) :=
      .of_forall ⟨norm_nonneg _,norm_nonneg _⟩
    unfold ratio Beam.freq
    ugrow [x,s,level_le_sub,valid_scale.rpow_pos (-P.u),norm]
  unfold ratio Beam.freq
  ugrow [x,s,level_le_sub]

variable [WPairAPI]

theorem later : Ev (1 ≤ P.b'.time - P.b.time) := by
  obtain ⟨s,t,_,tr,_,src,dst⟩ := ((h.tests.geometry h.large).2.resolve_left h.apart).2.2 h.hi'
  have a := on_glint src (by upar) (by upar)
  have b := on_glint dst (by upar) (by upar)
  have x : Close .fine P.b.time s := a.time
  have y : Close .fine t P.b'.time := b.time.symm
  filter_upwards [(h.connect tr a b).long _ (.const 2),close_half x,close_half y] with _ z a b
  linarith only [z,a,b]

variable [BoxChartAPI] [Master] [Tempo] [Graphite] [SketchAPI] [EngineTheory] [TestAPI]
    [Latency] [Act3]

theorem preliminary : ∃ (F : Hy Sym) (G : Hy Ch.Grid) (T : Hy Trace),
    Viable ⟨l,r,F,G,P.b,P.b',P.u,P.u',1/3,1/3,P.Y,P.X⟩ T := by
  obtain ⟨G,m,b⟩ := grid_listing (.const 1) (.of_forall zero_lt_one)
    (.const ∅) (.of_forall fun i hi => (Finset.notMem_empty _ hi).elim)
    (h.tests.src.time.left.and (h.tests.tgt.time.right.and h.later))
  obtain ⟨_,_,F,s,-,cv⟩ := h.tests.choose_sketch
  have t : Timed ⟨l,r,F,G,P.b,P.b',P.u,P.u',1/3,1/3,P.Y,P.X⟩ :=
    ⟨m,(Snug.of_eq b.left).symm,(Snug.of_eq b.right.left).symm⟩
  exact ⟨F,G,(bothSigns s t h.tests h.spatial cv (high_focus h.tests.src h.hi)
    (high_focus h.tests.tgt h.hi')).travels h.toAtGates h.large⟩

theorem polar {v : Bool} (d : Faces (P.b.polar v).k c.left.stamp.k) : v = true := by
  obtain ⟨_,_,_,a⟩ := h.preliminary
  exact (a.oriented h.toAddressed).1.polar a.src.ne d

variable [TravelAPI] [Schedule] [WriterMap] [ScheduleOK]

theorem cheap [PriceAPI] [PermitAPI] [GatePermitAPI]
    (ne : ¬ Ev (c.τ.N c.bank = c.N)) : Answer c P (P.size n l) := by
  obtain ⟨_,_,_,v⟩ := h.preliminary
  have u : Ev (P.u = P.u') := v.equal_rate h.toAddressed
  have low : P.size n l ≲[sub] hh ^ (-priceFee) := by
    refine Budget.Bound.trans ?_ (.of_ev_eq (show
      Ev (hh ^ (-((P.u - P.u') * S + priceFee)) = _) from
      u.mono fun e => by rw [e,sub_self,zero_mul,zero_add]))
    by_contra g
    obtain ⟨_,_,_,_,w,_⟩ := h.tests.price_sep h.spatial h.later (u.mono Eq.ge) g
    exact ne (h.caught w)
  exact ⟨fun x => cheap_price low _ x.cap,
    fun e => (ne (h.event (emit_slip ⟨h.emits.alive,e⟩))).elim,
    .inr (cheap_price low _ (by upar))⟩

variable [Rain] [Ruler] [Scope] [Ink] [BowAPI] [RulerOK] [RulerColors]
    [CartoonAPI] [CartoonCloseAPI] [PassTheory] [Soundstage] [SparkAPI]

theorem route_cost (s : Strung c) {d : Hy ℝ} (g : Coupon c.t (c.right.phase P.b'.x) d) :
    WirePrice c.t (P.size n l) d := by
  obtain ⟨_,_,stage⟩ := s.stage h.tests.window h.room h.pitch h.srcHigh
  obtain ⟨_,b⟩ := stage.book
  exact (b.wired (P := P) h.toAtGates h.tests h.hi h.hi'
    (.refl (h.pitch.pos.mono ne_of_gt))).price g

theorem answer [PriceAPI] [PermitAPI] [GatePermitAPI] :
    Answer c P (P.size n l) := by
  by_cases slip : Ev (c.τ.N c.bank = c.N)
  swap
  · exact h.cheap slip
  obtain ⟨_,_,_,v⟩ := h.preliminary
  obtain ⟨p,_,m⟩ := v.dispatch
    ⟨h.toAtGates,h.hi.and (h.hi'.and (.of_forall ⟨rfl,rfl⟩)),slip⟩
  have s : Strung c := ⟨h.emits,slip,ev_exists.mpr ⟨p,m.along⟩⟩
  refine ⟨h.route_cost s,?_,.inl m.right.align⟩
  intro y e
  refine ⟨filter_all _ => (¡(s.paths_eq e)) ▸ ¡s.paths,?_,m.right.angle⟩
  suffices g : OnBand c.h c.left P.b → OnBand c.h c.right P.b' by
    intro a
    have b : OnBand c.h c.left P.b := by
      uswap a
      exact (s.h_eq e).mono fun eq => by rw [eq]
    uswap g b
    exact (s.gate_wave e).mono fun eq => by rw [eq]
  exact fun b => (m.right.band s.wave.pos).mpr ((m.left.band s.wave.pos).mp b)

end Beacon
end

theorem makeWireAPI
    [DeviceOK] [BuiltOK] [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK]
    [Badges] [Geo.WireAPI] [WPairAPI] [BoxChartAPI] [Master] [Tempo] [Graphite]
    [SketchAPI] [EngineTheory] [TestAPI] [Latency] [Act3] [TravelAPI]
    [Schedule] [WriterMap] [ScheduleOK] [Rain] [Ruler] [Scope] [Ink] [BowAPI]
    [RulerOK] [RulerColors] [CartoonAPI] [CartoonCloseAPI] [PassTheory] [Soundstage]
    [SparkAPI] [PriceAPI] [PermitAPI] [GatePermitAPI] :
    WireAPI where
  through := by
    intro _ n l r b b' u u' Y X g g' i j k v w nn high high' f t x d x' d'
    let : Fact Scale.Ok := ⟨w.window.ok⟩
    let c : Hy Cable := ⟨g,i,⟨g',k⟩,j,⌊(actual (cal.label i)).N g.outBank⌋₊⟩
    have h : Beacon c ⟨b,b',u,u',Y,X⟩ n l r := by
      refine ⟨atGates f t ((Mic.of_eq (Cue.left f).mark_eq).trans x)
        ((Mic.of_eq (Cue.right (t := c.t) t).mark_eq).trans x') d d',w,high,high',nn,?_⟩
      exact .of_forall fun m e => show m = ⌊c.τ.N c.bank⌋₊ by rw [e, Nat.floor_natCast]
    have a := h.answer
    have m : Ev (c.t ∈ layout.terms) := t.mem.mono fun e => layout.mem_terms.mpr e
    exact ⟨h.polar d, a.price .zero, fun e => (a.live e).1, fun e => (a.live e).2.1,
      fun e => (a.live e).2.2, fun wr _ g => a.price (.env m wr (.of_forall rfl) g),
      fun wr k b => a.price (.tail m wr (.of_forall k) b), fun _ => a.aligned⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Paths.makeWireAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
