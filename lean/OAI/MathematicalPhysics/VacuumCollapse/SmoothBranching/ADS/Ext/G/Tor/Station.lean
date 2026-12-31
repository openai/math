module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorCase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Packing the stationary normalization

Put local stationary data into launch format. This handles all
coarse estimates; the sharper yaw calculations to finish verifying
the chart can then be made with the resulting stored fields in hand.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

variable [Request] [Design] [Block]

open scoped KArith
open TS Orb

abbrev station : Note :=
  ⟨-6,longRate,by rw [abs_le]; constructor <;> karith, le_rfl,long_echo⟩

theorem reserve : Reserve station.e (-5) :=
  ⟨room (show (-6:K)+_ ≤ -5 by karith),by rw [abs_le]; constructor <;> karith⟩

variable [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory]

private theorem slower {j f} (h : Ribbon (table.pool false j) shifts 0 f) :
    Ribbon (station.desk.pool false j) Ward.all.axes 0 f := by
  refine ⟨?_,fun v => h.law ⟨Ward.Uses.e v,Ward.Uses.d v⟩⟩
  have m : (station.desk.pool false j).Map (table.pool false j) mute :=
    (station.desk.fee.mute.fee table.rates).map (fun _ hx => Booth.Thick.mute hx)
  refine (h.toFringe.comp m).congr fun z hz => ?_
  have i := shift_law.mp (h.law (a := .shift z.1 (z.2.1 0)) ⟨rfl,rfl⟩) (m.maps hz)
  rw [mute_add] at i
  exact (i hz).symm

structure Centered (f : K × K → K) : Prop extends Song station.desk Ward.all 0 f where
  center x : Price T.sVal (f x - nu)
  slope : Fringe station.musicPad (s 295) (spur f)

variable [ElemTheory]

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] in
private theorem cozy : (score longRate Aurora.width).Cozy :=
  cozy_score width_pos.le (rates long_echo).t

private theorem Centered.add {f g} (h : Centered f) (k : Song station.desk Ward.all dust g) :
    Centered (f+g) where
  toSong := h.toSong.add (k.mono (by price []))
  center x := by
    rw [Pi.add_apply,add_sub_right_comm]
    exact (h.center x).add ((k.price (mem_univ x)).mono (by price []))
  slope :=
    (h.slope.add ((k.toFringe.spur cozy).mono
      (show (s 295 : ℝ) ≤ dust - 2*Aurora.width by price []))).congr
        fun _ hx => (spur_add (h.holAt cozy hx) (k.holAt cozy hx)).symm

private theorem poly {a b c : K} (ha : Price T.sVal a) (hb : Price T.sVal b)
    (hc : Price T.sVal c) :
    Centered (fun x => nu+a+b*fold x.2+c*(fold x.2)^2) := by
  let f (x : K × K) := nu+a+b*fold x.2+c*(fold x.2)^2
  let m := thin longRate 0 univ
  have mm : m.Cozy := cozy_thin (long_echo.trans echo_sign.le)
  have l : station.musicPad ≤ m.pad :=
    Mesh.pad_mono (le_trans score_thin
      ⟨.rfl, fun _ _ _ h => ⟨h.1,h.2.mono width_pos.le⟩⟩)
  have y : Star m.pad 0 (fun x => fold x.2) := axis_thin.fold le_rfl
  have g : Fringe m.pad T.sVal (fun x => f x - nu) :=
    (((Fringe.const ha).add ((Fringe.const hb).mulK0 y.fringe)).add
      ((Fringe.const hc).mulK0 (y.pow 2).fringe)).congr fun _ _ => by unfold f; ring
  have h : Fringe m.pad 0 f :=
    ((g.mono spin_cost.le).add (.const price_nu)).congr fun _ _ => sub_add_cancel ..
  change Centered f
  refine ⟨⟨h.restrict l,fun _ _ _ x => ?_,fun _ i x => ?_⟩,
    fun x => g.price (mem_univ x), ?_⟩
  · unfold f; rw [Prod.snd_add,add_zero]
  · unfold f; rw [Prod.snd_add,tiles_fold i.2]
  · refine (((g.spur mm).mono (show (s 295 : ℝ) ≤ T.sVal - 0 by price [])).congr
      (f' := spur f) (fun x hx => ?_)).restrict l
    unfold spur
    rw [(h.holAt mm hx).difZ_sub (.const _),difZ_const,sub_zero]

namespace Work

variable {A H F L : TS K → K} (w : Work A H)
include w

omit [ElemTheory] in
private theorem anthem : Anthem station.desk Ward.all 0 H :=
  ⟨slower w.h,w.foot _,w.invariant _⟩

omit [ElemTheory] in
private theorem quad {z} (h : table.Deep z) :
    Price dust (H z - H z.foot - initialQ z) := by
  obtain ⟨_,_,_,_,_,_,m⟩ := w.outline
  have a := (m _ h).sub (m _ h.foot)
  rw [I_foot,c_foot,initialQ_foot,add_zero,sub_sub_sub_comm,add_sub_cancel_left] at a
  exact a

private theorem song [IntegrationTheory] [GenericTheory] [KSeeGeometry] [KSee] :
    ∃ f, Centered f ∧ ∀ z, Aria.booth.Deep (-5) z → f (z.1,z.c) = frequency H z := by
  obtain ⟨a,b,c,pa,pb,pc,m⟩ := w.outline
  let f (x : K × K) := nu+a+b*fold x.2+c*(fold x.2)^2
  have h : Centered f := poly pa pb pc
  have j : Choir station.desk Ward.all dust (fun z => frequency H z - f (z.1,z.c)) := by
    refine (w.anthem.choir.sub h.toSong.choir).reprice (fun z hz => ?_)
    have t := m _ hz.foot
    rw [I_foot,c_foot,initialQ_foot,add_zero] at t
    simp only [f,frequency,fold_c hz.crown]
    have u := t.div hz.crown.I_exact.low
    rw [sub_zero,sub_div,mul_div_cancel_left₀ _ hz.crown.I_pos.ne'] at u
    exact u
  refine ⟨_,h.add (j.sing reserve (fun _ _ _ => trivial)),fun z hz => ?_⟩
  rw [Pi.add_apply,j.music_eq reserve hz,add_sub_cancel]

private theorem finish {f} (p : Packed station (-5) Ward.all 0 A H F L f)
    (r : Centered f) : ∃ _ : Chart, SetIn A H := by
  let b := bundle F L f
  have fix (t φ) : Fixed b t φ := p.fixed trivial
  have l : (-5:K) ≤ -4 := by karith
  have c : Cargo longRate 0 b.toBooth (-4) F L f :=
    (p.cargo.narrow Aria.scale_pos l).refreq f
  let y : Chart := ⟨b,project A⟩
  refine ⟨y,rfl,c,fix, fun _ => p.face,fun _ => p.target,fun _ => p.freq,?_⟩
  suffices Sharp b.toBooth → Form Aurora.round (-4) 0.002 b (project A) from
    fun h => ⟨this h,fix⟩
  have e : Engine station (-4) A F :=
    ⟨⟨(slower w.a).toFringe,w.gradient⟩,fun _ hz => p.face (hz.mono l),
      reserve.le.trans l,by rw [abs_le]; constructor <;> karith⟩
  have s := Note.phase (a := station) e.k0 e.le r.slope
  intro sh
  refine ⟨rfl,c,fun _ _ => fix _ _, r.center,fun x => r.slope.price (mem_univ x),
    sh.positive,sh.precession,sh.twist,r.toFringe.restrict (thin_open width_pos.le),
    s, s.inv_locked sh.lock, e.equation w.equation (fun _ hz => p.target (hz.mono l)),
    e.gradient,?_, e.proj_reg,e.right,e.left⟩
  intro z hz
  have x := Booth.of_far Aria.scale_pos e.k0 hz
  change Price _ (clean L z - initialQ z)
  rw [p.loft (x.mono l)]
  exact w.quad (x.mono e.le)

end Work

theorem inlay [IntegrationTheory] [GenericTheory] [KmanTheory] : Inlay where
  embed w := by
    obtain ⟨_,h,i⟩ := w.song
    obtain ⟨_,_,p⟩ := pack_song reserve (fun _ _ _ => trivial)
      (slower w.a) w.anthem h.toSong i
    exact w.finish p h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tor.Station.inlay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Station
