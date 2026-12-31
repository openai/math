module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Trip.Still
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Across boxes

Off-core part of the low transfer. Use quietness at endpoints (including
boxes anchored on a short pulse), and otherwise the middle-box transition
from radial localization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Trip

set_option autoImplicit false

-- Common ambient assumptions across parts of the Xfer proof.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Echo Wave.Lab Hear Packet Channel
open Echo.Rays hiding s
open scoped FastAdd

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [Channel.Theory]
variable [KmanTheory] [GenericTheory] [TorusAPI.SpaceTheory] [TimeTheory] [TimeTestTheory]
variable [Neck.ExpansionTheory] [Neck.FamilyTheory] [Neck.NeckTheory] [GlyphTheory]
variable [ParcelTheory] [HearAPI.Areas]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

variable {S : Stage} {T : BandSpec} {X : Plan} {σ : Dir} {d : Dock} {x t : K}
variable {p : KV 4} {y z : KESU} {θ : Phase} {m : TField A}
variable {u : Rail A} {v : Slip A}

local notation "ceiling" => (SmoothBranching.ADS.s 486 : ℝ)

open scoped KArith
variable (h : Trip S T X)
include h

variable {a r : ℝ} {j : K}

lemma change_base (gz : Adj X.s.L X.p y z) {w} (gw : Adj X.s.L X.p y w) :
    Adj X.s.L X.p z w := (gz.symm h.width h.pos).trans h.width h.pos gw

/-- Deep null widths mean almost no change of null coordinate. -/
lemma still (deep : Price (s 480) (X.s.L (co y σ))) (gz : Adj X.s.L X.p y z) :
    Price (s 480) (co z σ - co y σ) :=
  (gz.price_co h.width deep).mono (by price [h.pos])

/-! ## Polar arcs -/

omit h in
lemma Off.interval (gy : Off X y) : χ y ∈ Set.Icc 0 (K.pi / 2) := by
  refine ⟨χ_nonneg y,le_of_not_gt fun e => ?_⟩
  have k := K.sin_pos_of_pos_of_lt_pi (sub_pos.mpr e)
    (by karith [χ_le_pi y,K.pi_pos])
  rw [K.sin_sub_pi_div_two,cos_χ] at k
  exact not_lt_of_ge gy.half (neg_pos.mp k)

omit h in
lemma Off.track (gy : Off X y) {p} : χ y ∈ track p := subset_kThick gy.interval

lemma radial (gy : Off X y) : ∃ a, ExactPrice a (Rays.s y) := by
  obtain ⟨a,k⟩ := h.width.exactAt y.1
  exact exists_exact (k.div_low_zero_iff.mp gy.away).ne_zero

lemma chi_pos (gy : Off X y) : 0 < χ y := by
  obtain ⟨a,k⟩ := h.radial gy
  exact (χ_nonneg y).lt_of_ne fun e => k.ne_zero (by rw [Rays.s,← e,K.sin_zero])

lemma nval (gy : Off X y) : (nDir y).1 = n y := by
  obtain ⟨a,k⟩ := h.radial gy
  simpa only [nDir,krad_n k.ne_zero, one_smul] using KSph.krad_smul_toSph (n y)

lemma polar (gy : Off X y) :
    discPoint y = pt y.1 (χ y) (nDir y) := by
  calc
    _ = ktx y.1 (space (discPoint y)) := (ktx_ksp _).symm
    _ = _ := by rw [space_discPoint,pt,rho_half_eq gy.track,cos_χ,
      h.nval gy, ← s_smul_n y, smul_smul, div_eq_inv_mul]; rfl

lemma ang (gy : Off X y) : angleAt (discPoint y) = χ y := by
  rw [h.polar gy,angleAt_pt _ _ gy.track (h.chi_pos gy)]

lemma dir (gy : Off X y) : dirAt (discPoint y) = nDir y := by
  rw [h.polar gy,dirAt_pt _ _ gy.track (h.chi_pos gy)]

lemma voyage_mem (gy : Off X y) : χ y ∈ voyage S.w T.r :=
  h.ang gy ▸ h.angle (h.off_sea gy)

lemma sr_exact (gy : Off X y) (ga : ExactPrice a (Rays.s y)) :
    ExactPrice a (rhoAt (discPoint y)) := by zprice [ga,val_discPoint gy.half]

structure Path (X : Plan) (z : K → KESU) : Prop where
  off (u : K) : u ∈ delta → Off X (z u)
  adj (u : K) : u ∈ delta → Adj X.s.L X.p (z 0) (z u)
  time : Arc (fun u => (z u).1)
  space : Arc (fun u => discPoint (z u))
  angle : Arc (fun u => χ (z u))
  n : Arc (fun u => nDir (z u))
  n_move (u : K) : u ∈ delta → nDir (z u) ∈ kBall X.p (nDir (z 0))

lemma path (gy : Off X y) {f : K → KESU} (g : Arc f) (p : Set.MapsTo f delta (patch X y)) :
    Path X f := by
  have sp := tightZ_kesu_stereo.hol g (fun _ u => subset_kThick (p u).1)
  have off u (gu : u ∈ delta) := h.off_adj gy (p gu)
  obtain ⟨_,k⟩ := h.radial gy
  have a u gu := h.sr_exact (off u gu) ((p gu).2.exact_s h.width h.pos gy.away k)
  have l : Arc (fun u => χ (f u)) :=
    (hol_angleAt _ sp a).congr (fun u gu => h.ang (off u gu))
  have n' : Arc (fun u => nDir (f u)) :=
    (hol_dirAt _ sp a).congr (fun u gu => h.dir (off u gu))
  have adj u (gu : u ∈ delta) := h.change_base (p zero_mem_delta).2 (p gu).2
  refine ⟨off,adj,g.fst,sp,l,n',fun u gu => ?_⟩
  change High _ ((nDir _).1-(nDir _).1)
  exact (show Arc (fun u => (nDir (f u)).1) from n').high_sub_zero (fun v gv => by
    rw [h.nval (off v gv),h.nval (off 0 zero_mem_delta)]
    exact (adj v gv).price_n (off 0 zero_mem_delta).away) gu

omit h in
lemma Path.start {f} (p : Path X f) : Off X (f 0) := p.off 0 zero_mem_delta

lemma chi_cost (gy : Off X y) (k : ExactPrice a (Rays.s y)) (gz : Adj X.s.L X.p y z) :
    Price (X.p+a) (χ z - χ y) :=
  gz.price_χ h.width (polar_co gy.away h.width k)

lemma chi_move {f} (p : Path X f) (k : ExactPrice a (Rays.s (f 0))) {u : K} (gu : u ∈ delta) :
    High (X.p+a) (χ (f u) - χ (f 0)) :=
  p.angle.high_sub_zero (fun _ gv => h.chi_cost p.start k (p.adj _ gv)) gu

/-! ## If there's short support in a patch, both null widths are deep -/

omit h in
lemma home_track (d : Dock) {r} : d.home ∈ track r := by
  cases d; exact track_zero; exact track_wall

omit h in
lemma home_end (d : Dock) : d.home ∉ middle S.P := by
  cases d
  · exact fun k => k.2.1 (by simp [Center,Dock.home])
  · exact fun k => k.2.2 (by simp [Edge,Dock.home,wallAngle])

lemma event_near (d n) : Price (s 570) (S.event d n - d.home) := by
  simpa only [event_face h.stage d 0 n,Dir.val_plus,one_mul] using
    h.stage.price .plus 0 _ n (home_track d)

lemma pit_deep (gy : Off X y) (g : Close S T d v)
    (nz : pit S T d v θ (discPoint y) ≠ 0) (σ) :
    Price (s 480) (X.s.L (co y σ)) := by
  let j := clockTurn (y.1-d.home)
  change v (T.N * (y.1-K.pi*j-S.event d _)) (T.short d (angleAt _)) (dirAt _) ≠ 0 at nz
  rw [h.dir gy,h.ang gy] at nz
  have k := short_reach h.stage h.band d _ (h.voyage_mem gy)
  have ts := h.tiny ((g.string _ k _).support _ nz)
  have rs : Price (s 450) (χ y - d.home) := by
    have b := g.support _ _ k _ nz
    cases d
    · have := h.tiny (x := rho (χ y)) b
      rw [Dock.home,sub_zero]
      zprice [this,val_rho (show χ y ∈ sector from gy.track)]
    · exact (h.tiny (x := depth (χ y)) b).sub_symm
  have gj : IntK j := (turn_move (v := y.1-d.home) (u := y.1-d.home) (by simp)).1
  have gh : IntK (hop d σ) := by cases d <;> cases σ <;> simp [hop]
  have pe := h.stage.price σ 0 _ (nDir y) (home_track d)
  rw [face_event h.stage] at pe
  apply h.hit (gj.add gh)
  have b := ts.add (pe.mono (by price []))
  have c : Price (s 450) (σ.val * (χ y - d.home)) := by zprice [σ.price_val,rs]
  convert b.sub c using 1
  unfold Rays.co; ring

lemma deep_moves (gz : Adj X.s.L X.p y z)
    (d : Price (s 480) (X.s.L (co y σ))) :
    Price (s 480) (X.s.L (co z σ)) := by
  obtain ⟨_,k⟩ := h.width.exactAt (co y σ)
  exact (gz.exact_co h.width h.pos σ k).price.mono (d.le k.low)

lemma pit_calm (gy : Off X y) (g : Close S T d v) :
    Calm (pit S T d v) (patch X y) := by
  by_cases b : ∀ z ∈ patch X y, ∀ θ, pit S T d v θ (discPoint z) = 0
  · exact Calm.zero b
  push Not at b
  obtain ⟨z,gz,θ,nz⟩ := b
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro f gf pf
  have p := h.path gy gf pf
  have dk (σ) := h.deep_moves (h.change_base gz.2 (pf zero_mem_delta).2)
    (h.pit_deep (h.off_adj gy gz) g nz σ)
  have mt u (gu : u ∈ delta) : Price (s 480) ((f u).1 - (f 0).1) :=
    ((p.adj u gu).price_time h.width dk).mono (by price [h.pos])
  let j := clockTurn ((f 0).1-d.home)
  have turn u (gu : u ∈ delta) : Turn ((f u).1-d.home) j :=
    turn_move (by rw [sub_sub_sub_cancel_right]; exact (mt u gu).high (by price []))
  let N u := nDir (f u)
  let Q u := T.N * ((f u).1 - K.pi*j - S.event d (N u))
  let L u := T.short d (χ (f u))
  have mn u gu : N u ∈ kBall S.P.p (N 0) := h.tier ▸ p.n_move u gu
  have aq : Arc Q := by
    have ev := (h.stage.cool .plus).angle _ (home_track d) (home_end d) 0 (N 0) p.n mn
    exact (Arc.const _).mul ((p.time.sub (.const _)).sub
      (ev.congr fun _ _ => (event_face h.stage d 0 _).symm))
  have mq u (gu : u ∈ delta) : Q u ∈ kBall (T.h-T.r) (Q 0) := by
    change High _ (Q u-Q 0)
    dsimp [Q]
    rw [← mul_sub,sub_sub_sub_comm,sub_sub_sub_cancel_right]
    apply High.mono _ (sub_nonpos.mpr h.band.freq)
    apply h.scaled
    exact (mt u gu).sub (((h.event_near d (N u)).sub_trans (h.event_near d (N 0)).sub_symm).mono
      (by price []))
  have al : Arc L := hol_short _ d p.angle fun _ gu => (p.off _ gu).track
  have mr u (gu : u ∈ delta) : L u ∈ kBall 0 (L 0) := by
    have c := ((p.adj u gu).price_χ h.width dk).mono
      (show (s 480 : ℝ) ≤ _ by price [h.pos])
    change High 0 (L u-L 0)
    cases d <;> simp only [L,BandSpec.short,← mul_sub] <;> apply h.scaled
    · zprice [c,val_rho_sub (p.off u gu).track p.start.track]
    · rw [depth,depth,sub_sub_sub_cancel_left]
      exact c.sub_symm
  have reach := short_reach h.stage h.band d _ (h.voyage_mem p.start)
  have arc : Arc (fun u => v.eval (Q u,L u,N u)) := by
    cases d
    · have eρ : rho (χ (f 0)) = rhoAt (discPoint (f 0)) := by
        rw [← h.ang p.start, rho_angleAt]
      refine g.hol_far h.stage h.band _ _ reach ?_ _ (aq.pair (al.pair p.n))
        (fun u gu => ⟨mq u gu,⟨mr u gu,?_⟩,mn u gu⟩)
      · rw [BandSpec.short,eρ,shortY]
        exact h.far (h.off_active p.start)
      · change High _ ((T.N * _ - T.N * _) / _)
        rw [← mul_sub,BandSpec.short,mul_div_mul_left _ _ (show T.N ≠ 0 from (mon_pos _).ne'),← h.tier]
        obtain ⟨_,k⟩ := h.radial p.start
        zprice [h.chi_move p k gu,h.sr_exact p.start k,eρ,val_rho_sub (p.off u gu).track p.start.track]
    · exact g.hol_wall h.stage h.band _ _ reach _ (aq.pair (al.pair p.n))
        (fun u gu => ⟨mq u gu,mr u gu,mn u gu⟩)
  refine arc.congr fun u gu => ?_
  dsimp only
  rw [on_at (S := S) (pit S T d v),h.ang (p.off u gu),h.dir (p.off u gu)]
  exact (rolls_pit g h.stage h.band _ _ _ (h.voyage_mem (p.off u gu)) _ _ (turn u gu)).symm

/-! ## Rebase at the straight front -/

def adjust (S : Stage) (T : BandSpec) (σ : Dir) : Channel.Field K :=
  fun θ x n => T.N * (σ.val*x - S.G.face σ θ x n)

def straight (S : Stage) (T : BandSpec) (σ : Dir) (u : Rail A) : Rail A :=
  fun q θ x n => u (q+adjust S T σ θ x n) θ x n

lemma ready : Ready S.P (halo S.P T.r) := (Packet.wide h.stage h.band).ready

lemma straight_stave (g : Long S T σ u) : Stave S T σ (straight S T σ u) := by
  have c : Cool S.P σ T.r (adjust S T σ) :=
    (Color.const σ h.ready T.N).smul
      (((Color.const σ h.ready σ.val).smul (Color.radius σ h.ready) h.ready).sub
        (Cool.weaken (h.stage.cool σ) (by price [h.band.high])) h.ready) h.ready
  have p : Cost 1 (track T.r) (adjust S T σ) := by
    intro θ x gx n
    unfold adjust BandSpec.N
    zprice [h.stage.price σ θ x n (Packet.sub h.band gx),h.low]
  obtain ⟨r,b⟩ := g.bound
  refine ⟨fun i => ?_, ⟨r,fun q θ x gx n => b _ θ x gx n⟩, ?_, ?_⟩
  · let U := (Set.univ : Set K) ×ˢ belt (track T.r)
    have d : LiftsOn (fun z => z.1 + (adjust S T σ).flat z.2) U :=
      (LiftsOn.id.fst).add (c.lifts.comp (.snd .id) (fun _ e => e.2))
    exact (g.lifts_coord i).comp (d.pair (.snd .id)) (fun _ e => ⟨trivial,e.2⟩)
  · intro q
    refine Color.substitute (f := fun t => u (q+t)) h.ready (fun _ _ => g.cool _) ?_
      (fun _ _ => b _) c p (by norm_num)
    intro θ x gx n
    refine (g.string θ x gx n).band.hol q ((Arc.const _).add .id) (fun t gt => ?_)
    change High _ (q+t-q)
    rw [add_sub_cancel_left]
    exact (mem_delta.mp gt).mono (sub_nonpos.mpr h.band.freq)
  · intro θ x gx n
    have k := g.string θ x gx n
    refine ⟨k.band.shift _,fun q nz => ?_⟩
    have e := k.support _ nz
    simpa using e.sub ((p θ x gx n).mono (by price [h.band.buffer.1]))

lemma straight_lay (gy : Off X y) (g : Long S T σ u) (turn : Turn (co y σ) j) :
    lay S T σ u θ (discPoint y) =
      straight S T σ u (T.N * (co y σ - K.pi*j))
        (S.turnPhase (θ - y.1 • S.ν) j) (χ y) (nDir y) := by
  rw [on_at (S := S) (lay S T σ u),h.ang gy,h.dir gy,show discPoint y 0 = y.1 from rfl,
    rolls_lay g h.stage h.band _ _ _ (h.voyage_mem gy) _ _ turn]
  unfold straight adjust Rays.co faceStroke
  rw [← mul_add,sub_right_comm y.1 _ (K.pi*j),sub_add_sub_cancel]

/-! ## Anchored lay -/

structure Mark (X : Plan) (σ : Dir) (j : K) (y : KESU) : Prop where
  integer : IntK j
  near : Price (s 450) (co y σ - K.pi*j)
  clear : ¬ Rim X.s.L X.p y

lemma mark_deep (k : Mark X σ j y) : Price (s 480) (X.s.L (co y σ)) :=
  h.hit k.integer k.near

lemma move (k : Mark X σ j y) (gz : Adj X.s.L X.p y z) : Mark X σ j z :=
  ⟨k.integer,((h.still (h.mark_deep k) gz).mono (by price [])).sub_trans k.near,
    mt (gz.rim_iff h.width h.pos).mpr k.clear⟩

omit h in
lemma Mark.turn (k : Mark X σ j y) : Turn (co y σ) j :=
  ⟨k.integer,by zprice +sign [k.near]⟩

lemma mark (gy : Off X y) (g : Long S T σ u)
    (nz : lay S T σ u θ (discPoint y) ≠ 0) : ∃ j, Mark X σ j y := by
  have t := turn_move (v := co y σ) (u := co y σ) (by simp)
  rw [on_at (S := S) (lay S T σ u),h.ang gy,h.dir gy,show discPoint y 0 = y.1 from rfl,
    rolls_lay g h.stage h.band _ _ _ (h.voyage_mem gy) _ _ t] at nz
  obtain ⟨q,k⟩ := h.lay_anchor g gy.track nz
  change Price _ (co y σ - _) at q
  refine ⟨_,t.1,q,fun r => ?_⟩
  have d := h.hit t.1 q
  have u := (rim_iff_co h.width h.pos σ).mp r
  have z : Price (s 480) y.z := by zprice [u,h.width.ne (co y σ),h.pos,d]
  have s : High 0 (T.short .wall (χ y)) :=
    h.scaled (price_z_iff.mp z).sub_symm
  exact not_lt_of_ge (k .wall) (by zprice +sign [s])

lemma end_adj (gy : Off X y) (endY : χ y ∉ middle S.P)
    (clear : ¬ Rim X.s.L X.p y) (gz : z ∈ patch X y) :
    χ z ∉ middle S.P := by
  obtain ⟨_,_,p⟩ := h.stage.good.valid
  obtain ⟨_,k⟩ := p.strip.width.exactAt 0
  rcases h.ready.ends _ gy.track endY with c | e
  · obtain ⟨_,ga⟩ := h.radial gy
    refine Center.not_middle ?_
    have gz' := gz.2.exact_s h.width h.pos gy.away ga
    unfold Rays.s at ga gz'
    unfold Center at *
    zprice [c,k,sector_val_sin gy.track,sector_val_sin (h.off_adj gy gz).track,ga,gz']
  · refine Edge.not_middle ?_
    obtain ⟨_,ga⟩ := exists_exact (z_ne clear)
    have hi := gz.2.high_χ h.width h.pos clear ga
    have : valZ y.z = valZ (K.pi/2 - χ y) := by
      rw [← cos_χ]
      exact sector_val_cos gy.track
    unfold Edge at *
    apply k.div_price_iff.mpr
    exact (k.div_price_iff.mp e).sub_trans (by
      have p := k.div_price_iff.mp e
      zprice [this,hi,ga,p])

lemma chi_window {f} (p : Path X f) (clear : ¬ Rim X.s.L X.p (f 0))
    {u : K} (gu : u ∈ delta) :
    χ (f u) ∈ window (χ (f 0)) ((halo S.P T.r).rad (χ (f 0))) := by
  simp only [halo]
  split
  · obtain ⟨a,k⟩ := h.radial p.start
    rw [← h.tier]
    refine disc_sub_window (p := X.p+a) ?_ (h.chi_move p k gu)
    unfold Rays.s at k
    zprice +sign [k,sector_val_sin p.start.track]
  · obtain ⟨a,k⟩ := exists_exact (z_ne clear)
    refine disc_sub_window (p := a) ?_ ((p.adj u gu).high_χ h.width h.pos clear k)
    have : valZ (f 0).z = valZ (K.pi/2 - χ (f 0)) := by
      rw [← cos_χ]
      exact sector_val_cos p.start.track
    zprice +sign [k,this]

lemma lay_calm (gy : Off X y) (g : Long S T σ u)
    (k : Mark X σ j y) (ep : χ y ∉ middle S.P) :
    Calm (lay S T σ u) (patch X y) := by
  have s := h.straight_stave g
  let Q z := T.N * (co z σ - K.pi*j)
  have endZ z gz := h.end_adj gy ep k.clear (z := z) gz
  have eq z (gz : z ∈ patch X y) θ : lay S T σ u θ (discPoint z) =
      straight S T σ u (Q z) 0 (χ z) (nDir z) := by
    rw [h.straight_lay (h.off_adj gy gz) g (h.move k gz.2).turn]
    exact (s.cool _).neutral _ (h.off_adj gy gz).track (endZ _ gz) _ 0 _
  refine ⟨fun z gz θ => (eq z gz θ).trans (eq z gz 0).symm,?_⟩
  intro f gf pf
  have p := h.path gy gf pf
  have k0 := h.move k (pf zero_mem_delta).2
  have aq : Arc (fun t => Q (f t)) :=
    (Arc.const _).mul ((p.time.sub ((Arc.const _).mul p.angle)).sub (.const _))
  have mq t (gt : t ∈ delta) : Q (f t) ∈ kBall (T.h-T.r) (Q (f 0)) := by
    change High _ (Q _ - Q _)
    simp only [Q,← mul_sub,sub_sub_sub_cancel_right]
    exact (h.scaled (h.still (h.mark_deep k0) (p.adj t gt))).mono (sub_nonpos.mpr h.band.freq)
  have e0 := endZ _ (pf zero_mem_delta)
  have stay := h.ready.window_radius p.start.track e0
  have jointHol q := (s.cool q).hol_end h.ready _ p.start.track e0 (nDir (f 0))
  have jnt := Packet.joint s (fun _ hz => (stay hz.2.1).1) jointHol (Q (f 0))
  have a := jnt (aq.pair ((Arc.const 0).pair (p.angle.pair p.n)))
    (fun t gt => ⟨mq t gt,trivial,h.chi_window p k0.clear gt,h.tier ▸ p.n_move t gt⟩)
  exact a.congr (fun t gt => (eq _ (pf gt) 0).symm)

lemma hot_refines : (hot X 14).Refines S.P where
  tier := h.refinement.tier
  strip := h.refinement.strip
  heat _ e := by
    obtain ⟨_,k,_⟩ := h.refinement.heat _ e
    have : X.heat = none := h.range.cold
    rw [this] at k
    contradiction
  atom k := by
    obtain ⟨⟨a,b,c⟩,d,e,w,⟨f,g,h⟩⟩ := h.refinement.atom k
    exact ⟨⟨a,b,c⟩,d,e,w,⟨f,g,h⟩⟩

variable [Channel.Transfer] [TorusAPI.CoeffTheory]
  [Box.ChartTheory] [Box.LocalTheory] [BasicPaletteTheory]

lemma pass_mid (gy : Off X y) (g : Long S T σ u)
    (k : Mark X σ j y) (mid : χ y ∈ middle S.P) :
    Pass X y (lay S T σ u) := by
  refine ⟨fun r => (k.clear r).elim,?_⟩
  intro w e i l gl η saw
  let Q₀ := T.N * (co y σ - K.pi*j)
  let span := Box.spanAt X.s.L X.p (co y σ)
  let scale := T.N * span
  let shift := j • (K.pi • S.ν + Phase.deck)
  let Q a := Q₀ + scale*a
  let family (a : K) : Channel.Field K :=
    fun θ x n => Cart.coord (straight S T σ u (Q a) θ x n) i
  let f θ z := Cart.coord (w θ (discPoint z)) i
  obtain ⟨_,ck,p⟩ := h.stage.good.valid
  have s := h.straight_stave g
  have d := h.mark_deep k
  refine Transfer.transition (g := f) (f := family) (c := shift) p h.hot_valid h.hot_refines
    h.stage.good.good mid k.integer (k.near.mono (by price [ck])) (d.mono (by price [ck]))
    ?_ ?_ ?_ h.stage.rate ?_ gl saw
  · exact fun a _ => ((s.cool (Q a)).mid h.ready).coord i
  · let U := Box.tile K ×ˢ belt (middle S.P)
    have q : LiftsOn (fun z => Q z.1) U :=
      (LiftsOn.const _).add ((LiftsOn.const _).mul (.fst .id))
    exact (s.lifts_coord i).comp (q.pair (.snd .id)) (fun _ gz => ⟨trivial,h.ready.sub gz.2⟩)
  · intro θ x gx n a ga ba
    have aq : Arc (fun u => Q (a u)) := (Arc.const _).add ((Arc.const _).mul ga)
    refine Cart.arc_iff.mp ((s.string θ x (h.ready.sub gx) n).band.hol Q₀ aq ?_) i
    intro u gu
    change High _ (Q₀ + _ - Q₀)
    rw [add_sub_cancel_left]
    unfold scale span Box.spanAt BandSpec.N
    zprice [show Price 0 (a u) from ba gu, h.pos,h.low,d,h.band.freq]
  · intro z gz θ
    change Adj X.s.L X.p y z at gz
    have zz : z ∈ patch X y := ⟨(gz.z_pos h.width h.pos k.clear gy.half).le,gz⟩
    have ne : span ≠ 0 := mul_ne_zero (mon_pos _).ne' (h.width.ne _)
    have eq : Q (param (hot X 14) σ y z) = T.N * (co z σ - K.pi*j) := by
      change T.N * _ + T.N * span * ((co z σ - co y σ)/span) = _
      rw [mul_assoc,mul_div_cancel₀ _ ne]
      ring
    unfold f family
    rw [e _ zz,h.straight_lay (h.off_adj gy zz) g (h.move k gz).turn,eq]
    rfl

lemma pass_lay (gy : Off X y) (g : Long S T σ u) : Pass X y (lay S T σ u) := by
  have pkg := parcel_long g h.stage h.band
  by_cases b : ∀ z ∈ patch X y, ∀ θ, lay S T σ u θ (discPoint z) = 0
  · exact h.pass_calm gy pkg (Calm.zero b)
  push Not at b
  obtain ⟨z,gz,θ,nz⟩ := b
  obtain ⟨j,k⟩ := h.mark (h.off_adj gy gz) g nz
  have ky := h.move k (gz.2.symm h.width h.pos)
  by_cases m : χ y ∈ middle S.P
  · exact h.pass_mid gy g ky m
  · exact h.pass_calm gy pkg (h.lay_calm gy g ky m)

lemma passes (g : Parcel S T m) (gy : Off X y) : Pass X y m := by
  refine generate (o := none) g ?_ (fun _ _ => Pass.add) (fun _ _ _ => h.pass_lay gy) ?_
  · intro _ _ k e
    exact k.congr fun _ gz θ => e θ (h.off_sea (h.off_adj gy gz))
  · exact fun _ _ _ k =>
      h.pass_calm gy (parcel_close k h.stage h.band) (h.pit_calm gy k)

omit h [HearAPI.Areas] in
theorem xfer [HearTheory] : XferTheory where
  full g s t r p f d hp :=
    let h := Trip.mk s t r p f d
    h.transfer g hp fun _ => h.passes g

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.Trip.xfer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Trip
