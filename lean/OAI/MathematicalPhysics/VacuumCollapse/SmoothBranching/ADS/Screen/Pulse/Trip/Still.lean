module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet.JointRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Xfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Low transfer at the center

Shows how a high wave with carrier frequency not too high is also a
low wave in a narrower plan (whose marks have deeper widths), part one.
We get the profile at the center, and core regularity after cutting.
This includes the two-ended expansion: either the center profile vanishes
throughout, or its annular region is within the center-short annulus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

-- Common ambient assumptions across parts of the Xfer proof.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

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

structure Trip (S : Stage) (T : BandSpec) (X : Plan) : Prop where
  stage : S.OK
  band : T.OK
  low : T.r ≤ s 461
  range : (S.refinery X).Valid 14
  refinement : X.Refines S.P
  deep : ∀ t, Price (s 450) (K.sin t) → Price (s 480) (X.s.L t)

namespace Trip
open scoped KArith
variable (h : Trip S T X)
include h

lemma valid : X.Valid ceiling := h.range.plan

variable {a r : ℝ} {j : K}

lemma width : Width X.s.L := h.valid.strip.width
lemma pos : 0 < X.p := h.valid.pos
lemma w0 : 0 ≤ S.w := h.stage.good.w0
lemma tier : X.p = S.P.p := h.refinement.tier
lemma r0 : 0 ≤ T.r := by price [h.band.high]
lemma bounds (g : ExactPrice a (X.s.L t)) : 0 ≤ a ∧ a ≤ ceiling := by
  have := (h.valid.strip.floor t).le g.inv.low
  exact ⟨(h.width.price t).le g.low,by linarith⟩

lemma hit (gj : IntK j) (g : Price (s 450) (t - K.pi*j)) :
    Price (s 480) (X.s.L t) :=
  h.deep t (price_sin_iff.mpr ⟨_,gj,mul_comm j K.pi ▸ g⟩)

lemma angle (g : p ∈ sea S.w T.r) : angleAt p ∈ voyage S.w T.r :=
  (angleAt_mem_voyage h.w0 h.r0).mpr g

lemma tiny (g : Price (-T.β) (T.N*x)) : Price (s 450) x := by
  unfold BandSpec.N at g
  rw [mon_neg] at g
  have q := (ExactPrice.mon T.r).price.mul g
  rw [mul_inv_cancel_left₀ (mon_pos _).ne'] at q
  exact q.mono (by price [h.band.high,h.band.buffer.2])

lemma scaled (g : Price (s 480) x) : High 0 (T.N*x) := by
  unfold BandSpec.N
  zprice [h.low,g]

lemma lay_anchor {n} (g : Long S T σ u) (gx : x ∈ track T.r)
    (nz : u (T.N * (t - K.pi*j - S.G.face σ θ x n)) θ x n ≠ 0) :
    Price (s 450) (t - σ.val*x - K.pi*j) ∧ (∀ d, 1 ≤ T.short d x) := by
  have k := h.tiny ((g.string _ _ gx _).support _ nz)
  have e := h.stage.price σ θ x n (Packet.sub h.band gx)
  refine ⟨?_,g.support _ _ _ gx _ nz⟩
  rw [sub_right_comm, ← sub_add_sub_cancel (t - _) (S.G.face σ θ x n)]
  exact k.add (e.mono (by price []))

lemma lay_zero (gp : p ∈ sea S.w T.r) (ga : ExactPrice a (X.s.L (p 0)))
    (gc : High a (rhoAt p)) (g : Long S T σ u) :
    lay S T σ u θ p = 0 := by
  by_contra nz
  have jt := turn_move (v := p 0 - σ.val * angleAt p) (u := p 0 - σ.val * angleAt p)
    (by simp)
  change u _ _ _ _ ≠ 0 at nz
  obtain ⟨k,l⟩ := h.lay_anchor g (voyage_track h.w0 (h.angle gp)) nz
  have ge := h.width.exact_of_sub (t := p 0 - σ.val * angleAt p) ga (by
    rw [sub_right_comm,sub_self,zero_sub]
    have : High a (angleAt p) := by unfold angleAt; zprice [gc,val_angle (rhoAt p)]
    zprice [σ.price_val,this])
  have gl := h.scaled (gc.price.mono ((h.hit jt.1 k).le ge.low))
  have := l .center
  rw [BandSpec.short,rho_angleAt] at this
  exact not_lt_of_ge this (by zprice +sign [gl])

lemma wall_zero (gp : p ∈ sea S.w T.r) (gc : High 0 (rhoAt p))
    (g : Close S T .wall v) : pit S T .wall v θ p = 0 := by
  by_contra nz
  have gr := short_reach h.stage h.band .wall _ (h.angle gp)
  have k := h.tiny (x := depth (angleAt p)) (g.support _ _ gr _ nz)
  have e : High 0 (angleAt p) := by unfold angleAt; zprice [gc,val_angle (rhoAt p)]
  unfold depth wallAngle at k
  zprice [k,e]

/-- Core agreement with just the center pulse. -/
lemma center (g : Parcel S T m) : ∃ v, Close S T .center v ∧
    ∀ {p} (_ : p ∈ sea S.w T.r) {a}, ExactPrice a (X.s.L (p 0)) → High a (rhoAt p) →
      ∀ θ, m θ p = pit S T .center v θ p := by
  obtain ⟨u,v,gu,gv,e⟩ := g
  refine ⟨_,gv .center,?_⟩
  intro p gp a ga gc θ
  rw [e _ gp]
  simp only [dispatch,Pi.add_apply,h.lay_zero gp ga gc (gu _),
    h.wall_zero gp (gc.mono (h.bounds ga).1) (gv _),zero_add,add_zero]

lemma neutral (g : Parcel S T m) (gp : p ∈ sea S.w T.r)
    (ga : ExactPrice a (X.s.L (p 0))) (gc : High a (rhoAt p)) (θ) : m θ p = m 0 p := by
  obtain ⟨_,_,e⟩ := h.center g
  rw [e gp ga gc,e gp ga gc]
  rfl

lemma quiet (g : Parcel S T m) (gp : p ∈ sea S.w T.r)
    (ga : ExactPrice a (X.s.L (p 0))) (gc : High a (rhoAt p))
    (wide : ¬ (s 480 : ℝ) ≤ a) (θ) : m θ p = 0 := by
  by_contra nz
  obtain ⟨v,gv,e⟩ := h.center g
  rw [e gp ga gc] at nz
  let t := p 0
  have jt := turn_move (v := t-Dock.center.home) (u := t-Dock.center.home) (by simp)
  have gr := short_reach h.stage h.band .center _ (h.angle gp)
  have b := (gv.string _ gr _).support _ nz
  apply wide
  refine Price.le (near_disc h.stage h.band h.valid h.deep jt.1 (u := t) ?_ ?_) ga.low
  · rw [sub_right_comm]; exact b
  · change High X.p ((t-t)/_); simp

variable {e : ℝ}

omit h in
lemma rho_move {q} (g : High e (space q - space p)) : High e (rhoAt q - rhoAt p) := by
  obtain ⟨_,_,g⟩ := g
  rw [rhoAt,rhoAt,← mul_sub]
  exact ⟨_,by assumption,by zprice [g.krad_sub]⟩

omit h in
lemma dir_move {q} (k : ExactPrice r (rhoAt p)) (g : High (e+r) (space q - space p)) :
    dirAt q ∈ kBall e (dirAt p) := by
  let new := ktx (p 0) (space q)
  have h' : High (e+r) (new-p) := by
    have ep : ktx (p 0) (space p) = p := ktx_ksp p
    simpa only [ktx_sub,ep] using (High.ktx (show High (e+r) (p 0 - p 0) by simp) g)
  have : dirAt new = dirAt q := by
    unfold dirAt; rw [show space new = space q from ksp_ktx ..]
  rw [← this]
  change High _ ((dirAt new).1 - (dirAt p).1)
  zprice [h',k,val_dirAt_sub new p]

lemma reach_center (gp : p ∈ sea S.w T.r) :
    T.N * rhoAt p ∈ T.reach S.w .center := by
  simpa only [BandSpec.short,rho_angleAt] using short_reach h.stage h.band .center _ (h.angle gp)

omit h in
lemma shortY : T.shortY (T.N * rhoAt p) = yRat ftn burner p := by
  change burner * ftn * T.N / (T.N * rhoAt p) = ftn * burner / rhoAt p
  rw [mul_comm burner, mul_comm _ T.N,BandSpec.N,mul_div_mul_left _ _ (mon_pos _).ne']

lemma core_hol (g : Parcel S T m) (gp : p ∈ sea S.w T.r)
    (ga : ExactPrice a (X.s.L (p 0))) (gc : High a (rhoAt p))
    (mode : e = S.w ∨ (e = X.p ∧ High 0 (yRat ftn burner p))) :
    Hol (m 0) {q ∈ sea S.w T.r | q 0 ∈ timeDisc X (p 0) ∧ space q ∈ earDisc e p} := by
  have e0 : 0 ≤ e := mode.elim (fun he => he.symm ▸ h.w0) (fun he => he.1.symm ▸ h.pos.le)
  obtain ⟨r,k⟩ := exists_exact (wide_sea h.stage h.band p gp).ne_zero
  intro q aq bq
  have mt z (hz : z ∈ delta) : High a (q z 0 - p 0) :=
    (ga.div_high_iff.mp (bq hz).2.1).mono (by price [h.pos])
  have ms z (hz : z ∈ delta) : High (e+r) (space (q z) - space p) :=
    k.inv_smul_high_iff.mp (bq hz).2.2
  have qr z (hz : z ∈ delta) : ExactPrice r (rhoAt (q z)) := by
    zprice [e0,k,rho_move (ms z hz)]
  have gw z hz := h.width.exact_of_sub ga (mt z hz)
  have ar := gc.lt k.low
  by_cases wd : ¬ (s 480 : ℝ) ≤ a
  · exact (Arc.const 0).congr (fun z hz =>
      (h.quiet g (bq hz).1 (gw z hz) ((qr z hz).price.high ar) wd 0).symm)
  obtain ⟨v,gv,eq⟩ := h.center g
  let Q (t : K) := T.N * (t - K.pi * clockTurn (p 0) - S.G.vertex)
  have H : Hol v.eval (kBall (T.h - T.r) (Q (p 0)) ×ˢ shortBall e (T.N * rhoAt p) ×ˢ
      kBall e (dirAt p)) := by
    rcases mode with rfl | ⟨rfl,far⟩
    · intro z az bz
      have a' := gv.hol_center h.stage h.band _ _ (h.reach_center gp) (dirAt p)
        (az.fst.pair (az.snd.fst.pair ((Arc.const 0).pair az.snd.snd)))
        (fun _ ht => ⟨(bz ht).1,(bz ht).2.1,mem_kBall,(bz ht).2.2⟩)
      simpa only [Slip.eval,yaw_zero h.range.axes.1] using a'
    · rw [h.tier]
      exact gv.hol_far h.stage h.band _ _ (h.reach_center gp) (shortY ▸ far) _
  have qt : Arc (fun z => Q (q z 0)) :=
    (Arc.const _).mul (((aq.apply _).sub (Arc.const _)).sub (Arc.const _))
  have qs := (Arc.const T.N).mul (hol_rhoAt r aq qr)
  refine (H (qt.pair (qs.pair (hol_dirAt r aq qr))) ?_).congr ?_
  · intro z hz
    refine ⟨?_,⟨?_,?_⟩,dir_move k (ms z hz)⟩
    · change High _ (Q (q z 0) - _)
      simp only [Q,← mul_sub,sub_sub_sub_cancel_right]
      exact (h.scaled ((mt z hz).price.mono (not_not.mp wd))).mono (sub_nonpos.mpr h.band.freq)
    · change High 0 (T.N * _ - T.N * _)
      exact (h.scaled ((qr z hz).price.mono ((not_not.mp wd).trans ar.le))).sub
        (h.scaled (gc.price.mono (not_not.mp wd)))
    · change High e ((T.N * rhoAt (q z) - T.N * _) / _)
      rw [← mul_sub,mul_div_mul_left _ _ (show T.N ≠ 0 from (mon_pos _).ne')]
      exact k.div_high_iff.mpr (rho_move (ms z hz))
  · intro z hz
    dsimp only
    rw [eq (bq hz).1 (gw z hz) ((qr z hz).price.high ar)]
    have turn : Turn (q z 0 - Dock.center.home) (clockTurn (p 0)) :=
      turn_move (by simp only [Dock.home,sub_zero]; exact (mt z hz).mono (h.bounds ga).1)
    rw [on_at (S := S) (pit S T .center v),
        rolls_pit gv h.stage h.band _ _ _ (h.angle (bq hz).1) _ _ turn]
    rw [dockStroke,BandSpec.short,rho_angleAt]
    rfl

/-! ## Matching -/

lemma b_exact (ga : ExactPrice a (X.s.L t)) : ExactPrice (14+a) (b X.s 14 t) :=
  (ExactPrice.mon 14).mul ga

lemma of_spot (gp : p ∈ (S.refinery X).spot ftn 14) (ga : ExactPrice a (X.s.L (p 0))) :
    p ∈ sea S.w T.r ∧ High a (rhoAt p) := by
  have q : Price (14+a) (rhoAt p) := (h.b_exact ga).div_price_zero_iff.mp gp.2
  refine ⟨mem_sea.mpr ⟨?_,.inl ?_⟩,q.high (by linarith)⟩
  · rw [mul_comm massUnit (3:K)]
    by_cases e : 3 * massUnit ≤ rhoAt p
    · exact .inl e
    have v : High S.w ((rhoAt p - 3 * massUnit)/rhoAt p) := gp.1.2.resolve_left e
    have pos : 0 < rhoAt p := gp.1.1
    have pr : Price (s 800) (rhoAt p) := by zprice +sign [pos,e]
    right; zprice [pr,v,pos]
  · zprice +sign [q,(h.bounds ga).1]

lemma spot (gp : p ∈ (S.refinery X).spot ftn 14) : p ∈ sea S.w T.r :=
  (h.of_spot gp (h.width.exactAt _).choose_spec).1

lemma spot_neutral (g : Parcel S T m) (gp : p ∈ (S.refinery X).spot ftn 14) (θ) :
    m θ p = m 0 p := by
  obtain ⟨_,k⟩ := h.width.exactAt (p 0)
  obtain ⟨v,q⟩ := h.of_spot gp k
  exact h.neutral g v k q θ

omit h in
lemma pit_ray (n : KS2) (gx : 0 < x) :
    rhoAt (ktx t ((x/2) • n.1)) = x ∧
    pit S T .center v 0 (ktx t ((x/2) • n.1)) =
      v (vertexQ S T t) (T.N*x) n := by
  have ks : space (ktx t ((x/2) • n.1)) = _ := ksp_ktx ..
  have kr : krad (space (ktx t ((x/2) • n.1))) = x/2 := by
    rw [ks,krad_smul,abs_of_pos (half_pos gx),n.krad_val,mul_one]
  have e : rhoAt (ktx t ((x/2) • n.1)) = x := by rw [rhoAt,kr]; ring
  refine ⟨e,?_⟩
  change v (vertexQ S T t) (T.N * rho (angleAt _)) (dirAt _) = _
  rw [rho_angleAt,e]
  apply congrArg
  apply Subtype.ext
  apply smul_right_injective _ (half_pos gx).ne'
  have d := KSph.krad_smul_toSph (space (ktx t ((x/2) • n.1)))
  rw [kr] at d
  exact d.trans ks

lemma neck (g : Parcel S T m) (t n) :
    Neck.Both (gapScale X.s ftn burner 14 t) (ray X.s 14 m 0 t n) := by
  obtain ⟨a,k⟩ := h.width.exactAt t
  have gap := h.range.gap (m := ftn) (.inl rfl) t
  by_cases wa : ¬ (s 480 : ℝ) ≤ a
  · refine (Neck.Both.const gap 0).congr fun x hx => ?_
    obtain ⟨p,q⟩ := h.of_spot (h.range.ray_mem (.inl rfl) t n x hx).1 k
    exact (h.quiet g p k q wa 0).symm
  obtain ⟨v,gv,e⟩ := h.center g
  let b₀ := b X.s 14 t
  have bp : 0 < b₀ := h.range.b_pos t
  have pp : Price 0 (T.N*b₀/T.b) := by
    have : ExactPrice (14+a) b₀ := h.b_exact k
    unfold BandSpec.N BandSpec.b
    zprice [this,h.low,wa,h.band.neck.2]
  have npos : 0 < T.N := mon_pos _
  have bpos : 0 < T.b := mon_pos _
  have eq : T.gap = T.N*b₀/T.b * 1 * gapScale X.s ftn burner 14 t := by
    change burner*ftn*T.N/T.b = _ * (ftn*burner/b₀)
    field_simp
  refine ((gv.both rfl (vertexQ S T t) n).scale gap eq
    (by positivity) pp (by zprice [])).congr ?_
  intro x hx
  obtain ⟨p,q⟩ := h.of_spot (h.range.ray_mem (.inl rfl) t n x hx).1 k
  dsimp only
  rw [show T.b * (T.N*b₀/T.b*x) = T.N*(b₀*x) by field_simp]
  exact ((e p k q 0).trans (pit_ray n (mul_pos bp hx.1)).2).symm

open scoped Matrix in
lemma spot_yaw (g : Parcel S T m) (gp : p ∈ (S.refinery X).spot ftn 14) :
    Hol (fun φ => m 0 (ktx (p 0) ((S.Q * turntable φ * S.Qᵀ) *ᵥ space p))) (disc X.p 0) := by
  obtain ⟨a,k⟩ := h.width.exactAt (p 0)
  obtain ⟨s,q⟩ := h.of_spot gp k
  obtain ⟨v,gv,e⟩ := h.center g
  intro φ ag bg
  let n := dirAt p
  have x0 : 0 < rhoAt p := gp.1.1
  have spin := gv.center rfl (vertexQ S T (p 0)) _ (h.reach_center s) n
  have short : T.N*rhoAt p ∈ shortBall S.w (T.N*rhoAt p) :=
    ⟨mem_kBall,by simp [relBall]⟩
  rw [← h.tier] at spin
  refine (spin ((Arc.const _).pair (ag.pair (Arc.const n))) (fun _ hz => ⟨short,bg hz,mem_kBall⟩)).congr ?_
  intro z _
  let y := yaw S.Q (φ z) n
  have yz : (S.Q * turntable (φ z) * S.Qᵀ) *ᵥ space p = (rhoAt p / 2) • y.1 := by
    rw [yaw_val h.range.axes.1,← Matrix.mulVec_smul,rhoAt,mul_div_cancel_left₀ _ (two_ne_zero' K)]
    exact congrArg _ (KSph.krad_smul_toSph _).symm
  dsimp only; rw [yz]
  obtain ⟨rz,ez⟩ := pit_ray (t := p 0) (S := S) (T := T) (v := v) y x0
  refine ((e (p := ktx (p 0) ((rhoAt p / 2) • y.1)) ?_ k ?_ 0).trans ez).symm
  · rw [mem_sea,rz]; exact mem_sea.mp s
  · rwa [rz]

omit h in
lemma ks (t) (l) : space (ktx t l) = l := ksp_ktx ..

omit h in
lemma sea_time {w r} {l : KV 3} (s : ktx t l ∈ sea w r) (t' : K) :
    ktx t' l ∈ sea w r := by
  have e : rhoAt (ktx t' l) = rhoAt (ktx t l) := by simp [rhoAt,ks]
  rw [mem_sea,e]; exact mem_sea.mp s

lemma mantle (g : Parcel S T m) {q}
    (hp : ∀ θ x, x ∈ shell gate 1 → Price q (m θ x)) :
    (S.refinery X).Mantle ftn 14 q m where
  neutral _ gp := h.spot_neutral g gp
  price _ gp := g.price h.stage h.band 0 (hp _) _ (h.spot gp)
  lifts := (g.lifts h.stage h.band).comp ((LiftsOn.const 0).pair .id)
    (fun _ gp => ⟨trivial,h.spot gp⟩)
  period t l gp j hj := by
    have d := Gate.deck (g.per h.stage h.band) (g.deck h.stage h.band) 0 0 (t + K.pi*j) l
      (sea_time (h.spot gp)) hj
    simp only [stamp,smul_zero,add_zero,add_sub_cancel_right] at d
    exact d.trans (h.spot_neutral g gp _)
  yaw _ gp := h.spot_yaw g gp
  neck := h.neck g
  time p gp := by
    obtain ⟨_,k⟩ := h.width.exactAt (p 0)
    obtain ⟨s,gc⟩ := h.of_spot gp k
    intro _ aq bq
    refine h.core_hol g s k gc (.inl rfl) (aq.ktx (Arc.const _)) ?_
    intro z hz
    refine ⟨h.spot (h.range.spot_time _ gp _ (bq hz)),bq hz,?_⟩
    simp [ks,earDisc]
  annulus p gp := by
    obtain ⟨_,k⟩ := h.width.exactAt (p 0)
    obtain ⟨s,gc⟩ := h.of_spot gp k
    intro _ aq bq
    refine h.core_hol g s k gc (.inl rfl) ((Arc.const _).ktx aq) ?_
    intro z hz
    refine ⟨h.spot (h.range.spot_near (.inl rfl) _ gp _ (bq hz)),?_,?_⟩
    · change p 0 ∈ timeDisc X (p 0); simp [timeDisc]
    · rw [ks]; exact bq hz
  wide p gp hy := by
    obtain ⟨_,k⟩ := h.width.exactAt (p 0)
    obtain ⟨s,gc⟩ := h.of_spot gp k
    intro _ aq bq
    refine h.core_hol g s k gc (.inr ⟨rfl,hy⟩) ((Arc.const _).ktx aq) ?_
    intro z hz
    refine ⟨h.spot (h.range.spot_wide (.inl rfl) _ gp hy _ (bq hz)).1,?_,?_⟩
    · change p 0 ∈ timeDisc X (p 0); simp [timeDisc]
    · rw [ks]; exact bq hz

/-! ## Cutting -/

lemma mask_small (ga : ExactPrice a (X.s.L (p 0))) (g : High (14+a) (rhoAt p)) :
    mask X.s 14 p = 0 := by
  have : High 0 (xRat X.s 14 p) := (h.b_exact ga).div_high_zero_iff.mpr g
  exact K.smoothTransition.zero_of_nonpos (by zprice +sign [this])

lemma mask_big (ga : ExactPrice a (X.s.L (p 0))) (g : ¬ Price (14+a) (rhoAt p)) :
    mask X.s 14 p = 1 := by
  have e : ¬ Price 0 (xRat X.s 14 p) := mt (h.b_exact ga).div_price_zero_iff.mp g
  have pos : 0 ≤ xRat X.s 14 p := div_nonneg
    (mul_nonneg (by norm_num) (krad_nonneg _)) (h.range.b_pos _).le
  exact K.smoothTransition.one_of_one_le (by zprice +sign [e,pos])

lemma active (gp : p ∈ kThick (2*ceiling) kTube)
    (k : Low (14+ceiling) (rhoAt p)) : p ∈ sea S.w T.r := by
  rw [mem_sea]
  have pos : 0 ≤ rhoAt p := mul_nonneg (by norm_num) (krad_nonneg _)
  refine ⟨.inl (by zprice +sign [k,pos]),?_⟩
  obtain ⟨q,gq,r⟩ := gp
  have g : rhoAt q ≤ 2 := by
    change space q ⬝ᵥ space q ≤ 1 at gq
    unfold rhoAt; nlinarith [krad_sq (space q)]
  rcases le_total (rhoAt p) 2 with z | z
  · exact .inl z
  right
  change High _ (p-q) at r
  have e : Price (2*ceiling) (rhoAt p - rhoAt q) := by zprice [r,val_rhoAt_sub p q]
  rw [← neg_sub]
  exact ((e.of_le (sub_nonneg.mpr z) (by karith [g])).high (by price [h.low])).neg

lemma active_mask (gp : p ∈ kThick (2*ceiling) kTube)
    (nz : mask X.s 14 p ≠ 0) : p ∈ sea S.w T.r := by
  obtain ⟨_,ga⟩ := h.width.exactAt (p 0)
  exact h.active gp fun e => nz (h.mask_small ga (e.mono (by price [(h.bounds ga).2])))

lemma crop_per (g : Parcel S T m) : PerT (crop X.s 14 m) kTube where
  phase p gp θ ν k := by
    unfold crop
    by_cases z : mask X.s 14 p = 0
    · simp [z]
    · exact congrArg (mask X.s 14 p • ·)
        ((g.per h.stage h.band).phase p (h.active_mask (subset_kThick gp) z) θ _ k)
  time θ t l gp j hj := by
    have e : mask X.s 14 (ktx (t+2*K.pi*j) l) = mask X.s 14 (ktx t l) := by
      have s0 : K.sin (2*K.pi*j) = 0 := K.sin_eq_zero_iff.mpr
        ⟨j+j,hj.add hj,by ring⟩
      simp only [mask,xRat,rhoDisk,ks,b,show ∀ r, ktx r l 0 = r from fun _ => rfl,
        h.width.add_of_sin_zero _ s0]
    unfold crop
    rw [e]
    by_cases z : mask X.s 14 (ktx t l) = 0
    · simp [z]
    · rw [(g.per h.stage h.band).time θ t l (h.active_mask (subset_kThick gp) z) _ hj]

lemma crop_order (g : Parcel S T m) (gp : p ∈ kTube) :
    Phase.Order 2 (fun θ => crop X.s 14 m θ p) := by
  unfold crop
  by_cases z : mask X.s 14 p = 0
  · simp only [z,zero_smul]
    exact .const _ _
  exact (g.order h.stage h.band p (h.active_mask (subset_kThick gp) z)).map
    (mask X.s 14 p • LinearMap.id : A →ₗ[K] A)

lemma ratio_lifts : Lifts (xRat X.s 14) :=
  lifts_rhoAt.div ((LiftsOn.const _).mul (h.valid.strip.liftL.comp (LiftsOn.id.apply _) (by simp)))
    (fun _ _ => (h.range.b_pos _).ne')

lemma crop_lifts (g : Parcel S T m) :
    LiftsOn (Function.uncurry (crop X.s 14 m))
      (kThick (2*ceiling) (Set.univ ×ˢ kTube)) := by
  let Xr (z : Phase × KV 4) := xRat X.s 14 z.2
  have xr (U) : LiftsOn Xr U := h.ratio_lifts.comp (.snd .id) (by simp)
  refine LiftsOn.glue (fun | false,z => Xr z < 1/2 | true,z => 1/4 < Xr z) ?_ ?_ ?_
  · rintro (_|_)
    · exact DetectOn.lt (xr _) (.const _)
    · exact DetectOn.lt (.const _) (xr _)
  · intro z _
    rcases lt_or_ge (Xr z) (1/2) with k | k
    · exact ⟨false,k⟩
    · exact ⟨true,lt_of_lt_of_le (by norm_num) k⟩
  rintro (_|_)
  · refine (LiftsOn.const 0).congr fun z gz => ?_
    have k : 2 * Xr z - 1 ≤ 0 := by karith [show Xr z < _ from gz.2]
    change 0 = K.smoothTransition (2 * Xr z - 1) • _
    rw [K.smoothTransition.zero_of_nonpos k,zero_smul]
  · refine ((((LiftsOn.const _).mul (xr _)).sub (.const _)).smoothTransition).smul
      ((g.lifts h.stage h.band).mono ?_)
    rintro z ⟨⟨l,gl,d⟩,k⟩
    refine ⟨trivial,h.active ⟨_,gl.2,(mem_kBall_prod.mp d).2⟩ ?_⟩
    obtain ⟨_,ga⟩ := h.width.exactAt (z.2 0)
    exact ((h.b_exact ga).div_low_zero_iff.mp (show Low 0 (Xr z) by
      zprice +sign [show 1/4 < Xr z from k])).mono (by price [(h.bounds ga).2])

lemma mask_arc (ga : ExactPrice a (X.s.L t)) {q : K → KV 4} (aq : Arc q)
    (gt : ∀ z ∈ delta, High a (q z 0 - t))
    (gr : ∀ z ∈ delta, ExactPrice r (rhoAt (q z))) :
    Arc (fun z => mask X.s 14 (q z)) := by
  have k z hz := h.width.exact_of_sub ga (gt z hz)
  rcases lt_or_ge r (14+a) with lo | hi
  · exact (Arc.const 1).congr fun z hz =>
      (h.mask_big (k z hz) (fun e => lo.not_ge (e.le (gr z hz).low))).symm
  have tl : Arc (fun z => X.s.L (q z 0)) := by
    have ad : Arc (fun z => (q z 0 - t)/X.s.L t) := by
      simp only [div_eq_mul_inv]
      exact ((aq.apply _).sub (.const _)).mul (.const _)
    refine ((h.valid.strip.regL t).comp ad
      (fun z hz => mem_delta.mpr (ga.div_high_zero_iff.mpr (gt z hz)))).congr ?_
    intro z _
    dsimp only; rw [mul_div_cancel₀ _ ga.ne_zero,add_sub_cancel]
  have gb z hz := h.b_exact (k z hz)
  have ax : Arc (fun z => xRat X.s 14 (q z)) :=
    (hol_rhoAt r aq gr).div ((Arc.const _).mul tl)
      (fun z hz => (gb z hz).price) (gb 0 zero_mem_delta).low
  have px z hz : Price 0 (xRat X.s 14 (q z)) :=
    (gb z hz).div_price_zero_iff.mpr ((gr z hz).price.mono hi)
  refine (((Arc.const _).mul ax).sub (.const _)).smoothTransition ?_
  intro z hz
  zprice [px z hz,px 0 zero_mem_delta]

lemma regular (g : Parcel S T m) :
    RegularZ (2*ceiling) (Function.uncurry (crop X.s 14 m)) (Set.univ ×ˢ kTube) where
  lifts := h.crop_lifts g
  hol := by
    rintro ⟨θ,p⟩ gp z az bz
    obtain ⟨a,k⟩ := h.width.exactAt (p 0)
    have hi := (h.bounds k).2
    have d u (hu : u ∈ delta) : High (2*ceiling) ((z u).2 - p) :=
      (mem_kBall_prod.mp (bz hu)).2
    have gt u hu : High a ((z u).2 0 - p 0) :=
      ((d u hu).apply 0).mono (by price [hi])
    by_cases e : High (14+a) (rhoAt p)
    · refine (Arc.const 0).congr fun u hu => ?_
      have f := h.width.exact_of_sub k (gt u hu)
      change 0 = mask _ _ _ • _
      rw [h.mask_small f,zero_smul]
      zprice [e,d u hu,val_rhoAt_sub (z u).2 p,hi]
    change Low _ _ at e
    obtain ⟨r,gr⟩ := exists_exact e.ne_zero
    have maskHol := h.mask_arc k az.snd gt (r := r) (fun u hu => by
      zprice [gr,e,d u hu,val_rhoAt_sub (z u).2 p,hi])
    have core := h.active (subset_kThick gp.2) (e.mono (by price [hi]))
    exact maskHol.smul (g.hol h.stage h.band θ p core (by price [h.low])
      (e.mono (by price [hi,h.stage.good.width.2])) az bz)

/-! ## Core boxes -/

abbrev discPoint (y : KESU) := KESU.stereo y

omit h in
lemma space_discPoint (y : KESU) :
    space (discPoint y) = (1 + KESU.z y)⁻¹ • KS3.xyz y.2 := by
  rw [discPoint,KESU.stereo,space_vecT]
  change (1 + 1 * KESU.z y)⁻¹ • KS3.xyz y.2 = _
  rw [one_mul]

omit h in
lemma val_discPoint (gy : y ∈ KESU.half) :
    valZ (rhoAt (discPoint y)) = valZ (Rays.s y) := by
  rw [rhoAt,space_discPoint,krad_smul,← s_eq]
  zprice [KESU.low_denom gy, cos_χ y]

omit h in
lemma move_discPoint (gy : y ∈ KESU.half) (gr : 0 ≤ r) (d : High r (z.2.1-y.2.1)) :
    High r (space (discPoint z) - space (discPoint y)) := by
  simp only [discPoint,KESU.stereo,space_vecT]
  have low : Low 0 (KSph.denom true y.2) := by
    change Low _ (1 + 1 * KESU.z y)
    rw [one_mul]; exact KESU.low_denom gy
  exact (tightZ_stereo 3 true).mapsTo gr y.2 low (show z.2 ∈ kBall _ _ from d)

structure Calm (m : TField A) (U : Set KESU) : Prop where
  neutral : ∀ y ∈ U, ∀ θ, m θ (discPoint y) = m 0 (discPoint y)
  hol : Hol (fun y => m 0 (discPoint y)) U

omit h in
lemma Calm.zero {U : Set KESU} (g : ∀ y ∈ U, ∀ θ, m θ (discPoint y) = 0) : Calm m U :=
  ⟨fun y gy θ => (g y gy θ).trans (g y gy 0).symm,
   (Hol.const 0).congr fun _ gy => (g _ gy 0).symm⟩

lemma far (k : Low (14+ceiling) (rhoAt p)) : High 0 (yRat ftn burner p) := by
  change High _ (mon (s 800)*burner / rhoAt p)
  unfold burner
  zprice [k]

lemma box_core (g : Parcel S T m) (gy : y ∈ KESU.half) (gc : Rays.Core X.s.L y) :
    Calm (crop X.s 14 m) ((hot X 14).coreDisc y) := by
  obtain ⟨a,ga⟩ := h.width.exactAt y.1
  obtain ⟨lo,hi⟩ := h.bounds ga
  let U := (hot X 14).coreDisc y
  let w := (hot X 14).coreWidth y
  have gt z (gz : z ∈ U) : High a (z.1-y.1) :=
    (ga.div_high_iff.mp gz.2.1).mono (le_add_of_nonneg_left h.pos.le)
  have gl z gz := h.width.exact_of_sub ga (gt z gz)
  have move {r} (k : ExactPrice r w) (hr : 0 ≤ r) z (gz : z ∈ U) :=
    move_discPoint gy hr (k.inv_smul_high_zero_iff.mp gz.2.2)
  classical
  have we : w = if High 0 (Rays.s y / b X.s 14 y.1) then b X.s 14 y.1
      else mon X.p * Rays.s y := rfl
  rw [(h.b_exact ga).div_high_zero_iff] at we
  split at we
  next q =>
    refine Calm.zero fun z gz θ => ?_
    have d := rho_move (move (we ▸ h.b_exact ga) (by price [lo]) z gz)
    unfold crop
    rw [h.mask_small (p := discPoint z) (gl z gz),zero_smul]
    zprice [val_discPoint gy,d,q]
  next q =>
    change Low _ _ at q
    obtain ⟨r,k⟩ := exists_exact q.ne_zero
    have ar := (ga.div_high_zero_iff.mp gc).lt k.low
    have mve := move (we ▸ (ExactPrice.mon X.p).mul k) (by price [h.pos,ar,lo])
    have ey : ExactPrice r (rhoAt (discPoint y)) := by zprice [val_discPoint gy,k]
    have ez z (gz : z ∈ U) : ExactPrice r (rhoAt (discPoint z)) := by
      zprice [ey,rho_move (mve z gz),h.pos]
    have near : r ≤ 14+ceiling := (k.price.le q).trans (by price [hi])
    have seaZ z (gz : z ∈ U) :=
      h.active (subset_kThick (KESU.mapsTo_stereo gz.1)) ((ez z gz).low.mono near)
    constructor
    · intro z gz θ
      unfold crop
      rw [h.neutral g (seaZ z gz) (gl z gz) ((ez z gz).price.high ar) θ]
    intro z az bz
    have sy := h.active (subset_kThick (KESU.mapsTo_stereo gy)) (ey.low.mono near)
    have hol := h.core_hol g sy ga (ey.price.high ar) (.inr ⟨rfl,h.far (ey.low.mono near)⟩)
    have az' := tightZ_kesu_stereo.hol az fun _ ht => subset_kThick (bz ht).1
    exact (h.mask_arc ga az' (fun _ ht => gt _ (bz ht)) (fun _ ht => ez _ (bz ht))).smul
      (hol az' fun _ ht => ⟨seaZ _ (bz ht),(bz ht).2.1,ey.inv_smul_high_iff.mpr (mve _ (bz ht))⟩)

/-! ## Remaining criterion -/

/-- Off-core box. -/
structure Off (X : Plan) (y : KESU) : Prop where
  half : y ∈ KESU.half
  away : ¬ Rays.Core X.s.L y

abbrev patch (X : Plan) (y : KESU) :=
  {z ∈ KESU.half | Adj X.s.L X.p y z}

lemma off_adj (gy : Off X y) (gz : z ∈ patch X y) : Off X z := by
  refine ⟨gz.1,?_⟩
  rw [← gz.2.core_iff h.width h.pos]
  exact gy.away

lemma off_low (gy : Off X y) (ga : ExactPrice a (X.s.L y.1)) :
    Low a (rhoAt (discPoint y)) := by
  have k : Low a (Rays.s y) := ga.div_low_zero_iff.mp gy.away
  zprice [k,val_discPoint gy.half]

lemma off_active (gy : Off X y) :
    Low (14+ceiling) (rhoAt (discPoint y)) := by
  obtain ⟨a,ga⟩ := h.width.exactAt y.1
  exact (h.off_low gy ga).mono (by price [(h.bounds ga).2])

lemma off_sea (gy : Off X y) : discPoint y ∈ sea S.w T.r :=
  h.active (subset_kThick (KESU.mapsTo_stereo gy.half)) (h.off_active gy)

lemma crop_off (gy : Off X y) :
    crop X.s 14 m θ (discPoint y) = m θ (discPoint y) := by
  obtain ⟨a,ga⟩ := h.width.exactAt y.1
  unfold crop
  rw [h.mask_big (p := discPoint y) ga,one_smul]
  intro e
  linarith [e.le (h.off_low gy ga)]

def probe (m : TField A) (i : Cart.Index A) (l : Phase) (y : KESU) : KC :=
  Phase.coeff (fun θ => (Cart.coord (m θ (discPoint y)) i : KC)) l

/-- Conclusion desired at an off-core box. We can phrase this locally
on a physical patch, to make it clear we don't use what happens across the wall. -/
structure Pass (X : Plan) (y : KESU) (m : TField A) : Prop where
  rim : Rim X.s.L X.p y → Calm m (patch X y)
  allow (w : TField A) (e : ∀ z ∈ patch X y, ∀ θ, w θ (discPoint z) = m θ (discPoint z))
    (i : Cart.Index A) (l : Phase) (gl : l.Label) (η : Box.Patch) :
    Box.Saw X.s.L X.p y (probe w i l) η →
      Allow (hot X 14) y l (Box.dual X.s.L X.p y η)

variable {l : Phase} {U : Set KESU} {m' : TField A}

omit h in
lemma Calm.congr (g : Calm m U) {V} (s : V ⊆ U)
    (e : ∀ z ∈ V, ∀ θ, m' θ (discPoint z) = m θ (discPoint z)) : Calm m' V :=
  ⟨fun z gz θ => by rw [e _ gz θ,e _ gz 0,g.neutral _ (s gz) θ],
   (g.hol.mono s).congr fun z gz => (e z gz 0).symm⟩

omit h in
lemma Pass.congr (g : Pass X y m)
    (e : ∀ z ∈ patch X y, ∀ θ, m' θ (discPoint z) = m θ (discPoint z)) :
    Pass X y m' :=
  ⟨fun r => (g.rim r).congr (by rfl) e,fun w d => g.allow w (fun z gz θ => (d z gz θ).trans (e z gz θ))⟩

omit h in
lemma Pass.add (g : Pass X y m) (g' : Pass X y m') : Pass X y (m + m') where
  rim r := {
    neutral := fun z gz θ => congrArg₂ (· + ·) ((g.rim r).neutral z gz θ) ((g'.rim r).neutral z gz θ)
    hol := (g.rim r).hol.add (g'.rim r).hol }
  allow w d i l gl η saw := by
    have ep : probe w i l = fun z => probe m i l z + probe (w-m) i l z := by
      funext z
      rw [probe,probe,probe,← Phase.coeff_add]
      simp
    rw [ep] at saw
    exact saw.of_add.elim (g.allow m (fun _ _ _ => rfl) i l gl η)
      (g'.allow (w-m) (fun z gz θ => by simp [d z gz]) i l gl η)

variable [TorusAPI.CoeffTheory]

open Classical in
omit h in
lemma Calm.eq (g : Calm m U) (i) (gl : l.Label) (gy : y ∈ U) :
    probe m i l y = if l = 0 then (Cart.coord (m 0 (discPoint y)) i : KC) else 0 := by
  unfold probe
  rw [← Phase.coeff_const _ gl]
  simp only [show (fun θ => (Cart.coord (m θ _) i : KC)) = (fun _ => (Cart.coord (m 0 _) i : KC))
    from funext fun θ => by rw [g.neutral _ gy θ]]

omit h in
lemma Calm.hol_probe (g : Calm m U) (i) (gl : l.Label) :
    Hol (probe m i l) U := by
  by_cases k : l = 0
  · intro z az bz
    refine (Cart.arc_iff.mp (g.hol az bz) i).ofK.congr fun t ht => ?_
    dsimp only; rw [g.eq i gl (bz ht),ite_eq_left k]
  · exact (Hol.const 0).congr fun y gy => by rw [g.eq i gl gy,ite_eq_right k]

variable [Box.ChartTheory] [Box.LocalTheory] [Echo.BasicPaletteTheory]

lemma saw_calm (gy : Off X y) (g : Calm m (patch X y))
    (lm : LiftsOn (fun z => m 0 (discPoint z)) (patch X y))
    {i} (gl : l.Label) {η} (saw : Box.Saw X.s.L X.p y (probe m i l) η) :
    l = 0 ∧ Price 0 η := by
  have wf {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] {C : Type} [Reps B C] [AddCommGroup C] [Module ℝ C] [RepsCart B C]
      (f : B → KESU) (kf : Box.Quiet f) (pf : Set.MapsTo f (Box.tile B) (patch X y))
      {ξ} (w : Box.WF (fun u => probe m i l (f u)) ξ) :
      l = 0 ∧ Price 0 ξ := by
    by_cases k : l = 0
    · have lg : LiftsOn (probe m i l) (patch X y) :=
        (lm.coord.apply i).ofK.congr fun _ gz => by rw [g.eq i gl gz,ite_eq_left k]
      exact ⟨k,(Box.hol_tile_iff_wf (lg.comp kf.lifts pf)).mp
        ((g.hol_probe i gl).comp kf.hol pf) _ w⟩
    · exact False.elim <| Box.not_wf_zero (w.congr fun u hu => by
        dsimp only; rw [g.eq i gl (pf hu),ite_eq_right k])
  have ch := (Box.chart_lens h.width h.pos y).quiet
  by_cases r : Rim X.s.L X.p y
  · obtain ⟨zero,w⟩ := (Box.saw_rim r).mp saw
    have edge : Box.Quiet (Box.edge X.s.L X.p y) := by
      have p : Set.MapsTo (fun v => (0,v)) (Box.tile Vec) (Box.tile Box.Patch) :=
        fun _ hv => Price.pair .zero hv
      exact ⟨ch.lifts.comp ((LiftsOn.const _).pair .id) p,ch.hol.comp ((Hol.const _).pair .id) p⟩
    have pf : Set.MapsTo (Box.edge X.s.L X.p y) (Box.tile Vec) (patch X y) := by
      intro v gv
      refine ⟨?_,Box.adj_edge h.width h.pos gv⟩
      change 0 ≤ KESU.z _
      rw [← cos_χ,Box.χ_edge h.width h.pos r gv,cos_χ]
      exact gy.half
    obtain ⟨k,e⟩ := wf _ edge pf w
    exact ⟨k,Price.pair (zero ▸ Price.zero) e⟩
  · refine wf _ ch (fun u gu => ?_) ((Box.saw_not_rim r).mp saw)
    have a := Box.adj_chart (x := y) h.width h.pos gu
    exact ⟨(a.z_pos h.width h.pos r gy.half).le,a⟩

lemma pass_calm (gy : Off X y) (g : Parcel S T m) (k : Calm m (patch X y)) :
    Pass X y m := by
  refine withRaw A ?_
  intros
  refine ⟨fun _ => k, ?_⟩
  intro w e i l gl η saw
  have lifts := tightZ_kesu_stereo.lifts.mono (show patch X y ⊆ _ from
    fun _ gz => subset_kThick gz.1)
  have lm := (g.lifts h.stage h.band).comp ((LiftsOn.const 0).pair lifts)
    (fun _ gz => ⟨trivial,h.off_sea (h.off_adj gy gz)⟩)
  obtain ⟨rfl,q⟩ := h.saw_calm gy (k.congr (by rfl) e)
    (lm.congr fun _ gz => (e _ gz 0).symm) gl saw
  exact Allow.of_price ((Box.price_dual h.width h.pos _ q).mono (show -X.p ≤ _ by simp))

lemma hot_valid : (hot X 14).Valid ceiling := h.range.hot

lemma rim_sub (gy : Off X y) (r : Rim X.s.L X.p y) : (hot X 14).rimDisc y ⊆ patch X y := by
  intro z gz
  obtain ⟨q,k,a⟩ := BasicPaletteTheory.rimDisc_strict h.hot_valid gy.half r gz
  have w : X.p ≤ (hot X 14).rimWidth y := by
    unfold Plan.rimWidth
    split
    · change X.p ≤ 2*X.p
      linarith [h.pos]
    · exact le_rfl
  have v := w.trans k.le
  obtain ⟨u,e⟩ := a.polar gy.away
  exact ⟨gz.1,Adj.of_polar gy.away (fun σ => (u σ).mono v) (e.mono v)⟩

lemma transfer (g : Parcel S T m) {q}
    (hp : ∀ θ x, x ∈ shell gate 1 → Price q (m θ x))
    (ps : ∀ y, Off X y → Pass X y m) : (S.refinery X).Full 14 q m := by
  refine ⟨h.mantle g hp, ?_, ?_, ?_⟩
  case refine_2 =>
    rw [fieldSet_ftn]
    exact fun θ t l gp => g.deck h.stage h.band θ t l (gate_sub_sea gp)
  case refine_3 => rw [fieldSet_ftn]; exact hp
  have pass y gy : Pass X y (crop X.s 14 m) :=
    (ps y gy).congr fun _ gz _ => h.crop_off (h.off_adj gy gz)
  have per := h.crop_per g
  intro i
  let L : A →ₗ[K] K := LinearMap.proj i ∘ₗ Cart.coord.toLinearMap
  refine ⟨⟨?_,?_⟩,(h.regular g).coord.apply i,
    (fun p gp => (h.crop_order g gp).map L),?_⟩
  · exact fun p gp θ ν k => congrArg L (per.phase p gp θ ν k)
  · exact fun θ t p gp j k => congrArg L (per.time θ t p gp j k)
  intro l gl
  change (hot X 14).Paint l (probe (crop X.s 14 m) i l)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro y gy c nz
    have self : y ∈ (hot X 14).coreDisc y := ⟨gy,by simp⟩
    by_contra k
    exact nz (by rw [(h.box_core g gy c).eq i gl self,ite_eq_right k])
  · exact fun y gy c => (h.box_core g gy c).hol_probe i gl
  · exact fun y gy c => (pass y ⟨gy,c⟩).allow _ (fun _ _ _ => rfl) i l gl
  · intro y gy r
    have o : Off X y := ⟨gy,r.not_core h.width h.pos⟩
    exact (((pass y o).rim r).hol_probe i gl).mono (h.rim_sub o r)

end Trip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
