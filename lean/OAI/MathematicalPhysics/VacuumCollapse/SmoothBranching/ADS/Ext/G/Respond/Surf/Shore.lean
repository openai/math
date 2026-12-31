module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.Pair

/-!
# The background in the collar

Reflecting proof. Preliminary geometry and width/price estimates
for the fields about which we linearize the regular wall problem.
We also include tools for locality and time translation of the
reduced equations, and for interfacing to the scalar-coordinate
wave operators in `Waves`/`Mono`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc Filter AxK Drums
open scoped Matrix FastAdd

variable [Zoom]

abbrev swell : ℝ := σG/10000

/-- Parameters for the wave problem close to the wall. -/
structure Shore where
  /-- Stage. -/
  s : Stage
  /-- Collar width. -/
  c : ℝ
  /-- Cord rate. -/
  r : ℝ
  /-- Cost for lower-order coefficients. -/
  a : ℝ
  y₀ : KV 4 → Paint K

namespace Shore
abbrev M (B : Shore) := Mesh.cord B.r B.c (YardAt B.c)
abbrev U (B : Shore) := YardAt B.c
abbrev baseKit (B : Shore) := potKit B.s B.y₀

structure Ready (B : Shore) : Prop where
  good : B.s.Good
  rate : B.r ∈ Set.Ioo 0 B.c
  fee : B.c ≤ wallFee
  width : ∃ w : ℝ, σG/1000 ≤ w ∧ w ≤ B.r ∧ w + 2*swell ≤ B.a ∧
    Fringe (Mesh.disc w Set.univ).pad (-swell) B.y₀
  room : B.a < B.c
  skew (x) : Drum.skew (B.y₀ x) = B.y₀ x
  calm (x) (hx : z x = 0) : Price swell (B.y₀ x)

def soft (s : Stage) (w : Cache K KC) : Shore :=
  ⟨s, σG/400, σG/1000, σG/500, w.base⟩

def realDay (d : Day) (r : ℝ) : Shore :=
  ⟨d.toStage, wallFee, r, 3*σG, d.y⟩

lemma real_ready {d : Day} {r} (h : d.Sound) (hr : r ∈ Set.Icc σG (3*σG)) :
    Ready (realDay d r) where
  good := h.good
  rate := ⟨sigma_pos.trans_le hr.1,hr.2.trans_lt (by unfold realDay; change _ < 4*σG; rarith)⟩
  fee := le_rfl
  width := ⟨σG/100,by rarith,(by rarith : σG/100 ≤ σG).trans hr.1,by
    change _ ≤ 3*σG; unfold swell; rarith, h.stored.fringe_disc.mono (by unfold swell; rarith)⟩
  room := by change 3*σG < 4*σG; rarith
  skew := h.skew
  calm x hx := by
    show Price _ (d.y x)
    rw [(h.cauchy x hx).1]
    exact .zero

end Shore

lemma form_price : Price 0 (Drum.form : Sq 5 K) := by
  intro i j
  simp only [Drum.form,Matrix.diagonal_apply]
  split
  · split
    · exact Price.one.neg
    · exact Price.one
  · exact Price.zero

lemma sk_price {x : Sq 5 K} {p : ℝ} (h : Price p x) : Price p (Drum.sk x) := by
  rw [Drum.sk]
  zprice [h,form_price]

lemma skew_price {x : Paint K} {p : ℝ} (h : Price p x) :
    Price p (Drum.skew x) := fun i => sk_price (h i)

section
variable {I R : Type} [Reps I R] {P : Pad I} {p : ℝ}

lemma f_sk {f : I → Sq 5 K} (h : Fringe P p f) :
    Fringe P p (fun i => Drum.sk (f i)) where
  lift := h.lift.linear Drum.skLinear
  price hi := sk_price (h.price hi)
  arc hj := (h.arc hj).linear Drum.skLinear

lemma f_skew {f : I → Paint K} (h : Fringe P p f) :
    Fringe P p (fun i => Drum.skew (f i)) where
  lift := h.lift.linear Drum.skewLinear
  price hi := skew_price (h.price hi)
  arc hj := (h.arc hj).linear Drum.skewLinear

end

lemma Shore.soft_ready {s : Stage} (good : s.Good) {w} (h : Unfired s w)
    (hk : 10^200 ≤ (s.k : ℝ)) :
    Ready (soft s w) where
  good := good
  rate := by show σG/1000 ∈ Set.Ioo 0 (σG/400); constructor <;> rarith
  fee := by show σG/400 ≤ 4*σG; rarith
  width := by
    refine ⟨σG/1000,le_rfl,le_rfl,?_,?_⟩
    · show _ ≤ σG/500; unfold swell; rarith
    have k := h.stored.fringe_disc
    rw [Check.rate,Check.softPrice,one_mul,one_mul] at k
    exact f_skew k
  room := by show σG/500 < σG/400; rarith
  skew _ := Drum.skew_skew _
  calm x hx := by
    have k : Price (1.86 * s.k) (w.base x - 0) := (h.wall x hx).1
    rw [sub_zero] at k
    exact k.mono (by unfold swell; price [hk])

lemma stage_framed {s : Stage} (g : s.Good) : s.seed.drum.Framed := by
  have h : ExactPrice 0 s.seed.rate :=
    ⟨g.frugal.data 4, by zprice +sign [g.ticks.rate_mem.1]⟩
  exact ⟨h.ne_zero,h.price,(neg_zero : -(0 : ℝ) = 0) ▸ h.inv.price,g.frugal.data 5⟩

omit [Zoom] in
lemma swell_pos : 0 < swell := by unfold swell; rarith

lemma hall_sub {x} (hx : x ∈ Yard) : x ∈ Day.hall :=
  show |z x| ≤ _ by zprice +sign [show Price (4*σG) (z x) from price_z_yard hx]

namespace Shore.Ready
variable {B : Shore} (h : Shore.Ready B)
include h

lemma size : 0 < B.c := h.rate.1.trans h.rate.2

lemma low : σG/1000 ≤ B.r := by
  obtain ⟨_,w,r,_⟩ := h.width
  exact w.trans r

lemma low_a : σG/1000 ≤ B.a := by
  obtain ⟨_,w,_,a,_⟩ := h.width
  exact w.trans ((le_add_of_nonneg_right (mul_nonneg (by norm_num) swell_pos.le)).trans a)

lemma a_pos : 0 < B.a := lt_of_lt_of_le (by rarith) h.low_a

lemma around : B.U ⊆ Around :=
  fun _ hx => (price_z_yard hx).high h.size

lemma framed : B.s.seed.drum.Framed :=
  stage_framed h.good

lemma velvet {A R : Type} [Prices A] [Arcs A] [Reps A R] {f : KV 4 → A}
    (v : Velvet f) : Fringe B.M.pad 0 f :=
  .mesh (v.lift.mono h.around) (fun _ hx => v.price (h.around hx))
    fun _ hx => (v.hol (h.around hx)).mono (fun _ hy => hy.1.mono h.rate.1.le)

lemma ink : Fringe B.M.pad 0 B.s.seed.ink :=
  h.good.ready.ink.fringe_cord h.low

lemma pot : Fringe B.M.pad 0 B.s.seed.pot :=
  h.good.ready.pot.fringe_cord h.low

variable [SpoolTheory]

lemma belt : Belt B.r B.c B.U :=
  belt_yard h.size ⟨h.rate.1.le,h.rate.2.le⟩

lemma cozy : B.M.Cozy := h.belt.cozy

lemma eventually {x} (hx : x ∈ B.U) : ∀ᶠ t in nhdsZ x, t ∈ B.U :=
  eventually_of_mem (disc_mem_nhdsZ B.c) fun _ ht => h.cozy.sub hx (h.cozy.disc hx ht)

lemma base [ArcTheory] : Fringe B.M.pad swell B.y₀ := by
  obtain ⟨w,_,wer,wea,k⟩ := h.width
  have wc := wer.trans_lt h.rate.2
  refine (k.restrict (Mesh.pad_mono (Mesh.cord_le_disc.trans
    (Mesh.disc_mono wer (Set.subset_univ _))))).reprice ?_
  intro x hx
  let x' := setZ 0 x
  have xp : Price B.c (x'-x) := by
    rw [show x' = setZ 0 x from rfl,setZ,add_sub_cancel_left,sub_zero]
    zprice [price_z_yard hx,h.belt.fringe_dr.price hx]
  have d : Hol B.y₀ (disc w x) := k.hol Mesh.cozy_disc_univ trivial
  have e := d.price_sub_disc (fun _ _ => k.price trivial)
    (mem_disc.mpr (xp.high wc)) mem_disc_self xp
  zprice [h.calm x' (h.belt.z_set hx (anchor_zero h.size)),e,wea,h.room]

end Shore.Ready

lemma price_basis (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j; rw [Pi.single_apply]; split
  · exact Price.one
  · exact Price.zero

namespace Shore.Ready
variable {B : Shore} (h : Shore.Ready B)
include h

lemma jets [ArcTheory] (i : PaintIx) (a b : Fin 4) :
    let f := fun x => paintRow i (B.y₀ x)
    Fringe B.M.pad (-B.a) (Cal.D b f) ∧
    Fringe B.M.pad (-2*B.a) (Cal.D a (Cal.D b f)) := by
  obtain ⟨w,_,wer,wea,k⟩ := h.width
  have m : B.M.pad ≤ (Mesh.disc w Set.univ).pad :=
    Mesh.pad_mono (Mesh.cord_le_disc.trans (Mesh.disc_mono wer (Set.subset_univ _)))
  have d := ((k.apply i.1).entry i.2.1 i.2.2.1).diff Mesh.cozy_disc_univ (price_basis b)
  exact ⟨(d.restrict m).mono (by show _ ≤ -swell - w; price [wea,swell_pos]),
    ((d.diff Mesh.cozy_disc_univ (price_basis a)).restrict m).mono
      (by show _ ≤ -swell - w - w; price [wea,swell_pos])⟩

variable [SpoolTheory]

lemma target : Fringe B.M.pad B.c B.baseKit.target :=
  (((fringe_z_yard h.size h.belt.rate).pow 3).smul (f_sk h.ink)).mono (by price [h.size])

lemma dtarget [ArcTheory] (i : GaugeIx) (a : Fin 4) :
    Fringe B.M.pad 0 (Cal.D a (fun x => gaugeRow i (B.baseKit.target x))) :=
  ((h.target.entry i.1 i.2.1).diff h.cozy (price_basis a)).mono (sub_self _).ge

end Shore.Ready

/-! ## Fabric prices -/

section
variable [FrameTheory] {d : Drum K} (hd : d.Framed) {x} (hx : x ∈ Around)
include hd hx

lemma blanket_exact : ExactPrice 0 (d.blank x).det := by
  have w := hd.velvet
  have p := ((Launch.RayChart.Pair.same (p := 0) (w.blank.price hx)).det.left)
  have l := ((Launch.RayChart.Pair.same (p := 0) (w.blank_inv.price hx)).det.left)
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv] at l
  exact ⟨p,by simpa using l.inv (inv_ne_zero (w.regularAt hx).frame.det)⟩

open Launch.RayChart in
private lemma cloth_pair {p : ℝ} {y w} (h : Pair p y w) :
    Pair p (d.fabricAt x y) (d.fabricAt x w) := by
  have f i : Pair p (d.coframe x y i) (d.coframe x w i) := by
    have e (a : Paint K) : d.coframe x a i = d.coframe x 0 i + a i *ᵥ Drum.X x := by
      simp [Drum.coframe,Matrix.add_mulVec,add_assoc]
    rw [e y,e w]
    exact (Pair.same ((hd.velvet.coframe.price hx) i)).add
      ((h.atIdx i).mulVec (.same (hd.velvet.X.price hx)))
  have g i : Price 0 (difZ omega x (Pi.single i 1)) :=
    (hd.velvet.scale.dif (.const (price_basis i))).price hx
  exact .mat (fun i j => ((f i).dot ((Pair.same form_price).mulVec (f j))).add
    ((Pair.same (g i)).mul (.same (g j))))

lemma fabric_diff {p : ℝ} {y w}
    (hy : Price 0 y) (hw : Price 0 w) (e : Price p (y-w)) :
    Price p (d.fabricAt x y - d.fabricAt x w) :=
  (cloth_pair hd hx ⟨hy,hw,e⟩).diff

variable [Drums.Theory] {y : Paint K}

open Launch.RayChart in
private lemma fabric_pair {p : ℝ} (hp : 0 < p) (hy : Price p y) :
    Pair p (d.fabricAt x y) (d.blank x) := by
  rw [← Drums.Theory.fabric_zero (hd.velvet.regularAt hx)]
  exact cloth_pair hd hx ⟨hy.mono hp.le,.zero,by rwa [sub_zero]⟩

lemma fabric_cheap {p : ℝ} (hp : 0 < p) (hy : Price p y) :
    Price 0 (d.fabricAt x y) ∧ ExactPrice 0 (d.fabricAt x y).det ∧
    Price p ((d.fabricAt x y)⁻¹ - (d.blank x)⁻¹) :=
  let b := blanket_exact hd hx
  let g := fabric_pair hd hx hp hy
  ⟨g.left, g.det.unit hp b, (g.matInv hp b).diff⟩

lemma fabric_normal (hy : Price swell y) :
    Price swell ((dr x ⬝ᵥ (d.fabricAt x y)⁻¹ *ᵥ dr x)-1) := by
  have k := (hd.velvet.regularAt hx).frame
  have e : (d.blank x)⁻¹ *ᵥ dr x = dr x := by
    conv_lhs => rw [← k.blank_dr]
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ k.det.isUnit,Matrix.one_mulVec]
  have n := Launch.RayChart.Pair.same (p := swell) (hd.velvet.dr.price hx)
  have g := (fabric_pair hd hx swell_pos hy).matInv swell_pos (blanket_exact hd hx)
  simpa only [e,k.dr_dr] using (n.dot (g.mulVec n)).diff

end

/-! ## Locality and reduction -/

lemma wave_congr {x} {A B : KV 4 → Paint K} {i j}
    (d : Drum K) (e : A =ᶠ[nhdsZ x] B) (h : i =ᶠ[nhdsZ x] j) :
    d.wave i A x = d.wave j B x := by
  have f : d.fabric A =ᶠ[nhdsZ x] d.fabric B :=
    e.mono (fun _ hy => by simp only [Drum.fabric,hy])
  have fx := eq_of_eventuallyEq_nhdsZ f
  have ex := eq_of_eventuallyEq_nhdsZ e
  have b : d.backdrop A =ᶠ[nhdsZ x] d.backdrop B := by
    filter_upwards [eventually_eventually_nhdsZ e,e] with y hy ay
    funext u v
    rw [Drum.backdrop,Drum.backdrop,difZ_congr hy,ay]
  have c : d.curvature A =ᶠ[nhdsZ x] d.curvature B := by
    filter_upwards [b,e] with y hy ay
    funext u v
    rw [Drum.curvature,Drum.curvature,hy,ay]
  have g : d.gauge i A =ᶠ[nhdsZ x] d.gauge j B := by
    filter_upwards [b,f,h] with y by' fy hy
    rw [Drum.gauge,Drum.gauge,Drum.div,Drum.div,fy,by',hy]
  have ga : Drum.gamma (d.fabric A) x = Drum.gamma (d.fabric B) x := by
    simp only [Drum.gamma,fx,difZ_congr f]
  have cov {u v} (k : u =ᶠ[nhdsZ x] v) : d.cov A u x = d.cov B v x := by
    funext a
    simp only [Drum.cov,difZ_congr k,ex,eq_of_eventuallyEq_nhdsZ k]
  have cc a r : d.cov A (fun y => d.curvature A y a r) x =
      d.cov B (fun y => d.curvature B y a r) x :=
    cov (c.mono fun _ hy => by simp only [hy])
  simp only [Drum.wave,cov g,Drum.yang,cc,eq_of_eventuallyEq_nhdsZ c,fx,ga]

lemma op_congr {J : Type} (C : Coeff J) (k) {x v w}
    (h : ∀ j, v j =ᶠ[nhdsZ x] w j) (i) : C.op k v i x = C.op k w i x := by
  have d i j : Cal.D i (v j) =ᶠ[nhdsZ x] Cal.D i (w j) :=
    (eventually_eventually_nhdsZ (h j)).mono fun _ e => difZ_congr e _
  have dd a b : Cal.D a (Cal.D b (v i)) x = Cal.D a (Cal.D b (w i)) x :=
    difZ_congr (d b i) _
  simp only [Coeff.op,dd,eq_of_eventuallyEq_nhdsZ (d _ _),eq_of_eventuallyEq_nhdsZ (h _)]

lemma linOp_congr (L : Systems) (k) {x v w} (h : v =ᶠ[nhdsZ x] w) :
    L.linOp k v x = L.linOp k w x := by
  refine paint_ext fun i => ?_
  rw [Systems.linOp,Systems.linOp,paintRow_pack,paintRow_pack]
  apply op_congr
  exact fun j => h.mono fun _ e => congrArg (paintRow j) e

lemma true_lin {L : Systems} (l : Laws L) {k : Kit} {x v} (h : k.SoundAt x)
    (hv : HolAt v x) (e : ∀ᶠ t in nhdsZ x, Drum.skew (v t) = v t) :
    difZ (fun A => k.d.wave k.ink A x) k.A v = L.linOp k v x := by
  -- Laws gives identity for the skew component; the linear Op too
  -- is local.
  have w := l.lin_eq h hv
  rw [← l.skew_comm h hv] at w
  rw [linOp_congr _ _ e] at w
  rw [← w]
  exact difZ_congr_line (.of_forall fun t => wave_congr _
    (e.mono fun _ eq => by simp only [Pi.add_apply, Pi.smul_apply, eq]) .rfl)

section
variable [FrameTheory] [Drums.Theory] [SpoolTheory] [ArcTheory]

namespace Shore.Ready
variable {B : Shore} (h : Shore.Ready B)
include h

omit [ArcTheory] in
lemma fit {x} (hx : x ∈ B.U) {y} (hy : HolAt y x) (hp : Price swell (y x)) :
    (potKit B.s y).FitAt x where
  loc := h.framed.velvet.regularAt (h.around hx)
  ink := h.ink.holAt h.cozy hx
  A := hy
  det := (fabric_cheap h.framed (h.around hx) swell_pos hp).2.1.ne_zero

omit [ArcTheory] in
lemma sound {x} (hx : x ∈ B.U) {y} (hy : HolAt y x) (hp : Price swell (y x))
    (hs : ∀ x ∈ B.U, Drum.skew (y x) = y x) :
    (potKit B.s y).SoundAt x :=
  ⟨h.fit hx hy hp,(h.eventually hx).mono hs⟩

lemma base_sound {x} (hx : x ∈ B.U) : B.baseKit.SoundAt x :=
  h.sound hx (h.base.holAt h.cozy hx) (h.base.price hx) (fun x _ => h.skew x)

end Shore.Ready

lemma forge_base {s : Stage} (g : s.Good) {w} (h : Unfired s w)
    (hk : 10^200 ≤ (s.k : ℝ)) : Primed s w.base := by
  have b := Shore.soft_ready g h hk
  exact ⟨b.base.mono swell_pos.le,
    fun _ hx => (b.base.price hx).high swell_pos,
    fun _ hx => b.base_sound hx,
    fun _ hx => (fabric_cheap b.framed (b.around hx) swell_pos (b.base.price hx)).2.1⟩

end

lemma wall [FrameTheory] [Silk.Ward] [ArcTheory] {k : Kit} (hd : k.d.Framed)
    {x} (hx : z x = 0) (hs : k.SoundAt x)
    {f} (hf : HolAt f x) {c}
    (hc : ∀ t, z t = 0 → k.d.CauchyAt c f k.A t) :
    k.WallAt (Wall.stress k.d c f) x where
  toSoundAt := hs
  on := hx
  hol := by
    obtain ⟨_,st,_⟩ := Silk.Ward.stress hd
    exact st.holAt (Silk.around_of_wall hx) hf _
  cauchy := hf.eventually.mono fun t h ht =>
    ⟨Silk.Ward.stress_tt hd ht _ h,hc _ ht⟩

/-! ## Time shifts -/

lemma delay_ink (t M) : (Rigid.delay t).ink M = M := by
  rw [Rigid.ink_apply]
  simp

lemma delay_paint (t A) : (Rigid.delay t).paint A = A := by
  funext i
  simp [Rigid.paint_apply,Matrix.one_apply,delay_ink]

variable {s : Stage} {v : KV 4}

lemma chiming (g : s.Good) (hv : Slides s.seed.trueSpace v) :
    ∃ t, Silk.Beat s.seed.drum t ∧ ∀ x, x + v = shiftT t x := by
  obtain ⟨i,hi,rfl⟩ := (Ticks.slides_trueSpace _).mp hv
  refine ⟨i * s.seed.period, ?_, fun x => ?_⟩
  swap
  · exact ktx_ext (by rfl) (by
      rw [shiftT,ksp_ktx,ksp_add]
      have e z : ksp (vec4 z 0 0 0 : KV 4) = 0 := by
        funext j; fin_cases j <;> rfl
      rw [e,add_zero])
  · rw [Silk.Beat,mul_left_comm, mul_div_assoc]
    exact hi.mul g.ticks.spin_int

lemma z_slide (g : s.Good) (hv : Slides s.seed.trueSpace v) (x) : z (x+v) = z x := by
  obtain ⟨t,_,e⟩ := chiming g hv
  rw [z,z,e,Silk.shift_eq,Rigid.srad_φ]

lemma wave_shift [Drums.Theory] (g : s.Good) (hv : Slides s.seed.trueSpace v)
    {x A A'} (h : (potKit s A).SoundAt (x+v))
    (e : ∀ᶠ t in nhdsZ x, A' t = A (t+v)) :
    s.seed.drum.wave s.seed.ink A' x = s.seed.drum.wave s.seed.ink A (x+v) := by
  obtain ⟨t,_,p⟩ := chiming g hv
  simp only [Silk.shift_eq] at p
  rw [p] at h ⊢
  have a := (Drums.Theory.cov _ h.toFitAt).wave
  rw [delay_paint] at a
  refine Eq.trans ?_ a
  show _ = s.seed.drum.wave
    (fun y => (Rigid.delay t).ink (s.seed.ink _))
    (fun y => (Rigid.delay t).paint (A _)) x
  simp only [delay_paint,delay_ink,← p,g.ready.ink.tile.weaken (Ticks.space_true _) hv]
  exact wave_congr _ e .rfl

lemma cauchy_shift [Silk.Ward] [FrameTheory] [ArcTheory]
    (g : s.Good) (hv : Slides s.seed.trueSpace v)
    {x : KV 4} (hx : z x = 0) {A A' μ μ'} (e : ∀ᶠ t in nhdsZ x, A' t = A (t+v))
    (hμ : HolAt μ (x+v)) (hμ' : HolAt μ' x)
    (m : ∀ᶠ t in nhdsZ x, z t = 0 → μ' t = μ (t+v))
    (h : s.seed.drum.CauchyAt s.seed.charge (s.seed.pot + μ) A (x+v)) :
    s.seed.drum.CauchyAt s.seed.charge (s.seed.pot + μ') A' x := by
  obtain ⟨t,b,p⟩ := chiming g hv
  simp only [p] at e h hμ m
  refine ⟨(of_eventually_nhdsZ e).trans h.1, ?_⟩
  have r : dr x = dr (shiftT t x) := by simp [Silk.shift_eq,Rigid.dr_φ]
  have pot y : HolAt s.seed.pot y := ⟨_,g.ready.pot.hol _⟩
  obtain ⟨_,st,_⟩ := Silk.Ward.initial (stage_framed g)
  have k : HolAt (s.seed.pot + μ) (shiftT t x) := (pot _).add hμ
  have a := Silk.around_of_wall hx
  rw [r,difZ_congr (g := fun y => A (shiftT t y)) e,Silk.difZ_shift,h.2,st.shift a _ b k]
  have l : HolAt (shiftT t) x := by rw [← funext p]; exact .add .id (.const _)
  refine st.congr a (k.comp l) ((pot _).add hμ') ?_ _
  filter_upwards [m] with y hy
  intro hz
  simp only [Pi.add_apply, hy (hz.trans hx),← p,g.ready.pot.tile.weaken (Ticks.space_true _) hv]

/-! ## Matching operators in real and complex values -/

/-- Assemble a system from the `Drums` coefficients. We give the principal
matrix separately so the coefficients can be used with a prescribed
metric from the day; we will check the principal coefficient used here
matches that from the kit on our collar. -/
def pipe (Y : Type) [Bins Y] (C : Coeff (Bins.Belt Y))
    (k : Kit) (m : KV 4 → Sq 4 K) : Mono.Coeff Y where
  g := m
  j a i l x := KC.ofK (C.first k a i l x)
  k i l x := KC.ofK (C.zero k i l x)

section

variable [ArcTheory]
variable {Y : Type} [Prices Y] [Arcs Y]
  [Bins Y] [Racked Y] {k : Kit} {m : KV 4 → Sq 4 K} {x}

lemma pipe_bin (C : Coeff (Bins.Belt Y)) (e : m x = k.u x) {v}
    (hv : HolAt v x) (i) :
    bin i ((pipe Y C k m).yy v x) =
      KC.mk (C.op k (fun l y => (bin l (v y)).re) i x)
        (C.op k (fun l y => (bin l (v y)).im) i x) := by
  rw [Mono.Coeff.yy,Waves.YY,Bins.bin_rebin]
  refine Waves.Yrow_KC (g := k.u) (j := C.first k) (k := C.zero k) ?_
    (fun a b => congrArg (fun M : Sq 4 K => KC.ofK (M a b)) e) (fun _ _ => rfl) (fun _ => rfl)
  obtain ⟨r,hv⟩ := hv
  exact fun l => ⟨r,fun _ hf hp => Racked.arc_iff.mp (hv hf hp) l⟩

omit [ArcTheory] in
lemma op_zero {J : Type} (C : Coeff J) (k i x) : C.op k (fun _ _ => 0) i x = 0 := by
  have d a : Cal.D a (fun _ : KV 4 => (0:K)) = fun _ => 0 :=
    funext fun _ => difZ_const _ _ _
  simp [Coeff.op,d]

lemma pipe_zero [AddCommGroup Y] [Module KC Y] [Binned Y]
    {C : Coeff (Bins.Belt Y)} (e : m x = k.u x) {v}
    (hv : HolAt v x) {w : Bins.Belt Y → KV 4 → K}
    (real : ∀ i y, bin i (v y) = KC.mk (w i y) 0)
    (hw : ∀ i, C.op k w i x = 0) :
    (pipe Y C k m).yy v x = 0 := by
  apply bin_ext
  intro i
  rw [pipe_bin C e hv,bin_zero]
  simp [real,hw,op_zero]
  apply KC.ext <;> simp

end

open Tint (re im pack wash)

section
variable {A Z : Type} [AddCommGroup A] [AddCommGroup Z] [Module K A] [Module K Z]
  [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A]

def reLin : Z →ₗ[K] A := (LinearMap.fst ..).comp (Tint.axes K Z).toLinearMap

def imLin : Z →ₗ[K] A := (LinearMap.snd ..).comp (Tint.axes K Z).toLinearMap

def washLin : A →ₗ[K] Z := (Tint.axes K Z).symm.toLinearMap.comp (LinearMap.inl ..)

lemma reLin_apply (z : Z) : reLin z = re z := rfl

lemma imLin_apply (z : Z) : imLin z = im z := rfl

variable [Hue A Z]
lemma washLin_apply (a : A) : washLin (Z := Z) a = wash a := rfl

lemma wash_zero : wash (0 : A) = (0 : Z) :=
  map_zero (washLin (Z := Z))

variable [Prices A] [Arcs A] [Cart A] [Prices Z] [Arcs Z] [Cart Z]

lemma wash_holAt {x} {v : KV 4 → A} (hv : HolAt v x) :
    HolAt (fun y => wash (v y) : KV 4 → Z) x := hv.linear washLin

lemma wash_trace [ArcTheory] {x} {v : KV 4 → A} (hv : HolAt v x) :
    Cache.traceZ (wash v) x = (wash (Cache.traceZ v x) : Z × Z) :=
  Prod.ext rfl (hv.difZ_linear washLin _)

omit [Hue A Z] in
lemma re_trace [ArcTheory] {x} {v : KV 4 → Z} (hv : HolAt v x) :
    Cache.traceZ (re v) x = re (Cache.traceZ v x) :=
  Prod.ext rfl (hv.difZ_linear reLin _)

end

section

lemma lin_zero (L : Systems) (k x) : L.linOp k 0 x = 0 :=
  paint_ext fun i => op_zero L.lin k i x

variable [ArcTheory] {x : KV 4} {m : KV 4 → Sq 4 K}

lemma pipe_paint (L : Systems) (k : Kit) (e : m x = k.u x) {v}
    (hv : HolAt v x) :
    (pipe (Paint KC) L.lin k m).yy v x =
      pack (L.linOp k (re v) x) (L.linOp k (im v) x) := by
  apply bin_ext
  intro i
  rw [pipe_bin _ e hv]
  rfl

lemma pipe_wash (L : Systems) (k : Kit) (e : m x = k.u x) {v} (hv : HolAt v x) :
    (pipe (Paint KC) L.lin k m).yy (wash v) x =
      wash (L.linOp k v x) := by
  rw [pipe_paint L k e (show HolAt (wash v) x from wash_holAt hv),
    Tint.re_wash,Tint.im_wash,lin_zero]
  rfl

lemma op_sub {J : Type} [Finite J] (C : Coeff J) (k)
    {v w : J → KV 4 → K} (hv : ∀ i, HolAt (v i) x) (hw : ∀ i, HolAt (w i) x) (i : J) :
    C.op k (fun i t => v i t - w i t) i x = C.op k v i x - C.op k w i x := by
  have d l a : Cal.D a (fun t => v l t - w l t) =ᶠ[nhdsZ x]
      fun t => Cal.D a (v l) t - Cal.D a (w l) t := by
    filter_upwards [(hv l).eventually,(hw l).eventually] with y hy hw
    exact hy.difZ_sub hw _
  have dd a b :
      Cal.D a (Cal.D b (fun t => v i t - w i t)) x =
        Cal.D a (Cal.D b (v i)) x - Cal.D a (Cal.D b (w i)) x :=
    (difZ_congr (d _ _) _).trans
      (((hv i).holAt_difZ_const _).difZ_sub ((hw i).holAt_difZ_const _) _)
  let := Fintype.ofFinite J
  simp only [Coeff.op,dd,eq_of_eventuallyEq_nhdsZ (d _ _),mul_sub,finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib,sub_add_sub_comm]

lemma lin_sub (L : Systems) (k) {v w} (hv : HolAt v x) (hw : HolAt w x) :
    L.linOp k (v - w) x = L.linOp k v x - L.linOp k w x :=
  paint_ext fun i => op_sub L.lin k
    (v := fun i y => paintRow i (v y)) (w := fun i y => paintRow i (w y))
    (fun _ => ((hv.apply _).apply _).apply _) (fun _ => ((hw.apply _).apply _).apply _) i

omit [ArcTheory] in
lemma skew_part {v : Paint KC} (e : Drum.skew v = v) (p : KC →ₗ[K] K) :
    let w : Paint K := fun a => Matrix.of fun i j => p (v a i j)
    Drum.skew w = w := by
  intro w
  funext a
  apply (Drum.sk_eq_self_iff _).mpr
  ext i j
  have h := congrArg (fun M => p (M i j))
    ((Drum.sk_eq_self_iff _).mp (show Drum.sk (v a) = v a from congrFun e a))
  simp only [Drum.form,w,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply,
    Matrix.neg_apply,Matrix.of_apply] at h ⊢
  by_cases a' : i.val < 2 <;> by_cases b : j.val < 2 <;> simpa [a',b] using h

lemma pipe_var {L : Systems} (l : Laws L) {k : Kit}
    (s : k.SoundAt x) (e : m x = k.u x) {v} (hv : HolAt v x)
    (hs : ∀ᶠ y in nhdsZ x, Drum.skew (v y) = v y) :
    var1 (fun A => k.d.wave k.ink A x) k.A v =
      (pipe (Paint KC) L.lin k m).yy v x := by
  have re_h : HolAt (re v) x := hv.linear reLin
  have im_h : HolAt (im v) x := hv.linear imLin
  rw [var1,tint,pipe_paint L k e hv,true_lin l s re_h,true_lin l s im_h]
  · exact hs.mono fun _ h => skew_part h KC.imₗ
  · exact hs.mono fun _ h => skew_part h KC.reₗ

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf
