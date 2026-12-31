module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Journal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Capsule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism

/-!
# Carrying the book and starting a solve

* Capsule implementation. Specialize a solver return to the next
  year. In particular we use the passive phase at zero and can
  handle further plate alterations outside the high band.
* Book inputs at a clean start (no carry). The stationary comparison
  goes through the static polar lens and the early metric.
* For using a carried book: how to get the axial hull.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.KGrow

section
open ZoomCalc Ultra Set

/-! ## Setting the passive phase to zero -/

section
variable [Zoom]

def still : Label K →ₗ[K] Label K where
  toFun := Cook.neutral
  map_add' _ _ := Prod.ext rfl (Prod.ext (zero_add _).symm rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext (smul_zero _).symm rfl)

lemma still_lifts {D} : LiftsOn still D :=
  .pair (.fst .id) (.pair (.const _) (.snd (.snd .id)))

lemma still_hol {D} : Hol still D :=
  .pair (.fst .id) (.pair (.const _) (.snd (.snd .id)))

lemma still_disc {w x} : MapsTo still (disc w x) (disc w (still x)) := by
  intro y hy
  rw [mem_disc,← map_sub]
  have h := mem_disc.mp hy
  exact h.fst.pair (High.zero.pair h.snd.snd)

lemma still_unit [GenericAPI.SizeTheory] {n} {v : Fin n → Label K} (h : Cart.size v ≤ 1) :
    Cart.size (fun i => still (v i)) ≤ 1 := by
  obtain ⟨p,h⟩ := Cart.size_le_iff.mp h
  rw [Cart.size_le_iff]
  refine ⟨p, ?_⟩
  rintro ⟨i,j|(j|j)⟩
  · exact h ⟨i,.inl j⟩
  · change |Cart.coord (0 : K) j| ≤ 1
    rw [map_zero]
    simp
  · exact h ⟨i,.inr (.inr j)⟩

lemma still_glide (C : Gauge) (x : Label K) (n) :
    let C' : Gauge := fun y => C (still y)
    let z := C'.source (x,n)
    C.source (still x,n) = (still z.1,z.2) ∧
    C.scale (still x,n) = C'.scale (x,n) ∧
    C.diff (still x,n) Label.dt = C'.diff (x,n) Label.dt := by
  intro C' z
  let h : Label K := (0,-x.v,0)
  have e (y : Label K) (hy : y.v = x.v) : y + h = still y :=
    Prod.ext (add_zero _) (Prod.ext ((sub_eq_add_neg y.v x.v).symm.trans (sub_eq_zero.mpr hy)) (add_zero _))
  obtain ⟨hs,hj,ht⟩ := Gauge.glide (C:=C') (C':=C) x h rfl
    (fun y hy => congrArg C (e y hy)) n
  rw [e x rfl] at hs hj ht
  rw [e z.1 rfl] at hs
  exact ⟨hs,hj,ht⟩

end

/-! ## From year to year -/

namespace Wave

variable [Request] [Design] [Forecast]
variable [Block] [Zoom] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

variable {a : Wave} {z : Slip}
local notation "b" => a.roll z

structure Across (a : Wave) (z : Slip) : Prop where
  left : a.Valid
  right : (a.roll z).Valid

namespace Across
variable (h : Across a z)
include h

lemma x : (b).y.x = a.y.f := h.left.next.x

lemma fee : a.w 240 ≤ (b).y.x * c 80 := by rw [h.x]; eprice [a.y.pos]

lemma slack : 3*(b).y.X⁻¹ ≤ 0.01*a.y.X⁻¹ := by
  kgrow [h.right.X.price,h.left.X.low,h.left.X.pos,a.y.pos,h.x]

lemma home : (b).shelf ⊆ a.home := by
  rintro x ⟨t, ⟨lo,hi⟩, hx⟩
  have wx : a.mist ≤ (b).y.x * c 80 := le_trans (by eprice [a.y.pos]) h.fee
  exact ⟨t, by constructor <;> kgrow [h.slack,h.left.X.pos,lo,hi], disc_anti wx hx⟩

lemma core : (b).shelf ⊆ a.core := by
  intro x hx
  obtain ⟨t, ⟨lo,hi⟩, hx⟩ := h.home hx
  exact ⟨t, by constructor <;> kgrow [lo,hi,h.left.X.pos],hx⟩

lemma iris : Set.Iic (0.105+2*(b).y.X⁻¹) ⊆ a.iris :=
  Set.Iic_subset_Iic.mpr (by kgrow [h.slack,h.left.X.pos]) |>.trans (a.subset_pad _)

lemma axis : Set.Iic (0.105+3*(b).y.X⁻¹) ⊆ a.axis :=
  Set.Iic_subset_Iic.mpr (by kgrow [h.slack,h.left.X.pos]) |>.trans (a.subset_pad _)

lemma gap : 54*(b).δ ≤ 0.001*a.δ := by
  change 54*a.δ' ≤ _
  kgrow [h.left.δ.low,h.left.δ.pos,h.left.δ'.price,h.left.cut.wide_pos,h.left.ladder]

lemma top {t} (ht : 0.2406 ≤ t) : a.D t ≤ -(0.001*a.δ) := by
  kgrow [ht,h.left.δ_small,h.left.peak_mem.2]

lemma aged : (b).y.age ≠ 0 := h.left.next.age_ne_zero

lemma clock (x : Label K) : a.clock (still x) = (b).clock x := by
  change x.t + a.shift 0 = x.t + _
  rw [a.shift_zero, shift, ite_eq_right h.aged]

lemma train (x : Label K) (n) : a.train (still x,n) = (b).train (x,n) := by
  simp only [Wave.train,h.clock]; rfl

lemma point (x : Label K) (n) : a.point (still x,n) = (b).point (x,n) := by
  simp only [Wave.point, Wave.polar, h.train]; rfl

lemma tune (x : Label K) : a.tune (still x) = (b).tune x := by
  simp only [Wave.tune,note,h.clock]; rfl

end Across

namespace Release

variable {F g C r k} (hl : a.Release F g C r k) (h : Across a z)
include hl h

lemma low' [GenericAPI.SizeTheory] {x} (hx : x ∈ slab (b).shelf) :
    (b).low (fun y => C (still y)) (fun y => r (still y)) (2*(b).y.X⁻¹) x := by
  intro n hn v hv
  rw [iterZ_linear,iterZ_linear]
  refine (hl.low (still x) (h.core hx) _ hn _ (still_unit hv)).trans (sub_le_sub_left ?_ _)
  kgrow [h.slack,h.left.X.pos]

lemma recipe [GenericAPI.SizeTheory] :
    Cook.Recipe (2*K.pi) (b).spinT (b).y.X ((b).y.x*c 80) (b).shelf
      (fun x => (C (still x), r (still x))) where
  buffer := (b).buffer_shelf.slab
  hol x hx := by
    have bw := a.buffer_core.slab.weaken (show a.mist ≤ a.w 240 by eprice [a.y.pos])
    have hc : still x ∈ slab a.core := h.core hx
    exact ((hl.paid.hol bw hc).pair (hl.rent.hol bw hc)).comp still_hol
      (fun _ h' => disc_anti h.fee (still_disc h'))
  lifts := (hl.paid.lifts.pair hl.rent.lifts).comp still_lifts fun _ hx => h.core hx
  size x hx := by
    have hp := hl.low' h hx 0 (by decide) 0 (by rw [Cart.size_zero]; norm_num)
    rw [iterZ_zero,iterZ_zero] at hp
    refine hp.trans_lt ?_
    have hd : (b).d 640 ≤ 1 := by
      rw [h.right.d_eq]
      exact pow_le_one₀ h.right.small.1.le (h.right.small.2.trans (by norm_num))
    kgrow [hd,h.right.X.pos]
  loop x hx y yc yθ yψ yt := by
    rw [map_add]
    have yt' : IntK ((b).y.time.inherited * y.t / (2*K.pi)) := by
      simpa only [spinT, div_div_eq_mul_div, mul_comm] using yt
    obtain ⟨e,e'⟩ := hl.loop (still x) (h.core hx) (still y)
      ⟨yc,yθ,yψ,h.left.next_round yt'⟩
    rw [e,e']
  toric x hx := hl.toric (still x) (h.core hx)
  axial x hx hc := hl.axis (still x) (h.core hx) (h.axis hc)
  top x hx hc := by
    obtain ⟨e,e'⟩ := hl.top (still x) (h.core hx) (h.top hc)
    exact Prod.ext e e'

lemma fresh' {x} (hx : x ∈ slab (b).shelf) (hd : |(b).D x.c| ≤ 54*(b).δ) :
    High (b).N (C (still x),r (still x)) ∧ C.anchored (still x) := by
  obtain ⟨hp,ha⟩ := hl.freshness (still x) (h.core hx) (hd.trans h.gap)
  exact ⟨hp.high (by eprice [a.y.pos,h.x]), ha⟩

end Release

abbrev reading (a : Wave) (H : Plate.Fn K) : Graph := a.graph fun _ => H
abbrev marker (a : Wave) (m : Plate.Fn K) : K × Cylinder K → K :=
  fun p => m (Plate.rot p.1 (a.point p.2))

/-- Specialize the gauge at the zero passive phase to certify
the plate of the next year. -/
lemma Log.certify [GenericAPI.SizeTheory] (h : Across a z) (charts : (b).Charts)
    {q p m} (hl : a.Log q p m)
    {H : Plate.Fn K} (ho : (b).Offered ((b).reading H))
    (hs : ∀ u ∈ (b).tube, H ((b).point u) = p ((b).point u)) :
    ∃ C r, (b).Certificate ((b).reading H) ((b).marker m) C r := by
  obtain ⟨J,G,v,F,C,r,k,rfl,rel,ret⟩ := hl
  let C' : Gauge := fun y => C (still y)
  let r' : Note := fun y => r (still y)
  have rc := rel.recipe h
  have wd : (b).y.x*c 80 ≤ (b).w 10 := by eprice [(b).y.pos]
  have low (x) (hx : x ∈ slab (b).shelf) : (b).low C' r' (b).y.X⁻¹ x := by
    intro n hn d hd
    exact (rel.low' h hx n hn d hd).trans
      (sub_le_sub_left (by kgrow [h.right.X.pos]) _)
  have paid : Paid ((b).y.x*c 80) (slab (b).shelf) C' :=
    (Paid.mk rc.lifts rc.hol).fst
  have path := charts ho h.right.shelf_band (rc.buffer.weaken wd)
    (paid.weaken wd) low
  have same (x) (hx : x ∈ slab (b).shelf) (n) (hn : n ∈ disc ((b).y.x*c 132) 0) :
      C'.push ((b).reading H) (x,n) = C.push (a.graph (J+G)) (still x,n) := by
    have hw : (x,n) ∈ (b).spot x := mem_disc.mpr <|
      (show High _ (x - x) by rw [sub_self]; exact .zero).pair (mem_disc.mp hn)
    obtain ⟨es,ej,et⟩ := still_glide C x n
    simp only [reading, Gauge.push, graph, es,ej,et,h.train,h.point,
      hs _ ((path x hx).tube hw)]
    rfl
  exact ⟨C',r', {
    recipe := rc
    low := fun _ hx => rel.low' h hx
    jet := fun x hx => by
      rw [(Graph.normal (same x hx)).1, ret.jet (still x) (h.home hx), h.tune]
    tame := fun x hx => by
      rw [Wave.tame,(Graph.normal (same x hx)).2]
      exact (ret.tame (still x) (h.home hx)).trans (sub_le_sub_left (by kgrow [h.slack,h.left.X.pos]) _)
    fresh := fun _ hx hd => rel.fresh' h hx hd
    marked := fun x hx hc θ => by
      have hu := ret.marked (still x) (h.home hx) (h.iris hc) rfl θ
      rw [(still_glide C x 0).1, h.point] at hu
      exact hu
  }⟩

end Wave

/-! ## Raw data at the checkpoint -/

open G Harbor

section

variable [Request] [Design] [Forecast]
variable [Block] [Legacy]

-- Checkpoint is always the noninitial case (no passive clock shift).

variable [UIdx]

def phaseR (z : Cylinder ℝ) : TS ℝ :=
  Legacy.lens.base (trackR (z,1))

def pointR (z : Cylinder ℝ) : Plate.Pt ℝ :=
  TS.cartR (z.1.t,(phaseR z).2)

def rotR (θ : ℝ) (z : Plate.Pt ℝ) : Plate.Pt ℝ :=
  (Ax.rot θ z.1,sp (Ax.rot θ (tx 0 z.2)))

def file (s : Slide) : Blank where
  y := s.y
  peak := s.peak
  cap := ADS.d ^ ADS.s 640
  tune x := Legacy.lens.freq (x.t,x.c)
  g z := s.H (pointR z) - (phaseR z).1
  m p := s.m (rotR p.1 (pointR p.2))

end

variable [Request] [Design] [Forecast]
variable [Block]

@[instance_reducible] public def capsule [Legacy] : Capsule where
  check w s := letI := w; (file s).Good

/-! ## Reading the raw data -/

namespace Wave

variable [Zoom] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

structure Rot : Prop where
  model : ModelsOn (Function.uncurry Plate.rot) (Function.uncurry rotR) univ
  band {z} (t) : z ∈ Plate.band → Plate.rot t z ∈ Plate.band
  loop (z θ u t) : IntK (u/(2*K.pi)) →
    Plate.rot (θ+u) (Plate.shift t z) = Plate.shift t (Plate.rot θ z)

variable {a : Wave}

namespace Valid
variable (h : a.Valid)
include h

omit [AlmanacTables] [Morn] [Shed] [Legacy] h in
lemma freq {x} (hx : x ∈ slab shelfBand) : (a.clock x,x.c) ∈ a.p.freqDom := by
  obtain ⟨lo,hi⟩ := hx
  constructor
  · exact le_trans (by norm_num) lo
  · exact hi.trans (le_trans (by norm_num : (0.24091:K) ≤ 1)
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))))

lemma tone {x} (hx : x ∈ slab shelfBand) {k} (hk : a.Loop k) :
    a.tune (x+k) = a.tune x := by
  have e : (x+k).c = x.c := (show x.c + k.c = _ by rw [hk.c,add_zero])
  rw [tune,note,clock_add,e]
  exact h.optic.worthy.freq_time _ (freq hx) _ (h.loop_time hk)

lemma belt [GenericAPI.SizeTheory] {z} (hz : z ∈ a.tube) : (z,1) ∈ Track.belt := by
  obtain ⟨⟨lo,hi⟩,hb⟩ := h.tube_mem hz
  exact ⟨⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩,
    hb.trans (by kgrow [h.d_eq 520,h.small]), by norm_num⟩

lemma high [GenericAPI.SizeTheory] (w : a.Window) {q} (f : a.Frame q)
    {z} (hz : z ∈ a.tube) : 85/1000 ≤ q.R (a.point z).1 := by
  have e : |q.R (a.point z).1 - z.1.c| ≤ a.d 254 / 2 :=
    (w.scene _ hz).here.radius q f.s
  have hd : a.d 254 < 1e-6 := by kgrow [h.d_eq 254,h.small]
  kgrow [hd, (abs_le.mp e).1, (h.tube_mem hz).1.1]

end Valid

namespace Snapshot

variable {q : Hall K} {H m : Plate.Fn K} {s : Hy Slide} (h : a.Snapshot q H m s)
include h

lemma clock (x : Label K) : a.clock x = x.t := by
  rw [Wave.clock,shift,ite_eq_right h.aged,add_zero]

lemma loop (rot : Rot) (w : a.Window) {z} (hz : z ∈ a.tube)
    {k} (hk : a.Loop k) (θ u) (hu : IntK (u/(2*K.pi))) :
    a.marker m (θ+u,(z.1+k,z.2)) = a.marker m (θ,z) := by
  have ht : IntK ((k.ψ-k.θ)/(2*K.pi)) := by rw [sub_div]; exact hk.ψ.sub hk.θ
  have e : a.point (z.1+k,z.2) = Plate.shift k.t (a.point z) :=
    (w.loop _ hz _ hk).1.straight ht
  simp only [marker,e,rot.loop _ _ _ _ hu]
  exact h.time _ hk.round.fast _
    (Plate.ne_zero_of_mem_band (rot.band _ (w.scene _ hz).here.band))

variable [GenericAPI.SizeTheory] [TrackTheory] [CartTheory]

lemma path (w : a.Window) {z} (hz : z ∈ a.tube) {r : Hy (Cylinder ℝ)} (hr : Reads z r) :
    Reads (a.point z) (a.p.atWorld pointR r) ∧
    Reads (a.p.lens.sigma (a.train z)) (a.p.atWorld phaseR r).1 := by
  have t : Reads (a.train z) (trackR (r,1)) := by
    rw [Wave.train,h.clock]
    exact TrackTheory.laws.models (h.valid.belt hz) (hr.pair Reads.one)
  have l : Reads (a.p.lens.base (a.train z)) (a.p.atWorld phaseR r) :=
    h.valid.optic.base_model (w.lies _ hz) t
  refine ⟨CartTheory.laws.models (w.scene _ hz).belt
    (x := TS.pt (r.1.t,(a.p.atWorld phaseR r).2)) ?_, l.fst⟩
  refine Reads.pair (reads_pi_iff.mpr ?_) l.snd.snd
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact ⟨hr.fst.snd.snd.snd,reads_pi_iff.mp l.snd.fst⟩

lemma paper (rot : Rot) (w : a.Window) :
    a.Paper (a.reading H) (a.marker m) (a.p.atWorld file s) where
  valid := h.valid
  offer := h.offer
  link := h.link
  peak := h.peak
  cap := by rw [h.valid.d_eq]; exact h.valid.read_base.pow _
  tone := fun _ hx _ hk => h.valid.tone hx hk
  loop := fun _ hz _ hk => h.loop rot w hz hk
  tune := by
    intro x hx r hr
    have t : Reads (a.clock x,x.c) (r.t,r.c) :=
      Reads.pair (by rw [h.clock]; exact hr.snd.snd.snd) hr.fst
    exact h.valid.optic.freq_model (Valid.freq hx) t
  graph := by
    intro z hz r hr
    obtain ⟨hp,hσ⟩ := h.path w hz hr
    exact (h.graph (w.scene _ hz).here.band hp).sub hσ
  marker := by
    intro z hz r hr
    have hp := (h.path w hz.2 hr.snd).1
    exact h.mask (rot.band _ (w.scene _ hz.2).here.band)
      (rot.model trivial (hr.fst.pair hp))

end Snapshot
end Wave

variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

lemma correct
    [GenericAPI.SizeTheory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    [TrackTheory] [CartTheory] [WindowTheory]
    (rot : ∀ [Zoom], Wave.Rot)
    (charts : ∀ [Zoom], ∀ a : Wave, a.Valid → a.Charts) :
    letI := capsule; CapsuleTheory := by
  let := capsule
  constructor
  · intro _ a q H m s hs hg
    obtain ⟨C,r,h⟩ := (hs.paper rot (WindowTheory.glass _ hs.valid)).read (charts _ hs.valid) hg
    exact ⟨C,r,h.book,h.top,h.marked⟩
  · intro _ a z q H m s p v hs hl hp
    have w := WindowTheory.glass _ hs.valid
    have c := charts _ hs.valid
    obtain ⟨C,r,h⟩ := hl.certify ⟨v,hs.valid⟩ c hs.offer fun _ hu =>
      hp _ (Plate.ne_zero_of_mem_band (w.scene _ hu).here.band)
        (hs.valid.high w hs.frame hu)
    exact (hs.paper rot w).write c h

end
section
open ZoomCalc Ultra Set

section
variable [Zoom]

lemma periodic {u} (hu : IntK (u/(2*K.pi))) : u.sin = 0 ∧ u.cos = 1 := by
  obtain ⟨n,hn⟩ := hu
  have r := hn.mul ((Reads.ofNat 2).mul (show Reads K.pi _ from Reads.real Real.pi))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne')] at r
  refine ⟨r.sin.eq Reads.zero (.of_forall ?_), r.cos.eq Reads.one (.of_forall (by simp))⟩
  intro inst
  simpa using Real.sin_add_int_mul_two_pi 0 n

lemma rotation : Wave.Rot where
  band θ := Plate.rot_mem_band θ
  loop z θ u t hu := by
    obtain ⟨s,c⟩ := periodic hu
    rw [Plate.rot_shift]
    simp [Plate.rot,AxK.rot,K.cos_add,K.sin_add,s,c]
  model := by
    intro p _ z hz
    have c := hz.fst.cos
    have s := hz.fst.sin
    refine Reads.pair (reads_pi_iff.mpr ?_) (reads_pi_iff.mpr ?_)
    · have h := hz.snd.fst.apply
      intro i
      fin_cases i
      · exact h 0
      · exact (c.mul (h 1)).sub (s.mul (h 2))
      · exact (s.mul (h 1)).add (c.mul (h 2))
      · exact h 3
    · have h := hz.snd.snd.apply
      intro i
      fin_cases i
      · exact (c.mul (h 0)).sub (s.mul (h 1))
      · exact (s.mul (h 0)).add (c.mul (h 1))
      · exact h 2

public lemma spin_one (f) : Plate.Spin 1 f := by
  intro θ h z hz
  have e := rotation.loop z 0 θ 0 (by simpa [Plate.Turn] using h)
  rw [zero_add,Plate.shift_zero,Plate.rot_zero,Plate.shift_zero] at e
  rw [e]

end

/-! ## Gear and chart probes -/

namespace Wave
variable [Request] [Design] [Forecast]
variable [Block] [Zoom] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]
variable [GenericAPI.SizeTheory] [EngineTheory]

variable {a : Wave} {w : ℝ} {C : Gauge} {D : Set K}

public structure Cased (a : Wave) (w : ℝ) (D : Set K) (C : Gauge) : Prop where
  valid : a.Valid
  band : D ⊆ shelfBand
  light : Engine.Light w (a.d 640) D C

omit [EngineTheory] in
public lemma cased (h : a.Valid) (d : D ⊆ shelfBand) (w' : 0 < w)
    (b : Buffered w (slab D)) (p : Paid w (slab D) C)
    {r s} (l : ∀ x ∈ slab D, a.low C r s x) (hs : 0 ≤ s) :
    a.Cased w D C := ⟨h,d,{
  fee := w'
  pos := by rw [h.d_eq]; exact pow_pos h.small.1 _
  cap := by kgrow [h.d_eq 640,h.small]
  small := fun _ hx => abs_le.mpr
    ⟨le_trans (by norm_num) (d hx).1,le_trans (d hx).2 (by norm_num)⟩
  width := b
  paid := p
  low := fun x hx j hj v hv => by
    have h := l x hx j hj v hv
    rw [File.pair_size,max_le_iff] at h
    exact h.1.trans (sub_le_self _ hs)
}⟩

namespace Cased

variable {x : Label K}

omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
  [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] [EngineTheory] in
lemma foot (hx : x ∈ slab D) : (x,0) ∈ Engine.bench D :=
  ⟨hx,0,by rw [Cart.size_zero]; norm_num,mem_disc_self⟩

variable (h : a.Cased w D C)
include h

omit [GenericAPI.SizeTheory] in
lemma gear : Engine.Gear w (a.d 640) D C := EngineTheory.gear h.light

public lemma source (hx : x ∈ slab D) : C.source (x,0) ∈ a.tube := by
  refine ⟨_, ?_, ?_, mem_disc_self⟩
  · have hc : |(C.source (x,0)).1.c - x.c| ≤ 1e4*a.d 640 := by
      have h := h.gear.source_near _ (foot hx)
      rw [File.pair_size,File.pair_size,Cart.size_k,max_le_iff,max_le_iff] at h
      exact h.1.1
    have hd : a.d 640 ≤ 1e-12 := by kgrow [h.valid.small,h.valid.d_eq 640]
    constructor <;> kgrow [hd,abs_le.mp hc,(h.band hx).1,(h.band hx).2]
  · have hz := h.gear.source_near _ (foot hx)
    rw [File.pair_size,max_le_iff,Prod.snd_sub,sub_zero] at hz
    exact hz.2.trans (by kgrow [h.valid.small,h.valid.d_eq 640,h.valid.d_eq 520])

lemma scale (hx : x ∈ slab D) {z} (hz : z ∈ disc w (x,0)) : C.scale z ≠ 0 := by
  have near := h.gear.scale_near z (h.gear.width (foot hx) hz)
  apply ne_of_gt
  kgrow [h.light.cap,abs_le.mp near]

variable [ArcTheory]

lemma maps (hx : x ∈ slab D) {r} (hr : w ≤ r) :
    MapsTo C.source (disc r (x,0)) (disc (r-w) (C.source (x,0))) := by
  intro z hz
  have hp (y) (hy : y ∈ disc w (x,0)) : Price 0 (C.source y - y) :=
    Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _)
      ((h.gear.source_near _ (h.gear.width (foot hx) hy)).trans (by kgrow [h.light.cap])))
  have hz' := mem_disc.mp hz
  have ha := ((h.gear.source.hol h.gear.width (foot hx)).sub Hol.id).high_sub_disc
    hp (disc_anti hr hz) mem_disc_self hz'
  rw [zero_add, sub_sub_sub_comm] at ha
  exact mem_disc.mpr (by simpa using ha.add (hz'.mono (sub_le_self _ h.light.fee.le)))

omit [GenericAPI.SizeTheory] [EngineTheory] in
lemma diff (hx : x ∈ slab D) (v) : Hol (fun z => C.diff z v) (disc w (x,0)) := by
  have i : Hol (fun z : Cylinder K => z) (disc w (x,0)) := .id
  have m : MapsTo Prod.fst (disc w ((x,0) : Cylinder K)) (disc w x) :=
    fun _ hz => mem_disc.mpr (mem_disc.mp hz).fst
  have c := h.light.paid.hol h.light.width hx
  have d := (c.hol_difZ_const (.disc ..) v).comp i.fst m
  exact (d.fst.add (d.snd.fst.mul (i.snd.fst.sub (c.comp i.fst m).snd.snd))).add
    (d.snd.snd.mul i.snd.snd)

end Cased

lemma Valid.charts [ArcTheory] (v : a.Valid) : a.Charts := by
  intro g C r D hg hd b p l x hx
  have h := cased v hd (by eprice [a.y.pos]) b p l v.X.pos.le
  have wr : a.w 10 ≤ a.y.x*c 132 := by eprice [a.y.pos]
  have bw := a.buffer_tube.weaken (show a.mist ≤ a.w 10 by eprice [a.y.pos])
  have m := (h.maps hx wr).mono_right (disc_anti
    (show a.w 10 ≤ _ by eprice [a.y.pos]))
  exact {
    scale := fun _ hz => h.scale hx (disc_anti wr hz)
    tube := fun _ hz => bw (h.source hx) (m hz)
    push := ((h.diff hx _).mono (disc_anti wr)).add
      (((h.gear.scale.hol h.gear.width (Cased.foot hx)).mono (disc_anti wr)).mul
        ((hg.paid.hol bw (h.source hx)).comp
          ((h.gear.source.hol h.gear.width (Cased.foot hx)).mono (disc_anti wr)) m))
  }

end Wave

variable [Request] [Design] [Forecast]
variable [Block] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

public theorem capsule_theory
    [GenericTheory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    [TrackTheory] [CartTheory] [WindowTheory] [EngineTheory] :
    letI := capsule; CapsuleTheory :=
  correct rotation (fun _ v => v.charts)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.capsule
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.capsule_theory

/-! ## Startup assistance: stationary polar comparison

Preparing inputs for the initial broad solve and for border comparisons
(the latter require comparing to the early polar continuation). -/

section
namespace Wave
open scoped ZoomCalc.KTrigBox
open ZoomCalc Set Harbor

section
variable [Zoom]
open Matrix
local notation "Mat" => KMat 4 4

/-- Price-preserving time-trivial frame. -/
structure Decent (j : Mat) : Prop where
  price : Price 0 j
  det : Low 0 j.det
  row : j 0 = Pi.single 0 1
  col : jᵀ 0 = Pi.single 0 1

namespace Decent

variable {j : Mat} (d : Decent j)
include d

lemma tprice : Price 0 jᵀ := fun i k => d.price k i

lemma round (x) : jᵀ *ᵥ j⁻¹ᵀ *ᵥ x = x := by
  rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d.det.ne_zero),
    transpose_one,one_mulVec]

lemma spatial (p : KV 3) : ∃ q : KV 3,
    j⁻¹ᵀ *ᵥ Fin.cons 0 p = Fin.cons 0 q ∧ (p ≠ 0 → q ≠ 0) ∧ (Low 0 p → Low 0 q) := by
  let y : KV 4 := j⁻¹ᵀ *ᵥ Fin.cons 0 p
  have he : jᵀ *ᵥ y = Fin.cons 0 p := d.round _
  have hy : y 0 = 0 := by
    simpa only [mulVec,d.col,single_dotProduct,one_mul,Fin.cons_zero] using congrFun he 0
  let q := Fin.tail y
  have e : y = Fin.cons 0 q := by simpa [hy] using (Fin.cons_self_tail y).symm
  refine ⟨q,e,?_,?_⟩
  · intro hp hq
    rw [e,hq] at he
    apply hp
    rw [show (Fin.cons 0 0 : KV 4) = 0 by ext i; cases i using Fin.cases <;> simp,
      mulVec_zero] at he
    exact (Fin.tail_cons ..).symm.trans (congrArg Fin.tail he.symm)
  · intro hp hq
    have h : High 0 y := high_pi_iff.mpr (Fin.cases (hy ▸ High.zero) (fun i => hq.apply i))
    obtain ⟨u,hu,h⟩ := h
    have h := (d.tprice.mulVec h).high (by rwa [zero_add] : 0 < 0 + u)
    rw [he] at h
    exact hp (high_pi_iff.mpr fun i => by simpa using h.apply i.succ)

omit d in
lemma quad (g : Mat) (x : KV 4) :
    quadForm (jᵀ * g * j) x = quadForm g (j⁻¹ᵀ *ᵥ x) := by
  simp only [quadForm, Matrix.mul_inv_rev, ← mulVec_mulVec, ← transpose_nonsing_inv]
  rw [dotProduct_mulVec, mulVec_transpose]

lemma time (g : Mat) : (jᵀ*g*j)⁻¹ 0 0 = g⁻¹ 0 0 := by
  have aux (g : Mat) : g⁻¹ 0 0 = quadForm g (Pi.single 0 1) := by
    rw [quadForm,mulVec_single_one,single_dotProduct,one_mul]; rfl
  have t : j⁻¹ᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    calc
      _ = j⁻¹ᵀ *ᵥ jᵀ *ᵥ Pi.single 0 1 := by rw [mulVec_single_one jᵀ]; rw [← d.row]; rfl
      _ = _ := by rw [mulVec_mulVec,← transpose_mul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d.det.ne_zero),transpose_one,one_mulVec]
  rw [aux,quad,t,← aux]

lemma healthy {g} (h : Healthy g) : Healthy (jᵀ * g * j) :=
  let p : Price 0 (jᵀ * g * j) := by simpa using (d.tprice.mul h.price).mul d.price
  let u : Low 0 (jᵀ * g * j).det := by
    rw [det_mul,det_mul,det_transpose]
    simpa using (d.det.mul h.det_low).mul d.det
  { symm := by rw [Matrix.IsSymm,transpose_mul,transpose_mul,h.symm.eq,transpose_transpose, mul_assoc]
    price := p
    inv_price := by simpa using p.matrix_invZ u
    det_neg := by
      rw [det_mul,det_mul,det_transpose,mul_comm j.det,mul_assoc,← sq]
      exact mul_neg_of_neg_of_pos h.det_neg (sq_pos_of_ne_zero d.det.ne_zero)
    det_low := u
    time_neg := by rw [d.time]; exact h.time_neg
    time_low := by rw [d.time]; exact h.time_low
    spatial_pos := fun p hp => by
      obtain ⟨q,e,hq,_⟩ := d.spatial p
      rw [quad,e]
      exact h.spatial_pos q (hq hp)
    spatial_low := fun p hp => by
      obtain ⟨q,e,_,hq⟩ := d.spatial p
      rw [quad,e]
      exact h.spatial_low q (hq hp) }

end Decent

open AxK

lemma polar_price {x} (hr : Price 0 (x 2)) : Price 0 (polarJac x) := by
  have mul {a b : K} (h : Price 0 a) (g : Price 0 b) : Price 0 (a*b) := by simpa using h.mul g
  intro i j
  fin_cases i <;> fin_cases j
  · exact Price.one
  · exact Price.zero
  · exact Price.zero
  · exact Price.zero
  · exact Price.zero
  · exact mul (mul hr.neg (Price.cos (x 3))) (Price.sin (x 1))
  · exact mul (Price.cos (x 3)) (Price.cos (x 1))
  · exact mul (mul hr.neg (Price.sin (x 3))) (Price.cos (x 1))
  · exact Price.zero
  · exact mul (mul hr (Price.cos (x 3))) (Price.cos (x 1))
  · exact mul (Price.cos (x 3)) (Price.sin (x 1))
  · exact mul (mul hr.neg (Price.sin (x 3))) (Price.sin (x 1))
  · exact Price.zero
  · exact Price.zero
  · exact Price.sin (x 3)
  · exact mul hr (Price.cos (x 3))

lemma polar_decent [AxK.Theory] {x : KV 4} (hr : x 2 ∈ Icc 1 5) (hy : |x 3| ≤ 1.54) :
    Decent (polarJac x) where
  price := polar_price (by kgrow [hr.1,hr.2])
  det := by
    have hc : 0.02 < (x 3).cos := by ktrigbox [abs_le.mp hy]
    rw [det_polarJac]
    kgrow [hc,hr.1]
  row := by funext i; rw [Pi.single_apply]; fin_cases i <;> rfl
  col := by funext i; rw [Pi.single_apply]; fin_cases i <;> rfl

end

variable [Request] [Design] [Forecast]

section
variable [Block] [Zoom] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]
variable [GenericAPI.SizeTheory]

lemma tier {a : Wave} (v : a.Valid) {h} (f : a.Frame h)
    {z} (hz : z ∈ a.tube) {p} (l : a.Localized z.1.c p) :
    Tier h 0.243 p := by
  have hr := l.radius h f.s
  have hd : a.d 254 < 1e-6 := by kgrow [v.d_eq 254,v.small]
  obtain ⟨lo,hi⟩ := (v.tube_mem hz).1
  refine ⟨l.band,?_,by kgrow [abs_le.mp hr,hd,lo],by kgrow [abs_le.mp hr,hd,hi]⟩
  exact ⟨(l.cone h f.s).1,(l.cone h f.s).2.trans f.eta⟩

public lemma related_gain {a : Wave} (v : a.Valid) {h} (f : a.Frame h)
    (w : a.Window) {H G} (g : Gain h a.y H G) :
    a.Related (a.graph H) (a.graph G) := by
  intro z hz
  obtain ⟨b,c,l,r⟩ := tier v f hz (w.scene _ hz).here
  rw [graph,graph,sub_sub_sub_cancel_right]
  exact (g z.1.v _ ⟨b,c,l,r.trans (by norm_num)⟩).mono (by eprice [a.y.pos])

end

variable [Block] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]
open AxK

@[expose] public def Eos := ∀ x, |srad x - 3| ≤ 0.01 → Healthy (Morn.early x)

public structure Morning (a : Wave) (h : Hall K) (H : Plate.Family K) : Prop where
  valid : a.Valid
  port : a.p = standard
  first : a.y.age = 0
  window : a.Window
  day : a.WindowDay
  frame : a.Frame h
  backing : a.Backing H
  broad : Broad h a.y H
  eos : Eos

namespace Morning

variable {a : Wave} {h : Hall K} {H : Plate.Family K} (m : a.Morning h H)
include m

lemma s : T.sZ = a.p.s := by
  rw [m.valid.s_eq_pow]
  apply (Reads.mon _).eq (m.valid.read_pow _)
  rw [m.port]
  apply Ultra.Ev.of_forall
  intro i
  rw [stepR,Real.rpow_neg Zoom.big_pos.le,← Real.inv_rpow Zoom.big_pos.le,Zoom.big,inv_inv]
  rfl

lemma fee : width ≤ a.w 1 := by unfold width; eprice [m.valid.x_first m.first]

lemma tiny : a.p.s < 1e-6 := by
  have d : a.p.dw = 1 := by rw [m.port]; rfl
  kgrow [d,m.valid.ps.price]

lemma strip {x} (hx : x ∈ Legacy.day) : |x 2 - 3| ≤ 0.01 := by
  obtain ⟨l,r⟩ := (show (x 2 - 3) / a.p.s ∈ Icc 0.05 1.05 from m.s ▸ hx.2)
  have h := m.valid.ps.pos
  rw [le_div_iff₀ h] at l
  rw [div_le_iff₀ h] at r
  exact abs_le.mpr (by constructor <;> kgrow [h,l,r,m.tiny])

lemma dom {x} (hx : x ∈ Legacy.day) : x ∈ polarDom :=
  ⟨by kgrow [abs_le.mp (m.strip hx)], hx.1.trans_lt (by ktrigbox)⟩

variable [AxK.Theory]

lemma radius {z} (hz : z ∈ a.tube) :
    let x := (a.staticPolar z).pt.1
    h.R (a.staticPoint z).1 = (x 2 - 3) / a.p.s := by
  intro x
  have hd : x ∈ Legacy.day := m.day.day _ hz
  change (srad (AxK.polar x) - 3) / h.s = _
  rw [m.frame.s,srad_polar (m.dom hd)]

lemma stays [GenericAPI.SizeTheory] {z} (hz : z ∈ a.tube) :
    disc (a.w 1) (a.staticPolar z).pt.1 ⊆ Legacy.day := by
  intro y hy
  let x := (a.staticPolar z).pt.1
  have dy (i) : Price (a.w 1) (y i - x i) := (mem_disc.mp hy).price i
  have w : a.p.dw * T.sVal < a.w 1 := by eprice [m.valid.ladder]
  have sc := m.day.scene _ hz
  constructor
  · have lat : |x 3| ≤ 1.51 := sc.lat
    have d : |y 3 - x 3| ≤ 0.01 := by kgrow [dy 3,a.y.pos]
    exact abs_le.mpr (by constructor <;> kgrow [abs_le.mp lat,abs_le.mp d])
  · rw [m.s]
    have t : Tier h 0.243 (a.staticPoint z) := tier m.valid m.frame hz sc.here
    obtain ⟨l,r⟩ := t.2.2
    have d : |(y 2 - 3) / a.p.s - h.R (a.staticPoint z).1| ≤ 0.01 := by
      rw [m.radius hz,← sub_div,sub_sub_sub_cancel_right]
      kgrow [dy 2,w,m.valid.ps.low]
    constructor <;> kgrow [l,r,abs_le.mp d]

lemma lit {x} (hx : x ∈ Legacy.day) : Healthy (chart AxK.polar Morn.early x) := by
  have d := m.strip hx
  have r : x 2 ∈ Icc 1 5 := by constructor <;> kgrow [abs_le.mp d]
  simp only [chart,jac_polar]
  exact (polar_decent r hx.1).healthy (m.eos _ (by rwa [srad_polar (m.dom hx)]))

variable [Legacy.Begin]

omit [AxK.Theory] in
lemma price {x} (hx : x ∈ Legacy.day) :
    Price (a.y.x*c 135) (Legacy.clear x - chart AxK.polar Morn.early x) :=
  (Legacy.Begin.continuation _ hx).mono ((sub_le_sub m.broad.toll
    (mul_le_mul_of_nonneg_left m.fee (by norm_num))).trans' (by eprice [a.y.pos]))

variable [Silo.Warden.LowTheory]

lemma clear {x} (hx : x ∈ Legacy.day) : Healthy (Legacy.clear x) :=
  (m.lit hx).transfer (Legacy.Begin.symm _ hx) ((m.price hx).high (by eprice [a.y.pos]))

variable [GenericAPI.SizeTheory]

/-- Width input to the static comparison at startup. -/
public lemma hol {z} (hz : z ∈ a.tube) :
    Hol (fun p : Plate.Pt K => OpticK.root (Legacy.clear p.1) p.2)
      (disc (a.w 1) (a.staticPolar z).pt) := by
  intro g hg eg
  have path : MapsTo (fun t => (g t).1) delta (disc (a.w 1) (a.staticPolar z).pt.1) :=
    fun _ ht => mem_disc.mpr (mem_disc.mp (eg ht)).fst
  have hm := Legacy.Begin.hol _ (m.day.day _ hz) hg.fst
    (path.mono_right (disc_anti m.fee))
  exact hm.opticRoot hg.snd (fun _ ht => m.clear (m.stays hz (path ht)))
    (fun _ ht => Plate.disc_subset_band (m.day.scene _ hz).band
      (by eprice [a.y.pos]) (eg ht))

/-- Energy comparison input to the broad solve. -/
public lemma compare [CartTheory] {z} (hz : z ∈ a.tube) :
    Price (a.y.x*c 134.85)
      (H z.1.v (a.staticPoint z) -
        OpticK.root (Legacy.clear (a.staticPolar z).pt.1) (a.staticPolar z).pt.2) := by
  have s := m.day.scene _ hz
  obtain ⟨g,_,_,hg⟩ := m.broad.station
  obtain ⟨p,q⟩ := hg z.1.v (a.staticPoint z) (tier m.valid m.frame hz s.here) s.away
  have r := (p.mono (show a.y.x*c 135 ≤ _ by eprice [a.y.pos])).add q
  have e :
      OpticK.root (Morn.early (a.staticPoint z).1) (a.staticPoint z).2 =
      OpticK.root (chart AxK.polar Morn.early (a.staticPolar z).pt.1) (a.staticPolar z).pt.2 := by
    simp only [chart,jac_polar]
    exact CartTheory.laws.root _ s.dom _
  rw [sub_add_sub_cancel,e] at r
  have hx := m.day.day _ hz
  have a := r.sub ((m.lit hx).root_lip (m.clear hx) s.band (m.price hx))
  rw [sub_sub_sub_cancel_right] at a
  exact a.mono (by eprice [m.valid.ladder])

end Morning

namespace Morning
variable [ArcTheory] [GenericAPI.SizeTheory]

/-- Near invariance of the initial graph on the tube. -/
public lemma fix {a h H} (m : Morning a h H) {z} (hz : z ∈ a.tube)
    {k : Label K} (hc : k.c = 0) (ht : k.θ = 0) :
    Price (0.25*a.E) (a.graph H (z.1+k,z.2) - a.graph H z) := by
  obtain ⟨g,reg,ax,p⟩ := m.broad.station
  have e (w) (hw : w ∈ a.tube) :
      Price (0.25*a.E) (a.graph H w - (g (a.staticPoint w) - a.staticSigma w)) := by
    have r := m.window.scene _ hw
    have p₁ := (p w.1.v (a.point w) (tier m.valid m.frame hw r.here) r.away).1
    have b : a.staticPoint w ∈ Plate.band := (m.day.scene _ hw).here.band
    have first := m.valid.x_first m.first
    have tiny : a.E < 0.01 * ADS.s 800 := by
      unfold E Slip.f
      rw [first,(m.valid.pattern.d_cases.resolve_left
        (by rw [m.first]; simp)).2.1]
      have := m.valid.fits.1
      rw [Menu.ratio,firstMenu_v (q:=240) (by decide),firstMenu_v (q:=234.8) (by decide +kernel)]
      eprice []
    have p₂ := (reg.hol _ b).price_sub_disc
      (fun _ hy => reg.paid _ (Plate.disc_subset_band b reg.nonneg hy))
      (mem_disc.mpr ((m.day.point _ hw).high (by eprice [first])))
      mem_disc_self (m.day.point _ hw)
    have q := (p₁.mono (show 0.25*a.E ≤ _ by eprice [a.y.pos])).add
      (p₂.mono (by eprice [tiny,a.y.pos]))
    rw [sub_add_sub_cancel] at q
    rw [graph,sub_sub_sub_comm]
    exact q.sub ((m.day.sigma _ hw).mono (by eprice [tiny]))
  have hm : (z.1+k,z.2) ∈ a.tube := by
    obtain ⟨w,hw,p,t⟩ := hz
    refine ⟨(w.1+k,w.2),?_,p,mem_disc.mpr ?_⟩
    · change w.1.c + k.c ∈ _
      rwa [hc,add_zero]
    · simp; exact mem_disc.mp t
  obtain ⟨s,eσ⟩ := m.day.sends _ hz _ hc ht
  have eq : a.staticPoint (z.1+k,z.2) =
      Plate.shift k.t (Plate.rot k.ψ (a.staticPoint z)) := s.point
  have p := e _ hm
  have b : a.staticPoint z ∈ Plate.band := (m.day.scene _ hz).here.band
  rw [eq,eσ,(ax _ (Plate.rot_mem_band _ b)).2,(ax _ b).1] at p
  simpa only [sub_sub_sub_cancel_right] using p.sub (e _ hz)

end Morning

end Wave
end

/-! ## Marker hull -/

namespace Wave
open ZoomCalc Set

variable [Request] [Design] [Forecast]
variable [Block] [Zoom] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

variable {a : Wave}

public lemma Valid.clear_zero [GenericAPI.SizeTheory] (v : a.Valid) (w) :
    a.Clear 0 0 w 0 where
  paid := Wage.const _
  rent := Wage.const _
  toric _ _ _ _ := rfl
  loop _ _ _ _ := ⟨rfl,rfl⟩
  axis _ _ _ _ := rfl
  low x hx := by
    intro j hj u hu
    have t {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
        (n : ℕ) (y : Label K) (w) : iterZ n 0 y w = (0 : A) := by
      induction n generalizing y with
      | zero => rfl
      | succ n ih => simp [iterZ,ih]
    rw [t,t,sub_zero]
    exact le_trans (Cart.size_zero.le) (v.dp _).pos.le

namespace Memory
variable {F m C r} (b : a.Memory F m C r) (v : a.Valid)
include b v

public lemma clear : a.Clear C r (a.w 240) 0 where
  paid := b.book.paid.weaken (by eprice [a.y.pos])
  rent := b.book.rent.weaken (by eprice [a.y.pos])
  low x hx j hj u hu := (b.book.low x hx j hj u hu).trans (sub_le_sub_left v.X.pos.le _)
  toric := b.book.toric
  axis := b.book.axis
  loop := b.book.loop

variable [GenericAPI.SizeTheory] [EngineTheory]

lemma site {h} (f : a.Frame h) (w : a.Window) {x} (hx : x ∈ slab a.core)
    (ha : x.c ∈ a.axis) {z}
    (hz : z ∈ disc (a.w 12) (a.point (C.source (x,0)))) :
    z ∈ Plate.band ∧ 9/100 ≤ h.R z.1 ∧ h.R z.1 ≤ 11/100 ∧
    a.point (C.source (x,0)) ∈ Plate.band := by
  have c := cased v v.core_band (by eprice [a.y.pos])
    (a.buffer_core.slab.weaken (by eprice [a.y.pos])) b.book.paid b.book.low v.X.pos.le
  have p := c.gear.source_near _ (Cased.foot hx)
  rw [File.pair_size,File.pair_size,Cart.size_k,max_le_iff,max_le_iff] at p
  have d : |(C.source (x,0)).1.c - x.c| ≤ 1e4*a.d 640 := p.1.1
  have s := w.scene _ (c.source hx)
  have l := s.near z (disc_anti (by eprice [a.y.pos]) hz)
  have e : |h.R z.1 - x.c| ≤ 0.001 := by
    refine (abs_sub_le _ (C.source (x,0)).1.c _).trans
      ((add_le_add (l.radius _ f.s) d).trans ?_)
    kgrow [v.d_eq 254,v.d_eq 640,v.small]
  have lo : 0.093999 ≤ x.c := (v.core_mem hx).1
  have hi : x.c ≤ 0.105001 := v.axis_mem ha
  exact ⟨l.band,by kgrow [lo,abs_le.mp e],by kgrow [hi,abs_le.mp e],s.here.band⟩

public lemma aura [ArcTheory] {h} (f : a.Frame h) (w : a.Window)
    (reg : Plate.Regular0 (a.y.x*c 94) m) {H}
    (ax : ∀ v, ∀ z ∈ Plate.slit, 9/100 ≤ h.R z.1 → h.R z.1 ≤ 11/100 →
      (∀ θ, m (Plate.rot θ z) ≤ 1/5) → Plate.AxialAt (H v) z) :
    a.Aura H C := by
  intro x hx ha z hz u
  obtain ⟨bz,l,h,bx⟩ := b.site v f w hx ha hz
  apply ax u z (Plate.band_subset_slit bz) l h
  intro θ
  have bm := Plate.rot_mem_band θ bx
  have dz := Plate.rot_mem_disc θ hz
  have p := (reg.hol _ bm).high_sub_disc
    (fun _ hy => reg.paid _ (Plate.disc_subset_band bm reg.nonneg hy))
    (disc_anti (by eprice [a.y.pos]) dz) mem_disc_self (mem_disc.mp dz)
  have d : m (Plate.rot θ z) - m (Plate.rot θ (a.point (C.source (x,0)))) ≤ 0.1 := by
    kgrow [a.y.pos,p.price]
  kgrow [d,b.marked _ hx ha θ]

end Memory
end Wave

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
