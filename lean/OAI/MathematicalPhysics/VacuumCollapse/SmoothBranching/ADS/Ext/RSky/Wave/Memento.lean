module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Console
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.ConsoleMemento
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorLight

/-!
# Issuing a memorial

Proof of `MementoTheory`. The mixed book gives a canonical
transformation tying the static plate's graph to the
photon model through an entire band of inclinations.

The radial focusing discrepancy here is small even
through the inclination cutover. A collar gives exact
agreement for changing from the cylinder
construction to the high cap identification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Memento

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the common context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KGrow
open ZoomCalc G Harbor Set ZoomCalc.Cart Filter Engine

-- Keep defeq searches short in directional calculus.

attribute [local irreducible] HasDifZ

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy] [Zoom]
variable [ArcTheory] [GenericTheory] [EngineTheory] [MusicTheory] [TrackTheory] [CartTheory]

variable [IntegrationTheory] [ElemTheory]
variable {a : Wave}

section Bounds

variable {X Y : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

theorem join {z : X × Y} {r : K} (h : size z.1 ≤ r) (g : size z.2 ≤ r) : size z ≤ r :=
  let ⟨hr,f⟩ := size_le_iff.mp h
  size_le_iff.mpr ⟨hr, by
    rintro (i|j)
    exacts [f i,(size_le_iff.mp g).2 j]⟩

theorem sum_err {x y z : X} {r s t : K}
    (h : size (x-y) ≤ r) (g : size (y-z) ≤ s) (b : r+s ≤ t) : size (x-z) ≤ t := by
  rw [← sub_add_sub_cancel x y z]
  exact (size_add_le ..).trans ((add_le_add h g).trans b)

theorem unit {f : X → Y} {L r : K} (he : ∀ (c : K) (v : X), f (c • v) = c • f v)
    (h : ∀ v, size v ≤ 1 → size (f v) ≤ L) (hr : 0 < r) {v} (hv : size v ≤ r) :
    size (f v) ≤ r * L := by
  have hh := h (r⁻¹ • v) (by rw [size_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]; exact hv)
  rwa [he, size_smul,abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr] at hh

theorem sent {r : ℝ} {x y : X} {z w : Y} {L : K} (hp : Price 0 L)
    (hx : x ∈ disc r y) (he : size (z-w) ≤ L * size (x-y)) : z ∈ disc r w := by
  have h := hp.mul_high (high_size.mpr (mem_disc.mp hx))
  rw [zero_add] at h
  exact mem_disc.mpr (high_size.mp (h.of_abs_le (by
    rw [abs_of_nonneg (size_nonneg _)]
    exact he.trans (le_abs_self _))))

variable {R S : Type} [Reps X R] [Reps Y S] [AddCommGroup R] [AddCommGroup S]
    [Module ℝ R] [Module ℝ S] [RepsCart X R] [RepsCart Y S]

theorem disc_image {r : ℝ} {s : Set X} {f : X → Y}
    (hb : Buffered r s) (hf : Paid r s f)
    (hd : ∀ x ∈ s, ∀ v, size v ≤ 1 → size (difZ f x v) ≤ 2)
    {y} (hy : y ∈ s) : MapsTo f (disc r y) (disc r (f y)) := by
  intro x hx
  apply sent (L := 2) (by kgrow []) hx
  refine size_sub_le_of_hasDifZ zero_le_two hf.lifts
    (fun z hz v hv => ⟨_, (hf.holAt hb hz).hasDifZ v, hd z hz v hv⟩) ?_
  intro t ht
  apply hb hy
  rw [mem_disc, add_sub_cancel_left]
  simpa only [zero_add] using (Price.one.of_le ht.1 ht.2).smul_high (mem_disc.mp hx)

end Bounds

/-- Mission data. -/
structure Task (a : Wave) where
  va : a.Valid
  P : Plate K
  H : Plate.Family K
  zero : H 0 = P.H
  conic : Plate.Conic P.H
  band : ∀ z ∈ a.tube, a.point z ∈ Plate.band
  offered : a.Offered (a.graph H)
  C : Gauge
  r : Note
  book : a.Book (a.graph H) C r (a.w 10) a.E a.y.X⁻¹
  top : ∀ x ∈ slab a.core, 0.2407 ≤ x.c → C x = 0 ∧ r x = 0
  cap : a.capJet P

abbrev fee (a : Wave) := a.w 10

theorem mist (a : Wave) : a.mist ≤ fee a := by eprice [a.y.pos]

theorem fee_pos (a : Wave) : 0 ≤ fee a := by eprice [a.y.pos]

theorem buffer (a : Wave) : Buffered (fee a) (slab a.core) :=
  a.buffer_core.slab.weaken (mist a)

variable {z : TS K}

/-! ## Working region; retracing polar coordinates -/

def Ready (a : Wave) (z : TS K) : Prop :=
  z.I ∈ Icc 0.7 1.3 ∧ |z.2.1 2| ≤ 1.515 ∧ 0.0945 ≤ z.c ∧
    |z.2.1 1 - 3| + |z.2.2 1| ≤ a.d 700

namespace Ready

variable (va : a.Valid)

include va

theorem here (h : z ∈ memorialBand a.p) : Ready a z := by
  wsolve va [h] unfolding Ready

omit va

theorem crown (h : Ready a z) : z.Crown := by
  have lat : |z.2.1 2| < K.pi/2 := by wsolve _ [h] unfolding Ready
  have cv := z.I_sq

  have e : -2 ≤ z.2.2 0 ∧ z.2.2 0 ≤ -0.01 := by
    have v : |z.2.2 0 / K.cos (z.2.1 2)| ≤ 1.3 := by
      refine le_trans ?_ h.1.2
      exact le_of_sq_le_sq (by rw [sq_abs,cv]; exact le_add_of_nonneg_right (sq_nonneg _)) z.I_nonneg
    wsolve _ [h,v,TS.lat_cos lat,K.cos_le_one (z.2.1 2)] unfolding Ready, TS.c
  exact ⟨lat, by wsolve _ [e], by kgrow [e], by kgrow [h.2.2.1]⟩

include va

theorem motion {x : K} (h : High (fee a) x) : |x| ≤ a.d 739 := by
  have p : a.p.dw * s 739 < fee a := by eprice [va.ladder]
  kgrow [h,p,(va.dp 739).low,(va.dp 739).pos]

theorem around (h : z ∈ memorialBand a.p) {w} (hw : w ∈ disc (fee a) z) :
    Ready a w ∧ |w.c-z.c| ≤ 1e-6 := by
  have g := (here va h).crown
  have d := mem_disc.mp hw
  wsolve va [h, motion va (g.high_c (fee_pos a) d), motion va (g.high_I (fee_pos a) d),
    motion va (d.snd.fst.apply 2), motion va (d.snd.fst.apply 1), motion va (d.snd.snd.apply 1)]
    unfolding Ready

theorem tube (h : Ready a z) : z ∈ a.p.tube := by
  wsolve va [h] unfolding Ready

theorem seen (h : Ready a z) (hc : z.c ≤ 0.24085) : z ∈ Track.seen := by
  refine ⟨?_,?_,join ?_ ?_,?_⟩ <;> try rw [size_k]
  all_goals wsolve va [h,hc] unfolding Ready

end Ready

variable {δ : K} {q : Rolls K}

def InView (a : Wave) (q : Rolls K) : Prop :=
  q.1.1.c ∈ Icc 0.0945 0.24085 ∧ q.2 ∈ Icc 0.7 1.3 ∧
  q.1.1.v = 0 ∧ size q.1.2 ≤ a.d 650

structure Encodes (a : Wave) (z : TS K) (q : Rolls K) : Prop where
  view : InView a q
  read : track q = z

section
variable (va : a.Valid)
include va

theorem InView.belt (h : InView a q) : q ∈ Track.belt := by
  wsolve va [h] unfolding InView

theorem InView.bench (h : InView a q) : q.1 ∈ Engine.bench a.core :=
  ⟨va.mem_core (by wsolve _ [h.1]),_,by wsolve va [h.2.2.2],mem_disc_self⟩

theorem Encodes.c (h : Encodes a z q) : z.c = q.1.1.c :=
  h.read ▸ TrackTheory.laws.c q (h.view.belt va)

theorem Ready.sectionView (h : Ready a z) (hc : z.c ≤ 0.24085) (δ : K) :
    InView a (retrace δ z) := by
  refine ⟨⟨h.2.2.1,hc⟩,h.1,rfl,join ?_ ?_⟩ <;>
    rw [size_k] <;> wsolve va [h] unfolding Ready, retrace

theorem Ready.sectionEncodes (h : Ready a z) (hc : z.c ≤ 0.24085) (hp : z ∈ Track.patch δ) :
    Encodes a z (retrace δ z) :=
  ⟨h.sectionView va hc _, TrackTheory.laws.right δ z hp _ mem_disc_self⟩

end

namespace Task
open scoped ZoomCalc.ZMove

variable (s : Task a)

/-! ## Perturbed cylinder variables -/

theorem gear : Gear (fee a) (a.d 640) a.core s.C :=
  Console.gears s.va (mist a) (by wsolve s.va) s.book.toClear

/-- Mixed variables, from target cylinder coordinates. -/
def mid (q : Rolls K) : Cylinder K := s.C.back q.1

/-- Source variables, including scaled action. -/
def src (q : Rolls K) : Rolls K :=
  (s.C.source (s.mid q),q.2 * s.C.scale (s.mid q))

/-- Primitive correction at unit action. -/
def per : Cylinder K → K := fun m => s.C.diff m Label.dt

/-- Source polar variables and primitive correction. -/
def convert (q : Rolls K) : TS K × K := (track (s.src q),q.2 * s.per (s.mid q))

theorem midBench (h : InView a q) : s.mid q ∈ bench a.core :=
  let g := h.bench s.va
  ⟨g.1,g.2⟩

theorem midOut (h : InView a q) : s.C.out (s.mid q) = q.1 :=
  s.gear.out_back _ (h.bench s.va)

theorem srcNear (h : InView a q) : size (s.src q - q) ≤ a.d 635 := by
  refine join (sum_err (s.gear.source_near _ (s.midBench h))
    (s.gear.back_near _ (h.bench s.va)) (by wsolve s.va)) ?_
  rw [size_k]
  wsolve s.va [s.gear.scale_near _ (s.midBench h),h.2.1] unfolding src

theorem srcC (h : InView a q) : |(s.src q).1.1.c - q.1.1.c| ≤ a.d 635 :=
  (size_k _).symm.trans_le
    (Console.pair_bound (Console.pair_bound (Console.pair_bound (s.srcNear h)).1).1).1

theorem srcTube (h : InView a q) : (s.src q).1 ∈ a.tube :=
  ⟨_, by wsolve s.va [h.1,s.srcC h], Console.add_error h.2.2.2
     (Console.pair_bound (Console.pair_bound (s.srcNear h)).1).2 (by wsolve s.va),
    mem_disc_self⟩

theorem action (h : InView a q) : (s.src q).2 ∈ Icc 0.1 10 := by
  have d := (Console.pair_bound (s.srcNear h)).2
  rw [size_k] at d
  wsolve s.va [h.2.1,d]

theorem belt_of_tube (va : a.Valid) (h : q.1 ∈ a.tube) (hi : q.2 ∈ Icc 0.1 10) :
    q ∈ Track.belt := by
  wsolve va [va.tube_mem h,hi]

theorem track_tube (va : a.Valid) (h : q.1 ∈ a.tube) (hi : q.2 ∈ Icc 0.1 10) :
    track q ∈ a.p.tube := by
  have b := belt_of_tube va h hi
  obtain ⟨c,lat,_,i⟩ := TrackTheory.laws.image b
  refine ⟨by wsolve _ [i], c.1, by wsolve _ [lat], ?_⟩
  obtain ⟨r,m⟩ := Console.pair_bound (va.tube_mem h).2
  rw [size_k] at r m
  rw [TrackTheory.laws.I _ b]
  wsolve va [r,m,hi] unfolding track,TS.dial,TS.of

theorem srcBelt (h : InView a q) : s.src q ∈ Track.belt :=
  belt_of_tube s.va (s.srcTube h) (s.action h)

/-! ## Descent to polar variables

Different encodings of the same point differ by a deck shift.
Such shifts preserve all corrections, so we can descend.
-/

theorem deck {p} (hq : Encodes a z q) (hp : Encodes a z p) :
    s.convert q = s.convert p := by
  obtain ⟨i,n,c,t,e,r⟩ := TrackTheory.laws.fibers q p
    (hq.view.belt s.va) (hp.view.belt s.va) (hq.read.trans hp.read.symm)
  let k := q.1.1 - p.1.1
  have kc : k.c = 0 := sub_eq_zero.mpr c
  have kt : k.t = 0 := sub_eq_zero.mpr t
  have kv : k.v = 0 := sub_eq_zero.mpr (hq.view.2.2.1.trans hp.view.2.2.1.symm)
  have ke : k.ψ = k.θ := e
  have lk : a.Loop k := ⟨kc,r,by rw [ke]; exact r,by rw [kv,kt]; exact .zero⟩
  let m := s.mid p
  have mb := s.midBench hp.view
  obtain ⟨scale,src,dest,diff⟩ := s.C.shift m k kc (fun _ hy =>
    (s.book.loop _ (buffer a mb.1 hy) k lk).1)

  have read : s.C.out (m.1+k,m.2) = q.1 := by
    have f : s.C.dest m = p.1.1 := congrArg Prod.fst (s.midOut hp.view)
    exact Prod.ext (dest.trans (by rw [f]; exact add_sub_cancel ..)) n.symm
  have back : s.mid q = (m.1+k,m.2) := by
    rw [mid,←read]
    exact s.gear.back_out _ ⟨Console.slab_shift mb.1 kc,mb.2⟩

  unfold convert Task.src per
  rw [back,i,scale,src,diff]
  refine Prod.ext ?_ rfl
  let x := (s.C.source m).1
  change track ((x+k,_),_) = track ((x,_),_)
  have xc : (x+k).c = x.c := by wsolve _ [kc]
  have xθ : (x+k).θ-x.θ = k.θ := add_sub_cancel_left ..
  have xt : (x+k).t-x.t = 0 := by wsolve _ [kt]
  have xe : (x+k).ψ-x.ψ = k.θ := by wsolve _ [ke]
  rw [TrackTheory.laws.deck _ _ _ _ xc (by rw [xθ]; exact r),xt,xe,xθ,sub_self]
  have vz : (vec3 0 0 0 : KV 3) = 0 := by funext j; fin_cases j <;> rfl
  simp [Lens.send, vz]

  rfl

/-- In the upper collar the mixed gauge is identically zero. -/
theorem collar (h : Encodes a z q) (hc : 0.24072 ≤ z.c) : s.convert q = (z,0) := by
  let m := s.mid q
  have hi : 0.24072 ≤ m.1.c := (h.c s.va) ▸ hc
  obtain ⟨sc,src,dest,diff⟩ := Gauge.shift' s.C 0 m 0 rfl
    (b := fee a) (fun y hy => (s.top y (buffer a (s.midBench h.view).1 hy)
      (by wsolve s.va [hi,Ready.motion s.va (mem_disc.mp hy).fst])).1.symm)
  rw [Gauge.zero_scale] at sc
  rw [Gauge.zero_source,add_zero,add_zero] at src
  rw [Gauge.zero_dest,add_zero,add_zero] at dest
  have f : m = q.1 := by
    calc
      _ = s.C.out m := Prod.ext dest rfl
      _ = _ := s.midOut h.view
  unfold convert Task.src per
  change (track (s.C.source m,q.2 * s.C.scale m), q.2 * s.C.diff m _) = _
  change m = s.C.source m at src
  rw [← src,← sc,← diff,Gauge.zero_diff,mul_one,mul_zero]
  rw [f]; exact Prod.ext h.read rfl

open Classical in
def go (z : TS K) : TS K × K :=
  if h : ∃ q, Encodes a z q then s.convert h.choose else (z,0)

def before (z : TS K) := (s.go z).1

theorem go_convert (h : Encodes a z q) : s.go z = s.convert q := by
  unfold go
  rw [dite_eq_left (show ∃ q, Encodes a z q from ⟨_,h⟩)]
  exact s.deck (Exists.choose_spec _) h

theorem go_cap (hc : 0.24072 ≤ z.c) : s.go z = (z,0) := by
  unfold go
  split
  · exact s.collar (Exists.choose_spec _) hc
  · rfl

-- Route through the time label to avoid a costly definitional
-- comparison between whole polar-coordinate outputs.

theorem convert_time (q : Rolls K) : (s.convert q).1.1 = q.1.1.t :=
  Eq.refl _

theorem track_time (q : Rolls K) : q.1.1.t = (track q).1 :=
  Eq.refl _

theorem time : (s.before z).1 = z.1 := by
  unfold before go
  split
  · rename_i h
    exact (s.convert_time _).trans ((track_time _).trans
      (congrArg Prod.fst h.choose_spec.read))
  · rfl

theorem through (h : Ready a z) : s.before z ∈ a.p.tube := by
  unfold before go
  split
  · rename_i he
    exact track_tube s.va (s.srcTube he.choose_spec.view) (s.action he.choose_spec.view)
  · exact h.tube s.va

theorem near : size (s.before z - z) ≤ a.d 630 ∧ |(s.before z).c-z.c| ≤ a.d 630 := by
  unfold before go
  split
  · rename_i hh
    let q := hh.choose
    have h : Encodes a z q := hh.choose_spec
    have b := s.srcBelt h.view
    change size (track (s.src q)-z) ≤ _ ∧ |(track (s.src q)).c-z.c| ≤ _
    refine ⟨?_,?_⟩
    · calc
        _ = size (track (s.src q) - track q) := by rw [h.read]
        _ ≤ _ := (TrackTheory.laws.lip _ _ b (h.view.belt s.va)).trans
          (by wsolve s.va [s.srcNear h.view])
    · rw [TrackTheory.laws.c _ b,h.c s.va]
      exact (s.srcC h.view).trans (by wsolve s.va)
  · simp [size_zero]
    wsolve s.va

/-! ## Regularity of the converter -/

variable [TransferTheory] [FilterTheory]
variable {m : Cylinder K}

theorem dtPaid : Paid (fee a) (slab a.core) (fun x => difZ s.C x Label.dt) :=
  s.book.paid.dif (buffer a).iso _

theorem perLift : LiftsOn s.per (bench a.core) := by
  have f : MapsTo Prod.fst (bench a.core) (slab a.core) := fun _ h => h.1
  have c := s.book.paid.lifts.comp (.fst .id) f
  have d := s.dtPaid.lifts.comp (.fst .id) f
  exact (d.fst.add (d.snd.fst.mul ((LiftsOn.id.snd.fst).sub c.snd.snd))).add
    (d.snd.snd.mul LiftsOn.id.snd.snd)

theorem perHol (h : m ∈ bench a.core) : Hol s.per (disc (fee a) m) := by
  have f : MapsTo Prod.fst (disc (fee a) m) (disc (fee a) m.1) :=
    fun _ hm => mem_disc.mpr (mem_disc.mp hm).fst
  have c := (s.book.paid.hol (buffer a) h.1).comp (.fst .id) f
  have d := (s.dtPaid.hol (buffer a) h.1).comp (.fst .id) f
  exact (d.fst.add (d.snd.fst.mul ((Hol.id.snd.fst).sub c.snd.snd))).add
    (d.snd.snd.mul Hol.id.snd.snd)

theorem convertLift : LiftsOn s.convert {q | InView a q} := by
  have mm : MapsTo s.mid {q | InView a q} (bench a.core) := fun _ => s.midBench
  have ml : LiftsOn s.mid {q | InView a q} :=
    s.gear.back.lifts.comp (.fst .id) (fun _ h => InView.bench s.va h)
  have sl : LiftsOn s.src {q | InView a q} :=
    (s.gear.source.lifts.comp ml mm).pair (LiftsOn.id.snd.mul (s.gear.scale.lifts.comp ml mm))
  exact (TrackTheory.laws.lifts.comp sl (fun _ => s.srcBelt)).pair
    (LiftsOn.id.snd.mul (s.perLift.comp ml mm))

theorem sourceMaps (h : m ∈ bench a.core) :
    MapsTo s.C.source (disc (fee a) m) (disc (fee a) (s.C.source m)) :=
  disc_image s.gear.width s.gear.source
    (fun _ hm v hv => Console.add_error hv (s.gear.dsource _ hm v) (by wsolve s.va [hv])) h

theorem midMaps (h : InView a q) :
    MapsTo s.mid (disc (fee a) q) (disc (fee a) (s.mid q)) := fun _ hp =>
  disc_image s.gear.width s.gear.back
    (fun _ hm v hv => Console.add_error hv (s.gear.dback _ hm v) (by wsolve s.va [hv]))
    (h.bench s.va) (mem_disc.mpr (mem_disc.mp hp).fst)

theorem srcMaps (h : InView a q) :
    MapsTo s.src (disc (fee a) q) (disc (fee a) (s.src q)) := by
  intro p hp
  have b := s.midBench h
  have d := s.midMaps h hp
  have hd := mem_disc.mp (disc_image s.gear.width s.gear.scale
    (fun _ hm v hv => by rw [size_k]; exact (s.gear.dscale _ hm v).trans (by wsolve s.va [hv])) b d)
  refine mem_disc.mpr ((mem_disc.mp (s.sourceMaps b d)).pair ?_)
  change High _ (p.2*s.C.scale (s.mid p)-q.2*s.C.scale (s.mid q))
  have c : |s.C.scale (s.mid p)| ≤ 2 := by
    wsolve s.va [s.gear.scale_near _ (s.gear.width b d)]
  have cp : Price 0 (s.C.scale (s.mid p)) := by kgrow [c]
  have qq : Price 0 q.2 := by kgrow [h.2.1.1,h.2.1.2]
  rw [← sub_add_sub_cancel _ (q.2 * s.C.scale (s.mid p)),← sub_mul,← mul_sub,mul_comm (p.2-_)]
  simpa only [zero_add] using! (cp.mul_high (mem_disc.mp hp).snd).add (qq.mul_high hd)

theorem midHol (h : InView a q) : Hol s.mid (disc (fee a) q) :=
  (s.gear.back.hol s.gear.width (h.bench s.va)).comp (.fst .id)
    (fun _ hd => mem_disc.mpr (mem_disc.mp hd).fst)

theorem srcHol (h : InView a q) : Hol s.src (disc (fee a) q) :=
  let b := s.midBench h
  let sh := s.gear.source.hol s.gear.width b
  let ch := s.gear.scale.hol s.gear.width b
  (sh.comp (s.midHol h) (s.midMaps h)).pair
    (Hol.id.snd.mul (ch.comp (s.midHol h) (s.midMaps h)))

theorem convertHol (h : InView a q) : Hol s.convert (disc (fee a) q) :=
  ((TrackTheory.laws.hol _ (s.srcBelt h)).comp (s.srcHol h)
    (fun _ hd => disc_anti (fee_pos a) (s.srcMaps h hd))).pair
    (Hol.id.snd.mul ((s.perHol (s.midBench h)).comp (s.midHol h) (s.midMaps h)))

/-! The descending map computed in any retrace section. -/

structure Chart (a : Wave) (δ : K) (z : TS K) : Prop where
  band : z ∈ memorialBand a.p
  low : z.c ≤ 0.2408
  patch : z ∈ Track.patch δ

theorem casesChart (va : a.Valid) (hz : z ∈ memorialBand a.p) :
    (∃ δ, Chart a δ z) ∨ 0.2408 ≤ z.c := by
  rcases le_total 0.2408 z.c with e|e
  · exact .inr e
  obtain ⟨_,p⟩ := TrackTheory.laws.cover z (Ready.seen va (Ready.here va hz) (by wsolve _ [e]))
  exact .inl ⟨_,hz,e,p⟩

theorem Chart.enc (h : Chart a δ z) (va : a.Valid) {y} (hy : y ∈ disc (fee a) z) :
    Encodes a y (retrace δ y) :=
  let ⟨r,d⟩ := Ready.around va h.band hy
  ⟨r.sectionView va (by wsolve _ [d,h.low]) δ,
    TrackTheory.laws.right δ z h.patch _ (disc_anti (fee_pos a) hy)⟩

theorem Chart.view (h : Chart a δ z) (va : a.Valid) : InView a (retrace δ z) :=
  (h.enc va mem_disc_self).view

theorem Chart.hol (h : Chart a δ z) : Hol (retrace δ) (disc (fee a) z) :=
  (TrackTheory.laws.back_hol δ z h.patch).mono (disc_anti (fee_pos a))

theorem Chart.maps (h : Chart a δ z) :
    MapsTo (retrace δ) (disc (fee a) z) (disc (fee a) (retrace δ z)) :=
  TrackTheory.laws.back_disc δ z h.patch _ (fee_pos a)

theorem capDisc (va : a.Valid) (hz : z ∈ memorialBand a.p) (hc : 0.2408 ≤ z.c)
    {y} (hy : y ∈ disc (fee a) z) : 0.24072 ≤ y.c := by
  wsolve _ [hc,(Ready.around va hz hy).2]

theorem goLift : LiftsOn s.go (memorialBand a.p) := by
  have l : LiftsOn TS.c (memorialBand a.p) :=
    TS.fringe_c.lift.mono (fun _ hz => (Ready.here s.va hz).crown)
  refine LiftsOn.glue₂ (.lt l (.const 0.2408)) (.lt (.const 0.24072) l)
    (fun z _ => by wsolve _) ?_
    ((LiftsOn.id.pair (.const 0)).congr (fun _ hz => (s.go_cap hz.2.le).symm))
  let D := {z ∈ memorialBand a.p | z.c < 0.2408}
  have hd : D ⊆ Track.seen := fun _ hz =>
    Ready.seen s.va (Ready.here s.va hz.1) (by wsolve _ [hz.2])
  let angle := fun i : Fin 4 => (i.val : K) * (K.pi/2)
  refine LiftsOn.glue (fun i z => 0.4 < Track.aim (angle i) z)
    (fun i => .lt (.const _) ((TrackTheory.laws.aim_lifts _).mono hd)) ?_ ?_
  · intro z hz
    obtain ⟨i,p⟩ := TrackTheory.laws.cover z (hd hz)
    exact ⟨i,p.2⟩
  intro i
  have ch : {z ∈ D | 0.4 < Track.aim (angle i) z} ⊆ {z | Chart a (angle i) z} :=
    fun _ hz => ⟨hz.1.1,hz.1.2.le,hd hz.1,hz.2⟩
  exact (s.convertLift.comp ((TrackTheory.laws.back_lifts _).mono (fun _ hz => (ch hz).patch))
    (fun _ hz => (ch hz).view s.va)).congr
    (fun _ hz => (s.go_convert ((ch hz).enc s.va mem_disc_self)).symm)

theorem goHol (hz : z ∈ memorialBand a.p) : Hol s.go (disc (fee a) z) := by
  rcases casesChart s.va hz with ⟨δ,h⟩|hc
  · exact ((s.convertHol (h.view s.va)).comp h.hol h.maps).congr
      (fun _ hy => (s.go_convert (h.enc s.va hy)).symm)
  · exact (Hol.id.pair (.const 0)).congr
      (fun _ hy => (s.go_cap (capDisc s.va hz hc hy)).symm)

theorem before_formula (h : Encodes a z q) : s.before z = track (s.src q) :=
  congrArg Prod.fst (s.go_convert h)

theorem before_cap (hc : 0.24072 ≤ z.c) : s.before z = z :=
  congrArg Prod.fst (s.go_cap hc)

theorem beforeMaps (hz : z ∈ memorialBand a.p) :
    MapsTo s.before (disc (fee a) z) (disc (fee a) (s.before z)) := by
  intro y hy
  rcases casesChart s.va hz with ⟨δ,h⟩|hc
  · have b := h.view s.va
    have e := h.enc s.va hy
    rw [s.before_formula e,s.before_formula (h.enc s.va mem_disc_self)]
    exact sent (by kgrow []) (s.srcMaps b (h.maps hy))
      (TrackTheory.laws.lip _ _ (s.srcBelt e.view) (s.srcBelt b))
  · rwa [s.before_cap (capDisc s.va hz hc hy), s.before_cap (capDisc s.va hz hc mem_disc_self)]

/-! ## Contact through the converter -/

theorem dmid (h : InView a q) (v) :
    HasDifZ s.mid q v (difZ s.mid q v) :=
  HolAt.hasDifZ ⟨_,s.midHol h⟩ _

theorem ddest (h : InView a q) (v) :
    difZ s.C.dest (s.mid q) (difZ s.mid q v) = v.1.1 := by
  have d : HolAt s.C.dest (s.mid q) :=
    (s.gear.out.holAt s.gear.width (s.midBench h)).fst
  apply ((s.dmid h v).comp d).uniq
  apply HasDifZ.id.fst.fst.congr
  filter_upwards [disc_mem_nhdsZ (fee a)] with p hp
  have e := s.gear.out_back _ (s.gear.width (h.bench s.va) (mem_disc.mpr (mem_disc.mp hp).fst))
  exact congrArg Prod.fst e.symm

theorem dsrc (h : InView a q) (v) :
    difZ s.src q v =
      (difZ s.C.source (s.mid q) (difZ s.mid q v),
        v.2 * s.C.scale (s.mid q) + q.2 * difZ s.C.scale (s.mid q) (difZ s.mid q v)) :=
  let ds := (s.dmid h v).comp (s.gear.source.holAt s.gear.width (s.midBench h))
  let dc := (s.dmid h v).comp (s.gear.scale.holAt s.gear.width (s.midBench h))
  (ds.pair (HasDifZ.id.snd.mul dc)).difZ

theorem viaGear (h : InView a q) (v : Rolls K) (hv : v.1.1.v = 0) :
    (track (s.src q)).2.2 ⬝ᵥ (difZ track (s.src q) (difZ s.src q v)).2.1 =
      (track q).2.2 ⬝ᵥ (difZ track q v).2.1 - (s.convert q).2 * v.1.1.t := by
  rw [TrackTheory.laws.contact _ _ (s.srcBelt h), TrackTheory.laws.contact _ _ (h.belt s.va),
    s.dsrc h v]
  let d := s.dmid h v
  have t : (difZ s.mid q v).1.t = v.1.1.t :=
    d.fst.snd.snd.snd.uniq HasDifZ.id.fst.fst.snd.snd.snd
  have vv : (difZ s.mid q v).1.v = 0 :=
    (d.fst.snd.fst.uniq HasDifZ.id.fst.fst.snd.fst).trans hv
  have n : (difZ s.mid q v).2 = v.1.2 :=
    d.snd.uniq HasDifZ.id.fst.snd
  have g := s.gear.contact _ (s.midBench h) (difZ s.mid q v)
  dsimp only at g
  rw [s.ddest h v,n,t,vv,mul_zero,sub_zero] at g
  dsimp only [src]
  rw [mul_assoc,g,mul_sub, ← mul_assoc]

  rfl

theorem Chart.der (h : Chart a δ z) (v) :
    HasDifZ (retrace δ) z v (difZ (retrace δ) z v) :=
  HolAt.hasDifZ ⟨_,h.hol⟩ _

theorem Chart.der_id (h : Chart a δ z) (va : a.Valid) (v) :
    difZ track (retrace δ z) (difZ (retrace δ) z v) = v := by
  apply ((h.der v).comp ⟨_,TrackTheory.laws.hol _ ((h.view va).belt va)⟩).uniq
  apply HasDifZ.id.congr
  filter_upwards [disc_mem_nhdsZ (fee a)] with y hy
  exact (h.enc va hy).read.symm

theorem dbefore (h : Chart a δ z) (v) :
    difZ s.before z v =
      difZ track (s.src (retrace δ z)) (difZ s.src (retrace δ z) (difZ (retrace δ) z v)) := by
  have b := h.view s.va
  have d := ((h.der v).comp ⟨_,s.srcHol b⟩).comp ⟨_,TrackTheory.laws.hol _ (s.srcBelt b)⟩
  apply HasDifZ.difZ
  apply d.congr
  filter_upwards [disc_mem_nhdsZ (fee a)] with y hy
  exact (s.before_formula (h.enc s.va hy)).symm

theorem dbefore_cap (hz : z ∈ memorialBand a.p) (hc : 0.2408 ≤ z.c) (v) :
    difZ s.before z v = v := by
  apply HasDifZ.difZ
  apply HasDifZ.id.congr
  filter_upwards [disc_mem_nhdsZ (fee a)] with y hy
  exact (s.before_cap (capDisc s.va hz hc hy)).symm

theorem pull (hz : z ∈ memorialBand a.p) (v) :
    (s.before z).2.2 ⬝ᵥ (difZ s.before z v).2.1 = z.2.2 ⬝ᵥ v.2.1 - (s.go z).2 * v.1 := by
  rcases casesChart s.va hz with ⟨δ,h⟩|hc
  · have e := h.enc s.va mem_disc_self
    have t : (difZ (retrace δ) z v).1.1.t = v.1 :=
      (h.der v).fst.fst.snd.snd.snd.uniq HasDifZ.id.fst
    have vv : (difZ (retrace δ) z v).1.1.v = 0 :=
      (h.der v).fst.fst.snd.fst.uniq (.const 0)
    rw [s.dbefore h,s.before_formula e,s.viaGear e.view _ vv,
      h.der_id s.va,e.read,s.go_convert e,t]
  · have c := capDisc s.va hz hc mem_disc_self
    rw [s.dbefore_cap hz hc,s.before_cap c,s.go_cap c]
    simp

/-! ## Differential bounds -/

variable {u : Rolls K}

theorem dmidNear (h : InView a q) (hu : size u ≤ 1e20) :
    size (difZ s.mid q u - u.1) ≤ a.d 639 := by
  have b := h.bench s.va
  have e : difZ s.mid q u = difZ s.C.back q.1 u.1 :=
    ((HasDifZ.id (x := q) (v := u)).fst.comp (s.gear.back.holAt s.gear.width b)).difZ
  rw [e]
  exact (s.gear.dback _ b _).trans (by wsolve s.va [(Console.pair_bound hu).1])

theorem dmidBound (h : InView a q) (hu : size u ≤ 1e20) :
    size (difZ s.mid q u) ≤ 1e21 :=
  Console.add_error (Console.pair_bound hu).1 (s.dmidNear h hu) (by wsolve s.va)

theorem dsrcNear (h : InView a q) (hu : size u ≤ 1e20) :
    size (difZ s.src q u - u) ≤ a.d 637 := by
  rw [s.dsrc h]
  have b := s.midBench h
  have r := s.dmidBound h hu
  refine join (sum_err (s.gear.dsource _ b _) (s.dmidNear h hu) (by wsolve s.va [r])) ?_
  have g := (Console.pair_bound hu).2
  rw [size_k] at g ⊢
  wsolve s.va [s.gear.scale_near _ b,s.gear.dscale _ b (difZ s.mid q u),r,h.2.1,g]

theorem dtrackNear (h : InView a q) (hu : size u ≤ 1e20) :
    size (difZ track (s.src q) (difZ s.src q u) - difZ track q u) ≤ a.d 630 := by
  have p := s.srcBelt h
  have r := h.belt s.va
  have k : HolAt track (s.src q) := ⟨_,TrackTheory.laws.hol _ p⟩
  have j : HolAt track q := ⟨_,TrackTheory.laws.hol _ r⟩
  have d := unit k.difZ_dir_smul (fun v => TrackTheory.laws.bound _ v p)
    (by wsolve s.va) (s.dsrcNear h hu)
  rw [k.difZ_dir_sub] at d
  refine sum_err d (unit (f := fun v => difZ track (s.src q) v - difZ track q v)
    ?_ (fun v => TrackTheory.laws.jac _ _ v p r) (by wsolve _) hu)
    (by wsolve s.va [s.srcNear h])
  intro c v
  rw [k.difZ_dir_smul,j.difZ_dir_smul,smul_sub]

theorem dbeforeNear (hz : z ∈ memorialBand a.p) {v} (hv : size v ≤ 1) :
    size (difZ s.before z v - v) ≤ a.d 630 := by
  rcases casesChart s.va hz with ⟨δ,h⟩|hc
  · have d := s.dtrackNear (h.view s.va) (TrackTheory.laws.back_bound _ _ _ h.patch hv)
    rwa [← s.dbefore h,h.der_id s.va] at d
  · rw [s.dbefore_cap hz hc,sub_self,size_zero]
    wsolve s.va

/-! ## Lens and geometry -/

def post (p : K × K) : Label K := (p.2,0,(0,0),p.1)

open Classical in
def correction (p : K × K) : K := if p.2 ≤ 0.24085 then s.r (post p) else 0

def lens : Lens K where
  base z :=
    let u := a.p.lens.base (s.before z)
    (u.1 - (s.go z).2, u.2)
  freq p := a.p.lens.freq p + s.correction p

theorem correction_cap {p} (hc : 0.24072 ≤ p.2) : s.correction p = 0 := by
  unfold correction
  split
  · rename_i e
    exact (s.top _ (s.va.mem_core (by wsolve _ [hc,e] unfolding post))
      (by wsolve _ [hc] unfolding post)).2
  rfl

theorem legacy_fee (va : a.Valid) (c) : a.p.fee c ≤ fee a := by
  unfold Port.fee Port.w Harbor.width
  split <;> eprice [va.ladder]

theorem legacy_base (va : a.Valid) (hz : z ∈ a.p.tube) :
    Hol a.p.lens.base (disc (fee a) z) := by
  refine ((va.optic.worthy.hol z hz).comp (.pair .id (.const (0,0)))
    (fun _ hd => ⟨disc_anti (legacy_fee va _) hd, mem_disc_self, mem_disc_self⟩)).congr ?_
  intro y _
  have vz : (vec3 0 0 0 : KV 3) = 0 := by funext i; fin_cases i <;> rfl
  simp [Lens.send,vz]

theorem holFreq (hz : z ∈ memorialBand a.p) : HolAt s.lens.freq (z.1,z.c) := by
  let p := (z.1,z.c)
  have f : p ∈ a.p.freqDom := by wsolve s.va [hz,(Ready.here s.va hz).crown.c_le]
  have h : Hol a.p.lens.freq (disc (fee a) p) :=
    ((s.va.optic.worthy.freq_hol p f).comp (.pair .id (.const 0))
      (fun _ hd => ⟨disc_anti (legacy_fee s.va _) hd,mem_disc_self⟩)).congr (fun _ _ => by simp)
  suffices b : Hol s.correction (disc (fee a) p) from ⟨_,h.add b⟩
  rcases le_total z.c 0.2408 with hc | hc
  · have b : post p ∈ slab a.core := s.va.mem_core (by wsolve _ [hz,hc] unfolding post)
    have mp : MapsTo post (disc (fee a) p) (disc (fee a) (post p)) := by
      intro t ht
      have d := mem_disc.mp ht
      unfold post
      simp only [mem_disc,Prod.mk_sub_mk,sub_self]
      exact d.snd.pair (High.zero.pair (High.zero.pair d.fst))
    refine ((s.book.rent.hol (buffer a) b).comp (by unfold post; zmove) mp).congr ?_
    intro t ht
    rw [correction,ite_eq_left (by wsolve s.va [hc,Ready.motion s.va (mem_disc.mp ht).snd])]
  · exact (Hol.const 0).congr (fun t ht => (s.correction_cap
      (by wsolve s.va [hc,Ready.motion s.va (mem_disc.mp ht).snd])).symm)

theorem map (hz : z ∈ memorialBand a.p) : s.before z ∈ a.p.tube :=
  s.through (Ready.here s.va hz)

theorem lift : LiftsOn s.lens.base (memorialBand a.p) :=
  let b := s.va.optic.worthy.lifts.comp s.goLift.fst (fun _ => s.map)
  (b.fst.sub s.goLift.snd).pair b.snd

theorem hol (hz : z ∈ memorialBand a.p) : Hol s.lens.base (disc (fee a) z) :=
  let b := (legacy_base s.va (s.map hz)).comp (s.goHol hz).fst (s.beforeMaps hz)
  (b.fst.sub (s.goHol hz).snd).pair b.snd

theorem contact (hz : z ∈ memorialBand a.p) : s.lens.Contact z := by
  intro v
  have m := s.map hz
  have d : HasDifZ s.before z v (difZ s.before z v) :=
    HolAt.hasDifZ ⟨_,(s.goHol hz).fst⟩ _
  have t : (difZ s.before z v).1 = v.1 :=
    d.fst.uniq (HasDifZ.id.fst.congr (Eventually.of_forall (fun _ => s.time.symm)))
  have x : difZ s.lens.x z v = difZ a.p.lens.x (s.before z) (difZ s.before z v) :=
    (d.comp ⟨_,(legacy_base s.va m).snd.fst⟩).difZ
  rw [x]
  change a.p.lens.mom (s.before z) ⬝ᵥ _ =
    _ + (a.p.lens.sigma (s.before z) - (s.go z).2) * v.1
  rw [s.va.optic.worthy.contact _ m,s.pull hz,t]
  ring

theorem point : lensPoint s.lens z =
    s.before z + (0,(a.p.lens.shift (s.before z)).2) := by
  apply Prod.ext
  · exact ((s.time (z := z)).symm.trans (add_zero _).symm)
  · exact (add_sub_cancel ..).symm

theorem close (hz : z ∈ memorialBand a.p) :
    size (lensPoint s.lens z - z) ≤ a.d 255 := by
  refine sum_err (r := a.d 370) ?_ s.near.1 (by wsolve s.va)
  rw [s.point,add_sub_cancel_left]
  exact join (by simpa only [size_zero] using (s.va.dp 370).pos.le)
    (Console.pair_bound (s.va.optic.worthy.close _ (s.map hz))).2

theorem closeDif (hz : z ∈ memorialBand a.p) (v) (hv : size v ≤ 1) :
    size (difZ (lensPoint s.lens) z v - v) ≤ a.d 255 := by
  have m := s.map hz
  have h : HolAt a.p.lens.shift (s.before z) :=
    ⟨_,(legacy_base s.va m).sub (.pair (.const _) (.snd .id))⟩
  have d : HasDifZ s.before z v (difZ s.before z v) :=
    HolAt.hasDifZ ⟨_,(s.goHol hz).fst⟩ _
  rw [((d.add ((HasDifZ.const 0).pair (d.comp h).snd)).congr
    (Eventually.of_forall (fun _ => s.point.symm))).difZ]
  have r := s.dbeforeNear hz hv
  have b : size (difZ s.before z v) ≤ 2 := Console.add_error hv r (by wsolve s.va)
  have k := unit h.difZ_dir_smul (s.va.optic.worthy.close_dif _ m) (by wsolve _) b

  refine sum_err (r := 2*a.d 259) ?_ r (by wsolve s.va)
  rw [add_sub_cancel_left]
  exact join (by dsimp only; rw [size_zero]; wsolve s.va) (Console.pair_bound k).2

theorem radial (hz : z ∈ memorialBand a.p) (hf : z.foot = z) :
    |s.lens.x z 1 - 3 - a.p.s*z.c| + |s.lens.mom z 1| ≤ a.p.s * a.d 254 := by
  have ⟨r,m⟩ := TS.foot_eq.mp hf
  have b := (size_le_iff.mp (s.near (z := z)).1).2
  have er : |(s.before z).2.1 1-z.2.1 1| ≤ a.d 630 :=
    b (.inr (.inl ⟨1,()⟩))
  have em : |(s.before z).2.2 1-z.2.2 1| ≤ a.d 630 :=
    b (.inr (.inr ⟨1,()⟩))
  change |a.p.lens.x (s.before z) 1 - _ - _| + |a.p.lens.mom (s.before z) 1| ≤ _
  wsolve s.va [er,em,r,m,(s.near (z := z)).2,s.va.optic.worthy.radial _ (s.map hz)]

/-! ## The energy error

On a chart at action `I`, passive phase zero, the error is `I` times
the book error at the mixed argument. Indeed we read the plate
energy in legacy variables of source action `I * scale`; by
homogeneity we are just evaluating the cylinder graph.
-/

theorem energy_track (h : q.1 ∈ a.tube) (hi : q.2 ∈ Icc 0.1 10) (v : q.1.1.v = 0) :
    s.P.H (lensPoint a.p.lens (track q)).cart - a.p.lens.sigma (track q) =
      q.2 * a.graph s.H q.1 := by
  have t : a.train q.1 = track (q.1,1) := by
    rw [train,clock,v,shift_zero,add_zero]
  have hm : a.train q.1 ∈ a.p.tube := by
    rw [t]; exact track_tube s.va h (by wsolve _)
  have e : track q = (a.train q.1).rise q.2 := by
    rw [t]
    refine TS.same rfl rfl rfl rfl ?_ ?_ ?_ <;>
      wsolve _ unfolding TS.rise, track, TS.dial, TS.of
  have pos : 0 < q.2 := by wsolve _ [hi]
  have me : (a.train q.1).rise q.2 ∈ a.p.tube := e ▸ track_tube s.va h hi
  have b : a.p.lens.base (track q) = _ :=
    (congrArg _ e).trans (s.va.optic.worthy.hom _ hm _ pos me)

  have l : lensPoint a.p.lens (track q) = (a.polar q.1).rise q.2 := by
    have bb := congrArg Prod.snd b
    exact Prod.ext rfl bb
  have p : (lensPoint a.p.lens (track q)).cart = Plate.zoom q.2 (a.point q.1) := by
    rw [l]
    exact CartTheory.laws.zooms q.2 (a.polar q.1).pt
  have n : (a.point q.1).2 ≠ 0 := ExactPrice.ne_zero (s.band q.1 h)
  rw [p,s.conic n pos, graph,v,s.zero,mul_sub,Lens.sigma,b]

def note : Note := fun x => a.tune x + s.r x

def residual : Graph := fun m => s.C.push (a.graph s.H) m - s.note m.1

theorem point_before : lensPoint s.lens z = lensPoint a.p.lens (s.before z) := by
  apply Prod.ext
  · exact (s.time (z := z)).symm
  · rfl

theorem sigma : s.lens.sigma z = a.p.lens.sigma (s.before z) - (s.go z).2 := rfl

theorem ham (h : Encodes a z q) : s.lens.ham z = q.2 * s.note (s.mid q).1 := by
  let x := (s.mid q).1
  have c : z.c = x.c := h.c s.va
  have t : z.1 = x.t := h.read ▸ rfl
  have v : x.v = 0 := h.view.2.2.1
  have i : z.I = q.2 := h.read ▸ TrackTheory.laws.I _ (h.view.belt s.va)
  have post' : post (x.t,x.c) = x.atAng 0 0 := Prod.ext rfl (Prod.ext v.symm rfl)
  have e : s.lens.freq (x.t,x.c) = s.note x := by
    change a.p.lens.freq _ + s.correction _ = a.p.lens.freq (a.clock x,x.c) + s.r x
    rw [clock,v,shift_zero,add_zero,correction,ite_eq_left (show x.c ≤ _ from h.view.1.2),post',
      s.book.toric x (s.midBench h.view).1]
  rw [Lens.ham,t,c,i,e]

theorem error (h : Encodes a z q) :
    lensError s.P s.lens z = q.2 * s.residual (s.mid q) := by
  have d := s.energy_track (s.srcTube h.view) (s.action h.view) h.view.2.2.1
  rw [lensError,s.point_before,s.sigma,s.ham h,s.before_formula h,s.go_convert h,
    sub_sub_eq_add_sub,add_sub_right_comm,d,residual,Gauge.push]
  dsimp only [convert,per,src]
  ring

theorem errorCap (hc : 0.24072 ≤ z.c) :
    lensError s.P s.lens z = lensError s.P a.p.lens z := by
  rw [lensError,s.point_before,s.sigma,s.before_cap hc,s.go_cap hc]
  have f : s.lens.freq (z.1,z.c) = a.p.lens.freq (z.1,z.c) := by
    dsimp only [lens]
    rw [s.correction_cap hc,add_zero]
  simp only [lensError,Lens.ham,f,sub_zero]

/-! ## Differentiating at the foot -/

variable {x : Label K}

theorem small (hx : x ∈ slab a.core) :
    Price a.E (s.residual (x,0)) := (s.book.jet x hx).fst

theorem holNote (hx : x ∈ slab a.core) : Hol s.note (disc (fee a) x) :=
  (((Console.tunePaid s.va).weaken (mist a)).hol (buffer a) hx).add
    (s.book.rent.hol (buffer a) hx)

theorem holPush (hx : x ∈ slab a.core) :
    Hol (s.C.push (a.graph s.H)) (disc (fee a) (x,0)) :=
  let h := Console.bench0 hx
  let g := s.offered.paid.hol (a.buffer_tube.weaken (mist a))
    (Console.source_tube s.va s.gear hx hx)
  (s.perHol h).add ((s.gear.scale.hol s.gear.width h).mul
    (g.comp (s.gear.source.hol s.gear.width h) (s.sourceMaps h)))

theorem holRes (hx : x ∈ slab a.core) :
    Hol s.residual (disc (fee a) (x,0)) :=
  (s.holPush hx).sub ((s.holNote hx).comp (.fst .id)
    (fun _ hd => mem_disc.mpr (mem_disc.mp hd).fst))

theorem normal (hx : x ∈ slab a.core) {v : NK} (hv : Price 0 v) :
    Price a.E (difZ s.residual (x,0) (0,v)) := by
  let g := s.C.push (a.graph s.H)
  have p : HolAt g (x,0) := ⟨_,s.holPush hx⟩
  have j : Price a.E (Graph.slope g (x,0) - 0) := (s.book.jet x hx).snd
  rw [sub_zero] at j
  have n := (HasDifZ.id (x := (x,(0:NK))) (v := (0,v))).fst.comp (g := s.note) ⟨_,s.holNote hx⟩
  have d : difZ s.residual (x,0) (0,v) = _ := ((p.hasDifZ _).sub n).difZ
  dsimp only at d
  rw [d, difZ_dir_zero, sub_zero]
  rw [show (0,v) = v.1 • Cylinder.du + v.2 • Cylinder.dp by
      simp [Cylinder.du,Cylinder.dp,Prod.smul_mk],
    p.difZ_dir_add,p.difZ_dir_smul,p.difZ_dir_smul]
  unfold Graph.slope at j
  simpa only [zero_add] using! (hv.fst.smul j.fst).add (hv.snd.smul j.snd)

theorem jetPrice (hx : x ∈ slab a.core) {v : Cylinder K} (hv : Price 0 v) :
    Price (a.E/16) (difZ s.residual (x,0) v) := by
  have p : HolAt s.residual (x,0) := ⟨_,s.holRes hx⟩
  have r : Hol (fun x => s.residual (x,0)) (disc (fee a) x) :=
    (s.holRes hx).comp (.pair .id (.const 0))
      (fun _ hy => mem_disc.mpr ((mem_disc.mp hy).pair (by rw [sub_self]; exact High.zero)))
  have b := r.price_difZ_disc (fun _ hy => s.small (buffer a hx hy)) mem_disc_self hv.fst
  have d := ((HasDifZ.id (x := x) (v := v.1)).pair (.const (0:NK))).comp p
  rw [d.difZ] at b
  rw [show v = (v.1,0)+(0,v.2) by simp, p.difZ_dir_add]
  exact (b.mono (by eprice [a.y.pos])).add ((s.normal hx hv.snd).mono (by eprice [a.y.pos]))

theorem chartJet (h : Chart a δ z) (hf : z.foot = z) {v} (hv : size v ≤ 1) :
    Price (a.E/16) (difZ (lensError s.P s.lens) z v) := by
  let q := retrace δ z
  let x := (s.mid q).1
  let u := difZ (retrace δ) z v
  have eq : s.mid q = (x,0) := by
    obtain ⟨r,m⟩ := TS.foot_eq.mp hf
    exact Prod.ext rfl (show (z.2.1 1 - 3,z.2.2 1 / z.I) = 0 by rw [r,m,zero_div,sub_self]; rfl)
  have hq : InView a q := h.view s.va
  have hx : x ∈ slab a.core := (s.midBench hq).1
  have p : HolAt s.residual (s.mid q) := by rw [eq]; exact ⟨_,s.holRes hx⟩
  have d := (h.der v).snd.mul (((h.der v).comp ⟨_,s.midHol hq⟩).comp p)
  have jet : difZ (lensError s.P s.lens) z v =
      u.2 * s.residual (s.mid q) + q.2 * difZ s.residual (s.mid q) (difZ s.mid q u) := by
    apply HasDifZ.difZ
    apply d.congr
    filter_upwards [disc_mem_nhdsZ (fee a)] with y hy
    exact (s.error (h.enc s.va hy)).symm
  have b : size u ≤ 1e20 := TrackTheory.laws.back_bound _ _ _ h.patch hv
  have w : Price 0 u := price_size.mp (by kgrow [b,size_nonneg u])

  have w' : Price 0 (difZ s.mid q u) :=
    price_size.mp (by kgrow [s.dmidBound hq b,size_nonneg (difZ s.mid q u)])
  have i : Price 0 q.2 := by kgrow [hq.2.1.1,hq.2.1.2]
  rw [jet,eq]
  exact ((w.snd.mul (s.small hx)).mono (by eprice [a.y.pos])).add
    ((i.mul (s.jetPrice hx w')).mono (by rw [zero_add]))

theorem memorial : Memorial a.p s.P (a.E/16) s.lens where
  lifts := s.lift
  hol := ⟨_,fun _ => s.hol⟩
  freq_hol := fun _ => s.holFreq
  contact := fun _ => s.contact
  close := fun _ => s.close
  close_dif := fun _ => s.closeDif
  radial := fun _ => s.radial
  jet z hz hf v hv := by
    rcases casesChart s.va hz with ⟨δ,h⟩|hc
    · exact s.chartJet h hf hv
    have e : lensError s.P s.lens =ᶠ[nhdsZ z] lensError s.P a.p.lens := by
      filter_upwards [disc_mem_nhdsZ (fee a)] with y hy
      exact s.errorCap (capDisc s.va hz hc hy)
    rw [difZ_congr e]
    exact (s.cap z hz (by wsolve _ [hc]) hf v hv).mono (by eprice [a.y.pos])

end Task

omit [Zoom]

theorem makeMementoTheory [TransferTheory] [FilterTheory] : MementoTheory where
  issue a va P H he hc hn hg C r hb ht hj :=
    ⟨_, Task.memorial (a := a) ⟨va,P,H,he,hc,hn,hg,C,r,hb,ht,hj⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Wave.Memento.makeMementoTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Memento
