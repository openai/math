module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Keel.Keel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Canvas.Loom

/-!
# Make a sail from unimodal windows
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real Filter
open Rig
namespace Canvas

open scoped Topology

def Loom.window {r} (F : Loom r) (a : Size r) (x y : ℝ) (le : y-x ≤ r) : Window :=
  ((F.crest a).overlap (le_max_right (y-x) 0)
    (max_le le (a.pos.le.trans (a.le.trans a.room)))).choose.shift x

lemma Loom.window_eq {r} (F : Loom r) (a : Size r) {x y : ℝ} (ord : x ≤ y)
    (le : y-x ≤ r) (t) :
    F.window a x y le t = min (F.w a (t-x)) (F.w a (t-y)) := by
  rw [window,Window.shift_apply,((F.crest a).overlap (le_max_right (y-x) 0)
    (max_le le (a.pos.le.trans (a.le.trans a.room)))).choose_spec,max_eq_left (sub_nonneg.mpr ord)]
  rw [show t-x-(y-x) = t-y by ring]

variable {ι G : Type} [Group G] {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}

structure Rack (A : Sample b.Valid) (C : Cloth A.block) (bw : ι → ℝ) where
  r : ℝ
  pos : 0 < r
  F : ι → Loom r
  valid : ∀ i ∈ A.block, (F i).Valid (C.w i) (bw i)
  under : C.Under A.test.val

namespace Rack

variable {A : Sample b.Valid} {C : Cloth A.block} (R : Rack A C bw)

lemma nonempty (hp : C.HasPitch) (large : C.Large bw) (under : C.Under A.test.val) :
    Nonempty (Rack A C bw) := by
  classical
  have : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ A.block, ∃ F : Loom r, F.Valid (C.w i) (bw i) := by
    rw [eventually_all_finset]
    exact fun i hi => Loom.exists_valid _ (hp i hi) (large i hi) C.pos
      (fun t p => by simpa using (C.fits i hi).time t p)
  obtain ⟨r,p,h⟩ := (eventually_mem_nhdsWithin.and this).exists
  choose! F g using h
  exact ⟨⟨r,p,F,g,under⟩⟩

def sail : Sail A where
  room := R.r
  pos := R.pos
  bound := C.radius
  eventually_bounded B := B.eventually_bounded
  window g c d h l i := (R.F i).window ⟨c,g.rim,g.pos,d,h⟩ _ _ (l.step.trans (d.trans h))

variable (f : Pattern R.sail)

def size : Size R.r := ⟨f.collar,f.grid.rim,f.grid.pos,f.rim_le,f.room⟩

lemma formula {l} (ord : l.Ordinary) (i) (t) :
    f.window l i t =
      min ((R.F i).w (R.size f) (t-l.x)) ((R.F i).w (R.size f) (t-l.y)) :=
  (R.F i).window_eq _ ord (l.step.trans f.rim_room) _

lemma point (k i t) : f.window (f.grid.pt k) i t =
    (R.F i).w (R.size f) (t-f.grid.atPt k) := by
  rw [R.formula f (f.grid.ord_pt k)]
  exact min_self _

lemma le {l} (ord : l.Ordinary) {i} (h : i ∈ A.block) (t) :
    f.window l i t ≤ C.w i (t-l.x) :=
  (R.formula f ord _ _).le.trans ((min_le_left ..).trans ((R.valid i h).le _ _))

lemma fits {l} (ord : l.Ordinary) {i} (h : i ∈ A.block) :
    Fits l.x C.radius C.height (f.window l i) where
  time t p := by simpa using (C.fits i h).time _ (p.trans_le (R.le f ord h t))
  height t := (R.le f ord h t).trans ((C.fits i h).height _)

lemma laws : R.sail.Law where
  append _ _ _ a _ sub := Base.Valid.put a.property
    (fun _ hi => A.axes (sub hi)) (fun _ _ => b.palette.const _)
  ov_min f k i t := by
    rw [R.formula f (f.grid.ord_ov k),R.point,R.point]
    rfl
  between f _ _ _ h h' i _ := by
    rw [R.point,R.point,R.point,min_comm]
    exact ((R.F i).crest (R.size f)).1 (sub_le_sub le_rfl (f.grid.mono h'))
      (sub_le_sub le_rfl (f.grid.mono h))
  late f k _ h t p := by
    have l : -C.radius ≤ t - f.grid.atPt k :=
      (abs_le.mp ((R.fits f (f.grid.ord_pt k) h).time t p)).1
    change -C.radius + _ ≤ t
    linarith only [l,f.grid.lo_le k]
  tile f d k x z h := by
    refine R.under d x (z + f.grid.atPt k) (fun i hi => ⟨(h i hi).1,(h i hi).2.trans_le ?_⟩)
    rw [← sub_sub]
    exact R.le f (f.grid.ord_pt k) (d.property.1 hi) _
  nest f g gap i _ _ _ _ _ p near := by
    rw [R.point] at p
    rw [R.point,R.point]
    exact (R.F i).nest (R.size f) (R.size g) gap p near

lemma broad (h : C.Short ℓ) : Keel.Broad R.sail ℓ bw C.radius C.height := by
  intro f l ord i hi
  refine ⟨fun _ _ => rfl,fun _ => ?_,?_,fun _ => R.fits f ord hi⟩
  · change bw i < (f.window l i).mass
    rw [← Window.mass_shift _ (-l.x)]
    have step : |l.y - l.x| ≤ R.r := by
      rw [abs_of_nonneg (sub_nonneg.mpr ord)]
      exact l.step.trans f.rim_room
    refine (R.valid i hi).mass (R.size f) _ step _ fun t => ?_
    rw [Window.shift_apply, R.formula f ord]
    rw [show t - -l.x - l.x = t by ring, show t - -l.x - l.y = t - (l.y-l.x) by ring]
  · obtain ⟨a,b,len,loc⟩ := h i hi
    refine ⟨a+l.x,b+l.x,by simpa,fun _ t p => ?_⟩
    obtain ⟨lo,u⟩ := loc () _ (p.trans_le (R.le f ord hi t))
    exact ⟨le_sub_iff_add_le.mp lo,sub_le_iff_le_add.mp u⟩

end Rack

theorem drift [LinearOrder ι] (A B : Sample b.Valid) (C : Cloth A.block) (hp : C.HasPitch)
    (large : C.Large bw) (short : C.Short ℓ) (under : C.Under A.test.val) :
    ∃ η > 0, ∀ L, ∃ j : Join A B, Drift ℓ bw C.radius C.height η L j := by
  obtain ⟨R⟩ := Rack.nonempty hp large (A:=A) under
  have := R.laws
  obtain ⟨η,p,_,_,d,_⟩ := Keel.route (R.broad short) B 0
  exact ⟨η,p,fun L => ⟨_,d L⟩⟩

end Canvas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
