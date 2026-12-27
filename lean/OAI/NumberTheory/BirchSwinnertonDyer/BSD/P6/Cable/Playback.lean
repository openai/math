module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Puncture

/-!
# Positive action

Construct static arrows on compressed coordinates via the Laurent
models. The slope estimate comes from a simple threshold calculation.
Also transfer the puncture exact sequence, completing the box.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Log P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}

open P4 Wide Laurent Mechanism

variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]

namespace Oval

variable (D : Station V) (x y : Oval V R)

/-- Positive action formula at a point. -/
abbrev play (f : x.wide ⟶ y.wide) := (x.film D).actY (y.film D) f

lemma play_allows (f : x.wide ⟶ y.wide) {d e : ℕ}
    (hd : 0 < d) (he : y.head ≤ e) (ha : f.Allows (D.low d) (D.low e)) :
    (x.play D y f).Allows d e :=
  Model.actY_allows _ _ (by exact_mod_cast hd)
    (y.H_le_of D he) (fun v hv => by
      simpa only [Station.low, D.diag_mem _ hv, neg_neg, Int.cast_natCast] using ha v)

lemma play_vanish (f : x.wide ⟶ y.wide) {d e : ℕ}
    (hd : 0 < d) (he : y.head ≤ e) (ha : f.Allows (D.low d) (D.low e))
    (r c) (hr : layer ((y.film D).Y.d r) ≤ e) (hc : d < layer ((x.film D).Y.d c)) :
    x.play D y f r c = 0 := by
  apply (x.play_allows D y f hd he ha).eq_zero _ ((y.cutY D he r).mp hr)
  exact le_of_not_gt fun lt =>
    hc.not_ge ((layer_pos_cut hd ((x.film D).Y_nonneg c)).mpr lt)

lemma play_slope (f : x.wide ⟶ y.wide) (k w : ℝ)
    (hk : 0 ≤ k) (hw : 0 ≤ w)
    (ha : ∀ i j : ℝ, 0 ≤ j → k*j + w ≤ i → f.Allows (D.diag (-i)) (D.diag (-j)))
    (r c) (h : k * layer ((y.film D).Y.d r) + (y.head*k + w + 1) <
      layer ((x.film D).Y.d c)) :
    x.play D y f r c = 0 := by
  let u := layer ((y.film D).Y.d r)
  let v := layer ((x.film D).Y.d c)
  change k*u + (y.head*k + w + 1) < (v:ℝ) at h
  have hv : 1 < v := by
    have := (show 0 ≤ k*(u + (y.head:ℝ)) by positivity)
    exact_mod_cast (show 1 < (v:ℝ) by linarith)
  refine x.play_vanish D y f (Nat.sub_pos_of_lt hv)
    (Nat.le_add_left y.head u) (ha _ _ (by positivity) ?_) r c
    (Nat.le_add_right ..) (by change v - 1 < v; omega)
  rw [Nat.cast_sub hv.le, Nat.cast_add, Nat.cast_one]
  linarith

end Oval

namespace Signal

variable {s : Signal V R W} {b : PBase W I} {X Y Z : I → Oval V R}
variable {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ}

omit [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)] in
lemma ReadyMap.off (hf : s.ReadyMap b a f) (i : I) :
    (f i).AllowsOff s.D.S 0 0 :=
  fun _ h => by simpa using hf.out i h

variable (s) (X Y)

abbrev script (f : ∀ i, (X i).wide ⟶ (Y i).wide) :=
  fun i => (X i).play s.D (Y i) (f i)

abbrev reels := fun i => (X i).ropeY s.D

abbrev track (f : ∀ i, (X i).wide ⟶ (Y i).wide) :=
  s.send (s.reels X) (s.reels Y) (s.script X Y f)

variable {s X Y}

lemma clear_script (hx : s.Good b X) (hy : s.Good b Y) (hf : s.ReadyMap b a f) :
    s.Clear b (s.script X Y f) := by
  obtain ⟨τ,t,h⟩ := hf.fee
  refine ⟨hx.film.actY hy.film hf.tame t h, fun i => ?_⟩
  exact (hx.film_point i).actY (hy.film_point i) (hf.support i _ le_rfl)
    ((t.reindex (fun _ => i)).mono (.const ..)) (fun _ => h i)

namespace Ready

variable [CostLinear ℝ C]
variable (hx : s.Ready b X) (hy : s.Ready b Y) (hz : s.Ready b Z)

lemma canPlay (hf : s.ReadyMap b a f) :
    CanSend hx.sturdyY.port hy.sturdyY.port a (s.track X Y f) := by
  obtain ⟨w,bill,nn,h⟩ := hf.book
  refine hx.sturdyY.canSend hy.sturdyY (clear_script hx.toGood hy.toGood hf)
    (((hy.bill.mul (.const _ (Real.exp (-a)))).add bill).add (.const _ 1))
    (fun i => by have := nn i; positivity)
    (fun i => (X i).play_slope s.D (Y i) (f i) _ _ (Real.exp_pos _).le (nn i) (h i))

abbrev play (hf : s.ReadyMap b a f) := (hx.canPlay hy hf).map

lemma play_floor (hf : s.ReadyMap b a f) : (hx.play hy hf).floor = s.track X Y f := by
  unfold play CanSend.map
  rfl

lemma play_static (hf : s.ReadyMap b a f) : (hx.play hy hf).Static := rfl

lemma play_vanish (hf : s.ReadyMap b a f)
    (i : I) (d e : ℕ) (hd : (X i).head ≤ d) (he : (Y i).head ≤ e)
    (ha : (f i).Allows (s.D.low d) (s.D.low e))
    (r c) (hr : (hy.sturdyY.port.l i).d r ≤ e) (hc : d < (hx.sturdyY.port.l i).d c) :
    (hx.play hy hf).floor i r c = 0 := by
  rw [play_floor]
  exact s.post_zero_of ((s.reels X i).label) ((s.reels Y i).label)
    ((X i).play_vanish s.D (Y i) _ ((X i).pos_head.trans_le hd) he ha _ _ hr hc)

lemma play_cut (hf : s.ReadyMap b a f) {d e : PLevel b.u} (hd : hx.head ≤ d) (he : hy.head ≤ e) :
    (hx.plateY hd).Shows (hy.plateY he) ((hx.play hy hf).cut d e)
      (fun i => ((X i).film s.D).Y.incl _ ≫ s.script X Y f i ≫ ((Y i).film s.D).Y.proj _) :=
  hx.sturdyY.plate_cut hy.sturdyY d e _ _
    (fun i => (X i).cutY s.D (hd i)) (fun i => (Y i).cutY s.D (he i))
    _ (f := s.script X Y f) (hx.play_floor hy hf)

variable {a' a'' : ℝ}

lemma play_comp {g : ∀ i, (Y i).wide ⟶ (Z i).wide}
    (hf : s.ReadyMap b a f) (hg : s.ReadyMap b a' g)
    (hk : s.ReadyMap b a'' (fun i => f i ≫ g i)) :
    hx.play hy hf ≫ hy.play hz hg = hx.play hz hk := by
  refine ((hx.play_static hy hf).comp (hy.play_static hz hg)).ext (hx.play_static hz hk) ?_
  rw [PCat.floor_comp, play_floor, play_floor, play_floor]
  refine (s.send_comp (s.reels X) (s.reels Y) (s.reels Z)
    (s.script X Y f) (s.script Y Z g)).symm.trans ?_
  exact congrArg (s.send _ _) (funext fun i =>
    ((X i).film s.D).actY_comp ((Y i).film s.D) ((Z i).film s.D) (f i) (hg.off i))

variable [Nontrivial V]

lemma play_id : hx.play hx hx.idReady = 𝟙 _ := by
  refine (hx.play_static hx hx.idReady).ext PCat.static_id ?_
  rw [play_floor, PCat.floor_id]
  exact congrArg (s.send (s.reels X) (s.reels X)) (funext fun i => ((X i).film s.D).actY_id)

lemma play_add {g : ∀ i, (X i).wide ⟶ (Y i).wide}
    (hf : s.ReadyMap b a f) (hg : s.ReadyMap b a' g)
    (hk : s.ReadyMap b a'' (fun i => f i + g i)) :
    hx.play hy hk = hx.play hy hf + hx.play hy hg := by
  refine (hx.play_static hy hk).ext ((hx.play_static hy hf).add (hx.play_static hy hg)) ?_
  rw [PCat.floor_add, play_floor, play_floor, play_floor]
  unfold track
  refine Eq.trans ?_ (map_add (s.send (s.reels X) (s.reels Y))
    (s.script X Y f) (s.script X Y g))
  exact congrArg (s.send _ _) (funext fun i =>
    ((X i).film s.D).actY_add ((Y i).film s.D) (f i) (g i))

end Ready
end Signal

/-! ## The single-place whistle -/

open DSeq

abbrev Station.key (D : Station V) : D.S := ⟨D.p,D.p_mem⟩

lemma strike (t : ℕ) : -(t:ℝ) = ((-t:ℤ):ℝ) := by simp

namespace Oval

variable (D : Station V) (x y : Oval V R)

/-- The puncture map at the key. -/
def whistle (d t : ℕ) :
    core ((x.wide.band D.p).B (-t) d) ⟶ (x.film D).Y.head d :=
  (x.film D).punctureOut' D.key (-t) d (strike t)

lemma whistle_natural (f : x.wide ⟶ y.wide) (hoff : f.AllowsOff D.S 0 0)
    {d e t u : ℕ} (hd : x.head ≤ d) (he : y.head ≤ e)
    (ha : f.Allows (D.low d) (D.low e))
    (hl : (f.localMap D.p).Allows (-t) (-u)) (hr : (f.localMap D.p).Allows d e) :
    x.whistle D d t ≫ (x.film D).Y.incl _ ≫ x.play D y f ≫ (y.film D).Y.proj _ =
      coreMap ((f.localMap D.p).app hl hr) ≫ y.whistle D e u :=
  (x.film D).punctureOut'_natural (y.film D) D.key f hoff
    (x.play_allows D y f (x.pos_head.trans_le hd) he ha) (y.H_le_of D he)
    (strike t) (strike u) hl hr

end Oval

namespace Signal
variable {s : Signal V R W} {b : PBase W I} {X Y : I → Oval V R}
variable {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ}

abbrev notes (s : Signal V R W) (X : I → Oval V R) {u : I → ℝ} (d t : PLevel u) :=
  fun i => (X i).whistle s.D (d i) (t i)

lemma Good.clear_notes (hx : s.Good b X) (d t : PLevel b.u) :
    s.Clear b (s.notes X d t) where
  tame := hx.film.punctureOut' (fun _ => s.D.key)
    (show Moderate b.u (fun i => ((-t i:ℤ):ℝ)) from
      t.moderate.neg.congr (fun i => strike (t i)))
    (show Moderate b.u (fun i => ((d i:ℤ):ℝ)) from d.moderate)
    (fun i => strike (t i))
  support i := (hx.film_point i).punctureOut' (fun _ => s.D.key)
    (.const ..) (.const _ ((d i:ℤ):ℝ)) (fun _ => strike (t i))

abbrev Good.bandPlate (hx : s.Good b X) (d t : PLevel b.u) :=
  (hx.put_B s.D.p (range d t)).plate

variable {d t e u : PLevel b.u}

lemma Good.shows_onB (hx : s.Good b X) (hy : s.Good b Y) (hf : s.GoodMap b f)
    (hl : ∀ i, ((f i).localMap s.D.p).Allows (range d t |>.l i) (range e u |>.l i))
    (hr : ∀ i, ((f i).localMap s.D.p).Allows (range d t |>.r i) (range e u |>.r i)) :
    (hx.bandPlate d t).Shows (hy.bandPlate e u)
      (hx.onB hy hf s.D.p (range d t) (range e u) hl hr)
      (fun i => coreMap (((f i).localMap s.D.p).app (hl i) (hr i))) :=
  Put.shows _ _ (fun _ => rfl)

variable [CostLinear ℝ C]

@[instance_reducible]
def plus (s : Signal V R W) : PlusBox s where
  piece x := s.reel (x.ropeY s.D)
  cert hx := hx.sturdyY.cert
  route x y f _ := s.post (x.ropeY s.D).label (y.ropeY s.D).label (x.play s.D y f)
  band x d t g := s.post (.single _) ((x.ropeY s.D).cutLabel d _ (x.cutY s.D g.depth))
    (x.whistle s.D d t)
  canSend hx hy _ _ hf := hx.canPlay hy hf
  band_carries hx d t g :=
    (hx.bandPlate d t).carries (hx.plateY (g.head hx)) (hx.clear_notes d t)

lemma Good.shows_band (hx : s.Good b X) (g : s.Gates b X d t) :
    (hx.bandPlate d t).Shows (hx.plateY (g.head hx)) (s.plus.bandTo hx g) (s.notes X d t) :=
  fun _ => rfl

lemma plus_natural (hx : s.Ready b X) (hy : s.Ready b Y)
    (hf : s.ReadyMap b a f) (g : s.Gates b X d t) (g' : s.Gates b Y e u)
    (hl : ∀ i, ((f i).localMap s.D.p).Allows (range d t |>.l i) (range e u |>.l i))
    (hr : ∀ i, ((f i).localMap s.D.p).Allows (range d t |>.r i) (range e u |>.r i))
    (ha : ∀ i, (f i).Allows (s.D.low (d i)) (s.D.low (e i))) :
    s.plus.bandTo hx.toGood g ≫ (s.plus.mapY hx hy hf).cut d e =
      hx.onB hy.toGood hf.toGoodMap s.D.p (range d t) (range e u) hl hr ≫
        s.plus.bandTo hy.toGood g' :=
  ((hx.shows_band g).comp
    (hx.play_cut hy hf (g.head hx.toGood) (g'.head hy.toGood))).eq
    ((hx.shows_onB hy.toGood hf.toGoodMap hl hr).comp (hy.shows_band g'))
    (fun i => (X i).whistle_natural s.D (Y i) (f i) (hf.off i)
      (g.valid i).depth (g'.valid i).depth (ha i) (hl i) (hr i))

omit [CostLinear ℝ C] in
lemma Good.shows_read (hx : s.Good b X) (g : s.Gates b X d t) :
    (hx.put_E g.p).plate.Shows (hx.bandPlate d t) (hx.readP g)
      (fun i => coreMap ((X i).wide.read s.D.p (d i) (g.p.high i) (g.p_val i).le)) :=
  Put.shows _ _ (fun _ => rfl)

end Signal

namespace Station.Gate

variable {D : Station V} {x : Oval V R} {d t : ℕ}

lemma puncture (g : D.Gate x d t) :
    (x.film D).Puncture (D.pole d t {false}) D.key (-t) d where
  depth := x.H_le_of D g.depth
  le := by omega
  high := g.single false
  edge := by change _ = -D.pole d t {false} D.p; simp
  others w hw := by
    have ne : (w:V) ≠ D.p := fun h => hw (Subtype.ext h)
    rw [Station.pole_false, update_of_ne _ _ ne, Station.low,
      D.diag_mem _ w.2, neg_neg, Int.cast_natCast]
  closed h := D.pole_out d t _ h

end Station.Gate

namespace Signal
variable {s : Signal V R W} {b : PBase W I} {X : I → Oval V R}
  {d t : PLevel b.u}

lemma Good.splits_plus [CostLinear ℝ C] (hx : s.Good b X) (g : s.Gates b X d t) :
    Splits (hx.readP g) (s.plus.bandTo hx g) := by
  let E := fun i => (g.valid i).puncture
  let k i := (-(t i):ℤ)
  let U := fun i => ((X i).film s.D).punctureSplit' (X i).frame (E i) (strike (t i))
  have hk : Moderate b.u fun i => (k i : ℝ) :=
    t.moderate.neg.congr (fun i => strike (t i))
  have h := hx.film.punctureSplit' hx.tame g.p.small hk
    (show Moderate b.u (fun i => ((d i:ℤ):ℝ)) from d.moderate) E
    (fun i => strike (t i))
  have p i := (hx.film_point i).punctureSplit' (hx.point i)
    (.const _ _ (g.p i)) (.const ..) (.const _ ((d i:ℤ):ℝ))
    (fun _ => E i) (fun _ => strike (t i))
  exact (hx.shows_read g).splits (hx.shows_band g) U
    ⟨h.r, fun i => (p i).r⟩ ⟨h.s, fun i => (p i).s⟩

variable [CostLinear ℝ C] [Nontrivial V]

lemma plus_valid (s : Signal V R W) (b : PBase W I) : s.plus.RulesHere b where
  id hx := hx.play_id
  add hx hy _ _ _ _ _ hf hg hk := hx.play_add hy hf hg hk
  comp hx hy hz _ _ _ _ _ hf hg hk := hx.play_comp hy hz hf hg hk
  vanishes hx hy _ _ hf := hx.play_vanish hy hf
  splits hx _ _ g := hx.splits_plus g
  natural hx hy _ _ hf _ _ _ _ := plus_natural hx hy hf

@[instance_reducible]
def studio (s : Signal V R W) : Box s where
  minus := s.minus
  plus := s.plus
  minus_valid := s.minus_valid
  plus_valid := s.plus_valid

end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
