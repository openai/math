module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Balloon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gimbal

/-!
# Extending the jet row to sections

The endpoint of a packet reading can be evaluated on a local ribbon slot
by imposing the endpoint leg(s) and ending with a native jet row.

Apply this to comparison across switch and coefficient maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open P2

variable {C : Context} {D E G : Backdrop C}

namespace Backdrop


theorem SameOff.link {v} (h : D.SameOff E v) (k : E.SameOff G v) : D.SameOff G v where
  off _ n := (h.off _ n).trans (k.off _ n)
  pin i := by simpa using (k.pin i).add (h.pin i)


theorem extend (D : Backdrop C) {v} (h : Here C v)
    {p : Packet} (e : p.face ⊆ v) {a} (ha : 0 ≤ a) :
    ∃ G, D ≤ G ∧ D.SameOff G v ∧ D.rect + p.pole a = G.rect := by
  let d (i : ℝ) := if i = p.root then Pole.uniform a else 0
  have off i (n : i ∉ v) : D.base i = (D.base + d) i := by
    have ne : i ≠ p.root := fun f => n (f.symm ▸ e p.root_mem)
    simp [d,ne]
  have live : {i | (D.base + d) i ≠ C.R.ref} ⊆ D.foot v := by
    intro i z
    by_cases hv : i ∈ v
    · exact .inl hv
    exact .inr ((off i hv).trans_ne z)
  have g : D.base ≤ D.base + d := le_add_of_nonneg_right (fun i => by
      have z := Pole.uniform_le.mpr ha
      simpa [d] using (ite_nonneg (by simpa using z : 0 ≤ Pole.uniform a) le_rfl
        (p := i = p.root)))
  refine ⟨⟨D.toLens,⟨_,(D.foot_finite v).subset live⟩,live.trans (D.foot_axes h),
    fun i => (D.nonneg i).trans (Pole.width_le_width (g i))⟩,g,⟨off,?_⟩,?_⟩
  · intro i
    change (D.base i + d i - _).IsPin
    rw [add_sub_cancel_left]
    unfold d
    split
    · exact Pole.isPin_uniform _
    · simp
  · have k : p.pole a = LegTwist.rectangle d := by rfl
    rw [k,rect,← map_add]
    rfl

variable (A : Primary)
variable {s t : Scene} {I J : Slab} {p q : Packet} {n : ℕ}

/-- First leg of an arithmetic reading, landing in a normalized slot.
The marker takes it exactly to the reading in the arithmetic step. -/
def spark (D : Backdrop C) (A : Primary) (hs : Here C s.face) (I : Slab) (c a) :
    D.qE A s c a ⟶ D.warm A (.step s I) :=
  D.baton A s I c a ≫ D.temper A (p := .step s I) hs c a

@[reassoc] theorem spark_marker (D : Backdrop C) (A : Primary)
    (hs : Here C s.face) (I) (c) {a} (ha : (D.wide A s c).High a) :
    D.spark A hs I c a ≫ D.marker A (p := .step s I) hs = D.see A s I c ha := by
  rw [spark,Category.assoc,← nozzle_def,baton_nozzle D A _ _ _ ha]


/-- Flare test. We will use u=0 when n exceeds height. -/
def flick (b : D ≤ G) (h : Contact n q p)
    (l : Nat.Primes) (u : Module.Dual ℚ_[l] (A.dR l)) :
    (fwd C l).obj (D.warm A q) ⟶ (fwd C l).obj (G.ground n p) :=
  if le : n ≤ A.height then D.anthem A q l u ≫ (fwd C l).map (plumb b ⟨le,h⟩) else 0


@[reassoc] theorem flick_post {G' : Backdrop C}
    (b : D ≤ G) (h : Contact n q p) (l u)
    (d : G ≤ G') (hp : Here C p.face) :
    flick A b h l u ≫ (fwd C l).map (plumb d (.refl n p)) =
      flick A (b.trans d) h l u := by
  unfold flick
  split
  · rw [Category.assoc,← (fwd C l).map_comp,plumb_plumb _ _ _ _ hp]
  · exact zero_comp ..


variable {A}

theorem flick_mono {G' : Backdrop C}
    (hp : Here C p.face) (d : G ≤ G') (same : G.SameOff G' p.face)
    {B : Primary} {l : Nat.Primes} {r}
    {b : D ≤ G} {k : E ≤ G} {h : Contact n q p} {j : Contact n r p} {u v}
    {T : QA C} {x : T ⟶ D.warm A q} {y : T ⟶ E.warm B r}
    (e : (fwd C l).map x ≫ flick A (b.trans d) h l u =
      (fwd C l).map y ≫ flick B (k.trans d) j l v) :
    (fwd C l).map x ≫ flick A b h l u =
      (fwd C l).map y ≫ flick B k j l v := by
  obtain ⟨w,hw,wh,-⟩ := plumb_rise n d same hp
  have : IsIso (plumb d (.refl n p)) := ⟨⟨w,hw,wh⟩⟩
  rw [← cancel_mono ((fwd C l).map (plumb d (.refl n p))),Category.assoc,
    flick_post _ _ _ _ _ _ hp,e,Category.assoc,flick_post _ _ _ _ _ _ hp]

end Backdrop
end BSD.P4.Rect


namespace BSD.P4.WX.Pose.Lays
open _root_.CategoryTheory CategoryTheory Rect P2 SharedCat

variable {C : Context} {D E G : Backdrop C} {A : Primary}
variable {s t : Scene} {c d : ℝ} {p : Packet} {n : ℕ}

variable {W : WX C} [Subsingleton W.α] {i : W.α} {j : W.Pose}
variable (x : j.Lays (fun _ => D.deed A s c))

variable (i)

abbrev legA (n : ℕ) (I : Slab) :=
  x.legging i n I


omit [Subsingleton W.α] in
theorem legD (I : Slab) (a : W.Cap) :
    W.Deck i D (.step s I) (a i) (x.top a) :=
  x.legging_deck i I a


variable {i}
theorem legR (n : ℕ) (I : Slab) :
    W.station.Restr x.box.ps (x.pants n I) :=
  W.station.restr_of_le (fun e h => ⟨e,List.mem_cons_of_mem _ h,le_rfl⟩)



variable (l : Nat.Primes)
local notation "gg" => Glass.towerPlus C.R l


theorem baton_end (I : Slab)
    (a : W.Cap) (ha : (D.wide A s c).High (a i)) :
    (fwd C l).map (D.baton A s I c (a i)) =
      (x.viaSee gg a ha).send ((x.legA i A.height I).cuff gg (x.legD i I a) A c)
        ((Γmap ((x.legA i A.height I).orderly.drop gg
          (x.legR A.height I) x.valid_word)).app (x.top a)) := by
  let u : W.Box := x.box.toTray.box (x.top a)
  let ps := x.pants A.height I
  have r : u.Refines {u with ps} := (Box.Refines.refl u).cut_right _
  exact ((x.viaSee gg a ha).send_resG _ r).symm.trans
    (congrArg _ ((r.sendsG gg).hom_eq_res_same))


variable {I : Slab} {rs : List (Cut W.T)} {v : W.I}
variable (k : W.Anchor i G n p rs v)
include x k

/-- Spoke slot restricts to final target, which is Ward-ed for the incoming leg. -/
theorem legTo (h : Contact n (.step s I) p) :
    W.station.Restr x.box.ps rs :=
  (x.legR n I).trans ((x.legA i n I).contact k h.spanway)


theorem legWard (h : Contact n (.step s I) p) (hi : I.hi ≤ c) :
    W.Ward rs j.root c :=
  have a := x.legA i n I
  k.holster.ward (a.band_restr.trans (a.contact k h.spanway)) hi


/-- Local calculation of a test after reading.

If `n` is too large, `u` must be zero; the result still holds in this
form, as needed for comparison across coefficients of different
heights. -/
theorem spark_end (b : D ≤ G) (h : Contact n (.step s I) p) (hi : I.hi ≤ c)
    (a : W.Cap) (ha : (D.wide A s c).High (a i)) (nn : 0 ≤ a i) (e : x.top a ≤ k.base)
    (hs : Here C s.face) (u)
    (reach : ¬ n ≤ A.height → u = 0) :
    (fwd C l).map (D.spark A hs I c (a i)) ≫ Backdrop.flick A b h l u =
      x.viaEnd l (k.baseFloor gg k.base_stamp) (x.legWard k h hi) (x.legTo k h) a ha e u := by
  unfold Backdrop.flick
  split
  next le =>
    have α : Spanway A.height (.step s I) n p := ⟨le,h⟩
    rw [Backdrop.spark,(fwd C l).map_comp,Category.assoc,
      (x.legA i A.height I).read_plumb A l k b α (x.legD i I a) nn e hi,
      x.baton_end l I a ha]
    erw [← Box.SeesG.send_comp,before_Gspan,Ward.drop_endRow]
    rfl
  next n =>
    rw [Limits.comp_zero, reach n,viaEnd_zero]


omit [Subsingleton W.α]
theorem reach_base (I : Slab) (a : W.Cap)
    (r : D.rect + (Packet.step s I).pole (a i) ≤ G.rect) :
    x.top a ≤ k.base := by
  apply k.stamp_mono
  rw [k.base_stamp,x.legD i I a]
  exact r


theorem reach_fee {j' : W.Pose} (y : j'.Lays (fun _ => E.deed A t d))
    {w} (f : W.Courier j.root j'.root c d w)
    (I J : Slab) (a : W.Cap)
    (r : D.rect + (Packet.step s I).pole (a i) + (Packet.step t J).pole (w.cost A) ≤ G.rect) :
    x.top a + f.fee A ≤ k.base := by
  apply k.stamp_mono
  rw [k.base_stamp,(W.stamp i).add,x.legD i I a,Courier.fee,stamp_pole,y.root i]
  exact r

end BSD.P4.WX.Pose.Lays

namespace BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory P2
open Filter


variable {C : Context} {D E G : Backdrop C}
variable {s t : Scene} {I J : Slab} {c d : ℝ} {p : Packet} {n : ℕ}
variable {a b : Caps} (A : Primary)


/-- Comparing readings across switch via row tests, before descent.
Use `flick_mono` to be able to pay all fees on the common final slot;
then both readings are calculated by `viaEnd`, already compared. -/
theorem combustion (de : D ≤ E)
    (st : s.uniform ≤ t.uniform) (can : s.uniform.CanSwitch t.uniform c d)
    (ic : I.hi ≤ c) (jd : J.hi ≤ d) (an : 0 ≤ a) (bn : 0 ≤ b)
    (ha : (D.wide A s c).High a) (hb : (E.wide A t d).High b)
    (pay : (D.deed A s c).Pays (E.deed A t d) a b)
    (al : (Ribbon.res C (D.deed A s c) (E.deed A t d)).Allows a b)
    (eg : E ≤ G) (h : Contact n (.step s I) p) (j : Contact n (.step t J) p)
    (hp : Here C p.face) (hs : Here C s.face) (ht : Here C t.face)
    (l u) (reach : ¬ n ≤ A.height → u = 0) :
    (fwd C l).map ((payQ C).map
        ((Ribbon.res C (D.deed A s c) (E.deed A t d)).onE ha hb al) ≫ E.spark A ht J d b) ≫
        flick A eg j l u =
      (fwd C l).map (D.spark A hs I c a) ≫ flick A (de.trans eg) h l u := by

  let z := (s.uniform.connector t.uniform).cost A
  obtain ⟨G₁,g₁,e₁,u₁⟩ := G.extend hp j.face bn
  obtain ⟨G₂,g₂,e₂,u₂⟩ := G₁.extend hp h.face an
  obtain ⟨G₃,g₃,e₃,u₃⟩ := G₂.extend hp j.face (le_sup_left (a := 0) (b := z))
  have rb : E.rect + (Packet.step t J).pole b ≤ G₃.rect :=
    (add_le_add (rect_mono eg) le_rfl).trans
      (u₁.le.trans (rect_mono (g₂.trans g₃)))
  have ra : D.rect + (Packet.step s I).pole a ≤ G₂.rect :=
    (add_le_add (rect_mono ((de.trans eg).trans g₁)) le_rfl).trans u₂.le
  have rf : _ ≤ G₃.rect := (add_le_add ra ((Packet.step t J).pole_mono le_sup_right)).trans u₃.le
  apply flick_mono hp ((g₁.trans g₂).trans g₃) ((e₁.link e₂).link e₃)


  obtain ⟨v,dx,dy,tk⟩ := ((D.foot_block (.step s I) hs).covers.and
    ((E.foot_block (.step t J) ht).covers.and (G₃.foot_block p hp).covers)).exists
  obtain ⟨_,_,k⟩ := tk.anchor n
  obtain ⟨_,x⟩ := dx.lays (D.deed_valid A hs c)
  obtain ⟨_,y⟩ := dy.lays (E.deed_valid A ht d)
  have := k.one
  have f := x.via y v.i st k.light can
  let a' : v.w.Cap := Ctrl.const _ a
  let b' : v.w.Cap := Ctrl.const _ b
  have ex := x.reach_base k I a' (ra.trans (rect_mono g₃))
  have ey := y.reach_base k J b' rb
  have fee := x.reach_fee k y f I J a' rf
  rw [(fwd C l).map_comp,Category.assoc]
  have bg := eg.trans ((g₁.trans g₂).trans g₃)
  exact (congrArg (_ ≫ ·) (y.spark_end l k bg j jd b' hb bn ey ht u reach)).trans
    ((x.res_viaEnd y l (k.baseFloor _ k.base_stamp) f (.primary st de can A) (x.legWard k h ic)
      (y.legWard k j jd) (y.legTo k j) a' b' (fun _ => pay) ha hb al fee ex ey u).trans
      (x.spark_end l k (de.trans bg) h ic a' ha an ex hs u reach).symm)


variable {A} {B : Primary}

theorem fuse (f : A ⟶ B)
    (ic : I.hi ≤ c) (an : 0 ≤ a)
    (ha : (D.wide A s c).High a) (hb : (D.wide B s c).High a)
    (al : (Ribbon.arrow C (D.deed A s c) (D.deed B s c) f.hom.matrix).Allows a a)
    (dg : D ≤ G) (h : Contact n (.step s I) p)
    (hp : Here C p.face) (hs : Here C s.face)
    (l : Nat.Primes) (u : Module.Dual ℚ_[l] (B.dR l)) (reach : ¬ n ≤ B.height → u = 0)
    (reach' : ¬ n ≤ A.height → u.comp (Primary.dRMap l f) = 0) :
    (fwd C l).map ((payQ C).map
        ((Ribbon.arrow C (D.deed A s c) (D.deed B s c) f.hom.matrix).onE ha hb al) ≫
        D.spark B hs I c a) ≫ flick B dg h l u =
      (fwd C l).map (D.spark A hs I c a) ≫ flick A dg h l (u.comp (Primary.dRMap l f)) := by
  obtain ⟨G₁,g,e,r⟩ := G.extend hp h.face an
  apply flick_mono hp g e
  obtain ⟨v,dx,tk⟩ := ((D.ribbon_valid hs).block.covers.and (G₁.foot_block p hp).covers).exists
  obtain ⟨_,_,k⟩ := tk.anchor n
  have := k.one
  obtain ⟨_,z⟩ := dx.lays (D.ribbon_valid hs)
  have x := z.prim k.light A (Bound.Lin.const _ c)
  have y := z.prim k.light B (Bound.Lin.const _ c)
  let a' : v.w.Cap := Ctrl.const _ a
  have ex := x.reach_base k I a' ((add_le_add (rect_mono dg) le_rfl).trans r.le)
  rw [(fwd C l).map_comp,Category.assoc]
  exact (congrArg (_ ≫ ·) (y.spark_end l k (dg.trans g) h ic a' hb an ex hs u reach)).trans
    ((x.amp_viaEnd l (k.baseFloor _ k.base_stamp) k.light y f
      (x.legWard k h ic) (x.legTo k h) a' ha hb al ex u).trans
      (x.spark_end l k (dg.trans g) h ic a' ha an ex hs _ reach').symm)

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
