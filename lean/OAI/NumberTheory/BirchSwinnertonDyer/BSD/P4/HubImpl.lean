module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ForestValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameHue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoreOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence

/-!
# Detecting strictness of captures locally
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Box.CapturesG
open Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {g : Glass C.R} {W V : WX C}
 {x : W.Box} {X : W.α → Dress C} (h : x.CapturesG g X)

lemma pulled_strict {y : V.Box} (s : W.Step V) (e : s.MatchBox x y)
    (k : y.CapturesG g (fun i => X (s.r i))) (c : k.Strict) :
    ((s.pullG g).obj h.vp).RelaxedStrict := by
  refine VP.relaxedStrict_of_copy (h.stepIso s e k.sound.blank).symm c (fun _ => rfl)
    (fun i => ?_)
  have r := congrArg (fun f => VP.Hom.raw f i) (h.stepIso s e k.sound.blank).inv_hom_id
  simp only [VP.Hom.raw_comp,VP.Hom.raw_id,h.step_raw,Category.comp_id] at r
  exact r

/-- Strict after a pull to some realizing box. -/
def TightOn {β : Type} (r : β → W.α) : Prop :=
  ((((W.pullStep r _ .rfl).pullG g).obj h.vp)).RelaxedStrict

lemma strict_cover {κ : Type*} [Finite κ] (A : κ → Set W.α) (hc : ∀ i, ∃ k, i ∈ A k)
    (loc : ∀ k : κ, h.TightOn (@Subtype.val _ (· ∈ A k))) :
    h.Strict := by
  obtain ⟨p,hp⟩ := h.vp.has
  have a (k) := VP.RelaxedStrict.charts (loc k) (h.vp.license_pull hp _ .rfl)
  exact VP.Saturated.concrete h.saturated
    (.test hp (.cover A hc (fun k => (a k).1)) (.cover A hc (fun k => (a k).2)))

lemma strict_fix {κ : Type*} (f : W.α → κ) (hf : (Set.range f).Finite)
    (loc : ∀ (β : Type) (r : β → W.α), ∀ k, (∀ i, f (r i) = k) → h.TightOn r) :
    h.Strict := by
  have := hf.fintype
  exact h.strict_cover (fun k : Set.range f => {i | f i = k.val})
    (fun i => ⟨⟨_,i,rfl⟩,rfl⟩) (fun k => loc _ _ k (fun i => i.property))

end BSD.P4.WX.Box.CapturesG

namespace BSD.P4.WX.Box.Recognizes
open Log _root_.CategoryTheory CategoryTheory P2
variable {C : Context} {W : WX C} {x : W.Box} {A : W.α → TCell} {s : W.α → Set ℝ}

lemma choose_strict (h : x.Recognizes A s) :
    ∃ D, (∀ i, (D i : Dress C).cell = A i) ∧ (∀ i, (D i).support = s i) ∧
      ∃ c : x.Captures D, c.Strict := by
  obtain ⟨v, ⟨r⟩⟩ := RepBy.exists_repBy h.sound.repr
  obtain ⟨y,⟨e⟩,cy⟩ := v.exists_iso_isConcrete
  let u := r.post e.symm
  exact ⟨h.dress u,fun _ => rfl,fun _ => rfl,h.captures u,
    (h.captures u).strict_of_calibrated (h.calibrated u) cy⟩

end BSD.P4.WX.Box.Recognizes

/-!
# Pane band shots

A pebble stands for a single band request at a hub. A shot is a
pose of pebbles in a window: one fixed root axis, controlled family.
A tint is an assignment of gauges at pebbles. Comparing, patching
and universalizing strict tints.
-/

namespace BSD.P4

/-- A valid band request on a star without leaves. -/
structure Pebble (C : Context) where
  X : Ribbon
  valid : X.Valid C
  leaves : X.leaves = ∅
  v : Place ℚ
  k : ℝ
  l : ℝ

namespace Pebble
variable {C : Context} (p : Pebble C)

abbrev cell := (p.X.wireData C).cellB p.v p.k p.l
abbrev axes := p.X.axes C
abbrev coeff := p.X.coeff
abbrev Unary := p.axes = {p.X.star.root}

lemma good : p.cell.Good C p.axes :=
  p.valid.wireData.band ..

/-- Dress for this pebble. -/
structure Wears (D : Dress C) : Prop where
  valid : D.Valid
  cell : D.cell = p.cell
  support : D.support = p.axes

end Pebble

/-- Give each request a dress. -/
abbrev Tints (C : Context) := Pebble C → Dress C

namespace WX

variable {C : Context}

/-- Positioned band requests. -/
structure Shot (W : WX C) where
  X : W.α → Ribbon
  root : W.I
  lays : Pose.Lays (W := W) (.point root) X
  v : W.Plc
  k : W.Depth
  l : W.Depth

namespace Shot
variable {W V : WX C} (s : W.Shot)

abbrev peek (i : W.α) : Pebble C :=
  ⟨s.X i,s.lays.valid i,by rw [← s.lays.leaves i]; simp,s.v i,s.k i,s.l i⟩

abbrev box := s.lays.wireBox.boxB s.v s.k s.l

abbrev Unary := ∀ i, (s.peek i).Unary

lemma addr (i) : s.box.addr i = (s.peek i).cell :=
  s.lays.shows.addrB ..

lemma sound : s.box.Sound := s.lays.valid_layout.band ..

lemma captures {d} (h : ∀ i, (s.peek i).Wears (d i)) : s.box.Captures d :=
  ⟨s.sound,fun i => ⟨s.sound.blank,(h i).valid,
    (h i).support.le.trans (s.lays.axes i),(s.addr i).trans (h i).cell.symm⟩⟩

/-- A strict gauge on this family. -/
def Exact (d : W.α → Dress C) : Prop :=
  ∃ h : ∀ i, (s.peek i).Wears (d i), (s.captures h).Strict

lemma exists_exact (e : ∀ i, W.support i = C.model.spread (s.peek i).axes) :
    ∃ d, s.Exact d := by
  have a : s.box.Recognizes (fun i => (s.peek i).cell) (fun i => (s.peek i).axes) :=
    ⟨s.sound,fun i => (s.peek i).good,s.lays.axes,s.addr,e⟩
  obtain ⟨d,f,g,c,h⟩ := a.choose_strict
  exact ⟨d,fun i => ⟨(c.sees i).valid,f i,g i⟩,h⟩

lemma single : ∃ p, s.box.ps = [p] := by
  exact ⟨_,rfl⟩

lemma eq_box (x : W.Box) (e : ∀ i, x.addr i = (s.peek i).cell) (l : ∃ p, x.ps = [p]) :
    x = s.box := by
  have h (i) := (e i).trans (s.addr i).symm
  refine Box.ext (funext fun i => WW.reaxis_injective (W.k i) (congrArg TCell.w (h i))) ?_
    (stamp_ext fun i => congrArg TCell.d (h i))
  obtain ⟨p,hp⟩ := l
  obtain ⟨q,hq⟩ := s.single
  rw [hp,hq]
  refine congrArg (fun p => [p]) (stamp_cut_ext (p := p) (q := q) fun i => ?_)
  have := congrArg TCell.ps (h i)
  simp only [Box.addr_ps,Tray.stampCuts,hp,hq] at this
  simpa using this

lemma along (t : W.Step V) {s' : V.Shot} (e : ∀ i, s.peek (t.r i) = s'.peek i) :
    t.MatchBox s.box s'.box := by
  rw [← s'.eq_box (t.box s.box)]
  · exact t.match_box s.box
  · intro i
    rw [← (t.match_box s.box).addr,s.addr,e]
  · obtain ⟨p,hp⟩ := s.single
    exact ⟨t.tm.cut p, show s.box.ps.map _ = _ by rw [hp]; rfl⟩

lemma Exact.step {s : W.Shot} {d} (h : s.Exact d)
    (t : W.Step V) {s' : V.Shot} (e : ∀ i, s.peek (t.r i) = s'.peek i) :
    s'.Exact (fun i => d (t.r i)) := by
  obtain ⟨w,c⟩ := h
  exact ⟨fun i => (e i) ▸ w _, (s.captures w).strict_step t (s.along t e) s'.sound.blank c⟩

/-- Reindex without changing the budget. -/
@[instance_reducible] def narrow {β : Type} (r : β → W.α) :
    (W.pull r (W.b.comp r)).Shot where
  X i := s.X (r i)
  root := s.root
  lays := s.lays.pull r _ .rfl
  v := (W.pullStep r _ .rfl).plc s.v
  k := (W.pullStep r _ .rfl).ctrl s.k
  l := (W.pullStep r _ .rfl).ctrl s.l

@[simp] lemma peek_narrow {β : Type} (r : β → W.α) (i) :
    (s.narrow r).peek i = s.peek (r i) := rfl

lemma exact_fix {κ : Type*} (f : W.α → κ) (hf : (Set.range f).Finite) {d}
    (loc : ∀ (β : Type) (r : β → W.α), ∀ k, (∀ i, f (r i) = k) →
      (s.narrow r).Exact (fun i => d (r i))) :
    s.Exact d := by
  have w (i) : (s.peek i).Wears (d i) :=
    (loc Unit (fun _ => i) (f i) (fun _ => rfl)).choose ()
  refine ⟨w, (s.captures w).strict_fix f hf (fun β r k e => ?_)⟩
  obtain ⟨w',c⟩ := loc β r k e
  exact (s.captures w).pulled_strict (W.pullStep r _ .rfl)
    (s.along _ (fun _ => rfl)) ((s.narrow r).captures w') c

end Shot
end WX
end BSD.P4

/-!
# Solo shots

Unary pebble families in their own window. It's permissible to
widen both axis count and support via a step.
-/

namespace BSD.P4.Pebble
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {α : Type}

/-- Controlled unary family. -/
structure Solo (b : Budget α) (p : α → Pebble C) : Prop where
  unary : ∀ i, (p i).Unary
  light : b.Light ∨ ∀ i, (p i).coeff.length = 0
  geo : Ribbon.Geo b.u (fun i => (p i).X)
  v : ExpLin b.u (fun i => (p i).v.sizeR)
  k : ExpLin b.u (fun i => (p i).k)
  l : ExpLin b.u (fun i => (p i).l)

@[instance_reducible] def single (p : Pebble C) : Unit ↪ ℝ :=
  ⟨fun _ => p.X.star.root, fun _ _ _ => Subsingleton.elim ..⟩

@[instance_reducible] def window (b : Budget α) (p : α → Pebble C) : WX C where
  α := α
  I := Unit
  b := b
  B i := C.model.block (p i).single
  allows i := C.model.allows_block (fun _ => (p i).valid.subset ((p i).X.root_live _))

lemma range_window (b : Budget α) (p : α → Pebble C) (i : α) :
    (window b p).range i = {(p i).X.star.root} :=
  haveI : Nonempty (window b p).I := ⟨()⟩
  Set.range_const

namespace Solo

variable {b : Budget α} {p : α → Pebble C} (h : Solo b p)

include h

lemma axes (i : α) : (p i).axes = (window b p).range i :=
  (h.unary i).trans (range_window ..).symm

/-- Single-axis shot. -/
@[instance_reducible] def shot : (window b p).Shot where
  X i := (p i).X
  root := ()
  lays := ⟨.make h.geo (fun i => (p i).valid) h.light (fun i => (h.axes i).le),
    fun _ => rfl,fun i => by simp [(p i).leaves]⟩
  v := ⟨_,h.v⟩
  k := ⟨_,h.k⟩
  l := ⟨_,h.l⟩

@[simp] lemma peek (i : α) : h.shot.peek i = p i := rfl

lemma exists_exact : ∃ d, h.shot.Exact d :=
  h.shot.exists_exact fun i => congrArg C.model.spread (h.axes i).symm

lemma apply {d} (hd : h.shot.Exact d)
    {W : WX C} (s : W.Shot) (r : W.α → α) (le : (b.comp r).LinLe W.b)
    (eq : ∀ i, p (r i) = s.peek i) :
    s.Exact (fun i => d (r i)) := by
  let e : Unit ↪ W.I := ⟨fun _ => s.root, fun _ _ _ => Subsingleton.elim ..⟩
  have sub (i) : ((window b p).B (r i)).Sub e (W.B i) := by
    refine ⟨W.spread_subset i (s := (window b p).range (r i)) ?_, fun _ => ?_⟩
    · rw [← h.axes,eq]
      exact s.lays.axes i
    · change W.k i s.root = _
      exact (s.lays.root i).trans (congrArg (fun x => x.X.star.root) (eq i).symm)
  let t : (window b p).Step W := ⟨r,e,sub,le⟩
  exact hd.step t eq

end Solo
end BSD.P4.Pebble

/-!
# Fixing the unary non-scalar gauges

If possible we select simultaneously strict gauges for the unary
band requests with coefficient other than the unit. The proof that
it is possible can come later.
-/

namespace BSD.P4
open Log

namespace Pebble

variable {C : Context}

/-- The pebble as a singleton shot. -/
lemma solo_point (p : Pebble C) (h : p.Unary) :
    Solo (.basic (0 : Unit → ℝ)) (fun _ => p) :=
  ⟨fun _ => h,.inl (Budget.light_basic _), .const _ p.valid,
    .const .., .const .., .const ..⟩

end Pebble

namespace Tints

variable {C : Context}

/-- Strictness on unary requests with word different from 1. -/
def Sharp (d : Tints C) : Prop :=
  ∀ {W : WX C} (s : W.Shot), s.Unary → (∀ i, (s.X i).coeff ≠ 1) →
    s.Exact (fun i => d (s.peek i))

lemma Sharp.wears {d : Tints C} (h : Sharp d) {p : Pebble C}
    (hu : p.Unary) (n : p.coeff ≠ 1) : p.Wears (d p) :=
  (h (p.solo_point hu).shot (fun _ => hu) (fun _ => n)).choose ()

open Classical in
def spot (C : Context) : Tints C :=
  if h : ∃ d : Tints C, Sharp d then h.choose else fun p => p.cell.dress C p.axes

lemma spot_wears {p : Pebble C} (hu : p.Unary) (n : p.coeff ≠ 1) :
    p.Wears (spot C p) := by
  unfold spot
  split
  · rename_i h; exact Sharp.wears h.choose_spec hu n
  · exact ⟨p.good.valid,rfl,rfl⟩

lemma sharp_spot_of (h : ∃ d : Tints C, Sharp d) : Sharp (spot C) := by
  rw [spot,dite_eq_left h]
  exact h.choose_spec

end Tints
end BSD.P4

/-!
# Hub gauge choice

For the unit word use `Lit`'s tuned rectangle gauge. For other
words first fix unary gauges (using choice, simultaneously strict
if possible; sharp existence proved separately), then join to
the spectator rectangle. Thus each such band splits into a unary
core and its scalar exterior, and likewise all further splittings
are literal up to relabeling.
-/

namespace BSD.P4

namespace Pebble
variable {C : Context} (p : Pebble C)

abbrev focus := ({p.X.star.root} : Set ℝ)

/-- The root-only unary request. -/
@[instance_reducible] def center : Pebble C :=
  ⟨p.X.crop C p.focus,p.valid.crop _,p.leaves,p.v,p.k,p.l⟩

abbrev edge := p.X.fringe C p.focus

lemma face : (p.X.star.face : Set ℝ) ⊆ p.focus := by
  rw [← p.X.insert_leaves,p.leaves]
  simp [focus]

lemma unary : p.center.Unary :=
  (p.X.axes_crop C p.face).trans (Set.inter_eq_self_of_subset_right
    (Set.singleton_subset_iff.mpr (p.X.root_live _)))

lemma more : Ribbon.More C p.center.X p.edge p.X :=
  p.valid.more p.face

lemma ext {p q : Pebble C} (e : p.X = q.X) (v : p.v = q.v) (k : p.k = q.k)
    (l : p.l = q.l) : p = q := by
  cases p; cases q; congr

lemma center_self (u : p.Unary) : p.center = p :=
  ext (p.valid.more_base.crop u.le (by simp)) rfl rfl rfl

lemma edge_self (u : p.Unary) : p.edge = P2.Box.base :=
  p.valid.more_base.fringe u.le (by simp)

open Classical in
def portrait : Dress C :=
  if hs : p.coeff = 1 then
    (show p.X.Lit C from ⟨p.valid,p.leaves,hs⟩).dress p.v p.k p.l
  else (Tints.spot C p.center).join (C.plain p.edge)

lemma portrait_scalar (hs : p.coeff = 1) :
    p.portrait = (show p.X.Lit C from ⟨p.valid,p.leaves,hs⟩).dress p.v p.k p.l := by
  rw [portrait,dite_eq_left hs]

lemma portrait_unary (u : p.Unary) (n : p.coeff ≠ 1) :
    p.portrait = Tints.spot C p := by
  rw [portrait,dite_eq_right n,p.center_self u,p.edge_self u]
  exact Dress.join_bare _

lemma portrait_join (n : p.coeff ≠ 1) :
    p.portrait = p.center.portrait.join (C.plain p.edge) := by
  rw [p.center.portrait_unary p.unary n,portrait,dite_eq_right n]

lemma center_wears (n : p.coeff ≠ 1) :
    p.center.Wears p.center.portrait := by
  rw [p.center.portrait_unary p.unary n]
  exact Tints.spot_wears p.unary n

lemma joined (n : p.coeff ≠ 1) :
    p.Wears p.portrait ∧
    Dress.Split p.center.portrait (C.plain p.edge) p.portrait := by
  rw [p.portrait_join n]
  have t := p.center_wears n
  have cell : p.center.portrait.cell.attach C.R.ref (C.plain p.edge).cell = p.cell := by
    rw [t.cell]
    exact (p.more.cellB ..).symm
  have axes : p.center.portrait.support ∪ (C.plain p.edge).support = p.axes := by
    rw [t.support]
    exact p.more.axes.symm
  have h := t.valid.split_join p.more.plain.valid
    (by rw [t.support]; exact p.more.disjoint) rfl (by rw [cell,axes]; exact p.good)
  exact ⟨⟨h.z,cell,axes⟩,h⟩

lemma wears : p.Wears p.portrait := by
  by_cases e : p.coeff = 1
  · rw [p.portrait_scalar e]
    exact ⟨Ribbon.Lit.valid_dress ..,rfl,rfl⟩
  · exact (p.joined e).1

end Pebble

namespace Ribbon.HubChoice

variable (X : Ribbon) (C : Context)

open Classical in
def gauge (v k l) : Gauge (((X.wireData C).cellB v k l).raw C (X.axes C)) :=
  if h : X.Valid C ∧ X.leaves = ∅ then
    (Dress.fit _ _ ((Pebble.mk X h.1 h.2 v k l).portrait)).basis
  else .id _

abbrev dress (v : Place ℚ) (k l : ℝ) : Dress C := ⟨_,_,gauge X C v k l⟩

variable {X C}

lemma eq (p : Pebble C) : dress p.X C p.v p.k p.l = p.portrait := by
  unfold dress gauge
  rw [dite_eq_left (show _ ∧ _ from ⟨p.valid,p.leaves⟩)]
  exact Dress.fit_eq p.wears.cell p.wears.support

lemma valid (hx : X.Valid C) (he : X.leaves = ∅) (v k l) :
    (dress X C v k l).Valid :=
  let p : Pebble C := ⟨X,hx,he,v,k,l⟩
  have h : dress X C v k l = p.portrait := eq p
  h.symm ▸ p.wears.valid

lemma lit (h : X.Lit C) (v k l) :
    dress X C v k l = h.dress v k l :=
  let p : Pebble C := ⟨X,h.valid,h.leaves,v,k,l⟩
  (eq p).trans (p.portrait_scalar h.scalar)

lemma raw (hx : X.Valid C) (he : X.leaves = ∅) (hs : X.coeff = 1) (v k l) :
    (gauge X C v k l).raw = C.specs.obj (X.frameRect C v k l) :=
  congrArg Dress.raw (lit ⟨hx,he,hs⟩ v k l)

end Ribbon.HubChoice
end BSD.P4

/-!
# Strict portrait for unit-word bands
-/

namespace BSD.P4.WX.Shot

variable {C : Context} {W : WX C} (s : W.Shot)

abbrev portraits (i) := (s.peek i).portrait

lemma captures_portraits : s.box.Captures s.portraits :=
  s.captures (fun i => (s.peek i).wears)

lemma portraits_exact : s.Exact s.portraits ↔ s.captures_portraits.Strict :=
  ⟨fun h => h.choose_spec,fun h => ⟨fun i => (s.peek i).wears,h⟩⟩

/-- Tuned cap family. -/
abbrev cap : W.Cap :=
  let w : W.Depth := ⟨_,s.lays.geo.width (fun i => (s.X i).star.root)⟩
  s.v.single (-s.k) + s.v.spare.single (max s.l s.k - w)

lemma lit (h : ∀ i, (s.X i).coeff = 1) :
    s.lays.wireBox.FrameScan s.X s.v s.k s.l s.cap :=
  ⟨s.lays.valid_layout,s.lays.shows,s.lays.valid,fun i => (s.peek i).leaves,h,
    fun _ => rfl⟩

lemma lit_portraits (h : ∀ i, (s.X i).coeff = 1) : s.Exact s.portraits := by
  have e : s.portraits = fun i => ((s.lit h).lit i).dress (s.v i) (s.k i) (s.l i) :=
    funext fun i => (s.peek i).portrait_scalar (h i)
  rw [e]
  exact ⟨fun i => ⟨((s.lit h).lit i).valid_dress ..,rfl,rfl⟩, (s.lit h).strict_dress⟩

lemma unary_portraits (sharp : (Tints.spot C).Sharp) (h : s.Unary) :
    s.Exact s.portraits := by
  classical
  let f i := decide ((s.X i).coeff = 1)
  refine s.exact_fix f (Set.toFinite _) (fun _ r b e => ?_)
  cases b
  · have n (i) : (s.X (r i)).coeff ≠ 1 := of_decide_eq_false (e i)
    have p : (fun i => s.portraits (r i)) = fun i => Tints.spot C ((s.narrow r).peek i) :=
      funext fun i => (s.peek _).portrait_unary (h _) (n i)
    erw [p]
    exact sharp _ (fun _ => h _) n
  · exact (s.narrow r).lit_portraits fun i => of_decide_eq_true (e i)

end BSD.P4.WX.Shot

end OAI.NumberTheory.BirchSwinnertonDyer
