module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ZoneExt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Subdividing matched slots

Subdivide parallel keys by the same colour labels. At any pole or
seam coordinate we either keep both cuts or clip both by zero, so
the matched corners persist.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Mask.Test

open P2 P4 SharedCat Patch LegTwist _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {I : Type}

private def Both (x y u v : ℝ) := (u=x ∧ v=y) ∨ (u=0 ∧ v=0)

private lemma test {x y b p q u v a : ℝ}
    (i : b + a * (x-b) ≤ y)
    (j : b + a * (x-p-b) ≤ y-q)
    (k : Both p q u v) :
    b + a * (x-u-b) ≤ y-v := by
  rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact j
  · simpa using i

private abbrev Plane (I : Type) := Twist I Pole Seam

private structure Split (x y u v : Plane I) : Prop where
  pole (j : I) (w) : Both (x.pole j w) (y.pole j w) (u.pole j w) (v.pole j w)
  seam (i j : I) (z) : Both (x.seam i j z) (y.seam i j z) (u.seam i j z) (v.seam i j z)

private lemma mix {J : Slope} {b x y p q u v : Plane I}
    (h : J.Match b b x y) (k : J.Match b b (x-p) (y-q)) (s : Split p q u v) :
    J.Match b b (x-u) (y-v) := by
  intro a ha
  constructor
  · intro j w
    exact test (x := x.pole j w) (b := b.pole j w) (y := y.pole j w) (a := a)
      ((h a ha).1 j w) ((k a ha).1 j w) (s.pole j w)
  · intro i j z
    exact test (x := x.seam i j z) (b := b.seam i j z) (y := y.seam i j z) (a := a)
      ((h a ha).2 i j z) ((k a ha).2 i j z) (s.seam i j z)

variable [LinearOrder I] (F : Level)

private lemma split_pin (i : I) (v : Place ℚ) (q r : Cut Pole) (c : Place F) :
    Split (Twist.unary i q.val) (Twist.unary i r.val)
      (Twist.unary i (WZone.piecePin F v q c).val)
      (Twist.unary i (WZone.piecePin F v r c).val) := by
  refine ⟨fun j w => ?_,fun _ _ _ => .inl ⟨rfl,rfl⟩⟩
  by_cases h : j = i
  · subst j
    simp only [Twist.pole_unary_eq]
    induction w using PlaceOver.lab_cases v with
    | onLab =>
      rw [WZone.piecePin_lab,WZone.piecePin_lab]
      split
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
    | off w h =>
      exact .inr ⟨WZone.piecePin_off _ _ _ _ h,WZone.piecePin_off _ _ _ _ h⟩
  simp only [Twist.pole_unary_ne _ _ h]
  exact .inl ⟨rfl,rfl⟩

private lemma split_edge (i j : I) (q r : Cut Seam) (c : F.G) :
    Split (Twist.pair i j q.val) (Twist.pair i j r.val)
      (Twist.pair i j (WZone.pieceEdge F q c).val)
      (Twist.pair i j (WZone.pieceEdge F r c).val) := by
  refine ⟨fun _ _ => .inl ⟨rfl,rfl⟩,fun a b z => ?_⟩
  simp only [Twist.pair,SeamTuple.pair_apply]
  split_ifs
  · exact .inl ⟨rfl,rfl⟩
  · rw [WZone.pieceEdge_apply,WZone.pieceEdge_apply]
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  · simp only [Seam.toProfile_rev,Profile.transpose_apply,WZone.pieceEdge_apply]
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨mul_zero _,mul_zero _⟩
  · exact .inl ⟨rfl,rfl⟩

variable {R : Realization} {A : Finset ℝ} {U : R.sat.C} {t : Test R A U}
  {p : Nat.Primes} {S : Sense R p I} {d e : STw p I}

private abbrev relcut (p : Nat.Primes) (x : Cut (Plane I)) : Cut (STw p I) :=
  (TMap.ofHom (STw.ofTT p)).cut (plainCut x)

omit [LinearOrder I] in
private lemma mixed {x y u v : Cut (Plane I)} (s : Split x.val y.val u.val v.val)
    (h : t.FieldCorner S [relcut p x] [relcut p y] d e) :
    t.FieldCorner S [relcut p u] [relcut p v] d e := by
  obtain ⟨_,_,⟨d,e,top,rfl,rfl⟩,rfl,rfl⟩ := t.omatch_elim S h.top
  have iff (u v : Cut (Plane I)) :
      t.OMatch S (plain (SBase.ofOrd p d) - (relcut p u).val)
        (plain (SBase.ofOrd p e) - (relcut p v).val) ↔
      t.ordMatch S (d-u) (e-v) := by
    rw [← rmatch_ofOrd, ← omatch_plain,map_sub,map_sub,map_sub,map_sub]
    rfl
  exact Corners.single h.top ((iff ..).mpr (mix top ((iff ..).mp h.bot) s))

lemma FieldCorner.sliced {k l : WKey I} (g : I → GQ) (par : k.Parallel l)
    (h : t.FieldCorner S (k.zone.scuts p) (l.zone.scuts p) d e) :
    t.FieldCorner S ((k.zone.slice F g).scuts p) ((l.zone.slice F g).scuts p) d e := by
  rw [WZone.scuts_eq, WZone.scuts_eq] at h ⊢
  cases par with
  | glob => exact h
  | pin =>
    exact mixed (split_pin F ..) h
  | edge =>
    exact mixed (split_edge F ..) h

end BSD.P3.Mask.Test

namespace BSD.P3.Mask.Test

open P2 P4 SharedCat Patch LegTwist _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)
  (lit : Ready A S)


variable {x x' y y' : Wrd I} {ps qs ps' qs' : List (Cut (STw p I))}
  {d e d' e' : STw p I} {f : WOp x x'} {g : WOp y y'}

attribute [local instance] gauges_fin

variable (U) in
private abbrev restrict (x : Wrd I) (a : S.Restr ps ps') (d) :=
  (gauges U S).map ((S.res x a).app d)

private lemma reach_restrict (m : t.WMatch x y)
    (h : t.FieldCorner S ps qs d e) (h' : t.FieldCorner S ps' qs' d e)
    (a : S.Restr ps ps') (b : S.Restr qs qs') :
    t.reach S lit m h ≫ restrict U S y b e =
      restrict U S x a d ≫ t.reach S lit m h' :=
  (t.signal S lit m).qslot_res _ _ _ _ _ _ d e h h'

variable (U) in
@[reassoc] private lemma eval_restrict (hf : f.Admits S ps)
    (a : S.Restr ps ps') (h : d + STw.ofTT p f.cost ≤ d') :
    (gauges U S).map ((f.eval S ps).app d d' h) ≫ restrict U S x' a d' =
      restrict U S x a d ≫ (gauges U S).map ((f.eval S ps').app d d' h) := by
  unfold restrict
  rw [← Functor.map_comp, ← Functor.map_comp, hf.res_eval]

omit [Finite I] [LinearOrder I] in
private lemma up {d d' : STw p I} {z : TT I}
    (u : d.leg = 0) (v : d'.leg = 0) (nn : 0 ≤ z.twist)
    (h : d + STw.ofTT p z ≤ d') : d ≤ d' :=
  ⟨(le_add_of_nonneg_right (show 0 ≤ (STw.ofTT p z).twist from
    map_nonneg (SBase.ofOrd p) nn)).trans h.1,le_of_eq (u.trans v.symm)⟩

private lemma via_slice
    (hf : f.Admits S ps) (hg : g.Admits S qs)
    (m : t.WMatch x y) (m' : t.WMatch x' y')
    (h : t.FieldCorner S ps qs d e) (h' : t.FieldCorner S ps qs d' e')
    (hd : d + STw.ofTT p f.cost ≤ d') (he : e + STw.ofTT p g.cost ≤ e')
    (a : S.Restr ps ps') (b : S.Restr qs qs')
    (j : t.FieldCorner S ps' qs' d e) (j' : t.FieldCorner S ps' qs' d' e')
    (sq : t.FieldSquare S lit m m' (f.eval S ps') (g.eval S qs') j j' hd he) :
    ((gauges U S).map ((f.eval S ps).app d d' hd) ≫ t.reach S lit m' h') ≫ restrict U S y' b e' =
      (t.reach S lit m h ≫ (gauges U S).map ((g.eval S qs).app e e' he)) ≫ restrict U S y' b e' := by
  unfold FieldSquare at sq
  rw [Category.assoc,reach_restrict _ _ _ _ _ j' a b, eval_restrict_assoc _ _ hf,
    sq, ← Category.assoc, ← reach_restrict _ _ _ _ h j a b]
  rw [Category.assoc, Category.assoc, eval_restrict _ _ hg]

private lemma map_same {s t s' t' : BSD.Shape} {A B : Type} (e : s = s') (e' : t = t')
    {X : Matrix t s A} {Y : Matrix t' s' A} (h : HEq X Y) (f : A → B) :
    HEq (X.map f) (Y.map f) := by
  subst s' t'
  cases eq_of_heq h
  rfl

variable (U) in
private lemma ext_slice (F : Level) {z : WZone I} (hz : z.WFAt p)
    {Z} {a b : Z ⟶ (gauges U S).obj ((S.slot x (z.scuts p)).obj d)}
    (h : ∀ u, ∀ k : S.Restr (z.scuts p) ((z.slice F u).scuts p),
      a ≫ restrict U S x k d = b ≫ restrict U S x k d) :
    a = b :=
  Sense.slice_ext ((evaluation _ _).obj d ⋙ gauges U S) F hz (fun u _ => h u)

lemma field_square {k l : WKey I}
    (par : k.Parallel l) (wk : k.WFAt p) (wl : l.WFAt p)
    (sf : f.Single k) (sg : g.Single l) (mat : ∀ u, HEq (f.mat p u) (g.mat p u))
    (hf : f.Admits S ps) (hg : g.Admits S qs)
    (pk : ps = k.scuts p) (ql : qs = l.scuts p)
    (m : t.WMatch x y) (m' : t.WMatch x' y')
    (h : t.FieldCorner S ps qs d e) (h' : t.FieldCorner S ps qs d' e')
    (hd : d + STw.ofTT p f.cost ≤ d') (he : e + STw.ofTT p g.cost ≤ e') :
    t.FieldSquare S lit m m' (f.eval S ps) (g.eval S qs) h h' hd he := by
  rw [← WKey.scuts_zone] at pk ql
  subst ps qs
  have wk' := (WKey.wfAt_zone ..).mpr wk
  have wl' := (WKey.wfAt_zone ..).mpr wl
  have du := up h.top.src h'.top.src hf.ready.wf.twist_nonneg hd
  have eu := up h.top.tgt h'.top.tgt hg.ready.wf.twist_nonneg he
  obtain ⟨F,fF,gF⟩ := ((hf.ready.wfAt.eventually_readsAt S.n).and
    (hg.ready.wfAt.eventually_readsAt S.n)).exists
  unfold FieldSquare
  apply ext_slice U S F wl'
  intro u b
  refine via_slice _ _ _ hf hg m m' h h' hd he
    (S.restr_zone (WZone.slice_le F k.zone u)) b
    (FieldCorner.sliced F u par h) (FieldCorner.sliced F u par h') ?_
  exact t.display_square S lit
    (S.bright_zone (wk'.slice F u)) (S.bright_zone (wl'.slice F u))
    ((fF.steady_slice (sf.fits (WZone.fits_zone k)) u).display hf.ready)
    ((gF.steady_slice (sg.fits (WZone.fits_zone l)) u).display hg.ready)
    (map_same m.ι m'.ι (mat u) _) m m' _ _ du eu hd he

/-- The finite square on charts with global keys. -/
public theorem globe
    (sf : f.Single .glob) (sg : g.Single .glob) (mat : ∀ u, HEq (f.mat p u) (g.mat p u))
    (hf : f.Admits S []) (hg : g.Admits S [])
    (m : t.WMatch x y) (m' : t.WMatch x' y')
    (h : t.OMatch S d e) (h' : t.OMatch S d' e')
    (hd : d + STw.ofTT p f.cost ≤ d') (he : e + STw.ofTT p g.cost ≤ e') :
    (gauges U S).map ((f.evalX S).app d d' hd) ≫ (t.signal S lit m').app d' e' h' =
      (t.signal S lit m).app d e h ≫ (gauges U S).map ((g.evalX S).app e e' he) := by
  simpa only [FieldSquare, reach, Across.qslot_nil] using!
    t.field_square S lit .glob (WKey.wfAt_glob _) (WKey.wfAt_glob _)
      sf sg mat hf hg rfl rfl m m' (Corners.nil h) (Corners.nil h') hd he

end BSD.P3.Mask.Test

namespace BSD.P4.Active

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  (a : Active t W i)



private lemma sl_eq (b : Power) {ps : List (Cut W.T)} {k : WKey W.I}
    (h : ps.map (TMap.ofHom (W.dial.eval i)).cut = k.cuts) :
    sl W i b ps = k.scuts b.p := by
  rw [← WKey.scuts_zone,WZone.scuts_eq,WKey.cuts_zone, ← h,List.map_map]
  rfl

public theorem pulse : a.Pulse := by
  intro b x x' y y' m m' ps qs cost fee F G k l f g hf hg par mat d e d' e' h h' hd he
  have sq := t.field_square (sensor W i b) (a.beam.lit b)
    par hf.wf hg.wf hf.single hg.single mat (hf.admits b.n) (hg.admits b.n)
    (sl_eq b hf.cuts) (sl_eq b hg.cuts)
    m m' (h.small b) (h'.small b)
    ((hf.rel b.n).fee hd) ((hg.rel b.n).fee he)
  exact Across.onSections_square (Fr U (sensor W i b)) (Fr U (sensor W i b)) _ _ _ _ sq

end BSD.P4.Active

end OAI.NumberTheory.BirchSwinnertonDyer
