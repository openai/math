import OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra
import OAI.Geometry.Skein.CylinderSpacing

/-!
Transport along a slide is undone by the reverse slide. Sliding a unit past a neighboring cylinder
gives the corresponding cancellation identities.
-/

namespace OAI.Geometry.Skein.CylinderReparam

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks Cylinder Set Manifold.Gluing Manifold.Cutting
open FramedFamily PhasedTangle TangleCategory EnhancedSewing CylinderMovie

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d c : Cylinder.Boundary h Y}

structure PathAction (e : Cylinder.Boundary h Y) where
  Hom : DecoratedTangle e.signature → DecoratedTangle e.signature → Type
  id (x) : Hom x x
  mul {x y z} : Hom y z → Hom x y → Hom x z
  left {x y} (f : Hom x y) : mul (id y) f = f
  right {x y} (f : Hom x y) : mul f (id x) = f
  assoc {x y z w} (h : Hom z w) (g : Hom y z) (f : Hom x y) :
    mul (mul h g) f = mul h (mul g f)
  transport {x y : DecoratedTangle e.signature} : ObjectPath x y → Hom x y
  constant (x) : transport (.constant x) = id x
  square {x y z w : DecoratedTangle e.signature} {p : ObjectPath x y} {q : ObjectPath y w}
      {r : ObjectPath x z} {s : ObjectPath z w} :
    Square p q r s → mul (transport q) (transport p) = mul (transport s) (transport r)

namespace PathAction
variable (B : PathAction e) {x y z : DecoratedTangle e.signature}

lemma agrees {p q : ObjectPath x y} (h : EqOn p.curve q.curve unitIntervalSet) :
    B.transport p = B.transport q := by
  have sq : Square p (.constant y) (.constant x) q :=
    ⟨_,p.smoothFamily.reparam first,fun _ _ => rfl,fun _ _ => p.finish,
      fun _ _ => p.start, fun _ hr => h hr⟩
  simpa only [constant, left, right] using B.square sq

lemma cancels (j : ObjectPath x y) :
    B.mul (B.transport j.reverse) (B.transport j) = B.id x := by
  have q : Square j j.reverse (.constant x) (.constant x) := by
    refine ⟨_, j.smoothFamily.reparam (lerp_mem_unitInterval second first (.const _ zero01)), ?_, ?_, ?_, ?_⟩
    all_goals intro t _; simp [ObjectPath.reverse, ObjectPath.constant, lerp, j.start]
  rw [B.square q, constant, left]

lemma uncancels (j : ObjectPath x y) :
    B.mul (B.transport j) (B.transport j.reverse) = B.id y := by
  have e : B.transport j.reverse.reverse = B.transport j :=
    B.agrees (by intro t _; simp [ObjectPath.reverse])
  exact e ▸ B.cancels j.reverse

structure RepresentsSlide (f : B.Hom x y) (i : RelativeMarks Y) (t u : Intervals) : Prop where
  src : Realizes x i t
  tgt : Realizes y i u
  shows : ∃ j : ObjectPath x y, B.transport j = f ∧
    ∀ r ∈ unitIntervalSet, Realizes (j.curve r) i (Intervals.slide t u r)

variable {i j k : RelativeMarks Y} {t u v : Intervals}

lemma RepresentsSlide.unique {B : PathAction e} {f g : B.Hom x y}
    (hf : B.RepresentsSlide f i t u) (hg : B.RepresentsSlide g i t u) : f = g := by
  obtain ⟨p, rfl, hp⟩ := hf.shows
  obtain ⟨q, rfl, hq⟩ := hg.shows
  exact B.agrees (fun r hr => (hp r hr).unique (hq r hr))

lemma id_representsSlide (hx : Realizes x i t) : B.RepresentsSlide (B.id x) i t t :=
  ⟨hx, hx, _, B.constant x, fun _ _ => by rw [Intervals.slide_self]; exact hx⟩

def eqToHom (h : x = y) : B.Hom x y := by cases h; exact B.id x

variable [IntervalOperations]

lemma realization_path (hx : Realizes x i t) (hy : Realizes y i u) :
    ∃ p : ObjectPath x y, ∀ r, Realizes (p.curve r) i (Intervals.slide t u r) := by
  have : Nonempty R.X := inferInstanceAs (Nonempty ℝ)
  obtain ⟨a, ha, h⟩ :=
    exists_realization hx.composableMarks (P := R)
      (show IsCompact unitIntervalSet from isCompact_Icc)
    ((Intervals.Family.const t).slide (.const u) .refl)
    (fun r => hx.length.trans (Intervals.slide_length (hx.same_length hy) r).symm)
    (fun r => Intervals.slide_spaced hx.spaced hy.spaced r)
  change ∀ r : ℝ, Realizes (a r) i (t.slide u r) at h
  exact ⟨⟨a, (h _).unique (by rw [Intervals.slide_zero (hx.same_length hy)]; exact hx),
    (h _).unique (by rw [Intervals.slide_one (hx.same_length hy)]; exact hy),ha⟩,h⟩

lemma exists_slide (hx : Realizes x i t) (hy : Realizes y i u) :
    ∃ f : B.Hom x y, B.RepresentsSlide f i t u := by
  obtain ⟨p, hp⟩ := realization_path hx hy
  exact ⟨_, hx, hy, p, rfl, fun r _ => hp r⟩

lemma RepresentsSlide.mul {B : PathAction e} {g : B.Hom y z} {f : B.Hom x y}
    (hg : B.RepresentsSlide g i u v) (hf : B.RepresentsSlide f i t u) :
    B.RepresentsSlide (B.mul g f) i t v := by
  obtain ⟨r, hr⟩ := realization_path hf.src hg.tgt
  refine ⟨hf.src, hg.tgt, r, ?_, fun a _ => hr a⟩
  obtain ⟨p, rfl, hp⟩ := hf.shows
  obtain ⟨q, rfl, hq⟩ := hg.shows
  have ltu := hf.src.same_length hf.tgt
  have ls (a) : (t.slide u a).length = v.length :=
    (Intervals.slide_length ltu _).trans (hf.src.same_length hg.tgt)
  have : Nonempty (R.prod R).X := inferInstanceAs (Nonempty (ℝ × ℝ))
  have : T2Space (R.prod R).X := inferInstanceAs (T2Space (ℝ × ℝ))
  have hs : IsCompact unitSquareSet := isCompact_Icc.prod isCompact_Icc
  obtain ⟨a, ha, h⟩ := exists_realization hf.src.composableMarks (P := R.prod R) hs
    (((Intervals.Family.const t).slide (.const u) first).slide (.const v) second)
    (fun _ => by rw [Intervals.slide_length (ls _), Intervals.slide_length ltu, hf.src.length])
    (fun _ => Intervals.slide_spaced (Intervals.slide_spaced hf.src.spaced hf.tgt.spaced _) hg.tgt.spaced _)
  have sq : Square p q r (.constant z) := by
    refine ⟨a, ha, fun t ht => (h _).unique ?_, fun t ht => (h _).unique ?_,
      fun t _ => (h _).unique ?_, fun t _ => (h _).unique ?_⟩
    · simp only [Intervals.slide_zero (ls _)]
      exact hp t ht
    · simp only [Intervals.slide_one ltu]
      exact hq t ht
    · simp only [Intervals.slide_zero ltu]
      exact hr t
    · simp only [Intervals.slide_one (ls _)]
      exact hg.tgt
  rw [B.square sq, B.constant, B.left]

lemma RepresentsSlide.inv {B : PathAction e} {g : B.Hom y x} {f : B.Hom x y}
    (hf : B.RepresentsSlide f i t u) (e : B.mul g f = B.id x) : B.RepresentsSlide g i u t := by
  obtain ⟨a, ha⟩ := B.exists_slide hf.tgt hf.src
  have e' := (hf.mul ha).unique (B.id_representsSlide hf.tgt)
  have : g = a := by
    rw [← B.right g, ← e', ← B.assoc, e, left]
  exact this ▸ ha

section
variable {x : DecoratedTangle e.signature}

lemma rescale_representsSlide (hx : Realizes x i t) (a b : Interval) :
    B.RepresentsSlide (B.transport (rescalePath x a b)) i (Intervals.scale a t)
      (Intervals.scale b t) :=
  ⟨hx.rescale _, hx.rescale _, _, rfl, fun r _ => by
    rw [← Intervals.slide_scale]
    exact hx.rescale _⟩

end

lemma rescale_representsSlide_of_curve (hx : Realizes x i t) (a b : Interval) (p : ObjectPath y z)
    (h : p.curve = (rescalePath x a b).curve) :
    B.RepresentsSlide (B.transport p) i (Intervals.scale a t) (Intervals.scale b t) := by
  have hy : y = rescale x a := by rw [← p.start,h,(rescalePath x a b).start]
  have hz : z = rescale x b := by rw [← p.finish,h,(rescalePath x a b).finish]
  subst y z
  rw [B.agrees (p := p) (q := rescalePath x a b) (fun r _ => congrFun h r)]
  exact B.rescale_representsSlide hx a b

lemma left_representsSlide (hx : Realizes x i t) :
    B.RepresentsSlide (B.transport (unitorL x)) i (Intervals.orderedPair [] t .half) t := by
  simpa only [Intervals.orderedPair_nil_left, Intervals.scale_one]
    using B.rescale_representsSlide_of_curve hx OrderedPair.half.r 1 (unitorL x) rfl

lemma right_representsSlide (hx : Realizes x i t) :
    B.RepresentsSlide (B.transport (unitorR x)) i (Intervals.orderedPair t [] .half) t := by
  simpa only [Intervals.orderedPair_nil_right, Intervals.scale_one]
    using B.rescale_representsSlide_of_curve hx OrderedPair.half.l 1 (unitorR x) rfl

lemma concat_representsSlide {ed : e.tgt = d.src} (B : PathAction (e.seq d ed))
    {y : DecoratedTangle d.signature} (hx : Realizes x i t) (hy : Realizes y j u)
      (a b : OrderedPair) :
    B.RepresentsSlide (B.transport (concatPath x y ed a b)) (i++j) (Intervals.orderedPair t u a)
      (Intervals.orderedPair t u b) :=
  ⟨hx.concat hy ed _, hx.concat hy ed _, _, rfl, fun r _ => by
    rw [← Intervals.slide_orderedPair]
    exact hx.concat hy ed _⟩

variable {y : DecoratedTangle d.signature} {z : DecoratedTangle c.signature} {ed : e.tgt = d.src}
  {dc : d.tgt = c.src}
variable (B : PathAction ((e.seq d ed).seq c dc))

lemma associateFirst_representsSlide (hx : Realizes x i t) (hy : Realizes y j u)
    (hz : Realizes z k v) :
    B.RepresentsSlide (B.transport (associateFirst x y z ed dc)) (i++j++k)
      (Intervals.orderedPair (Intervals.orderedPair t u .half) v .half)
      (Intervals.orderedPair (Intervals.orderedPair t u .half) v .late) := by
  refine ⟨(hx.concat hy ed _).concat hz dc _, ?_, _, rfl, fun r _ => ?_⟩
  · rw [List.append_assoc, Intervals.orderedPair_thirds]
    exact hx.concat (hy.concat hz dc _) ed _
  · rw [← Intervals.slide_orderedPair]
    exact (hx.concat hy ed _).concat hz dc _

lemma assoc_representsSlide (hx : Realizes x i t) (hy : Realizes y j u) (hz : Realizes z k v) :
    B.RepresentsSlide (B.mul (B.transport (associateLast x y z ed dc))
        (B.transport (associateFirst x y z ed dc)))
      (i++j++k)
      (Intervals.orderedPair (Intervals.orderedPair t u .half) v .half)
      (Intervals.orderedPair t (Intervals.orderedPair u v .half) .half) := by
  refine RepresentsSlide.mul ?_ (B.associateFirst_representsSlide hx hy hz)
  rw [List.append_assoc, Intervals.orderedPair_thirds]
  exact concat_representsSlide (d := d.seq c dc) (ed := ed) B hx (hy.concat hz dc _) _ _

end PathAction

variable [IntervalOperations]

def joint {x x' : DecoratedTangle e.signature} {y y' : DecoratedTangle d.signature}
    (p : ObjectPath x x') (q : ObjectPath y y')
    (ed : e.tgt = d.src) (g : OrderedPair) :
    ObjectPath (concat x y ed g) (concat x' y' ed g) where
  curve t := concat (p.curve t) (q.curve t) ed g
  start := by rw [p.start,q.start]
  finish := by rw [p.finish,q.finish]
  smoothFamily := concat_family (show IsCompact unitIntervalSet from isCompact_Icc)
    p.smoothFamily q.smoothFamily (fun _ => ed) (.const g)

lemma PathAction.join_representsSlide {B : PathAction e} {C : PathAction d} {ed : e.tgt = d.src}
    (D : PathAction (e.seq d ed)) {x x' : DecoratedTangle e.signature}
      {y y' : DecoratedTangle d.signature} (g : OrderedPair)
    (op : B.Hom x x' → C.Hom y y' →
      D.Hom (concat x y ed g) (concat x' y' ed g))
    (law : ∀ (p : ObjectPath x x') (q : ObjectPath y y'),
      op (B.transport p) (C.transport q) = D.transport (joint p q ed g))
    {i j : RelativeMarks Y} {t t' u u' : Intervals} {f : B.Hom x x'} {h : C.Hom y y'}
    (hf : B.RepresentsSlide f i t t') (hh : C.RepresentsSlide h j u u') :
    D.RepresentsSlide (op f h) (i ++ j) (Intervals.orderedPair t u g)
      (Intervals.orderedPair t' u' g) := by
  obtain ⟨p, rfl, hp⟩ := hf.shows
  obtain ⟨q, rfl, hq⟩ := hh.shows
  rw [law]
  refine ⟨hf.src.concat hh.src .., hf.tgt.concat hh.tgt .., _, rfl, fun r hr => ?_⟩
  rw [← Intervals.orderedPair_slide (hf.src.same_length hf.tgt)]
  exact (hp r hr).concat (hq r hr) ed _

end

end OAI.Geometry.Skein.CylinderReparam

namespace OAI.Geometry.Skein.CylinderReparam

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks Cylinder Set Manifold.Gluing Manifold.Cutting
open FramedFamily PhasedTangle TangleCategory EnhancedSewing CylinderMovie

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y}

namespace PathAction

variable (B : PathAction e)

lemma transport_end {x y z : DecoratedTangle e.signature} (p : ObjectPath x y) (q : ObjectPath x z)
    (h : y = z) (he : p.curve = q.curve) :
    B.transport q = B.mul (B.eqToHom h) (B.transport p) := by
  cases h
  exact (B.agrees (fun r _ => congrFun he.symm r)).trans (B.left _).symm

lemma transport_start {x y z : DecoratedTangle e.signature} (p : ObjectPath y z)
    (q : ObjectPath x z)
    (h : x = y) (he : p.curve = q.curve) :
    B.transport q = B.mul (B.transport p) (B.eqToHom h) := by
  cases h
  exact (B.agrees (fun r _ => congrFun he.symm r)).trans (B.right _).symm

lemma rev_representsSlide [IntervalOperations] {x y : DecoratedTangle e.signature}
    {i : RelativeMarks Y} {t u : Intervals}
    {j : ObjectPath x y} (hj : B.RepresentsSlide (B.transport j) i t u) :
    B.RepresentsSlide (B.transport j.reverse) i u t :=
  hj.inv (B.cancels j)

end PathAction

variable [IntervalOperations]

/-- Motion between two spacings of a strand, presented with blank sides. -/
def switchUnit (x : DecoratedTangle e.signature) (a b : OrderedPair) :
    ObjectPath (concat (constantDecoration e.src) x rfl a)
      (concat x (constantDecoration e.tgt) rfl b) :=
  { rescalePath x a.r b.l with
    start := (rescalePath x a.r b.l).start.trans (constantDecoration_concat ..).symm
    finish := (rescalePath x a.r b.l).finish.trans (concat_constantDecoration ..).symm }

def switchUnitBack (x : DecoratedTangle e.signature) (a b : OrderedPair) :
    ObjectPath (concat x (constantDecoration e.tgt) rfl b)
      (concat (constantDecoration e.src) x rfl a) :=
  { rescalePath x b.l a.r with
    start := (rescalePath x b.l a.r).start.trans (concat_constantDecoration ..).symm
    finish := (rescalePath x b.l a.r).finish.trans (constantDecoration_concat ..).symm }

namespace PathAction

variable (B : PathAction e) {x : DecoratedTangle e.signature} {i : RelativeMarks Y} {t : Intervals}

lemma switchUnit_representsSlide (hx : Realizes x i t) (a b : OrderedPair) :
    B.RepresentsSlide (B.transport (switchUnit x a b)) i (Intervals.orderedPair [] t a)
      (Intervals.orderedPair t [] b) := by
  rw [Intervals.orderedPair_nil_left, Intervals.orderedPair_nil_right]
  exact B.rescale_representsSlide_of_curve hx _ _ _ rfl

lemma switchUnitBack_representsSlide (hx : Realizes x i t) (a b : OrderedPair) :
    B.RepresentsSlide (B.transport (switchUnitBack x a b)) i (Intervals.orderedPair t [] b)
      (Intervals.orderedPair [] t a) := by
  rw [Intervals.orderedPair_nil_left, Intervals.orderedPair_nil_right]
  exact B.rescale_representsSlide_of_curve hx _ _ _ rfl

lemma blankL (hx : Realizes x i t) (a b : OrderedPair) :
    B.RepresentsSlide (B.transport (concatPath (constantDecoration e.src) x rfl a b)) i
      (Intervals.orderedPair [] t a) (Intervals.orderedPair [] t b) :=
  PathAction.concat_representsSlide (e := Boundary.unit e.src) (d := e) (ed := rfl)
    B (Realizes.constantDecoration _) hx a b

lemma blankR (hx : Realizes x i t) (a b : OrderedPair) :
    B.RepresentsSlide (B.transport (concatPath x (constantDecoration e.tgt) rfl a b)) i
      (Intervals.orderedPair t [] a) (Intervals.orderedPair t [] b) := by
  simpa only [List.append_nil] using
    PathAction.concat_representsSlide (e := e) (d := Boundary.unit e.tgt) (ed := rfl)
      B hx (Realizes.constantDecoration _) a b

theorem snake (x : DecoratedTangle e.signature) (y : DecoratedTangle e.rev.signature)
    (alpha : ∀ g, B.Hom (concat (constantDecoration e.src) x rfl g)
      (concat (concat x y rfl .half) x rfl g))
    (beta : ∀ g, B.Hom (concat x (concat y x rfl .half) rfl g)
      (concat x (constantDecoration e.tgt) rfl g))
    (ha : ∀ g h : OrderedPair,
      B.mul (B.transport (concatPath (concat x y rfl .half) x rfl g h)) (alpha g) =
      B.mul (alpha h) (B.transport (concatPath (constantDecoration e.src) x rfl g h)))
    (hb : ∀ g h : OrderedPair,
      B.mul (B.transport (concatPath x (constantDecoration e.tgt) rfl g h)) (beta g) =
      B.mul (beta h) (B.transport (concatPath x (concat y x rfl .half) rfl g h)))
    (aligned :
      B.mul (beta .early) (B.mul (B.eqToHom (thirds x y x rfl rfl)) (alpha .late)) =
        B.transport (switchUnit x .late .early)) :
    B.mul (beta .half) (B.mul (B.mul (B.transport (associateLast x y x rfl rfl))
      (B.transport (associateFirst x y x rfl rfl))) (alpha .half)) =
      B.mul (B.transport (unitorR x).reverse) (B.transport (unitorL x)) := by
  have reach_eq :
      B.transport (associateFirst x y x rfl rfl) =
        B.mul (B.eqToHom (thirds x y x rfl rfl))
          (B.transport (concatPath (concat x y rfl .half) x rfl .half .late)) :=
    B.transport_end _ _ _ rfl
  rw [associateLast, reach_eq, assoc, assoc, ha, ← assoc, ← hb, assoc,
    ← B.assoc _ (alpha _), ← B.assoc (beta _), aligned]
  have s := Realizes.singleton x
  exact ((B.blankR s _ _).mul
    ((B.switchUnit_representsSlide s _ _).mul (B.blankL s _ _))).unique
      ((B.rev_representsSlide (B.right_representsSlide s)).mul (B.left_representsSlide s))

lemma concat_transport_rev {ed : e.tgt = d.src} (B : PathAction (e.seq d ed))
    (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature) (a b : OrderedPair) :
    B.transport (concatPath x y ed a b).reverse = B.transport (concatPath x y ed b a) := by
  refine B.agrees (fun t ht => ?_)
  change concat x y _ (a.slide b (1-t)) = _
  rw [OrderedPair.slide_rev a b ht]
  rfl

theorem snakeBack (x : DecoratedTangle e.signature) (y : DecoratedTangle e.rev.signature)
    (alpha : ∀ g, B.Hom (concat x (constantDecoration e.tgt) rfl g)
      (concat x (concat y x rfl .half) rfl g))
    (beta : ∀ g, B.Hom (concat (concat x y rfl .half) x rfl g)
      (concat (constantDecoration e.src) x rfl g))
    (ha : ∀ g h : OrderedPair,
      B.mul (B.transport (concatPath x (concat y x rfl .half) rfl g h)) (alpha g) =
      B.mul (alpha h) (B.transport (concatPath x (constantDecoration e.tgt) rfl g h)))
    (hb : ∀ g h : OrderedPair,
      B.mul (B.transport (concatPath (constantDecoration e.src) x rfl g h)) (beta g) =
      B.mul (beta h) (B.transport (concatPath (concat x y rfl .half) x rfl g h)))
    (aligned :
      B.mul (beta .late) (B.mul (B.eqToHom (thirds x y x rfl rfl).symm) (alpha .early)) =
        B.transport (switchUnitBack x .late .early)) :
    B.mul (beta .half) (B.mul (B.mul (B.transport (associateFirst x y x rfl rfl).reverse)
      (B.transport (associateLast x y x rfl rfl).reverse)) (alpha .half)) =
      B.mul (B.transport (unitorL x).reverse) (B.transport (unitorR x)) := by
  have reach_eq :
      B.transport (associateFirst x y x rfl rfl).reverse =
        B.mul (B.transport (concatPath (concat x y rfl .half) x rfl .late .half))
          (B.eqToHom (thirds x y x rfl rfl).symm) := by
    rw [← concat_transport_rev (e := e.seq e.rev rfl) (d := e) (ed := rfl)]
    exact B.transport_start _ _ _ rfl
  rw [associateLast, reach_eq, assoc, assoc,
    concat_transport_rev (e := e) (d := e.rev.seq e rfl) (ed := rfl), ha, ← assoc, ← hb, assoc,
    ← B.assoc _ (alpha _), ← B.assoc (beta _), aligned]
  have s := Realizes.singleton x
  exact ((B.blankL s _ _).mul
    ((B.switchUnitBack_representsSlide s _ _).mul (B.blankR s _ _))).unique
      ((B.rev_representsSlide (B.left_representsSlide s)).mul (B.right_representsSlide s))

end PathAction

end

end OAI.Geometry.Skein.CylinderReparam
