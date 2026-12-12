import OAI.Geometry.ExoticSphere.Disk.BarrelStacking
import OAI.Geometry.ExoticSphere.Disk.MatchingRealization
import OAI.Geometry.ExoticSphere.Disk.PerfectComparison

/-!
Planar insertion and vertical stacking preserve realizations of matchings. An empty seam permits
splitting.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle ExoticSphere.Disk.Barrel
open Skein.CylinderReparam

variable {J : Type}

abbrev ExoticSphere.Disk.Barrel.indices (p : J → Ends) := fun j => (p j).index

namespace ExoticSphere.Disk.Barrel

abbrev Tangle.value {q : Ends} {w : BarrelFrame} (k : Barrel.Tangle q w) (F : Skein.TangleOperad) :
    F.disk q :=
  F.objectOfTangle q.index k.actual

namespace Configuration

variable [Finite J] {p : J → Ends} {q : Ends} {c : J → Inset} {w : BarrelFrame}
variable (k : Barrel.Configuration p q c w)

abbrev value (F : Skein.TangleOperad) (x : ∀ j, F.disk (p j)) : F.disk q :=
  F.insertion (indices p) q.index k.op x

abbrev perfectMap {F : Skein.TangleOperad} (P : F.OperadLaws) :
    Morita.BundledCategory.GradedMultimap (fun j => F.disk (p j)) (F.disk q) (k.value F) :=
  P.onMorphisms (indices p) q.index k.op

abbrev dotted {F : Skein.TangleOperad} (P : F.OperadLaws) {I : J → Type}
    (x : ∀ j, (F.disk (p j)).Dotted (I j)) : (F.disk q).Dotted (Sigma I) :=
  (k.perfectMap P).dotted x

end Configuration
end ExoticSphere.Disk.Barrel

namespace Skein.TangleOperad

abbrev OperadLaws.composeDisks {F : TangleOperad} (P : F.OperadLaws)
    (l m r : ExoticSphere.Disk.Barrel.Boundary) (g : OrderedPair) :
    Morita.BundledCategory.Bifunctor (F.disk ⟨l, m⟩) (F.disk ⟨m, r⟩) (F.disk ⟨l, r⟩) :=
  P.two (indices (bands l m r)) (Ends.index ⟨l, r⟩) (stacking l m r g)

abbrev composeDiskObjects (F : TangleOperad) (l m r : ExoticSphere.Disk.Barrel.Boundary)
    (g : OrderedPair)
    (x : F.disk ⟨l, m⟩) (y : F.disk ⟨m, r⟩) : F.disk ⟨l, r⟩ :=
  F.insertion (indices (bands l m r)) (Ends.index ⟨l, r⟩) (stacking l m r g) (both x y)

end Skein.TangleOperad

namespace ExoticSphere.Disk.Matching

variable {F : Skein.TangleOperad} {q : Ends} {w : BarrelFrame}

namespace GradedRealization

variable (Q : GradedRealization F) (P : F.OperadLaws)

def VerticalComposition : Prop :=
  ∀ {l m r} {I K : Type} {a : Coloring I} {b : Coloring K} {x y d e},
    Q.Realizes ⟨l, m⟩ a x d → Q.Realizes ⟨m, r⟩ b y e → ∀ g : OrderedPair,
    Q.Realizes ⟨l, r⟩ (a.stack b) ((P.composeDisks l m r g).dotted₂ x y) (d+e)

variable [Finite J] {p : J → Ends} {c : J → Inset}

def PluggingDegree (k : Barrel.Configuration p q c w) (a : ℤ) : Prop :=
  ∀ {I : J → Type} {b : ∀ j, Coloring (I j)} {x : ∀ j, (F.disk (p j)).Dotted (I j)}
    {d : J → Degree},
    (∀ j, Q.Realizes (p j) (b j) (x j) (d j)) →
    Q.Realizes q (k.matching b) (k.dotted P x) ((0, a) + ∑ᶠ j, d j)

def Plugs (k : Barrel.Configuration p q c w) : Prop :=
  ∃ a, Q.PluggingDegree P k a ∧ (k.Vertical → a = 0)

end GradedRealization

structure PlanarRealization (F : Skein.TangleOperad)
    (P : F.OperadLaws) extends GradedRealization F where
  stitch : toGradedRealization.VerticalComposition P
  flat {q : Ends} {w} (k : Barrel.Tangle q w) (h : Flat w) :
    ∃ a : ℤ, toGradedRealization.Pure q k.matching (k.value F) (0, a) ∧ (PositiveVertical w → a = 0)
  plug {J : Type} [Finite J] {p : J → Ends} {q c w} (k : Barrel.Configuration p q c w) :
    k.Planar → toGradedRealization.Plugs P k

namespace PlanarRealization

variable {P : F.OperadLaws} (Q : PlanarRealization F P)

section

variable {l m r : Barrel.Boundary} {I K : Type} {d e : Degree}

lemma stitch_left {a : Coloring I} {b : Coloring Empty} {x y}
    (h : Q.Realizes ⟨l, m⟩ a x d) (k : Q.Pure ⟨m, r⟩ b y e) (g : OrderedPair) :
    Q.Realizes ⟨l, r⟩ ((a.stack b).reindex Sum.inl) (((P.composeDisks l m r g).left y).dotted x)
      (d+e) :=
  (Q.stitch h k g).reindex Sum.inl

lemma stitch_pure {a b : Coloring Empty} {x y}
    (h : Q.Pure ⟨l, m⟩ a x d) (k : Q.Pure ⟨m, r⟩ b y e) (g : OrderedPair) :
    Q.Pure ⟨l, r⟩ (a.stack b).erase (F.composeDiskObjects l m r g x y) (d+e) :=
  (Q.stitch h k g).erase

end

lemma flat_sky (k : Barrel.Tangle q w) (h : Flat w) (s : PositiveVertical w) :
    Q.Pure q k.matching (k.value F) 0 := by
  obtain ⟨a, u, v⟩ := Q.flat k h
  rw [v s] at u
  exact u.cast (by rfl)

variable [Finite J] {p : J → Ends} {c : J → Inset} {I : J → Type}
variable {d : J → Degree}

lemma sky_pluggingDegree (k : Barrel.Configuration p q c w) (h : k.Planar) (s : k.Vertical) :
    Q.PluggingDegree P k 0 :=
  let ⟨_, u, v⟩ := Q.plug k h
  fun f => (u f).cast (by rw [v s])

variable {b : ∀ j, Coloring (I j)} {x : ∀ j, (F.disk (p j)).Dotted (I j)}

lemma plug_realizes (k : Barrel.Configuration p q c w) (h : k.Planar)
    (f : ∀ j, Q.Realizes (p j) (b j) (x j) (d j)) :
    ∃ a : ℤ, Q.Realizes q (k.matching b) (k.dotted P x) ((0, a) + ∑ᶠ j, d j) :=
  let ⟨_, u, _⟩ := Q.plug k h
  ⟨_, u f⟩

lemma plug_sky (k : Barrel.Configuration p q c w) (h : k.Planar) (s : k.Vertical)
    (f : ∀ j, Q.Realizes (p j) (b j) (x j) (d j)) :
    Q.Realizes q (k.matching b) (k.dotted P x) (∑ᶠ j, d j) :=
  (Q.sky_pluggingDegree k h s f).cast (zero_add _)

lemma plug_zero (k : Barrel.Configuration p q c w) (h : k.Planar) (s : k.Vertical)
    (f : ∀ j, Q.Realizes (p j) (b j) (x j) 0) :
    Q.Realizes q (k.matching b) (k.dotted P x) 0 :=
  (Q.plug_sky (d := fun _ => 0) k h s f).cast (by simp)

end PlanarRealization
end ExoticSphere.Disk.Matching

end

end OAI.Geometry

/-! ## Detecting a blank seam -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle ExoticSphere.Disk.Barrel
open Function Skein.CylinderReparam ExoticSphere.Disk.Matching

namespace ExoticSphere.Disk.Matching

variable {I : Type}

namespace Coloring

def SeparatesSides (b : Coloring I) : Prop :=
  ∃ x, (∀ c ∈ b.west x, c = false) ∧ (∀ c ∈ b.east x, c = true)

lemma SeparatesSides.similar {a b : Coloring I} (d : SeparatesSides a) (t : a.Similar b) :
    SeparatesSides b := by
  obtain ⟨x, h⟩ := d
  use t.equivalence.e x
  rwa [t.equivalence.west, t.equivalence.east]

abbrev side (b : Coloring I) : Bool → b.color → List Bool :=
  both b.west b.east

lemma Equivalence.side {a b : Coloring I} (t : a.Equivalence b) (s x) :
    b.side s (t.e x) = a.side s x := by
  cases s
  · exact t.west x
  · exact t.east x

end Coloring

namespace Pairing

abbrev reflect (s : Matching.Pairing I) : Matching.Pairing I := ⟨_, s.east, s.west, s.mark⟩

lemma Noncrossing.reflect {s : Matching.Pairing I} (h : s.Noncrossing) : s.reflect.Noncrossing :=
  ⟨h.finite, fun a => le_trans (le_of_eq (Nat.add_comm ..)) (h.twice a),
    fun f => (h.tally f).symm, fun f => (h.planar f).symm⟩

variable (s : Matching.Pairing I)

lemma separatesSides_iff : s.coloring.SeparatesSides ↔ s.west.Disjoint s.east := by
  classical
  constructor
  · rintro ⟨f, L, R⟩
    exact fun a h k => Bool.false_ne_true
      ((L _ (List.mem_map.mpr ⟨a, h, rfl⟩)).symm.trans (R _ (List.mem_map.mpr ⟨a, k, rfl⟩)))
  · intro h
    refine ⟨fun a => decide (a ∈ s.east), ?_, ?_⟩
    · intro _ m; obtain ⟨a, k, rfl⟩ := List.mem_map.mp m
      exact decide_eq_false (fun t => h k t)
    · intro _ m; obtain ⟨a, k, rfl⟩ := List.mem_map.mp m
      exact decide_eq_true k

lemma Noncrossing.west_two {s : Matching.Pairing I} (h : s.Noncrossing)
    (both : ∀ f : s.name → Bool, ∃ c, s.west.map f = [c, c]) : s.west.Disjoint s.east := by
  classical
  have len : s.west.length = 2 := by
    obtain ⟨c, e⟩ := both (fun _ => false)
    rw [← List.length_map (f := fun _ => false), e]
    rfl
  obtain ⟨a, b, l⟩ := List.length_eq_two.mp len
  have eq : b = a := by
    obtain ⟨c, e⟩ := both (fun x => decide (x = a))
    rw [l] at e
    have t : decide (b = a) = decide (a = a) :=
      (List.cons.inj (List.cons.inj e).2).1.trans (List.cons.inj e).1.symm
    simpa using t
  subst b
  have t := h.twice a
  have n : a ∉ s.east := by simpa [l, List.count_eq_zero] using t
  rw [l]
  simp [n]

lemma Noncrossing.side_two {s : Matching.Pairing I} (h : s.Noncrossing) (r : Bool)
    (both : ∀ x, ∃ c, s.coloring.side r x = [c, c]) : s.coloring.SeparatesSides := by
  rw [separatesSides_iff]
  cases r
  · exact h.west_two both
  · exact (h.reflect.west_two both).symm

section

variable {G : Type} [Group G]

private lemma alternatingProduct_trivial (b : Bool) (xs : List G) (h : ∀ x ∈ xs, x = 1) :
    alternatingProduct b xs = 1 := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e, k⟩ := List.forall_mem_cons.mp h
    rw [alternatingProduct, ih _ k, e]
    simp

end

variable {p : s.name → Prop} (L : ∀ a ∈ s.west, p a)

private abbrev cutWest : Matching.Pairing Empty :=
  ⟨Subtype p, s.west.attachWith p L, [], Empty.elim⟩

variable (R : ∀ a ∈ s.east, ¬p a)

include R in
private lemma check_cutWest {G : Type} [Group G] (h : s.Check G) :
    (cutWest s L).Check G := by
  classical
  intro f
  change alternatingProduct true ((s.west.attachWith p L).map f) = 1
  let g (a) := if m : p a then f ⟨a, m⟩ else 1
  have e : (s.west.attachWith p L).map f = s.west.map g := by
    have : f = fun a => g a.val := funext fun a => by simp [g, a.property]
    rw [this]
    exact List.attachWith_map_val (f := g) L
  rw [e, h g]
  apply alternatingProduct_trivial
  intro _ m
  obtain ⟨a, k, rfl⟩ := List.mem_map.mp m
  exact dite_eq_right (R a k)

private lemma twice_cutWest (h : s.Noncrossing) [BEq (Subtype p)] [LawfulBEq (Subtype p)]
    (a : Subtype p) :
    (s.west.attachWith p L).count a ≤ 2 := by
  classical
  rw [← List.count_map_of_injective _ _ (@Subtype.val_injective _ p),
    List.attachWith_map_subtype_val]
  exact le_trans (Nat.le_add_right ..) (h.twice a.val)

include R in
private lemma noncrossing_cutWest (h : s.Noncrossing) : (cutWest s L).Noncrossing := by
  have := h.finite
  refine ⟨inferInstanceAs (Finite (Subtype p)), ?_,
    check_cutWest s L R h.tally, check_cutWest s L R h.planar⟩
  intro _ _ a
  exact le_trans (le_of_eq (by simp only [cutWest, List.count_nil, Nat.add_zero]))
    (twice_cutWest s L h a)

private abbrev cutEast : Matching.Pairing Empty :=
  (cutWest s.reflect (p := fun a => ¬p a) R).reflect

include L in
private lemma noncrossing_cutEast (h : s.Noncrossing) : (cutEast s R).Noncrossing :=
  (noncrossing_cutWest _ _ (fun _ k e => e (L _ k)) h.reflect).reflect

private lemma cut_similar :
    s.coloring.erase.Similar ((cutWest s L).coloring.stack (cutEast s R).coloring).erase := by
  classical
  let a := (cutWest s L).coloring
  let b := (cutEast s R).coloring
  let pair : a.color × b.color ≃ Coloring.CompatibleColors a b :=
    ⟨fun x => ⟨x.1, x.2, rfl⟩, fun y => (y.l, y.r), fun _ => rfl, fun _ => rfl⟩
  let e : s.coloring.color ≃ a.color × b.color :=
    ((Equiv.sumCompl p).symm.arrowCongr (.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  exact ⟨⟨e.trans pair,
    fun x => List.attachWith_map_val (f := x) L,
    fun x => List.attachWith_map_val (f := x) R, fun i => i.elim⟩⟩

lemma Noncrossing.split {s : Matching.Pairing I} (h : s.Noncrossing)
    (d : s.coloring.SeparatesSides) :
    ∃ a b : Matching.Pairing Empty, a.Noncrossing ∧ b.Noncrossing ∧ a.east = [] ∧ b.west = [] ∧
      s.coloring.erase.Similar (a.coloring.stack b.coloring).erase := by
  let p (a) := a ∈ s.west
  have l : ∀ a ∈ s.west, p a := fun _ => id
  have r : ∀ a ∈ s.east, ¬p a := fun _ k m => (s.separatesSides_iff.mp d) m k
  exact ⟨_, _, noncrossing_cutWest s l r h, noncrossing_cutEast s l r h, rfl, rfl,
      cut_similar s l r⟩

end Pairing

namespace Coloring

variable {b : Coloring I} {p : Ends}

lemma TemperleyLieb.side_two (h : b.TemperleyLieb) (r : Bool)
    (both : ∀ x, ∃ c, b.side r x = [c, c]) : b.SeparatesSides := by
  obtain ⟨s, k, t⟩ := h
  refine (k.side_two r ?_).similar t.symm
  intro x
  rw [← t.symm.equivalence.side r x]
  exact both _

lemma Fits.split (h : b.Fits p) (d : b.SeparatesSides) (l : p.l.charge = 0) :
    ∃ u v : Coloring Empty, u.Fits ⟨p.l, .nil⟩ ∧ v.Fits ⟨.nil, p.r⟩ ∧
      b.erase.Similar (u.stack v).erase := by
  obtain ⟨s, k, t⟩ := h.temperleyLieb
  obtain ⟨a, c, ka, kc, L, R, e⟩ := k.split (d.similar t)
  have f := t.erase.trans e
  have w := h.erase.width.to f
  let x := f.equivalence.e h.erase.temperleyLieb.nonempty.some
  have nl := (a.width.1 x.l).symm.trans (w.1 x)
  have nr := (c.width.2 x.r).symm.trans (w.2 x)
  exact ⟨_, _,
    ka.fits l nl (by rw [L]; rfl),
    kc.fits (l.symm.trans h.balanced) (by rw [R]; rfl) nr, f⟩

end Coloring

end ExoticSphere.Disk.Matching

namespace ExoticSphere.Disk.Barrel.Configuration

variable {J : Type} {p : J → Ends} {q : Ends} {c : J → Inset} {w : BarrelFrame} {I : J → Type}

lemma side (k : Barrel.Configuration p q c w) (b : ∀ j, Matching.Coloring (I j)) (r)
    (x : k.Coloring b) :
    (k.matching b).side r x = List.ofFn fun i => x.color (q.endpoint r i) := by
  cases r <;> rfl

structure BlankSeam (k : Barrel.Configuration p q c w) (b : ∀ j, Matching.Coloring (I j))
    (r : Bool) :
    Prop where
  planar : k.Planar
  two : (q.side r).n = 2
  zero : (q.side r).charge = 0
  color (x : k.Coloring b) (i j) : x.color (q.endpoint r i) = x.color (q.endpoint r j)

namespace BlankSeam

variable {k : Barrel.Configuration p q c w} {b : ∀ j, Matching.Coloring (I j)} {r : Bool}

lemma divide (h : k.BlankSeam b r) (t : (k.matching b).TemperleyLieb) :
    (k.matching b).SeparatesSides := by
  apply t.side_two r
  intro x
  rw [k.side]
  suffices ∀ {n : ℕ}, n = 2 → ∀ f : Fin n → Bool,
      (∀ i j, f i = f j) → ∃ c, List.ofFn f = [c, c] from
    this h.two _ (h.color x)
  rintro _ rfl f C
  exact ⟨f 0, by simp [C 1 0]⟩

lemma left (h : k.BlankSeam b r) (bal : q.Balanced) : q.l.charge = 0 := by
  cases r
  · exact h.zero
  · exact bal.trans h.zero

end BlankSeam
end ExoticSphere.Disk.Barrel.Configuration

namespace Skein.TangleOperad

/-- The object splits through a blank seam, with a sample way on each side. -/
structure FactorsThroughEmpty (F : TangleOperad) (q : Ends) (z : F.disk q) : Prop where
  left : Nonempty (Ends.DiskTangle ⟨q.l, .nil⟩)
  right : Nonempty (Ends.DiskTangle ⟨.nil, q.r⟩)
  like : ∃ x y, ∀ g, (F.disk q).Isomorphic z (F.composeDiskObjects q.l .nil q.r g x y)

end Skein.TangleOperad

namespace ExoticSphere.Disk.Matching.PlanarRealization

variable {F : Skein.TangleOperad} {P : F.OperadLaws} (Q : PlanarRealization F P) {q : Ends}

lemma split {I : Type} {b : Coloring I} {x d} (h : Q.Realizes q b x d)
    (s : b.SeparatesSides) (l : q.l.charge = 0) : F.FactorsThroughEmpty q x.obj := by
  obtain ⟨_, _, a, c, f⟩ := h.fits.split s l
  obtain ⟨y, hy⟩ := Q.exists_pure a d
  obtain ⟨z, hz⟩ := Q.exists_pure c 0
  exact ⟨hy.way, hz.way, y, z, fun g =>
    (h.erase.similar f).like ((Q.stitch_pure hy hz g).cast (add_zero _))⟩

variable {J : Type} [Finite J] {p : J → Ends} {c : J → Inset} {w : BarrelFrame} {r : Bool}
variable {k : Barrel.Configuration p q c w}

lemma bush_marks {I : J → Type} {b : ∀ j, Coloring (I j)}
    {x : ∀ j, (F.disk (p j)).Dotted (I j)}
    (h : k.BlankSeam b r) (t : ∀ j, ∃ d, Q.Realizes (p j) (b j) (x j) d) :
    F.FactorsThroughEmpty q (k.dotted P x).obj := by
  choose d hd using t
  obtain ⟨_, f⟩ := Q.plug_realizes k h.planar hd
  exact Q.split f (h.divide f.temperleyLieb) (h.left f.balanced)

lemma splits_at_blank_seam {b : J → Coloring Empty} {x : ∀ j, F.disk (p j)}
    (h : k.BlankSeam b r) (t : ∀ j, ∃ d, Q.Pure (p j) (b j) (x j) d) :
    F.FactorsThroughEmpty q (k.value F x) :=
  Q.bush_marks h t

end ExoticSphere.Disk.Matching.PlanarRealization

end

end OAI.Geometry

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Matching
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Barrel
open Skein.SignedDisk

variable {F : Skein.TangleOperad} (P : F.OperadLaws)

lemma binaryMap_eq (z : Bool → Site) (c : Site) (d : BinaryPlacement (z false) (z true) c) :
    binaryMap P d =
    P.two (fun i => Skein.TangleOperad.Color.ofBackground (unphased (z i)))
      (Skein.TangleOperad.Color.ofBackground (unphased c)) (Skein.Cylinder.binaryAt z d) := by
  obtain ⟨l, r, rfl⟩ := Skein.Cylinder.pairSite_ex z
  rfl

lemma stitch_half (T : TangleOperations) (l m r : Barrel.Boundary) :
    P.composeDisks l m r .half = binaryMap P (T.stack l.config m.config r.config) := by
  unfold Skein.TangleOperad.OperadLaws.composeDisks
  rw [stacking_half l m r T]
  exact (binaryMap_eq P (fun i => (bands l m r i).site) (Ends.mk l r).site _).symm

variable {T : TangleOperations} {J : Juxtaposition T} {p : Bool → Ends}

structure StackingLayout (J : Juxtaposition T) (p : Bool → Ends) where
  axis : OrderedPair
  level (b : Bool) (x : Manifold.Collars.DiskPoint) :
    x ∈ (T.union axis.toSplitPlace ((p false).side b).config ((p true).side b).config).sites →
    x.val 1 = 0

namespace StackingLayout

variable (y : StackingLayout J p)

abbrev mouth (b : Bool) : Boundary :=
  ⟨J.cat y.axis ((p false).side b).toOrderedConfig ((p true).side b).toOrderedConfig, y.level b⟩

abbrev out : Ends := ⟨y.mouth false, y.mouth true⟩

abbrev move := Composition.beside (J := J) y.axis
  (p false).l.toOrderedConfig (p false).r.toOrderedConfig (p true).l.toOrderedConfig
    (p true).r.toOrderedConfig

abbrev operation : BinaryPlacement (p false).site (p true).site y.out.site := y.move.actual

abbrev op : Insertion (ports p) y.out.sig :=
  Skein.Cylinder.binaryAt (fun i => (p i).site) y.operation

abbrev bi (P : F.OperadLaws) :
    Morita.BundledCategory.Bifunctor (F.disk (p false)) (F.disk (p true)) (F.disk y.out) :=
  P.two (indices p) y.out.index y.op

lemma bi_eq : y.bi P = binaryMap P y.operation :=
  (binaryMap_eq P (fun i => (p i).site) y.out.site y.operation).symm

end StackingLayout

def GradedRealization.Horizontal (Q : GradedRealization F) (P : F.OperadLaws)
    (J : Juxtaposition T) :
    Prop :=
  ∀ {p} (y : StackingLayout J p) {I K : Type} {a : Coloring I} {b : Coloring K} {u v d e},
    Q.Realizes (p false) a u d → Q.Realizes (p true) b v e →
    Q.Realizes y.out (a.horizontal b) ((y.bi P).dotted₂ u v) (d+e)

def GradedRealization.FlatRule (Q : GradedRealization F) : Prop :=
  ∀ {q w} (k : Barrel.Tangle q w), Flat w →
    ∃ a : ℤ, Q.Pure q k.matching (k.value F) (0, a) ∧ (PositiveVertical w → a = 0)

structure GradedRealization.CompositionLaws (Q : GradedRealization F) (P : F.OperadLaws)
    (J : Juxtaposition T) :
    Prop where
  flat : Q.FlatRule
  stitch : Q.VerticalComposition P
  horizontal : Q.Horizontal P J

end Disk.Matching

end

end OAI.Geometry.ExoticSphere
