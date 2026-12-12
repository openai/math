import OAI.Geometry.Skein.FamiliesOfLabels

/-!
A coherent lift on an essentially surjective family of boundaries extends to the full composition
system.
-/

/-! ## Core extension -/

namespace OAI.Geometry.Skein.DiskEnhancement.CompositionSystem

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.CategoryTheory.DG.MarkedDG DGModel

variable {N M I : Type*} {L : CompositionSystem N} {R : CompositionSystem M}
variable {f : N → M} {F : L.Map R f}
variable (A : L.Lift) (B : R.Lift)

def Map.along (F : L.Map R f) (i : I → N) :
    (L.along i).Map R (f ∘ i) where
  cell x y := F.cell (i x) (i y)
  mul x y z := F.mul (i x) (i y) (i z)
  assoc a b c := F.assoc a b c

namespace Lift

variable {x y z w : N}
universe u

def stack (G : LaxLabels.{u} MarkedDG) (a : G.obj (A.cat x y)) (b : G.obj (A.cat y z)) :
    G.obj (A.cat x z) :=
  G.map (A.mul ..) (G.pair a b)

def modelObject (G : LaxLabels.{u} MarkedDG) (a : L.Label x y) : G.obj (A.cat x y) :=
  G.labelOfObj a

lemma laxLabels_prefix (G : LaxLabels.{u} MarkedDG) (a : L.Label x y) (b : G.obj (A.cat y z)) :
    G.map (A.prefixBy a z) b = A.stack G (A.modelObject G a) b := by
  rw [Lift.prefixBy, LaxLabels.map_comp, map_factorR]; rfl

lemma laxLabels_append (G : LaxLabels.{u} MarkedDG) (a : G.obj (A.cat x y)) (b : L.Label y z) :
    G.map (A.appendBy x b) a = A.stack G a (A.modelObject G b) := by
  rw [Lift.appendBy, LaxLabels.map_comp, map_factorL]; rfl

variable {T : LabelFamily}

lemma valueAt_stack (a : T.obj (A.cat x y)) (b : T.obj (A.cat y z)) (i) :
    T.valueAt (A.stack T.toLaxLabels a b) i = L.stack (T.valueAt a i) (T.valueAt b i) := by
  rw [Lift.stack, T.valueAt_map, T.valueAt_pair, A.mul_obj]

lemma valueAt_modelObject (a : L.Label x y) (i) :
    T.valueAt (A.modelObject T.toLaxLabels a) i = a := T.valueAt_pureLabel ..

lemma Associative.relatedBy {A : L.Lift} (s : A.Associative)
    (a : T.obj (A.cat x y)) (b : T.obj (A.cat y z)) (c : T.obj (A.cat z w)) :
    (A.cell x w).RelatedBy T
      (A.stack T.toLaxLabels (A.stack T.toLaxLabels a b) c)
      (A.stack T.toLaxLabels a (A.stack T.toLaxLabels b c))
      (fun i => L.assoc (T.valueAt a i) (T.valueAt b i) (T.valueAt c i)) := by
  have v := (s x y z w).eval T (T.pair (T.pair a b) c)
  simp only [LaxLabels.map_comp, LaxLabels.map_tensor, LaxLabels.map_id, LaxLabels.assoc,
      T.valueAt_pair] at v
  exact v

namespace ExtendFromCore

structure ComponentLift (F : L.Map R f) (x y : N) where
  cellMap : A.cat x y ⟶ B.cat (f x) (f y)
  over : Over (A.cell x y) (B.cell ..) cellMap (F.cell x y)

structure MatchedLabels (F : L.Map R f) (T : LabelFamily) (x y : N) where
  a : T.obj (A.cat x y)
  b : T.obj (B.cat (f x) (f y))
  agree (i) : (F.cell x y).obj (T.valueAt a i) = T.valueAt b i

variable {A B}

def MatchedLabels.stack (u : MatchedLabels A B F T x y) (v : MatchedLabels A B F T y z) :
    MatchedLabels A B F T x z where
  a := A.stack T.toLaxLabels u.a v.a
  b := B.stack T.toLaxLabels u.b v.b
  agree i := by rw [A.valueAt_stack,B.valueAt_stack,F.stack,u.agree,v.agree]

def pureLabel (a : L.Label x y) : MatchedLabels A B F T x y where
  a := A.modelObject T.toLaxLabels a
  b := B.modelObject T.toLaxLabels ((F.cell x y).obj a)
  agree i := by rw [A.valueAt_modelObject,B.valueAt_modelObject]

namespace ComponentLift

def MapsLabels (d : ComponentLift A B F x y) (u : MatchedLabels A B F T x y) : Prop :=
  T.map d.cellMap u.a = u.b

def input (d : ComponentLift A B F x y) (a : T.obj (A.cat x y)) : MatchedLabels A B F T x y :=
  ⟨a, T.map d.cellMap a, fun _ => (d.over.valueAt ..).symm⟩

lemma mapsLabels_pureLabel (d : ComponentLift A B F x y) (a : L.Label x y) :
    d.MapsLabels (T := T) (pureLabel a) := by
  change T.map _ (T.labelOfObj _) = T.labelOfObj _
  rw [LaxLabels.map_labelOfObj, d.over.obj]

lemma ext {d e : ComponentLift A B F x y}
    (h : ∀ ⦃T : LabelFamily⦄ ⦃u : MatchedLabels A B F T x y⦄, d.MapsLabels u → e.MapsLabels u) : d =
      e := by
  have : e.cellMap = d.cellMap := LabelFamily.atom_ext fun _ a => h (u := d.input a) rfl
  cases d; cases e
  congr
  exact this.symm

lemma generationCriterion (d : ComponentLift A B F x w) (s : A.Associative) (t : B.Associative)
    (u : MatchedLabels A B F T x y) (v : MatchedLabels A B F T y z)
      (r : MatchedLabels A B F T z w) :
    d.MapsLabels ((u.stack v).stack r) ↔ d.MapsLabels (u.stack (v.stack r)) := by
  have l := (s.relatedBy u.a v.a r.a).post d.over
  simp only [F.assoc, u.agree, v.agree, r.agree] at l

  have b := t.relatedBy u.b v.b r.b
  dsimp only [MapsLabels, MatchedLabels.stack]
  constructor
  · intro h; rw [h] at l; exact l.eq b
  · intro h; rw [h] at l; exact l.symm.eq b.symm

end ComponentLift

variable {U : L.UnitConstraints} {V : R.UnitConstraints} (p : F.Preserves U V)

include p in
lemma prefix_solver (a : L.Label x y) (h : U.Invertible a) (d : ComponentLift A B F x z) :
    ∃ e : ComponentLift A B F y z, ∀ ⦃T : LabelFamily⦄ (u : MatchedLabels A B F T y z),
      e.MapsLabels u ↔ d.MapsLabels ((pureLabel a).stack u) := by
  have k := B.prefix_over ((F.cell x y).obj a) (f z)
  have ff := ((p.arm h).prefix_dk (f z)).qff
  obtain ⟨r, q, eq⟩ := k.post_lift ff (ψ := F.cell y z)
    (by rw [← F.prefix_nat]; exact (A.prefix_over a z).comp d.over)
  refine ⟨⟨r, q⟩, ?_⟩
  intro T u
  dsimp only [ComponentLift.MapsLabels, MatchedLabels.stack, pureLabel]
  rw [← A.laxLabels_prefix, ← B.laxLabels_prefix, ← LaxLabels.map_comp, ← eq, LaxLabels.map_comp]
  exact ⟨fun e => congrArg _ e, T.reflect (k.ff ff) (fun i => by rw [q.valueAt, u.agree])⟩

include p in
lemma append_solver (a : L.Label y z) (h : U.Invertible a) (d : ComponentLift A B F x z) :
    ∃ e : ComponentLift A B F x y, ∀ ⦃T : LabelFamily⦄ (u : MatchedLabels A B F T x y),
      e.MapsLabels u ↔ d.MapsLabels (u.stack (pureLabel a)) := by
  have k := B.append_over (f x) ((F.cell y z).obj a)
  have ff := ((p.arm h).append_dk (f x)).qff
  obtain ⟨r, q, eq⟩ := k.post_lift ff (ψ := F.cell x y)
    (by rw [← F.append_nat]; exact (A.append_over x a).comp d.over)
  refine ⟨⟨r, q⟩, ?_⟩
  intro T u
  dsimp only [ComponentLift.MapsLabels, MatchedLabels.stack, pureLabel]
  rw [← A.laxLabels_append, ← B.laxLabels_append, ← LaxLabels.map_comp, ← eq, LaxLabels.map_comp]
  exact ⟨fun e => congrArg _ e, T.reflect (k.ff ff) (fun i => by rw [q.valueAt, u.agree])⟩

def Factorization (d : ComponentLift A B F x y) (e : ComponentLift A B F y z)
    (r : ComponentLift A B F x z) :
    Prop :=
  ∀ ⦃T : LabelFamily⦄ ⦃u : MatchedLabels A B F T x y⦄ ⦃v : MatchedLabels A B F T y z⦄,
    d.MapsLabels u → e.MapsLabels v → r.MapsLabels (u.stack v)

def Square (d : ComponentLift A B F x y) (e : ComponentLift A B F y z)
    (r : ComponentLift A B F x z) :
    Prop :=
  A.mul x y z ≫ r.cellMap = (d.cellMap ⊗ₘ e.cellMap) ≫ B.mul ..

lemma Square.factorization {d : ComponentLift A B F x y} {e : ComponentLift A B F y z}
    {r : ComponentLift A B F x z}
    (h : Square d e r) : Factorization d e r := by
  intro T u v hu hv
  dsimp only [ComponentLift.MapsLabels, MatchedLabels.stack, Lift.stack]
  unfold ComponentLift.MapsLabels at hu hv
  rw [← LaxLabels.map_comp, h, LaxLabels.map_comp, LaxLabels.map_tensor, hu, hv]

lemma square_by {d : ComponentLift A B F x y} {e : ComponentLift A B F y w}
    {r : ComponentLift A B F x w}
    (a : L.Label y z) (arm : U.Invertible a) (j : ComponentLift A B F z w)
    (h : ∀ ⦃T : LabelFamily⦄ ⦃u : MatchedLabels A B F T x y⦄ ⦃v : MatchedLabels A B F T z w⦄,
      d.MapsLabels u → j.MapsLabels v →
        e.MapsLabels ((pureLabel a).stack v) ∧ r.MapsLabels (u.stack ((pureLabel a).stack v))) :
    Square d e r := by
  apply ((over_id _).tensor (A.prefix_over a w)).pre_cancel
    ((CohomologyCat.dk_of_iso _).tensor (arm.prefix_dk _)) ((A.mul_over ..).comp r.over)
  · rw [F.mul]; exact (d.over.tensor e.over).comp (B.mul_over ..)
  · apply LabelFamily.pair_ext
    intro T b c
    simp only [LaxLabels.map_comp, LaxLabels.map_tensor, LaxLabels.map_id, A.laxLabels_prefix]
    obtain ⟨l, m⟩ := h (u := d.input b) (v := j.input c) rfl rfl
    dsimp only [ComponentLift.MapsLabels, MatchedLabels.stack, pureLabel, ComponentLift.input] at l
    rw [l]
    exact m

variable {i : I → N}

lemma extension (s : A.Associative) (t : B.Associative) (p : F.Preserves U V)
    (h : U.EssentiallySurjective i)
    (base : ∀ j k, ComponentLift A B F (i j) (i k))
    (law : ∀ j k l, Factorization (base j k) (base k l) (base j l)) :
    ∃ d : ∀ x k, ComponentLift A B F x (i k),
      (∀ j k, d (i j) k = base j k) ∧
      ∀ x j k, Factorization (d x j) (base j k) (d x k) := by
  choose c a arm using h
  choose d test using fun x k => prefix_solver p (a x) (arm x) (base (c x) k)
  refine ⟨d, fun j k => (ComponentLift.ext ?_).symm, ?_⟩
  · intro T u hu
    exact (test (i j) k u).mpr (law _ _ _ (ComponentLift.mapsLabels_pureLabel ..) hu)
  · intro x j k T u v hu hv
    apply (test x k _).mpr
    apply (ComponentLift.generationCriterion _ s t ..).mp
    exact law _ _ _ ((test x j _).mp hu) hv

include p in
lemma homFamily (s : A.Associative) (t : B.Associative) (h : U.EssentiallySurjective i)
    (base : ∀ j k, ComponentLift A B F (i j) (i k))
    (law : ∀ j k l, Factorization (base j k) (base k l) (base j l)) :
    ∃ e : ∀ x y, ComponentLift A B F x y,
      (∀ j k, e (i j) (i k) = base j k) ∧
      ∀ x y z, Square (e x y) (e y z) (e x z) := by

  obtain ⟨d, respect, step⟩ := extension s t p h base law
  choose c a arm using show ∀ y, ∃ j, U.EquivalentBoundary y (i j) from
    fun y => let ⟨j, r⟩ := h y; ⟨j, r.symm⟩
  choose e test using fun x y => append_solver p (a y) (arm y) (d x (c y))
  have ed (x j) : e x (i j) = d x j := by
    refine (ComponentLift.ext ?_).symm
    intro T u hu
    exact (test x (i j) _).mpr (step x j _ hu (ComponentLift.mapsLabels_pureLabel ..))
  have middle (x j z) : Factorization (e x (i j)) (e (i j) z) (e x z) := by
    rw [ed]
    intro T u v hu hv
    apply (test x z _).mpr
    apply (ComponentLift.generationCriterion _ s t ..).mpr
    apply step _ _ _ hu
    rw [← respect]
    exact (test (i j) z _).mp hv
  refine ⟨e, fun j k => by rw [ed, respect], ?_⟩
  intro x y z
  apply square_by (a y) (arm y) (e (i (c y)) z)
  intro T u v hu hv
  refine ⟨middle _ _ _ (ComponentLift.mapsLabels_pureLabel ..) hv, ?_⟩
  apply (ComponentLift.generationCriterion _ s t ..).mp
  refine middle _ (c y) _ ?_ hv
  rw [ed]
  exact (test x y _).mp hu

end ExtendFromCore

variable {A B} {U : L.UnitConstraints} {V : R.UnitConstraints} {i : I → N}

def Map.along (u : A.Map B F) (i : I → N) :
    (A.along i).Map B (F.along i) where
  cell j k := u.cell (i j) (i k)
  over j k := u.over (i j) (i k)
  mul j k l := u.mul (i j) (i k) (i l)

open ExtendFromCore in
/-- Core extension. -/
theorem extend (s : A.Associative) (t : B.Associative)
    (p : F.Preserves U V) (h : U.EssentiallySurjective i)
    (b : (A.along i).Map B (F.along i)) :
    ∃ u : A.Map B F, u.along i = b := by
  let base (j k) : ComponentLift A B F (i j) (i k) := ⟨b.cell j k, b.over j k⟩
  obtain ⟨e, ok, sq⟩ := homFamily p s t h base fun j k l => Square.factorization (b.mul j k l)
  refine ⟨⟨fun x y => (e x y).cellMap, fun x y => (e x y).over, sq⟩, ?_⟩
  exact Lift.Map.ext fun j k => congrArg ComponentLift.cellMap (ok j k)

lemma core_ext (p : F.Preserves U V) (h : U.EssentiallySurjective i) {u v : A.Map B F}
    (e : ∀ j k, u.cell (i j) (i k) = v.cell (i j) (i k)) : u = v := by
  apply Lift.Map.ext
  intro x y
  obtain ⟨j, a, ha⟩ := h x
  obtain ⟨k, r⟩ := h y
  obtain ⟨b, hb⟩ := r.symm

  have m : u.cell (i j) y = v.cell (i j) y := by
    apply (B.append_over ..).post_cancel ((p.arm hb).append_dk _).qff (u.over ..) (v.over ..)
    rw [← u.append_nat, ← v.append_nat, e]
  apply (B.prefix_over ..).post_cancel ((p.arm ha).prefix_dk _).qff (u.over ..) (v.over ..)
  rw [← u.prefix_nat, ← v.prefix_nat, m]

lemma Rigid.of_core (h : U.EssentiallySurjective i) (r : (A.along i).Rigid) : A.Rigid := by
  constructor
  intro u v
  apply core_ext CompositionSystem.Map.Preserves.identity h
  intro j k
  have e : (u.along i).localize = (v.along i).localize :=
    Subsingleton.elim (h := r) _ _
  exact congrArg (fun w => w.cell j k) e

end Lift

end

end OAI.Geometry.Skein.DiskEnhancement.CompositionSystem
