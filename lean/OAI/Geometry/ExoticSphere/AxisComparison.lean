import OAI.Geometry.ExoticSphere.JetBounds.Handle

/-!
A torus reflection separates two spans by its opposite signs. Surjectivity in low degree then gives
strictness of a base change comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AxisComparison
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {J E : Morita.DGAlgebra} {e : Morita.AlgebraMorphism J E}
  {L R : Set (Morita.AlgebraCohomology E)}
variable {M : Morita.RightModule J}

set_option genInjectivity false

/-- Reflection test. -/
structure ReflectionTest (e : Morita.AlgebraMorphism J E)
    (L R : Set (Morita.AlgebraCohomology E)) where
  reflection : Morita.AlgebraFactorization e e
  left : ∀ z ∈ L, reflection.factor.ring z = z
  right : ∀ z ∈ R, reflection.factor.ring z = -z

lemma ReflectionTest.disjoint (h : ReflectionTest e L R)
    {x : Morita.Cohomology (e.extensionComplex M)} (l : Morita.FractionSpan e L x)
      (r : Morita.FractionSpan e R x) :
    x = 0 := by
  have one : h.reflection.cohomMap M x = x := by
    clear r
    induction l with
    | zero => exact map_zero _
    | add _ _ ih ig => rw [map_add,ih,ig]
    | generator _ _ p => rw [Morita.AlgebraFactorization.map_generator,h.left _ p]
  have two : h.reflection.cohomMap M x = -x := by
    clear one l
    induction r with
    | zero => rw [map_zero,neg_zero]
    | add _ _ ih ig => rw [map_add,ih,ig,neg_add]
    | generator _ _ p => rw [Morita.AlgebraFactorization.map_generator,h.right _ p,map_neg]
  have k : (2 : ℂ) • x = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact two.symm.trans one
  exact (smul_eq_zero.mp k).resolve_left (by norm_num)

end AxisComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AxisComparison
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {J E L R D : Morita.DGAlgebra} {e : Morita.AlgebraMorphism J E}
  {l : Morita.AlgebraMorphism J L} {r : Morita.AlgebraMorphism J R} {f : Morita.AlgebraMorphism J D}
variable {M : Morita.RightModule J}

lemma map_fractionSpan (s : Morita.AlgebraFactorization l e)
    {P : Set (Morita.AlgebraCohomology L)} {x : Morita.Cohomology (l.extensionComplex M)}
    (h : Morita.FractionSpan l P x) :
    Morita.FractionSpan e (s.factor.ring '' P) (s.cohomMap M x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | generator _ z p =>
    rw [Morita.AlgebraFactorization.map_generator]; exact .generator _ _ ⟨z, p, rfl⟩

lemma fractionSpan_triangle
    (s : Morita.AlgebraFactorization l e) (t : Morita.AlgebraFactorization l f)
      (u : Morita.AlgebraFactorization f e)
    (p : (t.factor.compose u.factor).MarkedIso s.factor)
    {P : Set (Morita.AlgebraCohomology L)} {x : Morita.Cohomology (l.extensionComplex M)}
    (h : Morita.FractionSpan l P x) :
    u.cohomMap M (t.cohomMap M x) = s.cohomMap M x := by
  induction h with
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ ih ig => rw [map_add,map_add,map_add,ih,ig]
  | generator _ z _ =>
    have h : u.factor.ring (t.factor.ring z) = s.factor.ring z :=
      (t.factor.compose_h _ _).symm.trans (p.map z)
    rw [Morita.AlgebraFactorization.map_generator, Morita.AlgebraFactorization.map_generator,
        Morita.AlgebraFactorization.map_generator, h]

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp
set_option genInjectivity false

structure BaseChangeDiagram (ls : Morita.AlgebraFactorization l e)
    (rs : Morita.AlgebraFactorization r e) where
  D : Morita.DGAlgebra
  f : Morita.AlgebraMorphism J D
  toTarget : Morita.AlgebraFactorization f e
  left : Morita.AlgebraFactorization l f
  right : Morita.AlgebraFactorization r f
  baseChange : Morita.BaseChangeSquare l r left.factor right.factor
  viaL : Nonempty ((left.factor.compose toTarget.factor).MarkedIso ls.factor)
  viaR : Nonempty ((right.factor.compose toTarget.factor).MarkedIso rs.factor)

variable {ls : Morita.AlgebraFactorization l e} {rs : Morita.AlgebraFactorization r e}
variable (p : BaseChangeDiagram ls rs)

def LowDegreeSurjectivity (P : Set (Morita.AlgebraCohomology R)) : Prop :=
  ∀ (M : Morita.RightModule J) n, M.VanishesBelow n → ∀ g, totalDegree g ≤ n + 1 →
    ∀ x, Morita.Homogeneous g x →
      ∃ y z, Morita.Homogeneous g y ∧ Morita.Homogeneous g z ∧ Morita.FractionSpan l Set.univ y ∧
        Morita.FractionSpan r P z ∧
        p.left.cohomMap M y - p.right.cohomMap M z = x

theorem BaseChangeDiagram.strict (b : Morita.HasModuleCounits) (d : Morita.HasCofiberModels)
    (l1 : Morita.LeftStrict l) (r1 : Morita.LeftStrict r)
    (l2 : Morita.LeftStrict ls.factor) (r2 : Morita.LeftStrict rs.factor)
    {P : Set (Morita.AlgebraCohomology R)} (openDeck : LowDegreeSurjectivity p P)
    (h : ReflectionTest e (ls.factor.ring '' Set.univ) (rs.factor.ring '' P)) :
    Morita.LeftStrict p.toTarget.factor := by
  have sf := (l1.comp (p.baseChange.vertical.strict r1)).path p.left.commutes.some
  have se := (l1.comp l2).path ls.commutes.some
  apply p.toTarget.strict b d sf
  intro M n m
  constructor
  · intro g low x gx zero
    obtain ⟨y, z, gy, gz, ry, rz, rfl⟩ := openDeck M n m g low x gx
    rw [map_sub,
      fractionSpan_triangle ls p.left p.toTarget p.viaL.some ry,
      fractionSpan_triangle rs p.right p.toTarget p.viaR.some rz] at zero
    have eq := sub_eq_zero.mp zero
    have vanish : ls.cohomMap M y = 0 :=
      h.disjoint (map_fractionSpan ls ry)
        (by rw [eq]; exact map_fractionSpan rs rz)
    rw [(ls.coneBound l1 l2 m).inj low gy vanish,
      (rs.coneBound r1 r2 m).inj low gz (eq.symm.trans vanish),
      map_zero, map_zero, sub_self]
  · intro g low x gx
    obtain ⟨y, gy, w⟩ := (se m).surj low gx
    exact ⟨_, (p.f.pointedBimodule.pairRight M).map_degree gy, (p.toTarget.map_point y).trans w⟩

end AxisComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AxisComparison
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open JetBounds Manifold.TorusGluing

attribute [local irreducible] Morita.QuasiFunctor.compose
set_option genInjectivity false

variable {E : Morita.DGAlgebra} {r : SlotEstimate E}

structure TorusAction (r : SlotEstimate E) where
  turn : TorusMatrix → Morita.AlgebraMorphism E E
  comp (u v) : Nonempty (((turn v).compose (turn u)).MarkedIso (turn (u * v)))
  base : Nonempty ((turn 1).MarkedIso E.identity)
  fixed (u) : Nonempty ((r.slotMap.compose (turn u)).MarkedIso r.slotMap)
  bare (u) : Morita.UniversalPairingIso (turn u).pointedBimodule

structure CompatibleActions {r : SlotEstimate E} (base : TorusMatrix → Morita.AlgebraMorphism E E)
    (d : InvertFirstJet r) where
  original : TorusAction r
  localized : TorusAction d.estimate
  base_turn (u) : Nonempty ((original.turn u).MarkedIso (base u))
  localize_commutes (u) : Nonempty ((d.localizedSlot.map.compose (localized.turn u)).MarkedIso ((original.turn u).compose d.localizedSlot.map))

def generators (r : SlotEstimate E) : Set (Morita.AlgebraCohomology r.classical) :=
  Set.range fun i => r.exteriorBasis.basis {i}

def firstReflection (k : ℤ) : TorusMatrix := ⟨-1, k, 0, 1, by simp⟩

def secondReflection (k : ℤ) : TorusMatrix := ⟨1, k, 0, -1, by simp⟩

structure SignRule (w : TorusAction r) : Prop where
  fixes_first (k) (z) : (w.turn (firstReflection k)).ring (r.comparison.ring z) = r.comparison.ring z
  negates_second (k) (z) (h : z ∈ generators r) : (w.turn (secondReflection k)).ring (r.comparison.ring z) = -(r.comparison.ring z)

open Incidence Decomposition

lemma reflects (s : Slot) :
    ∃ k l, firstReflection k * flipSlot s = flipSlot s * secondReflection l := by
  rw [flipSlot]
  split
  · exact ⟨-1, 1, rfl⟩
  · exact ⟨0, 0, rfl⟩

def canonicalMap (r : SlotEstimate E) : Morita.AlgebraFactorization r.holonomy r.slotMap :=
  ⟨r.comparison, ⟨.refl r.slotMap⟩⟩

def TorusAction.twistedMap (w : TorusAction r) (u : TorusMatrix) :
    Morita.AlgebraFactorization r.holonomy r.slotMap :=
  ⟨r.comparison.compose (w.turn u), ⟨(Morita.QuasiFunctor.MarkedIso.assoc ..).trans
        (w.fixed u).some⟩⟩

namespace TorusAction
variable (w : TorusAction r)

lemma act (u v) (z) :
    (w.turn (u*v)).ring z = (w.turn u).ring ((w.turn v).ring z) :=
  (Morita.algebraMap_eq_of_equivalent (w.comp u v).some z).symm.trans (Morita.comp_algebraMap ..)

abbrev BaseChangeDiagramAt (s : Slot) :=
  BaseChangeDiagram (canonicalMap r) (w.twistedMap (flipSlot s))

lemma strict (b : Morita.HasModuleCounits) (d : Morita.HasCofiberModels) (sg : SignRule w)
    {s : Slot}
    (p : w.BaseChangeDiagramAt s) (o : LowDegreeSurjectivity p (generators r)) :
    Morita.LeftStrict p.toTarget.factor := by
  obtain ⟨k, l, h⟩ := reflects s
  refine p.strict b d r.exteriorBasis.strict r.exteriorBasis.strict r.strict
    (show Morita.LeftStrict (r.comparison.compose _) from r.strict.comp ((w.bare _).cofiberBound 1)) o
    ⟨⟨w.turn (firstReflection k), w.fixed _⟩, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact sg.fixes_first k z
  · rintro _ ⟨z, hz, rfl⟩
    change (w.turn (firstReflection k)).ring ((r.comparison.compose (w.turn (flipSlot s))).ring z)
      = -((r.comparison.compose (w.turn (flipSlot s))).ring z)
    rw [Morita.comp_algebraMap, ← act, h, act, sg.negates_second l z hz, map_neg]

structure SlotBaseChange where
  atSlot (s : Slot) : w.BaseChangeDiagramAt s
  surjectivity (s) : LowDegreeSurjectivity (atSlot s) (generators r)

end TorusAction

end AxisComparison

end

end OAI.Geometry.ExoticSphere
