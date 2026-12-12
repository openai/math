import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.MarkedTensor

/-!
Endpoint comparison along a cylinder defines monodromy. We show how it transports through products
and comparisons.
-/

/-! ## Monodromy of cylinders -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.Monodromy
attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

structure NaturalLoop (X : MarkedDG) where
  line (x : X.Obj) : ArrowUnit X.dg
  isNatural : Comparison (𝟙 X) (𝟙 X) line

namespace NaturalLoop
variable {X Y Z : MarkedDG}

lemma realizes_class (a : NaturalLoop X) (x) : RepresentsIso x x (a.line x) :=
  a.isNatural.representsIso x

lemma natural (a : NaturalLoop X) {x y p} (h : RepresentsIso x y p) :
    p * a.line y = a.line x * p := by
  simpa only [id_arrowUnit] using (a.isNatural.natural_arrowUnit h).symm

def Intertwines (a : NaturalLoop X) (b : NaturalLoop Y) (f : X ⟶ Y) : Prop :=
  ∀ x, f.arrowUnit (a.line x) = b.line (f.obj x)

def pair (a : NaturalLoop X) (b : NaturalLoop Y) : NaturalLoop (X ⊗ Y) where
  line x := tensorCode x.1 x.2 (a.line x.1) (b.line x.2)
  isNatural := by
    have h := a.isNatural.tensor b.isNatural
    rw [id_tensorHom_id] at h
    exact h

namespace Intertwines
variable {a : NaturalLoop X} {b : NaturalLoop Y} {c : NaturalLoop Z}

lemma via {f g} (h : a.Intertwines b f) {p} (v : Comparison f g p) :
    a.Intertwines b g := by
  intro x
  apply mul_left_cancel (a := p x)
  rw [v.natural_arrowUnit (a.realizes_class x), h x, b.natural (v.representsIso x)]

lemma comp {f g} (h : a.Intertwines b f) (k : b.Intertwines c g) :
    a.Intertwines c (f ≫ g) := by
  intro x
  rw [comp_arrowUnit, h, k, comp_obj]; rfl

lemma of_left {f g} (k : b.Intertwines c g) (h : a.Intertwines c (f ≫ g))
    (ff : QuasiFullyFaithful g) :
    a.Intertwines b f := by
  intro x
  apply ff.arrowUnit_inj (f.representsIso (a.realizes_class x)) (b.realizes_class _)
  rw [k, ← comp_arrowUnit, h, comp_obj]; rfl

end Intertwines
end NaturalLoop

/-- Cylinder on X. -/
structure Cylinder (X : DGCat) where
  tube : DGCat
  constantPath : X ⟶ tube
  eval (i : Bool) : tube ⟶ X
  eval_constant i : constantPath ≫ eval i = 𝟙 X
  dk : DGCat.DKEquivalence constantPath

namespace Cylinder
variable {X Y Z : DGCat} (A : Cylinder X) (B : Cylinder Y)

lemma strictEval_constant (i) : strict A.constantPath ≫ strict (A.eval i) = 𝟙 X.marked := by
  rw [← strict_comp, A.eval_constant, strict_id]

lemma at_dk (i) : DKEquivalence (strict (A.eval i)) := by
  apply ((dk_strict A.constantPath).mpr A.dk).of_comp_right
  rw [strictEval_constant]; apply dk_of_iso

private theorem exists_endpointComparison :
    ∃ p, Comparison (strict (A.eval false) ≫ strict A.constantPath) (𝟙 _) p ∧
      ∀ n, (strict (A.eval false)).arrowUnit (p n) = 1 :=
  (A.at_dk false).qff.comparison_lift (a := strict (A.eval false) ≫ strict A.constantPath)
    (b := 𝟙 _)
    (q := 1) (by rw [comparison_one, assoc, A.strictEval_constant, id_comp, comp_id])

def endpointComparison := A.exists_endpointComparison.choose

lemma endpointComparison_via :
    Comparison (strict (A.eval false) ≫ strict A.constantPath) (𝟙 _) A.endpointComparison :=
  A.exists_endpointComparison.choose_spec.1

lemma endpointComparison_says (n) :
    RepresentsIso (A.constantPath.obj ((A.eval false).obj n)) n (A.endpointComparison n) :=
  A.endpointComparison_via.representsIso n

lemma endpointComparison_zero (n) :
    (strict (A.eval false)).arrowUnit (A.endpointComparison n) = 1 :=
  A.exists_endpointComparison.choose_spec.2 _

lemma endpointComparison_eq {x n p} (h : RepresentsIso (A.constantPath.obj x) n p)
    (w : (strict (A.eval false)).arrowUnit p = 1) :
    A.endpointComparison n = p := by
  have q := (strict (A.eval false)).representsIso h
  have e : (strict (A.eval false)).obj (A.constantPath.obj x) = x :=
    show (strict A.constantPath ≫ strict (A.eval false)).obj x = x by rw [strictEval_constant,id_obj]; rfl
  rw [w, representsIso_one, e] at q
  subst x
  apply (A.at_dk false).qff.arrowUnit_inj (A.endpointComparison_says n) h
  rw [endpointComparison_zero, w]

lemma endpointComparison_constantPath (x) : A.endpointComparison (A.constantPath.obj x) = 1 :=
  A.endpointComparison_eq (representsIso_one.mpr rfl) (map_one _)

/-- Transport along each section. -/
def transport (n : A.tube.Obj) : ArrowUnit X.marked.dg :=
  (strict (A.eval true)).arrowUnit (A.endpointComparison n)

lemma transport_via : Comparison (strict (A.eval false)) (strict (A.eval true)) A.transport := by
  have v := A.endpointComparison_via.post (strict (A.eval true))
  rw [assoc, strictEval_constant, id_comp, comp_id] at v
  exact v

lemma transport_says (n) :
    RepresentsIso ((A.eval false).obj n) ((A.eval true).obj n) (A.transport n) :=
  A.transport_via.representsIso n

lemma transport_constantPath (x) : A.transport (A.constantPath.obj x) = 1 := by
  rw [transport, endpointComparison_constantPath, map_one]

lemma transport_map (f : X ⟶ Y) (g : A.tube ⟶ B.tube) (r : A.constantPath ≫ g = f ≫ B.constantPath)
    (e : ∀ i, g ≫ B.eval i = A.eval i ≫ f) (n) :
    (strict f).arrowUnit (A.transport n) = B.transport (g.obj n) := by
  have j : B.endpointComparison (g.obj n) = (strict g).arrowUnit (A.endpointComparison n) := by
    have h := (strict g).representsIso (A.endpointComparison_says n)
    change RepresentsIso ((A.constantPath ≫ g).obj _) _ _ at h
    rw [r] at h
    refine B.endpointComparison_eq h ?_
    rw [← comp_arrowUnit, ← strict_comp, e, strict_comp, comp_arrowUnit, endpointComparison_zero,
        map_one]
  rw [transport, transport, j, ← comp_arrowUnit, ← comp_arrowUnit, ← strict_comp, ← strict_comp, e]

end Cylinder

structure CylinderLoop {X} (A : Cylinder X) where
  endomorphism : A.tube ⟶ A.tube
  fixesEnds (i) : endomorphism ≫ A.eval i = A.eval i

namespace CylinderLoop
variable {X Y : DGCat} {A : Cylinder X} {B : Cylinder Y}

def monodromy (s : CylinderLoop A) : NaturalLoop X.marked where
  line x := A.transport (s.endomorphism.obj (A.constantPath.obj x))
  isNatural := by
    have v := A.transport_via.pre (strict A.constantPath ≫ strict s.endomorphism)
    rw [assoc, assoc, ← strict_comp (b := A.eval false), ← strict_comp (b := A.eval true),
      s.fixesEnds, s.fixesEnds, A.strictEval_constant, A.strictEval_constant] at v
    exact v

lemma id (s : CylinderLoop A) (e : s.endomorphism = 𝟙 _) (x) : s.monodromy.line x = 1 := by
  change A.transport (s.endomorphism.obj _) = _
  rw [e]
  exact A.transport_constantPath x

lemma transport (s : CylinderLoop A) (n) :
    A.transport (s.endomorphism.obj n) =
      s.monodromy.line ((A.eval false).obj n) * A.transport n := by
  have v :=
    A.transport_via.natural_arrowUnit ((strict s.endomorphism).representsIso
        (A.endpointComparison_says n))
  rw [← comp_arrowUnit, ← comp_arrowUnit, ← strict_comp, ← strict_comp, s.fixesEnds, s.fixesEnds,
    A.endpointComparison_zero, one_mul] at v
  exact v.symm

lemma comp (s t u : CylinderLoop A) (e : t.endomorphism ≫ u.endomorphism = s.endomorphism) (x) :
    s.monodromy.line x = u.monodromy.line x * t.monodromy.line x := by
  change A.transport (s.endomorphism.obj _) = _
  rw [← e]
  refine (u.transport (t.endomorphism.obj _)).trans ?_
  change u.monodromy.line ((A.constantPath ≫ t.endomorphism ≫ A.eval false).obj _) * _ = _
  rw [t.fixesEnds, A.eval_constant]
  rfl

structure Across (s : CylinderLoop A) (t : CylinderLoop B) (f : X ⟶ Y)
    (g : A.tube ⟶ B.tube) : Prop where
  constantPath : A.constantPath ≫ g = f ≫ B.constantPath
  eval (i) : g ≫ B.eval i = A.eval i ≫ f
  endomorphism : s.endomorphism ≫ g = g ≫ t.endomorphism

lemma Across.intertwines {s : CylinderLoop A} {t : CylinderLoop B} {f g} (h : Across s t f g) :
    s.monodromy.Intertwines t.monodromy (strict f) := by
  intro x
  refine (A.transport_map B f g h.constantPath h.eval (s.endomorphism.obj
        (A.constantPath.obj x))).trans ?_
  change B.transport ((A.constantPath ≫ s.endomorphism ≫ g).obj x) = _
  rw [h.endomorphism, ← assoc, h.constantPath]
  rfl

end CylinderLoop

namespace Cylinder
variable {X Y : DGCat} (A : Cylinder X) (B : Cylinder Y)

def pair : Cylinder (X ⊗ Y) where
  tube := A.tube ⊗ B.tube
  constantPath := A.constantPath ⊗ₘ B.constantPath
  eval i := A.eval i ⊗ₘ B.eval i
  eval_constant i := by rw [tensorHom_comp_tensorHom,A.eval_constant,B.eval_constant,id_tensorHom_id]
  dk := by
    rw [← dk_strict, strict_tensor]
    exact ((dk_strict _).mpr A.dk).tensor ((dk_strict _).mpr B.dk)

lemma endpointComparison_pair (x y) :
    (A.pair B).endpointComparison (x, y) =
      tensorCode (A.constantPath.obj ((A.eval false).obj x)) (B.constantPath.obj
          ((B.eval false).obj y))
        (A.endpointComparison x) (B.endpointComparison y) := by
  refine (A.pair B).endpointComparison_eq (x := ((A.eval false).obj x, (B.eval false).obj y))
    ((A.endpointComparison_says x).tensorCode (B.endpointComparison_says y)) ?_
  change (strict (A.eval false ⊗ₘ B.eval false)).arrowUnit _ = _
  rw [strict_tensor]
  erw [tensor_arrowUnit _ _ (A.endpointComparison_says x) (B.endpointComparison_says y)]
  rw [A.endpointComparison_zero, B.endpointComparison_zero, tensorCode_one]

lemma transport_pair (x y) :
    (A.pair B).transport (x, y) =
      tensorCode ((A.eval false).obj x) ((B.eval false).obj y) (A.transport x) (B.transport y) := by
  rw [transport, endpointComparison_pair]
  change (strict (A.eval true ⊗ₘ B.eval true)).arrowUnit _ = _
  rw [strict_tensor]
  erw [tensor_arrowUnit _ _ (A.endpointComparison_says x) (B.endpointComparison_says y)]
  change tensorCode ((A.constantPath ≫ A.eval true).obj _) ((B.constantPath ≫ B.eval true).obj _) _
    _ = _
  rw [A.eval_constant, B.eval_constant]
  rfl

end Cylinder

lemma NaturalLoop.ext {X} {a b : NaturalLoop X} (h : ∀ x, a.line x = b.line x) : a = b := by
  cases a; cases b; congr; exact funext h

namespace CylinderLoop
variable {X Y : DGCat} {A : Cylinder X} {B : Cylinder Y}
variable (s : CylinderLoop A) (t : CylinderLoop B)

def pair : CylinderLoop (A.pair B) where
  endomorphism := s.endomorphism ⊗ₘ t.endomorphism
  fixesEnds i := show (s.endomorphism ⊗ₘ t.endomorphism) ≫ (A.eval i ⊗ₘ B.eval i) = _ from by
    rw [tensorHom_comp_tensorHom, s.fixesEnds, t.fixesEnds]; rfl

lemma monodromy_pair : (s.pair t).monodromy = s.monodromy.pair t.monodromy := by
  apply NaturalLoop.ext
  rintro ⟨x, y⟩
  refine (A.transport_pair B (s.endomorphism.obj (A.constantPath.obj x))
      (t.endomorphism.obj (B.constantPath.obj y))).trans ?_
  change tensorCode ((A.constantPath ≫ s.endomorphism ≫ A.eval false).obj _)
    ((B.constantPath ≫ t.endomorphism ≫ B.eval false).obj _) _ _ = _
  rw [s.fixesEnds, t.fixesEnds, A.eval_constant, B.eval_constant]
  rfl

end CylinderLoop

end Excision.Monodromy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.Monodromy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh

attribute [local irreducible] Perf etaPerf

/-- Full faithfulness of restriction across a Morita equivalence (weak form needed here). -/
def MoritaCancellation : Prop :=
  ∀ {X Y Z : DGCat} {w : X ⟶ Y}, DGCat.MoritaEquivalence w →
    ∀ f g : Y.marked ⟶ Z.marked,
      (∃ p, Comparison (strict w ≫ f) (strict w ≫ g) p) → ∃ p, Comparison f g p

variable {X Y Z : DGCat} {A : Cylinder X} {B : Cylinder Y} {C : Cylinder Z}

def Cylinder.perfect (A : Cylinder X) : Cylinder (Perf.obj X) where
  tube := Perf.obj A.tube
  constantPath := Perf.map A.constantPath
  eval i := Perf.map (A.eval i)
  eval_constant i := by rw [← Perf.map_comp, A.eval_constant, Perf.map_id]
  dk := (DGCat.dk_perf_iff _).mpr A.dk.morita

/-- Replace X using an isomorphism. -/
def Cylinder.rebase (A : Cylinder X) (f : Y ⟶ X) [IsIso f] : Cylinder Y where
  tube := A.tube
  constantPath := f ≫ A.constantPath
  eval i := A.eval i ≫ inv f
  eval_constant i := by rw [assoc, ← assoc A.constantPath,A.eval_constant,id_comp,IsIso.hom_inv_id]
  dk := by rw [← dk_strict,strict_comp]; exact ((dk_strict _).mpr (DGCat.dk_iso f) ).comp ((dk_strict _).mpr A.dk)

lemma Cylinder.rebase_transport (A : Cylinder X) (f : Y ⟶ X) [IsIso f] (n : A.tube.Obj) :
    (strict f).arrowUnit ((A.rebase f).transport n) = A.transport n :=
  (A.rebase f).transport_map A f (𝟙 A.tube) (comp_id _)
    (fun i => show (𝟙 A.tube) ≫ A.eval i = (A.eval i ≫ inv f) ≫ f from by
      rw [assoc, id_comp, IsIso.inv_hom_id, comp_id]) n

namespace CylinderLoop

def perfect (s : CylinderLoop A) : CylinderLoop A.perfect where
  endomorphism := Perf.map s.endomorphism
  fixesEnds i := show Perf.map _ ≫ Perf.map (A.eval i) = Perf.map _ from by
    rw [← Perf.map_comp, s.fixesEnds]

def rebase (s : CylinderLoop A) (f : Y ⟶ X) [IsIso f] : CylinderLoop (A.rebase f) where
  endomorphism := s.endomorphism
  fixesEnds i := show s.endomorphism ≫ A.eval i ≫ inv f = A.eval i ≫ inv f from by
    rw [← assoc, s.fixesEnds]

variable {s : CylinderLoop A} {t : CylinderLoop B} {u : CylinderLoop C}

lemma slide_back (s : CylinderLoop A) (f : Y ⟶ X) [IsIso f] :
    (s.rebase f).Across s f (𝟙 _) where
  constantPath := comp_id _

  eval i := show (𝟙 A.tube) ≫ A.eval i = (A.eval i ≫ inv f) ≫ f from by
    rw [assoc, id_comp, IsIso.inv_hom_id, comp_id]
  endomorphism := (comp_id s.endomorphism).trans (id_comp s.endomorphism).symm

lemma inclusion_intertwines (s : CylinderLoop A) :
    s.Across s.perfect (etaPerf.app X) (etaPerf.app A.tube) :=
  ⟨etaPerf.naturality _, fun _ => (etaPerf.naturality _).symm, etaPerf.naturality _⟩

lemma Across.comp {f g j k} (h : s.Across t f g) (r : t.Across u j k) :
    s.Across u (f ≫ j) (g ≫ k) where
  constantPath := by rw [← assoc,h.constantPath,assoc,r.constantPath,assoc]
  eval i := by rw [assoc,r.eval,← assoc,h.eval,assoc]
  endomorphism := by rw [← assoc,h.endomorphism,assoc,r.endomorphism,assoc]

lemma Across.perfect {f g} (h : s.Across t f g) :
    s.perfect.Across t.perfect (Perf.map f) (Perf.map g) where
  constantPath := (Perf.map_comp A.constantPath g).symm.trans (by rw [h.constantPath, Perf.map_comp];rfl)
  eval i := (Perf.map_comp g _).symm.trans (by rw [h.eval, Perf.map_comp];rfl)
  endomorphism := (Perf.map_comp s.endomorphism g).symm.trans (by rw [h.endomorphism, Perf.map_comp];rfl)

lemma Across.tensor {X' Y' : DGCat} {A' : Cylinder X'} {B' : Cylinder Y'}
    {s' : CylinderLoop A'} {t' : CylinderLoop B'} {f f' g g'}
    (h : s.Across t f g) (k : s'.Across t' f' g') :
    (s.pair s').Across (t.pair t') (f ⊗ₘ f') (g ⊗ₘ g') := by

  constructor
  · dsimp [Cylinder.pair]
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.constantPath, k.constantPath]
  · intro i; dsimp [Cylinder.pair]
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.eval, k.eval]
  · dsimp [CylinderLoop.pair, Cylinder.pair]
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.endomorphism, k.endomorphism]

private lemma liftComparison {W X Y Z P Q : DGCat}
    (brush : MoritaCancellation)
    {w : W ⟶ X} (hw : DGCat.MoritaEquivalence w)
    {x : NaturalLoop X.marked} {y : NaturalLoop Y.marked} {z : NaturalLoop Z.marked}
      {p : NaturalLoop P.marked} {q : NaturalLoop Q.marked}
    {m : W.marked ⟶ Y.marked} {k : W.marked ⟶ P.marked} {e : X.marked ⟶ Q.marked}
      {s : P.marked ⟶ Q.marked} {b : Y.marked ⟶ Z.marked} {r : P.marked ⟶ Z.marked}
    (he : x.Intertwines q e) (hs : p.Intertwines q s) (hb : y.Intertwines z b)
      (hr : p.Intertwines z r)
    (left : k ≫ s = strict w ≫ e)
    (right : k ≫ r = m ≫ b) (ds : DKEquivalence s) (fb : QuasiFullyFaithful b)
    {f : X.marked ⟶ Y.marked} {t} (v : Comparison (strict w ≫ f) m t) :
    x.Intertwines y f := by
  obtain ⟨d, _, i⟩ := ds.lift e
  have kd : x.Intertwines p d := hs.of_left (he.via i) ds.qff
  have u := i.pre (strict w)
  rw [← left, ← assoc] at u
  obtain ⟨_, a, _⟩ := ds.qff.comparison_lift u
  have av := (v.post b)
  rw [← right] at av
  have l := av.trans (a.post r)
  rw [assoc, assoc] at l
  obtain ⟨_, vv⟩ := brush hw _ _ ⟨_, l⟩
  exact hb.of_left ((kd.comp hr).via vv.symm) fb

lemma transportIntertwines (brush : MoritaCancellation) {w w' m m'}
    (left : s.Across t w w') (right : s.Across u m m') (h : DGCat.MoritaEquivalence w)
    {f : Y.marked ⟶ Z.marked}
    (square : ∃ p, Comparison (strict w ≫ f) (strict m) p) :
    t.monodromy.Intertwines u.monodromy f := by
  obtain ⟨_, v⟩ := square
  apply liftComparison (W := X) brush h (k := strict (etaPerf.app X))
    (t.inclusion_intertwines.intertwines)
    left.perfect.intertwines u.inclusion_intertwines.intertwines right.perfect.intertwines (v := v)
  · rw [← strict_comp, ← strict_comp]
    exact congrArg strict (etaPerf.naturality _).symm
  · rw [← strict_comp, ← strict_comp]
    exact congrArg strict (etaPerf.naturality _).symm
  · exact (dk_strict _).mpr ((DGCat.dk_perf_iff _).mpr h)
  · exact (qff_strict _).mpr ((DGCat.weakEq_morita _).mp (DGCat.weakEq_etaPerf Z)).1

end CylinderLoop
end Excision.Monodromy

end

end OAI.Geometry.ExoticSphere
