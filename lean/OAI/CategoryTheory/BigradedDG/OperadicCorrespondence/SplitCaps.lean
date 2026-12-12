import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Comparison
import OAI.Geometry.ExoticSphere.PageEstimates.EdgeBlocks

/-!
A split cap and its duality identities transport through a fully faithful correspondence.
-/

namespace OAI

noncomputable section

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.Geometry.ExoticSphere.PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {P Q : Type} {T : Composition P} {U : Composition Q} {p : P} {q : Q}

namespace Geometry.ExoticSphere.PageEstimates
variable (W : LeftAction T) {r s : P}
variable {a a' : T.hom p r} {b b' : T.hom r s} {c c' : W.module s}

lemma mapRightRight_e (a : T.hom p r) (b : T.hom r s) (f : ZeroHom (W.module s).underlying c c') :
    mapRight W.actLeft (T.compose a b) f = mapRight W.actLeft a (mapRight W.actLeft b f) := by
  apply Subtype.ext
  rw [val_mapRight, W.actLeft.L_apply, ← T.compose.map_one, W.assoc]
  rfl

lemma mapLeftRight_e (a : T.hom p r) (f : ZeroHom (T.hom r s).underlying b b') (c : W.module s) :
    mapLeft W.actLeft c (mapRight T.compose a f) = mapRight W.actLeft a (mapLeft W.actLeft c f) :=
  Subtype.ext (W.assoc ((T.hom p r).one a) f.1 ((W.module s).one c))

lemma mapLeftLeft_e (f : ZeroHom (T.hom p r).underlying a a') (b : T.hom r s) (c : W.module s) :
    mapLeft W.actLeft c (mapLeft T.compose b f) = mapLeft W.actLeft (W.actLeft b c) f := by
  apply Subtype.ext
  rw [val_mapLeft, val_mapLeft, W.actLeft.R_apply, T.compose.R_apply, W.assoc, W.actLeft.map_one]
  rfl

lemma unitAction_e (f : ZeroHom (W.module s).underlying c c') :
    mapRight W.actLeft (T.unit s) f = f :=
  Subtype.ext (W.unit_actLeft f.1)

variable (w : T.hom p s) (v : T.hom s p)
variable (cap : ZeroHom (T.hom s s).underlying (T.compose v w) (T.unit s))

private lemma cap_commutes (y : W.module p) (g : W.module s)
    (f : ZeroHom (W.module s).underlying g (W.actLeft v y)) :
    mapLeft W.actLeft y (mapRight T.compose w (mapLeft T.compose v cap)) ⬗
        mapRight W.actLeft (T.compose w v) (mapRight W.actLeft w f) =
      mapRight W.actLeft w f ⬗ mapRight W.actLeft w (mapLeft W.actLeft g cap) := by
  rw [mapLeftRight_e, mapLeftLeft_e, mapRightRight_e W w v, ← mapRightRight_e W v w f,
      ← mapRight_mul W.actLeft w (mapLeft W.actLeft (W.actLeft v y) cap) (mapRight W.actLeft (T.compose v w) f),
      ← ob_cross W.actLeft cap f, unitAction_e W f, mapRight_mul]

/- μg = cut(v*w*g), so associativity via cross. -/
lemma split_cap_separableAction (g : W.module s)
    (i : ZeroHom (T.hom s s).underlying (T.unit s) (T.compose v w))
    (h : cap ⬗ i = zeroId _) :
    SeparableAction W (T.compose w v) (W.actLeft w g)
      (mapRight W.actLeft w (mapLeft W.actLeft g cap)) := by
  refine ⟨mapRight T.compose w (mapLeft T.compose v cap), mapRight W.actLeft w
      (mapLeft W.actLeft g i), ?_, ?_, ?_⟩
  · rw [← mapRight_mul W.actLeft w (mapLeft W.actLeft g cap) (mapLeft W.actLeft g i),
        ← mapLeft_mul _ g cap i,
      h, mapLeft_unit, mapRight_unit]
  · rw [mapLeftRight_e W w (mapLeft T.compose v cap) (W.actLeft w g), mapLeftLeft_e,
        mapRightRight_e W w v, ← mapRightRight_e W v w (mapLeft W.actLeft g cap)]
    rw [← mapRight_mul W.actLeft w (mapLeft W.actLeft g cap) (mapLeft W.actLeft
          (W.actLeft v (W.actLeft w g)) cap)]
    rw [← mapRight_mul W.actLeft w (mapLeft W.actLeft g cap) (mapRight W.actLeft (T.compose v w)
          (mapLeft W.actLeft g cap))]
    rw [← ob_cross W.actLeft cap (mapLeft W.actLeft g cap), unitAction_e W
        (mapLeft W.actLeft g cap)]
  · exact (cap_commutes W w v cap (W.actLeft w g) g (mapLeft W.actLeft g i)).symm

end Geometry.ExoticSphere.PageEstimates

namespace CategoryTheory.BigradedDG.OperadicCorrespondence
section

variable {A B : Morita.BundledCategory} {x x' x'' : A} {y y' y'' : B}

namespace Correspondence
variable (c : Correspondence A B)

def homEquiv (s : c.Matching x y) (t : c.Matching x' y') :
    ZeroHom A.underlying x x' →ₗ[ℂ] ZeroHom B.underlying y y' :=
  onEdge (c.map s t)

lemma homEquiv_bij (s : c.Matching x y) (t : c.Matching x' y') :
    Function.Bijective (c.homEquiv s t) :=
  onEdge_bijective (c.bij s t)

lemma homEquiv_one (s : c.Matching x y) : c.homEquiv s s (zeroId x) = zeroId y :=
  Subtype.ext (c.one s)

lemma homEquiv_mul (s : c.Matching x y) (t : c.Matching x' y') (u : c.Matching x'' y'')
    (f : ZeroHom A.underlying x' x'') (g : ZeroHom A.underlying x x') :
    c.homEquiv s u (f ⬗ g) = c.homEquiv t u f ⬗ c.homEquiv s t g :=
  Subtype.ext (c.mul s t u f.1 g.1)

end Correspondence

namespace CompatiblePairing
variable {C D E F : Morita.BundledCategory} {z z' : C} {w w' : D}
variable {a : Correspondence A B} {b : Correspondence C D} {c : Correspondence E F}
variable {m : Binary A C E} {n : Binary B D F}
variable (p : CompatiblePairing a b c m n)

lemma map_L (s : a.Matching x y) (t : b.Matching z w) (u : b.Matching z' w')
    (f : C.cohomology z z') :
    c.map (p.pairLift s t) (p.pairLift s u) (m.L x f) = n.L y (b.map t u f) := by
  rw [m.L_apply, n.L_apply, p.map, a.one]

lemma map_R (s : a.Matching x y) (t : a.Matching x' y') (u : b.Matching z w)
    (f : A.cohomology x x') :
    c.map (p.pairLift s u) (p.pairLift t u) (m.R z f) = n.R w (a.map s t f) := by
  rw [m.R_apply, n.R_apply, p.map, b.one]

lemma homEquiv_L (s : a.Matching x y) (t : b.Matching z w) (u : b.Matching z' w')
    (f : ZeroHom C.underlying z z') :
    c.homEquiv (p.pairLift s t) (p.pairLift s u) (mapRight m x f) = mapRight n y
      (b.homEquiv t u f) :=
  Subtype.ext (p.map_L s t u f.1)

lemma homEquiv_R (s : a.Matching x y) (t : a.Matching x' y') (u : b.Matching z w)
    (f : ZeroHom A.underlying x x') :
    c.homEquiv (p.pairLift s u) (p.pairLift t u) (mapLeft m z f) = mapLeft n w (a.homEquiv s t f) :=
  Subtype.ext (p.map_R s t u f.1)

end CompatiblePairing
end

namespace ModuleComparison
variable {W : LeftAction T} {V : LeftAction U}
variable (c : ModuleComparison W V p q)
variable {n : T.hom p p} {e : W.module p} {n' : U.hom q q} {e' : V.module q}

lemma reflect_vibration (s : c.A.Matching n n') (t : c.E.Matching e e')
    {σ : ZeroHom (W.module p).underlying (W.actLeft n e) e}
    (h : SeparableAction V n' e' (c.E.homEquiv (c.ActLeft.pairLift s t) t σ)) :
    SeparableAction W n e σ := by
  obtain ⟨μ', τ', section_, mul, com⟩ := h
  obtain ⟨μ, rfl⟩ := (c.A.homEquiv_bij (c.Compose.pairLift s s) s).surjective μ'
  obtain ⟨τ, rfl⟩ := (c.E.homEquiv_bij t (c.ActLeft.pairLift s t)).surjective τ'
  refine ⟨μ, τ, ?_, ?_, ?_⟩
  · apply (c.E.homEquiv_bij t t).injective
    rw [c.E.homEquiv_one, c.E.homEquiv_mul t (c.ActLeft.pairLift s t)]
    exact section_
  · apply (c.E.homEquiv_bij (c.ActLeft.pairLift (c.Compose.pairLift s s) t) t).injective
    rw [c.E.homEquiv_mul (c.ActLeft.pairLift (c.Compose.pairLift s s) t) (c.ActLeft.pairLift s t),
        c.ActLeft.homEquiv_R,
      c.mix s s t, c.E.homEquiv_mul (c.ActLeft.pairLift s (c.ActLeft.pairLift s t)) (c.ActLeft.pairLift s t),
      c.ActLeft.homEquiv_L]
    exact mul
  · apply (c.E.homEquiv_bij (c.ActLeft.pairLift s t) (c.ActLeft.pairLift s t)).injective
    rw [c.E.homEquiv_mul (c.ActLeft.pairLift s t) t,
      c.E.homEquiv_mul (c.ActLeft.pairLift s t) (c.ActLeft.pairLift (c.Compose.pairLift s s) t),
      c.ActLeft.homEquiv_R, c.mix s s t, c.ActLeft.homEquiv_L]
    exact com

end ModuleComparison
end CategoryTheory.BigradedDG.OperadicCorrespondence

end

end OAI

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open Morita.BundledCategory OAI.Geometry.ExoticSphere.PageEstimates

lemma Correspondence.pulls {X Y : Morita.BundledCategory} (c : Correspondence X Y)
    {x : X} {y : Y} (s : c.Matching x y)
    {P : X → Prop} {Q : Y → Prop}
    (h : AdditiveClosure Y.underlying Q y)
    (find : ∀ z, Q z → ∃ u, AdditiveClosure X.underlying P u ∧ Nonempty (c.Matching u z)) :
    AdditiveClosure X.underlying P x := by
  choose p k using c.matching
  let t := fun x => (k x).some
  exact AdditiveClosure.of_fullyFaithful (c.operation p t) (c.arrow_ff p t)
    (h.equiv (c.cross (t x) s))
    (fun z hz => by
      obtain ⟨u, a, ⟨e⟩⟩ := find z hz
      exact ⟨u, a, ⟨c.cross (t u) e⟩⟩)

variable {P Q : Type} {t : Composition P} {u : Composition Q}
  {w : LeftAction t} {v : LeftAction u} {p : P} {q : Q}

local notation "A" => t.hom p p
local notation "B" => u.hom q q
local notation "E" => w.module p
local notation "F" => v.module q

namespace ModuleComparison

variable (c : ModuleComparison w v p q)

lemma pulls_duality {a b : A} {a' b' : B}
    (s : c.A.Matching a a') (j : c.A.Matching b b') (n : u.Duality a' b') :
    Nonempty (t.Duality a b) := by
  obtain ⟨cup, h⟩ := (c.A.bij c.unit (c.Compose.pairLift s j)).surjective n.cup
  obtain ⟨cap, e⟩ := (c.A.bij (c.Compose.pairLift j s) c.unit).surjective n.cap
  refine ⟨cup, cap,
    (c.A.map _ _).reflects_degree (c.A.bij ..).injective (h.symm ▸ n.cup_gr),
    (c.A.map _ _).reflects_degree (c.A.bij ..).injective (e.symm ▸ n.cap_gr), ?_, ?_⟩
  · apply (c.A.bij s s).injective
    rw [c.A.one, c.A.mul s (c.Compose.pairLift s (c.Compose.pairLift j s))]
    have p := c.Compose.map_L s (c.Compose.pairLift j s) c.unit cap
    rw [c.right, e] at p
    have b := c.Compose.map_R c.unit (c.Compose.pairLift s j) s cup
    rw [c.left, c.assoc, h] at b
    rw [p, b, n.forward]
  · apply (c.A.bij j j).injective
    rw [c.A.one, c.A.mul j (c.Compose.pairLift j (c.Compose.pairLift s j))]
    have p := c.Compose.map_L j c.unit (c.Compose.pairLift s j) cup
    rw [c.right, h] at p
    have b := c.Compose.map_R (c.Compose.pairLift j s) c.unit j cap
    rw [c.left, c.assoc, e] at b
    rw [p, b, n.backward]

lemma pulls_pulse {x : E} {y : F} {n a : A} {m b : B}
    (s : c.A.Matching n m) (j : c.E.Matching x y)
    (σ : ZeroHom (E).underlying (w.actLeft n x) x) (k : c.A.Matching a b)
    (h : Morita.ConeBound 1 (representerMap v (c.E.homEquiv (c.ActLeft.pairLift s j) j σ) b)) :
    Morita.ConeBound 1 (representerMap w σ a) := by
  refine Morita.ConeBound.post ((Morita.ConeBound.of_bij (c.A.bij k s)).comp h)
    (Morita.ConeBound.of_bij ((c.E.map (c.ActLeft.pairLift k j) j).inv_bijective (c.E.bij ..))) ?_
  intro r
  apply (c.E.bij (c.ActLeft.pairLift k j) j).injective
  rw [Morita.CohomologyMap.apply_inv, Morita.CohomologyMap.comp_apply, representerMap_apply,
      representerMap_apply, c.E.mul _ (c.ActLeft.pairLift s j), c.ActLeft.map_R]
  rfl

lemma pulls_one {x : E} {y : F} {a : A} {b : B}
    (s : c.A.Matching a b) (j : c.E.Matching x y)
    (h : Morita.ConeBound 1 (representerMap v (n := u.unit q) (zeroId y) b)) :
    Morita.ConeBound 1 (representerMap w (n := t.unit p) (zeroId x) a) := by
  apply c.pulls_pulse c.unit j _ s
  have e : c.E.homEquiv (c.ActLeft.pairLift c.unit j) j (zeroId x) = zeroId y := by
    rw [c.start j, c.E.homEquiv_one]
  rw [e]
  exact h

end ModuleComparison

variable (w)

def Stabilizes (G : A → Prop) (n : A) (x : E) : Prop :=
  ∃ σ : ZeroHom (E).underlying (w.actLeft n x) x,
    SeparableAction w n x σ ∧ (∀ a, G a → Morita.ConeBound 1 (representerMap w σ a))

lemma ModuleComparison.pulls_stabilizes {w : LeftAction t} (c : ModuleComparison w v p q)
    {G : A → Prop} {H : B → Prop} {n : A} {m : B} {x : w.module p} {y : F}
    (s : c.A.Matching n m) (j : c.E.Matching x y)
    (h : Stabilizes v H m y) (maps : ∀ a, G a → ∃ b, H b ∧ Nonempty (c.A.Matching a b)) :
    Stabilizes w G n x := by
  obtain ⟨τ, vib, gap⟩ := h
  obtain ⟨σ, rfl⟩ := (c.E.homEquiv_bij (c.ActLeft.pairLift s j) j).surjective τ
  refine ⟨σ, c.reflect_vibration s j vib, ?_⟩
  intro a ha
  obtain ⟨b, hb, ⟨k⟩⟩ := maps a ha
  exact c.pulls_pulse s j σ k (gap b hb)

lemma pulse_one {a : A} {x : E}
    (h : Morita.ConeBound 1 ((w.actLeft.right x).mapCohomology (x := a) (y := t.unit p))) :
    Morita.ConeBound 1 (representerMap w (n := t.unit p) (zeroId x) a) := by
  refine (congrArg (Morita.ConeBound 1) ?_).mpr h
  apply DFunLike.ext
  intro f
  erw [representerMap_apply, w.actLeft.right_h x f]
  exact Morita.id_cohomComp _

private lemma through {a b : A} (x : E) (f : (A).cohomology a b) (z : A) :
    w.actLeft.R x (t.compose.R z f) = w.actLeft.R (w.actLeft z x) f := by
  rw [w.actLeft.R_apply, t.compose.R_apply, w.assoc, w.actLeft.map_one]
  rfl

lemma split_coil {a b : A} (n : t.Duality a b)
    (nz : (A).one a ≠ 0)
    (m : ScalarEnd (A).underlying (t.unit p))
    (r : RegularHom (A).underlying (t.compose b a) (t.unit p)) :
    ∃ i : ZeroHom (A).underlying (t.unit p) (t.compose b a),
      (⟨n.cap, n.cap_gr⟩ : ZeroHom (A).underlying (t.compose b a) (t.unit p)) ⬗ i = zeroId _ :=
  section_exists m r _ (fun e => nz (by
    have d : n.cap = 0 := congrArg Subtype.val e
    rw [← n.forward, d, map_zero, map_zero, LinearMap.zero_apply]))

lemma retract_coil {a b : A} (n : t.Duality a b)
    (nz : (A).one a ≠ 0)
    (m : ScalarEnd (A).underlying (t.unit p))
    (r : RegularHom (A).underlying (t.compose b a) (t.unit p)) :
    Nonempty ((A).Retract (t.unit p) (t.compose b a)) := by
  obtain ⟨i, eq⟩ := split_coil n nz m r
  exact ⟨i.1, n.cap, i.gr, n.cap_gr, congrArg Subtype.val eq⟩

lemma stabilizes_cap {G : A → Prop} {a b : A} (n : t.Duality a b) (x : E)
    (nz : (A).one a ≠ 0)
    (m : ScalarEnd (A).underlying (t.unit p))
    (r : RegularHom (A).underlying (t.compose b a) (t.unit p))
    (h : ∀ z, G z → Morita.ConeBound 1 ((w.actLeft.right x).mapCohomology (x := t.compose z a)
          (y := a))) :
    Stabilizes w G (t.compose a b) (w.actLeft a x) := by
  let cap : ZeroHom (A).underlying (t.compose b a) (t.unit p) := ⟨n.cap, n.cap_gr⟩
  obtain ⟨i, eq⟩ := split_coil n nz m r
  refine ⟨_, split_cap_separableAction w a b cap x i eq, fun z hz => ?_⟩
  refine Morita.ConeBound.post (.of_bij (n.rightInv_bij z a)) (h z hz) ?_
  intro f
  refine (w.actLeft.right_h x (n.rightInv (x := z) (y := a) f)).trans ?_
  refine (w.actLeft.R_mul x (t.compose.L a n.cap) (t.compose.R a f)).trans ?_
  have l := congrArg Subtype.val (mapLeftRight_e w a cap x)
  exact congrArg₂ (fun (u : (E).cohomology (w.actLeft (t.compose a b) (w.actLeft a x))
        (w.actLeft a x))
      (v : (E).cohomology (w.actLeft z (w.actLeft a x)) (w.actLeft (t.compose a b) (w.actLeft a x))) => u ⋄ v)
    l (through w x f a)

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
