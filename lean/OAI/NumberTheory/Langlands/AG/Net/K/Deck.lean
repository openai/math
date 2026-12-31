module

public import OAI.NumberTheory.Langlands.AG.Net.K.KGlue
public import OAI.NumberTheory.Langlands.AG.Net.Weave
import OAI.NumberTheory.Langlands.AG.BComplex.Cone

/-!
# Approximating a cartesian family D by a global perfect complex P

A sail is a compatible family of arrows from P to D. Thus it induces
a 'band' from P's homology to D's global homology. We show rules for
building sails, especially `extend`: along a cone attaching a cell
to kill a relation in the band. Here we use global sections
of a weave of maps into D; local extension implies global extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Function

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P Q R : BComplex A} {F : ModuleCat.{0} A} {s : Bath A}
  {φ : A ⟶ B} {ψ : B ⟶ C} {n : ℤ}

structure Deck (s : Bath A) where
  obj {B : _} (x : s.Pt B) : BComplex B
  arr {B C : _} {x : s.Pt B} {y : s.Pt C}
    (f : s.fluid.hom x y) : ArrK (obj x) (obj y)
  base {B C : _} {x : s.Pt B} {y : s.Pt C}
    (f : s.fluid.hom x y) : ⌊arr f⌋ₐ = ⌊f⌋ₐ
  comp {B C D : _} {x : s.Pt B} {y : s.Pt C} {z : s.Pt D}
    (f : s.fluid.hom x y) (g : s.fluid.hom y z) :
      arr f ≫ₐ arr g = arr (f ≫ₐ g)
  perf {B : _} (x : s.Pt B) : (obj x).IsPerf
  cart {B C : _} {x : s.Pt B} {y : s.Pt C}
    (f : s.fluid.hom x y) : Cart (arr f)

namespace Deck
variable (D : Deck s)

abbrev hw (n : ℤ) : Weave s where
  obj x := (D.obj x).H n
  map f := onH _ (D.base f) n
  comp f g x := by
    simp only [onH_apply, ← D.comp, runH_comp]
  bc f h := onH_bc _ _ h (D.cart f) _

abbrev port (n : ℤ) := (D.hw n).hub

abbrev push {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) :=
  post (P := P) _ (D.base f) (Bath.eqn f)

set_option backward.isDefEq.respectTransparency.types false in
abbrev kw (p : P.IsPerf) : Weave s where
  obj x := maps x.val P (D.obj x)
  map f := D.push f
  comp f g u := launch_injective (by simp only [push, launch_post, Fluid.assoc, D.comp])
  bc f h := post_bc p _ _ _ h (D.cart f)

structure Sail (P : BComplex A) where
  vec {B : _} (x : s.Pt B) : maps x.val P (D.obj x)
  commute {B C : _} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) :
    D.push f (vec x) = vec y

variable {D}

namespace Sail

def nil : D.Sail P where
  vec _ := 0
  commute _ := map_zero _

variable (r : D.Sail P)

abbrev leg (x : s.Pt B) := launch (r.vec x)

lemma nat {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) :
    r.leg x ≫ₐ D.arr f = r.leg y :=
  (launch_post ..).symm.trans (congrArg launch (r.commute f))

lemma exists_band (n : ℤ) :
    ∃ b : P.H n →ₗ[A] D.port n, ∀ {B} (x : s.Pt B) (u),
      (D.hw n).leg x (b u) = runH (r.leg x) n u :=
  (D.hw n).liftLinear (fun x => onH (r.leg x) rfl n) fun f u =>
    (runH_comp ..).symm.trans (congrArg (fun a => runH a n u) (r.nat f))

def band (n : ℤ) : P.H n →ₗ[A] D.port n :=
  (r.exists_band n).choose

lemma band_at (x : s.Pt B) (u) :
    (D.hw n).leg x (r.band n u) = runH (r.leg x) n u :=
  (r.exists_band n).choose_spec x u

def add (t : D.Sail P) : D.Sail P where
  vec x := r.vec x + t.vec x
  commute _ := by rw [map_add, r.commute, t.commute]

lemma band_add (t : D.Sail P) (u) :
    (r.add t).band n u = r.band n u + t.band n u := by
  refine (D.hw n).ext fun x => ?_
  rw [map_add, band_at, band_at, band_at]
  exact map_add (act _ u) (r.vec x) (t.vec x)

abbrev pull (i : Hom Q P) (x : s.Pt B) :=
  pre (R := D.obj x) (hit (𝟙 A) i) (Category.id_comp x.val)

set_option backward.isDefEq.respectTransparency.types false in
lemma pull_push (i : Hom Q P) {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) (u) :
    D.push f (pull i x u) = pull i y (D.push f u) :=
  launch_injective (by simp only [push, pull, launch_post, launch_pre, Fluid.assoc])

def back (i : Hom Q P) : D.Sail Q where
  vec x := pull i x (r.vec x)
  commute _ := by rw [pull_push, r.commute]

set_option backward.isDefEq.respectTransparency.types false in
lemma band_nat (i : Hom P Q) (t : D.Sail Q)
    (h : ∀ {B} (x : s.Pt B), pull i x (t.vec x) = r.vec x) (u) :
    t.band n (i.H n u) = r.band n u := by
  refine (D.hw n).ext fun x => ?_
  rw [band_at, band_at]
  unfold leg
  rw [← h, pull, launch_pre, runH_comp, runH_hit]
  rfl

lemma band_back (i : Hom Q P) (u) :
    (r.back i).band n u = r.band n (i.H n u) :=
  ((r.back i).band_nat i r (fun _ => rfl) u).symm

lemma cell (p : Module.Projective A F) (g : F →ₗ[A] D.port n) :
    ∃ t : D.Sail (single F n), ∀ v, t.band n (singleH F n v) = g v := by
  have atPt {B} (x : s.Pt B) : ∃ u : maps x.val (single F n) (D.obj x),
      ∀ v, runH (launch u) n (singleH F n v) = (D.hw n).leg x (g v) := by
    obtain ⟨a, m, t⟩ := from_cell x.val p (((D.hw n).leg x).comp g)
    obtain ⟨u, rfl⟩ := exists_launch a m
    exact ⟨u, t⟩
  choose z hz using @atPt
  let t : D.Sail (single F n) := {
    vec x := z x
    commute f := launch_injective (cell_ext p rfl fun v => by
      rw [push, launch_post, runH_comp, hz, hz]
      exact (D.hw n).nat f _) }
  exact ⟨t, fun v => (D.hw n).ext fun x => (t.band_at x _).trans (hz x v)⟩

lemma extend_along (p : P.IsPerf) (q : Q.IsPerf) (i : Hom P Q)
    (h : ∀ {B} (x : s.Pt B), r.vec x ∈ (pull i x).range) :
    ∃ t : D.Sail Q, ∀ n u, t.band n (i.H n u) = r.band n u := by
  obtain ⟨m, hm⟩ := (D.kw p).lift r.vec r.commute
  obtain ⟨d⟩ := s.key
  obtain ⟨v, hv⟩ := (D.kw q).through (D.kw p) (pull i) (pull_push i) d m
    (fun j => by rw [hm]; exact h _)
  let t : D.Sail Q :=
    ⟨fun x => (D.kw q).leg x v, fun f => (D.kw q).nat f v⟩
  exact ⟨t, fun _ => r.band_nat i t (fun x => (hv x).trans (hm x))⟩

lemma extend_cone (f : Hom Q P) {Y : BComplex B} (a : ArrK P Y) (e : ⌊a⌋ₐ = φ)
    (null : hit (𝟙 A) f ≫ₐ a = hit φ 0) :
    ∃ b : ArrK (cone f) Y, ⌊b⌋ₐ = φ ∧ hit (𝟙 A) (inCone f) ≫ₐ b = a := by
  obtain ⟨g, rfl⟩ := exists_hit a e
  erw [hit_comp] at null
  obtain ⟨l, m, d⟩ := (hit_eq φ (f := g.comp f)).mp null
  simp only [zero_m, LinearMap.zero_apply, sub_zero] at d
  change ∀ x, g.m (f.m x) = _ at d
  let c : Map (ring φ) (cone f) Y := {
    m := g.m.comp (LinearMap.fst ..) + l.comp (LinearMap.snd ..)
    p_m i := by
      rintro ⟨x, y⟩
      change Y.p i (g.m x + l y) = g.m (P.p i x) + l (Q.p (i+1) y)
      rw [map_add, g.p_m, m]
    d_m := by
      rintro ⟨x, y⟩
      change Y.d (g.m x + l y) = g.m (P.d x + f.m y) + l (-Q.d y)
      rw [map_add, g.d_m, map_add, d, map_neg, add_assoc, add_neg_cancel_right] }
  refine ⟨hit φ c, rfl, (hit_comp ..).trans (hit_ext (Category.id_comp _) fun x => ?_)⟩
  change g.m x + l 0 = g.m x
  rw [map_zero, add_zero]

set_option backward.isDefEq.respectTransparency.types false in
/-- Extension to the cone attaching a cell. -/
lemma extend (p : P.IsPerf) (h : FiniteProjective A F) (f : Hom (single F n) P)
    (kill : ∀ u, r.band n (f.H n u) = 0) :
    ∃ t : D.Sail (cone f), ∀ i u, t.band i ((inCone f).H i u) = r.band i u := by
  apply r.extend_along p (perf_cone _ h p)
  intro B x
  obtain ⟨b, m, e⟩ := extend_cone f (r.leg x) (φ := x.val) rfl (by
    refine cell_ext h.projective ?_ fun u => ?_
    · simp [leg]
    rw [runH_hit, zero_H, runH_comp, runH_hit]
    erw [← r.band_at, kill, map_zero])
  obtain ⟨v, rfl⟩ := exists_launch b m
  exact ⟨v, launch_injective ((launch_pre ..).trans e)⟩

end Sail
end Deck
end Net.K
end OAI.NumberTheory.Langlands.AG
