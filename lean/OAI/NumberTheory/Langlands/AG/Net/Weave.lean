module

public import OAI.NumberTheory.Langlands.AG.Net.Bath.Sieve
public import OAI.NumberTheory.Langlands.AG.Net.Modules
import OAI.NumberTheory.Langlands.AG.Fluid.Pad

/-!
# Global elements for modules on a covering sieve

A Weave is a diagram of modules with base change for flat arrows.
Its sections are represented by a module giving base change to
every flat point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid

namespace Net
variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}

variable {s : Bath A}

/-- A finite flat cover within the bath. -/
structure Key (s : Bath A) where
  c : FlatCover A
  dom (i) : s.dom (c.f i)

lemma Bath.key (s : Bath A) : Nonempty (Key s) :=
  (s.cover.exists_cover).elim fun c h => ⟨c, h⟩

def Key.pt (d : Key s) (i : d.c.I) : s.Pt (d.c.B i) := ⟨_, d.dom i⟩

/-- The basic cover over a point. -/
abbrev Key.base (d : Key s) (x : s.Pt B) : FlatCover B := d.c.base x.val

def Key.route (d : Key s) (x : s.Pt B) (i : d.c.I) :
    s.fluid.hom x (Bath.push x ((d.base x).f i)) :=
  Bath.move _ _

def Key.enter (d : Key s) (x : s.Pt B) (i : d.c.I) :
    s.fluid.hom (d.pt i) (Bath.push x ((d.base x).f i)) :=
  ⟨pushout.inl (d.c.f i) x.val, pushout.condition⟩

structure Weave (s : Bath A) where
  obj {B : _} (x : s.Pt B) : ModuleCat.{0} B
  map {B C : _} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) :
    obj x →ₛₗ[ring ⌊f⌋ₐ] obj y
  comp {B C D : _} {x : s.Pt B} {y : s.Pt C} {z : s.Pt D}
    (f : s.fluid.hom x y) (g : s.fluid.hom y z) (u) :
    map g (map f u) = map (f ≫ₐ g) u
  bc {B C : _} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) :
    FF ⌊f⌋ₐ → IsBC (map f)

namespace Weave

open Fluid.Cover

private lemma scalarCone {F : Fluid k} [Moves F] {P : Pool F}
    (D : Diag s.fluid F) (g : D.Good P) (h : D.AlongFlat) :
    ∃ (M : F.obj A) (leg : ∀ {B} (x : s.Pt B), F.hom M (D.val x)),
      (∀ {B} (x : s.Pt B), ⌊leg x⌋ₐ = x.val) ∧
      (∀ {B C} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y),
        leg x ≫ₐ D.map f = leg y) ∧
      (∀ {B} (x : s.Pt B), FF x.val → Cart (leg x)) := by
  have ok : (s.mark.res D).Good P := fun _ _ _ => g _
  have wet : (s.mark.res D).AlongFlat := fun _ _ _ _ a _ _ => h a _ _
  obtain ⟨N, v, c, α, i⟩ := s.dense.extend ok (s.dense.strong Bath.legs ok wet)
  obtain ⟨b, rfl⟩ := (s.dense.bijective v c h).2 α
  let L : Flood F A := {
    dom := s.dom
    obj φ h := N.val (show s.Pt _ from ⟨φ, h⟩)
    map ψ e _ _ := N.map ⟨ψ, e⟩
    base _ _ _ _ := N.base_map _
    comp _ _ _ _ _ _ _ := (N.map_comp ..).symm }
  obtain ⟨M, -, ⟨r⟩⟩ := P.descent L s.cover s.post (fun _ _ => v _)
    (fun _ _ _ _ => c _ _ _)
  refine ⟨M, fun x => r.leg x.val x.property ≫ₐ b.eval x, ?_, ?_, ?_⟩
  · intro B x
    erw [base_comp, r.base, b.base_eval, Category.comp_id]
  · intro B C x y f
    erw [Fluid.assoc, ← b.naturality, ← Fluid.assoc]
    exact congrArg (· ≫ₐ b.eval y) (r.nat _ (Bath.eqn f) x.property y.property)
  · intro B x hx
    exact (r.cart ..).comp (i (x := (show s.mark.obj B from ⟨x, hx⟩)) trivial)

structure Source (W : Weave s) where
  space : ModuleCat.{0} A
  leg {B : _} (x : s.Pt B) : space →ₛₗ[ring x.val] W.obj x
  nat {B C : _} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) (m) :
    W.map f (leg x m) = leg y m
  bc {B : _} (x : s.Pt B) : FF x.val → IsBC (leg x)

variable (W : Weave s)

lemma hasSource : Nonempty W.Source := by
  let D : Diag s.fluid (modules k) := {
    obj _ := W.obj _
    arr f _ _ := ⟨_, W.map f⟩
    base _ _ _ := rfl
    comp f g _ _ _ := Semi.ext rfl fun m => (W.comp f g m).symm }
  have ok : D.Good (Modules.pool k) := fun _ _ _ => Modules.ok _
  have wet : D.AlongFlat := fun _ _ _ _ f _ _ h => Modules.cart (W.bc f h)
  obtain ⟨M, a, b, n, c⟩ := scalarCone D ok wet
  exact ⟨M, fun x => Modules.sl (a x) (b x),
    fun f m => congrArg (fun t => Modules.run t m) (n f),
    fun x h => Modules.sl_bc (c x h) _⟩

def source : W.Source := W.hasSource.some

def hub : ModuleCat.{0} A := W.source.space

def leg (x : s.Pt B) : W.hub →ₛₗ[ring x.val] W.obj x := W.source.leg x

lemma leg_bc (x : s.Pt B) : FF x.val → IsBC (W.leg x) := W.source.bc x

lemma nat {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) (m) :
    W.map f (W.leg x m) = W.leg y m := W.source.nat f m

lemma key_bc (d : Key s) (i) : IsBC (W.leg (d.pt i)) := W.leg_bc _ (d.c.flat i)

lemma ext_key (d : Key s) {m n : W.hub}
    (e : ∀ i, W.leg (d.pt i) m = W.leg (d.pt i) n) : m = n :=
  eq_cover d.c (W.key_bc d) e

lemma ext {m n : W.hub} (e : ∀ {B} (x : s.Pt B), W.leg x m = W.leg x n) : m = n :=
  W.ext_key s.key.some fun _ => e _

lemma lift (a : ∀ {B} (x : s.Pt B), W.obj x)
    (h : ∀ {B C} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y), W.map f (a x) = a y) :
    ∃ m : W.hub, ∀ {B} (x : s.Pt B), W.leg x m = a x := by
  obtain ⟨d⟩ := s.key
  have t : ∃ m, ∀ i, W.leg (d.pt i) m = a (d.pt i) := by
    refine glue_elem d.c (W.key_bc d) _ ?_
    intro i j D α β p _ e
    let f := Bath.move (d.pt i) α
    let g : s.fluid.hom (d.pt j) (Bath.push (d.pt i) α) := ⟨β, e.symm⟩
    exact ⟨_, W.map f, W.map g, W.bc f p,
      fun m => (W.nat f m).trans (W.nat g m).symm,
      (h f).trans (h g).symm⟩
  obtain ⟨m, e⟩ := t
  refine ⟨m, ?_⟩
  intro B x
  refine eq_cover (d.base x) (f := fun i => W.map (d.route x i))
    (fun i => W.bc (d.route x i) ((d.base x).flat i)) fun i => ?_
  erw [h, W.nat, ← h (d.enter x i), ← W.nat (d.enter x i), e]

lemma liftLinear {M : Type} [AddCommGroup M] [Module A M]
    (a : ∀ {B} (x : s.Pt B), M →ₛₗ[ring x.val] W.obj x)
    (h : ∀ {B C} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) (u),
      W.map f (a x u) = a y u) :
    ∃ b : M →ₗ[A] W.hub, ∀ {B} (x : s.Pt B) (u), W.leg x (b u) = a x u := by
  choose b e using fun u => W.lift (fun x => a x u) (fun f => h f u)
  exact ⟨⟨⟨b, fun _ _ => W.ext fun x => by rw [e, map_add, map_add, e, e]⟩,
    fun _ _ => W.ext fun x => by
      rw [e, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, e]; rfl⟩, fun x u => e u x⟩

/-- Find a section through a given linear map of Weaves; existence can be
tested just at a finite flat cover. -/
lemma through (V : Weave s)
    (a : ∀ {B} (x : s.Pt B), W.obj x →ₗ[B] V.obj x)
    (h : ∀ {B C} {x : s.Pt B} {y : s.Pt C} (f : s.fluid.hom x y) (u),
      V.map f (a x u) = a y (W.map f u))
    (d : Key s) (m : V.hub)
    (test : ∀ i, V.leg (d.pt i) m ∈ (a (d.pt i)).range) :
    ∃ v : W.hub, ∀ {B} (x : s.Pt B), a x (W.leg x v) = V.leg x m := by
  obtain ⟨p, hp⟩ := V.liftLinear (fun x => (a x).comp (W.leg x)) fun f u =>
    (h f _).trans (congrArg _ (W.nat f u))
  have : m ∈ p.range :=
    range_cover d.c (V.key_bc d) fun i =>
      ⟨_, _, a (d.pt i), W.key_bc d i, fun u => (hp _ u).symm, test i⟩
  obtain ⟨v, rfl⟩ := this
  exact ⟨v, fun x => (hp x v).symm⟩

end Weave
end Net
end OAI.NumberTheory.Langlands.AG
