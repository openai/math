module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Pass
public import OAI.NumberTheory.Transcendence.Geo.Topos.Slice

/-!
# Strict cochain comparison

For a universal homeomorphism of schemes and cartesian coefficients,
pullback on Godement cochains is bijective *on the nose*. Use the
point-family formula through the resolution, as in the seed slice lemmas.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.EtSite

open OverPoint

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  [UniversallyInjective f] [AlgebraicGeometry.Surjective f]

lemma bijective_pt : Bijective (map f) := by
  let (y : Y.GeomPt) : Unique (y.Lift f) :=
    ⟨⟨(lift_nonempty f y).some⟩, fun _ => (lift_subsingleton f y).elim ..⟩
  let g (y : Y.GeomPt) := (default : y.Lift f).up
  exact ⟨LeftInverse.injective (g := g) (fun x =>
    congrArg Lift.up (Subsingleton.elim _ (x.taut f))),
    fun y => ⟨g y,Lift.push_up _⟩⟩

variable [IsIntegralHom f]
universe u

private theorem gOverBij [EtIntegralBC.{max u 1}]
    {φ : Geom (EtSite X) (EtSite Y)} (he : φ = map f)
    {A : (EtSite Y).pt → Type*} {B : (EtSite X).pt → Type u} [∀ x, AddCommGroup (B x)]
    (k : ∀ x, A (φ x) → B x) (h : ∀ x, Bijective (k x)) (x) :
    Bijective (φ.gOver (p := x) k) := by
  subst φ
  have s (y) : Bijective (fiberLift f k y) := by
    obtain ⟨x,rfl⟩ := (bijective_pt f).surjective y
    have := lift_subsingleton f (map f x)
    let : Unique ((map f x).Lift f) := ⟨⟨x.taut f⟩, fun _ => Subsingleton.elim ..⟩
    exact ((Equiv.piUnique (fun t : (map f x).Lift f => B t.up)).bijective.of_comp_iff' _).mp (h x)
  rw [funext (gOver_eq_gFiber f B k x)]
  exact (bijective_gFiber f B x).comp
    ⟨Site.G.map_injective (fun y => (s y).1), Site.G.map_surjective (fun y => (s y).2)⟩

private theorem sky [EtIntegralBC.{max u 1}]
    {A : CxSh (EtSite Y)} {B : CxSh.{_,u} (EtSite X)} (k : A.Arrow B)
    (he : k.base = map f) (h : k.IsPull) :
    k.sky.IsPull :=
  fun x i => gOverBij f he (A := fun y => (A.stalk y).E i) (B := fun x => (B.stalk x).E i)
    (fun x => (k.app x).f i) (fun x => h x i) x

theorem bijective_rg [EtIntegralBC.{max u 1}]
    {A : CxSh (EtSite Y)} {B : CxSh.{_,u} (EtSite X)} (k : A.Arrow B)
    (he : k.base = map f) (h : k.IsPull) (i : ℤ) :
    Bijective (k.rg.f i) := by
  have s (n : ℕ) : (k.step n).IsPull := by
    induction n with
    | zero => exact sky f k he h
    | succ n ih => exact sky f (k.step n) he ih
  refine k.bijective_onCochains (k := Sh.Piece.unit k.base (Sh.const _ Unit)) ?_ i ?_
  · have e : Bijective k.base := by rw [he]; exact bijective_pt f
    constructor
    · rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ r
      have : a = b := e.injective (congrArg Sigma.fst r)
      subst b; rfl
    · rintro ⟨y,⟨⟩⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨⟨x, ()⟩,rfl⟩
  · exact fun x _ => (h x i).prodMap (Bijective.piMap fun n =>
      s n x (Cx.Tower.vdeg i (n+1)))

end OAI.NumberTheory.Transcendence.EtSite
