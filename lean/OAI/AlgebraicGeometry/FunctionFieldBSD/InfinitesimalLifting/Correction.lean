module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.NormalFrame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.BundleSh

/-! # A splitting of the augmentation supplies compatible functionals on stalks -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

private lemma atStalk {R : Type} [CommRing R] [IsLocalRing R]
    {X : Scheme.{0}} {I : X.IdealSheafData}
    {x : X.pt R} {y : X} (h : x.support = y) (g : X.Os y →+* R)
    (e : (X.ptOs y).map g = x) (v : D.Fiber I x) :
    ∃ w : I.stalk y →ₛₗ[g] R,
      ∀ (a : X.Raw) (ha : a y ∈ I.stalk y) (hx : a x.support ∈ I.stalk x.support),
        w ⟨_,ha⟩ = D.raw a hx v := by
  subst y
  have : g = x.evalOs := ptOs_map_injective _ (e.trans x.ptOs_map_evalOs.symm)
  subst g
  exact ⟨v, fun _ _ _ => rfl⟩

namespace Emb

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] {s : Step B A k} (d : Emb s)

structure Correction where
  eval (z : d.Z.X) : d.i.ker.stalk (d.j z) →ₛₗ[d.j.mapOs z] d.Z.X.Os z
  eps (z : d.Z.X) : eval z ⟨_,d.eps_mem _⟩ = 1
  gen {x y : d.Z.X} (h : y ⤳ x) (a : d.Y.X.Raw) (r : d.Y.X.RegAt (d.j x) a)
    (hx : a (d.j x) ∈ d.i.ker.stalk (d.j x)) (hy : a (d.j y) ∈ d.i.ker.stalk (d.j y)) :
    d.Z.X.generizationOs h (eval x ⟨_,hx⟩) = eval y ⟨_,hy⟩

lemma correction [IsArtinianRing B] (w : d.E.sheaf.Sections)
    (one : ∀ z : d.Z.X, d.aug.app (d.Z.X.ptOs z) (w z ()) = (1 : d.Z.X.Os z)) :
    Nonempty d.Correction := by
  have e (z : d.Z.X) : (d.j.pt (d.Z.X.ptOs z)).support = d.j z := by
    rw [pt.support_pt, pt.support_ptOs]
  choose v hv using fun z =>
    atStalk (I := d.i.ker) (e z) (d.j.mapOs z) (pt_ptOs d.j z).symm (w z ())
  refine ⟨v, fun z => (hv z d.eps _ (d.eps_mem _)).trans (one z), ?_⟩
  intro x y h a r hx hy
  rw [hv x a hx (by rw [e]; exact hx), hv y a hy (by rw [e]; exact hy),
    ← (d.E.regAt_iff.mp (w.isGlobal.regAt x)).gen h]
  exact (D.raw_map _ (by rw [← pt.pt_map, ptOs_map_generizationOs]) _ _
    (by rw [e]; exact r) _ _).symm

namespace Correction

variable {d} (c : d.Correction)

lemma eventually_zero {x : d.Z.X} (a : d.Y.X.Raw) (r : d.Y.X.RegAt (d.j x) a)
    (hx : a (d.j x) ∈ d.i.ker.stalk (d.j x)) (e : c.eval x ⟨_,hx⟩ = 0) :
    ∀ᶠ y in nhds x, ∃ hy : a (d.j y) ∈ d.i.ker.stalk (d.j y), c.eval y ⟨_,hy⟩ = 0 := by
  classical

  let v : d.Z.X.Raw := fun y => if h : a (d.j y) ∈ d.i.ker.stalk (d.j y) then
    c.eval y ⟨_,h⟩ else 0
  have t := d.j.continuous.tendsto x
  have m := t.eventually (d.i.ker.eventually_mem_stalk r hx)
  have hv : d.Z.X.RegAt x v := by
    apply regAt_of_gen
    filter_upwards [t.eventually r.eventually, m] with y ry hy z g
    unfold v
    rw [dite_eq_left hy, dite_eq_left (D.mem_gen (g.map d.j.continuous) ry hy)]
    exact c.gen g a ry _ _
  have vx : v x = 0 := (dite_eq_left hx).trans e
  filter_upwards [m, hv.eventuallyEq (regAt_zero ..) vx] with y hy ey
  exact ⟨hy, (dite_eq_left hy).symm.trans ey⟩

lemma corrected (z : d.Z.X) :
    ∃ (ι : Type) (_ : Finite ι) (t : ι → d.Y.X.Os (d.j z)) (eq : d.Equation (d.j z) t),
      ∀ n, c.eval z ⟨t n, eq.mem n⟩ = 0 := by
  obtain ⟨ι, hι, t, eq⟩ : ∃ (ι : Type) (_ : Finite ι) (t : ι → d.Y.X.Os (d.j z)),
      d.Equation (d.j z) t := d.equation (d.red.hom z)
  have sur : Function.Surjective (d.j.mapOs z) := d.j.stalkMap_surjective z
  choose u hu using fun n => sur (c.eval z ⟨_,eq.mem n⟩)
  refine ⟨ι, hι, _, eq.correct u, fun n => ?_⟩
  change c.eval z (⟨_,eq.mem n⟩ - u n • ⟨_,d.eps_mem _⟩) = 0
  rw [map_sub, LinearMap.map_smulₛₗ, c.eps, smul_eq_mul, mul_one, hu, sub_self]

end Correction

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
