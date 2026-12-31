module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Noncommuting atoms in a commutative variable system

For homogenization. Write `Poly G T` for polynomials with a (commutative)
monoid of exponents G, and free noncommuting atom alphabet T.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

open AddMonoidAlgebra

abbrev Idx (G T : Type) := G × Additive (FreeMonoid T)
abbrev Poly (G T : Type) := AddMonoidAlgebra ℤ (Idx G T)

variable {G H T S A : Type} [AddCommMonoid G] [AddCommMonoid H] [Ring A]

def X (g : G) : Poly G T := single (g,0) 1

@[simp] theorem X_zero : X 0 = (1 : Poly G T) := rfl

theorem X_add (g h : G) : X (g+h) = X g * (X h : Poly G T) := by
  simp [X,single_mul_single]

theorem X_comm (g : G) (p : Poly G T) : Commute (X g) p := by
  induction p using induction_linear with
  | zero => exact Commute.zero_right _
  | add _ _ ih jh => exact ih.add_right jh
  | single x n =>
    cases x
    show _ * _ = _ * _
    simp [X,single_mul_single,add_comm g]

theorem single_comm (g : G) (p : AddMonoidAlgebra A G) : Commute (single g 1) p := by
  induction p using induction_linear with
  | zero => exact Commute.zero_right _
  | add _ _ ih jh => exact ih.add_right jh
  | single =>
    show _ * _ = _ * _
    simp [single_mul_single,add_comm g]

def Y (t : T) : Poly G T := single (0,.ofMul (FreeMonoid.of t)) 1

def plugWord (a : T → AddMonoidAlgebra A G) :
    Multiplicative (Idx G T) →* AddMonoidAlgebra A G where
  toFun x := single x.toAdd.1 1 * FreeMonoid.lift a x.toAdd.2.toMul
  map_one' := by
    change 1 * FreeMonoid.lift a 1 = _
    rw [map_one, one_mul]
  map_mul' x y := by
    rw [(single_comm _ _).symm.mul_mul_mul_comm, single_mul_single, one_mul, ← map_mul]
    rfl

def plug (a : T → AddMonoidAlgebra A G) : Poly G T →+* AddMonoidAlgebra A G :=
  liftNCRingHom (Int.castRingHom _) (plugWord a) (fun _ _ => Commute.intCast_left)

theorem plug_single (a : T → AddMonoidAlgebra A G) (x : Idx G T) (n : ℤ) :
    plug a (single x n) = (n : AddMonoidAlgebra A G) * single x.1 1 * FreeMonoid.lift a x.2.toMul := by
  rw [plug,liftNCRingHom_single,mul_assoc]; rfl

@[simp] theorem plug_X (a : T → AddMonoidAlgebra A G) (g : G) :
    plug a (X g) = single g 1 := by simp [X,plug_single]

@[simp] theorem plug_Y (a : T → AddMonoidAlgebra A G) (t : T) :
    plug a (Y t) = a t := by
  simp [Y,plug_single]
  exact one_mul _

theorem hom_ext (f g : Poly G T →+* A) (hx : ∀ x, f (X x) = g (X x))
    (hy : ∀ t, f (Y t) = g (Y t)) : f = g := by
  have aux (w : FreeMonoid T) :
      f (single (0,.ofMul w) 1) = g (single (0,.ofMul w) 1) := by
    induction w using FreeMonoid.inductionOn with
    | one => change f 1 = g 1; simp
    | of t => exact hy t
    | mul a b ih jh =>
      have e : (single (0,.ofMul (a*b)) 1 : Poly G T) =
          single (0,.ofMul a) 1 * single (0,.ofMul b) 1 := by
        simp [single_mul_single]
      rw [e,map_mul,map_mul,ih,jh]
  apply RingHom.ext
  intro p
  induction p using induction_linear with
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  | single x n =>
    obtain ⟨x,w⟩ := x
    have e : single (x,w) n = (n : Poly G T) * X x * single (0,w) 1 := by
      have he : (n : Poly G T) = single 0 n := by simp [intCast_def]
      simp [he,X,single_mul_single]
    rw [e,map_mul,map_mul,map_mul,map_mul,map_intCast,map_intCast,hx]
    rw [show f (single (0,w) 1) = _ from aux w.toMul]
    rfl

variable {M N L : Type}

theorem mem_map {p : AddMonoidAlgebra A M} {f : M → N} {x}
    (h : x ∈ (mapDomain f p).coeff.support) :
    ∃ y ∈ p.coeff.support, f y = x := by
  classical
  exact Finset.mem_image.mp (Finsupp.mapDomain_support h)

variable [AddMonoid M] [AddMonoid N] [AddMonoid L]

theorem map_single (f : M →+ N) (x : M) (a : A) :
    mapDomainRingHom A f (single x a) = single (f x) a := mapDomain_single

theorem map_lift (p : AddMonoidAlgebra A M) (f : M → N) (i : N →+ L)
    (g : M →+ L) (z : L) (h : ∀ x ∈ p.coeff.support, i (f x) = z + g x) :
    mapDomainRingHom A i (mapDomain f p) =
      single z 1 * mapDomainRingHom A g p := by
  have e : mapDomainRingHom A i (mapDomain f p) = mapDomain (fun x => z + g x) p := by
    ext
    simp only [mapDomainRingHom_apply, coeff_mapDomain, ← Finsupp.mapDomain_comp]
    exact congrArg (fun v : L →₀ A => v _) (Finsupp.mapDomain_congr h)
  rw [e]
  clear e h
  induction p using induction_linear with
  | zero => simp
  | add _ _ ih jh => rw [mapDomain_add,map_add,mul_add,ih,jh]
  | single => rw [mapDomain_single,map_single,single_mul_single,one_mul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog
