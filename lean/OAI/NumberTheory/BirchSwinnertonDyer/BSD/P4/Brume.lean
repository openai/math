module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfMist


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


open Common.Hodge P3 _root_.MeasureTheory MeasureTheory

def Wispy {p : Nat.Primes} (f : Phase p → AInf p) : Prop :=
  ∀ n, ∃ g : SimpleFunc (Phase p) (WInt p n), ∀ q, g q = WInt.map p n (f q)

variable {p : Nat.Primes}

lemma Mist.wispy (x : Mist p) : Wispy (x : Phase p → AInf p) :=
  fun n => ⟨Mist.red p n x, fun _ => rfl⟩

private def wispyAlg (p : Nat.Primes) : Subalgebra ℤ_[p] (Phase p → AInf p) where
  carrier := {f | Wispy f}
  mul_mem' := by
    intro x y hx hy n
    obtain ⟨f,hf⟩ := hx n
    obtain ⟨g,hg⟩ := hy n
    exact ⟨f*g, by simp [hf, hg]⟩
  add_mem' := by
    intro x y hx hy n
    obtain ⟨f,hf⟩ := hx n
    obtain ⟨g,hg⟩ := hy n
    exact ⟨f+g, by simp [hf, hg]⟩
  algebraMap_mem' x := Mist.wispy (algebraMap _ (Mist p) x)

private structure WispyModel (p : Nat.Primes) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra ℤ_[p] carrier]
  incl : carrier →ₐ[ℤ_[p]] (Phase p → AInf p)
  inj : Function.Injective incl
  mem (a : Phase p → AInf p) : (∃ x, incl x = a) ↔ Wispy a

private opaque wisp (p : Nat.Primes) : WispyModel p := {
  carrier := wispyAlg p
  incl := (wispyAlg p).val
  inj := Subtype.val_injective
  mem _ := ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩
}

/-- Phase coefficients simple modulo every power of p. -/
@[no_expose] def Brume (p : Nat.Primes) : Type := (wisp p).carrier

namespace Brume

@[no_expose] instance : CommRing (Brume p) := (wisp p).ring
@[no_expose] instance : Algebra ℤ_[p] (Brume p) := (wisp p).algebra

attribute [local instance] WispyModel.ring WispyModel.algebra
@[no_expose] def eval (q : Phase p) : Brume p →ₐ[ℤ_[p]] AInf p :=
  (Pi.evalAlgHom _ _ q).comp (wisp p).incl

@[ext] lemma ext {x y : Brume p} (h : ∀ q, eval q x = eval q y) : x = y :=
  (wisp p).inj (funext h)

lemma wispy (x : Brume p) : Wispy fun q => eval q x :=
  ((wisp p).mem _).mp ⟨x,rfl⟩

lemma exists_eval (f : Phase p → AInf p) (h : Wispy f) :
    ∃ x, ∀ q, eval q x = f q := by
  obtain ⟨x,hx⟩ := ((wisp p).mem _).mpr h
  exact ⟨x, congrFun hx⟩

def mk (f : Phase p → AInf p) (h : Wispy f) : Brume p :=
  (exists_eval f h).choose

@[simp] lemma eval_mk (f : Phase p → AInf p) (h : Wispy f) (q : Phase p) :
    eval q (mk f h) = f q := (exists_eval f h).choose_spec q

def ofMist (p : Nat.Primes) : Mist p →ₐ[ℤ_[p]] Brume p where
  toFun x := mk x (Mist.wispy x)
  map_zero' := ext fun q => by simp
  map_one' := ext fun q => by simp
  map_mul' _ _ := ext fun q => by simp
  map_add' _ _ := ext fun q => by simp
  commutes' _ := ext fun q => by simp

@[simp] lemma eval_ofMist (x : Mist p) (q : Phase p) :
    eval q (ofMist p x) = x q := eval_mk x (Mist.wispy x) q

private def digit (n) (x : Brume p) : SimpleFunc (Phase p) (WInt p n) :=
  (wispy x n).choose

private lemma digit_eq (n) (x : Brume p) (q : Phase p) :
    digit n x q = WInt.map p n (eval q x) :=
  (wispy x n).choose_spec q

@[no_expose] def red (p : Nat.Primes) (n) :
    Brume p →ₐ[ℤ_[p]] SimpleFunc (Phase p) (WInt p n) where
  toFun := digit n
  map_zero' := by ext; simp [digit_eq]
  map_one' := by ext; simp [digit_eq]
  map_mul' _ _ := by ext; simp [digit_eq]
  map_add' _ _ := by ext; simp [digit_eq]
  commutes' x := by
    ext q
    rw [digit_eq, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply _ _ _ x).symm

lemma red_apply (n) (x : Brume p) (q : Phase p) :
    red p n x q = WInt.map p n (eval q x) := digit_eq ..

@[simp] lemma red_ofMist (n) (x : Mist p) :
    red p n (ofMist p x) = Mist.red p n x := by
  ext q
  rw [red_apply, eval_ofMist, Mist.red_apply]

lemma reduce_red {m n} (h : m ≤ n) (x : Brume p) :
    SimpleFunc.mapRingHom (WInt.reduce h) (red p n x) = red p m x := by
  ext; simp [red_apply]

end Brume
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
