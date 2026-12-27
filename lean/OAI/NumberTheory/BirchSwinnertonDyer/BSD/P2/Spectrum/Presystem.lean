module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheaf

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

/-!
# Packet system before sheafification

A `Presystem` carries all algebraic and pre-packet operations, and two
specific fee properties: a killing upper bound, and a matching witness.
Suitable both for transfer to saturated probes by ultrapower, and
for sheafification. To ensure the sheaf is covered by packets
we can first pass to the union here.
-/

open Ops CategoryTheory Probe

structure Presystem {d : Type} [Fintype d] (P : Shifts d) (Q : Probe.{0}) where
  X : Q.PreAb
  reduced : X.Reduced
  [mul : ∀ U, Mul (X U)]
  comm {U} (x y : X U) : x * y = y * x
  assoc {U} (x y z : X U) : x * y * z = x * (y * z)
  distrib {U} (x y z : X U) : (x + y) * z = x * z + y * z
  square {U} {x : X U} : x * x = 0 → x = 0
  res_mul {U V} (f : V ⟶ U) (x y : X U) : X.res f (x * y) = X.res f x * X.res f y
  act : P.Poly → PreAb.Hom X X
  act_add (p q) {U} (x : X U) : act (p + q) x = act p x + act q x
  act_one {U} (x : X U) : act 1 x = x
  act_mul (p q) {U} (x : X U) : act (p * q) x = act p (act q x)
  rel (e) {U} (x : X U) : act (P.rel e) x = 0
  multiplier (p) {U} (x y : X U) : act p (x * y) = act p x * y
  W : Band d → ∀ {U}, X U → Prop
  mono {a b U} {x : X U} : a ≤ b → W a x → W b x
  zero (b U) : W b (0 : X U)
  res {b U V} (f : V ⟶ U) {x : X U} : W b x → W b (X.res f x)
  add {b U} {x y : X U} : W b x → W b y → W b (x + y)
  neg {b U} {x : X U} : W b x → W b (-x)
  rat {b U} (q : ℚ) {x : X U} : W b x → W b (act (algebraMap ℚ _ q) x)
  prod {a b U} {x y : X U} : W a x → W b y → W (a + b) (x * y)
  shift {b U} (l) {x : X U} :
    W b x → W (b.shift (P.shape l)) (act (MvPolynomial.X l) x)
  meet {a b U} {x : X U} : W a x → W b x → W (a ⊓ b) x
  kill {b U} (x : X U) : W b x → ∃ (V : Q.C) (f : V ⟶ U),
    X.res f x = 0 ∧ Q.loss f ≤ ENNReal.ofReal b.mass
  witness (b) : ∃ (U : Q.C) (x : X U), W b x ∧
    ∀ ⦃V⦄ (f : V ⟶ U), X.res f x = 0 → ENNReal.ofReal b.mass ≤ Q.loss f

namespace Presystem

variable {d : Type} [Fintype d] {P : Shifts d} {Q : Probe.{0}} (s : Presystem P Q)

def Covers : Prop := ∀ ⦃U⦄ (x : s.X U), ∃ b, s.W b x

attribute [local instance] mul

private def bounded (U) : AddSubgroup (s.X U) where
  carrier := {x | ∃ b, s.W b x}
  zero_mem' := ⟨default, s.zero _ _⟩
  add_mem' := by
    rintro x y ⟨a,h⟩ ⟨b,k⟩
    obtain ⟨_,l,r⟩ := Band.directed a b
    exact ⟨_,s.add (s.mono l h) (s.mono r k)⟩
  neg_mem' := by rintro x ⟨a,h⟩; exact ⟨a, s.neg h⟩

private def trimmed : Q.PreAb where
  val U := s.bounded U
  res f x := ⟨s.X.res f x.val, Exists.elim x.property fun b h => ⟨b,s.res _ h⟩⟩
  res_id _ := Subtype.ext (s.X.res_id _)
  res_comp _ _ _ := Subtype.ext (s.X.res_comp ..)
  res_add _ _ _ := Subtype.ext (s.X.res_add ..)

@[reducible]
private def tmul (U) : Mul (s.trimmed U) :=
  ⟨fun x y => ⟨x.val * y.val, Exists.elim x.property fun _ h =>
    Exists.elim y.property fun _ k => ⟨_,s.prod h k⟩⟩⟩

private theorem act_bounded {U} (p) (x : s.trimmed U) :
    s.act p x.val ∈ s.bounded U := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [← MvPolynomial.algebraMap_eq]
    exact Exists.elim x.property fun _ h => ⟨_,s.rat _ h⟩
  | add _ _ h k =>
    rw [s.act_add]
    exact (s.bounded _).add_mem h k
  | mul_X p l h =>
    rw [mul_comm, s.act_mul]
    exact Exists.elim h fun _ h => ⟨_,s.shift l h⟩

private def tact (p : P.Poly) : PreAb.Hom s.trimmed s.trimmed where
  app x := ⟨s.act p x.val, s.act_bounded p x⟩
  natural _ _ := Subtype.ext ((s.act p).natural ..)
  app_add _ _ := Subtype.ext ((s.act p).app_add ..)

include s in
theorem trim : ∃ t : Presystem P Q, t.Covers := by
  -- uses s
  let t : Presystem P Q := {
    X := s.trimmed
    reduced := fun h => ⟨fun x y => Subtype.ext ((s.reduced h).allEq ..)⟩
    mul := s.tmul
    comm := fun _ _ => Subtype.ext (s.comm ..)
    assoc := fun _ _ _ => Subtype.ext (s.assoc ..)
    distrib := fun _ _ _ => Subtype.ext (s.distrib ..)
    square := fun h => Subtype.ext (s.square (congrArg Subtype.val h))
    res_mul := fun _ _ _ => Subtype.ext (s.res_mul ..)
    act := s.tact
    act_add := fun _ _ _ _ => Subtype.ext (s.act_add ..)
    act_one := fun _ => Subtype.ext (s.act_one ..)
    act_mul := fun _ _ _ _ => Subtype.ext (s.act_mul ..)
    rel := fun _ _ _ => Subtype.ext (s.rel ..)
    multiplier := fun _ _ _ _ => Subtype.ext (s.multiplier ..)
    W := fun b _ x => s.W b x.val
    mono := s.mono
    zero := s.zero
    res := fun f _ h => s.res f h
    add := fun h k => s.add h k
    neg := fun h => s.neg h
    rat := fun q _ h => s.rat q h
    prod := fun h k => s.prod h k
    shift := fun l _ h => s.shift l h
    meet := s.meet
    kill := fun x h =>
      let ⟨_,_,e,k⟩ := s.kill x.val h
      ⟨_,_,Subtype.ext e,k⟩
    witness := fun b =>
      let ⟨_,x,h,k⟩ := s.witness b
      ⟨_,⟨x,b,h⟩,h,fun _ f e => k f (congrArg Subtype.val e)⟩
  }
  exact ⟨t,fun _ x => x.property⟩

end Presystem
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
