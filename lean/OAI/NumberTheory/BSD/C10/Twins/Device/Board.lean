module
public import OAI.NumberTheory.BSD.C11.A.Twin.Copies
public import OAI.NumberTheory.BSD.Central.Deck.Env
public import OAI.NumberTheory.BSD.C12.Diag.Tensor
public import OAI.NumberTheory.BSD.C12.Diag.Neutral
public import OAI.NumberTheory.BSD.C10.Twins.Device.Look
public import OAI.NumberTheory.BSD.C10.Twins.Device.MaskOps
public import OAI.NumberTheory.BSD.C10.Scan.Lift
public import OAI.NumberTheory.BSD.C10.Twins.Device.Located
public import OAI.NumberTheory.BSD.C10.Reactor.D

/-!
# Outer readings of masks

Interface for joint relaxation, viewed from a simpler base deck A.
Works over the outer ranks limit for clears (`P` below), with
a fixed Shop. This allows application to all the raw masks at
different probes and rotations coherently.

The Board has two predicates:

* Reading: a form on the generic realization has been obtained
  by joint relaxation.
* Credit: a diagram has been presented; the purity-appropriate
  recovery criterion may be applied.

We'll only need these predicates for masks with good molds.
In intended models, goodness of molds is implicit in both.
For clean operations, we don't need lightness bundled; however
actual existence/uniqueness of readings, etc., will apply for light.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10

variable {G : PhaseGroup} {D : Deck G} {I : Type}
variable (A : Deck G) (s : D.Shop I)
variable (P : Transport (fun _ : I => A.A.N) s.M)

structure Board where
  Reading {a x y} (K : Mask A a) (H : P.Link a x) (l : s.look.Link x y) (F : s.B.Form y) : Prop
  Credit {a x y f} (K : Mask A a) (H : P.Link a x) (l : s.look.Link x y) (r : s.toScreen.Rep f y) : Prop

namespace Board
variable {A s P} (B : Board A s P)

variable [P.Exact] [P.Monoidal]

class Good : Prop where
  read {a x y} {K : Mask A a} (h : K.Light s.u)
      (H : P.Link a x) (l : s.look.Link x y) :
    ∃ F, B.Reading K H l F ∧ F.Neutral
  uniq {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y} {F F'} :
    B.Reading K H l F → B.Reading K H l F' → K.Light s.u → F = F'
  pressure {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y} {F} :
    B.Reading K H l F → K.Light s.u →
    ∀ (t) (p : Penalty x.Cut) (c : x.Cut → ∀ i, (a i).Cut), (∀ u, H.relCut (c u) u) →
      Tendsto (fun z : (_ : I) × ℕ => (K z.1 z.2).W t (p.push (fun u => c u z.1))) (plusJ s.u)
        (𝓝 (F.D.pressure t (p.push l.cut)))
  located {a x n y} {K : Mask A a} {H : P.Link a x}
      {j : s.old.Link x n} {k : s.view.Link n y} {F} :
    B.Reading K H (k.comp j) F → K.Light s.u → K.Pure .ver →
    Located (k.comp j) k.defect F.D

  via {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y} {F}
      {a' x' y'} {H' : P.Link a' x'} {l' : s.look.Link x' y'} {v e f} :
    B.Reading K H l F → H.relIso H' v e → l.relIso l' e f →
      B.Reading (K.via v) H' l' (F.transport f)
  tens {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y} {F}
      {a' x' y'} {K' : Mask A a'} {H' : P.Link a' x'} {l' : s.look.Link x' y'} {F'} :
    B.Reading K H l F → B.Reading K' H' l' F' →
      B.Reading (K.tens K') (H.tens H') (l.tens l') (F.tens F')
  copies {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y} {F} :
    B.Reading K H l F → ∀ (κ : Type) [Finite κ],
      B.Reading (K.copies κ) (.pi (fun _ : κ => H)) (.pi (fun _ => l)) (F.copies κ)

  supply {a x y} {K : Mask A a} {f} (h : K.Light s.u) (hp : K.Pure f)
      (H : P.Link a x) (l : s.look.Link x y) :
    ∃ r : s.toScreen.Rep f y, B.Credit K H l r
  blank {a x} (H : P.Link a x) (f) :
    B.Credit (Mask.blank A a) H (s.look.root x)
      ((s.neut f (s.old.obj x)).rebase (.refl _))

  valid {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y}
      {f} {r : s.toScreen.Rep f y} :
    B.Credit K H l r → ∃ b, r.Valid b
  rotate {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y}
      {f} {r : s.toScreen.Rep f y} :
    B.Credit K H l r → ∀ (z : f.Zs I G), B.Reading (K.tr z.vv) H l (r.form z)
  witness {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y}
      {f} {r : s.toScreen.Rep f y} {u : x.Cut} :
    B.Credit K H l r → K.Light s.u → K.Pure f →
    (r.form 1).D.reg (l.cut u) → Liftable s.u H K f u ((r.form 1).D.d (l.cut u)) →
    r.Witness (l.cut u)

  via_credit {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y}
      {f} {r : s.toScreen.Rep f y}
      {a' x'} {H' : P.Link a' x'} {l' : s.look.Link x' y} {v e} :
    B.Credit K H l r → H.relIso H' v e → l.relIso l' e (.refl _) →
      B.Credit (K.via v) H' l' r
  tens_credit {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y}
      {f} {r : s.toScreen.Rep f y}
      {a' x' y'} {K' : Mask A a'} {H' : P.Link a' x'} {l' : s.look.Link x' y'}
      {r' : s.toScreen.Rep f y'} :
    B.Credit K H l r → B.Credit K' H' l' r' →
      B.Credit (K.tens K') (H.tens H') (l.tens l') (r.tens r')
  copies_credit {a x y} {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y}
      {f} {r : s.toScreen.Rep f y} :
    B.Credit K H l r → ∀ (κ : Type) [Finite κ],
      B.Credit (K.copies κ) (.pi (fun _ : κ => H)) (.pi (fun _ => l)) (.pi (fun _ => r))

namespace Reading
export Good (uniq pressure located via tens copies)
end Reading

namespace Credit
export Good (valid rotate witness via_credit tens_credit copies_credit)
end Credit

end Board
end OAI.NumberTheory.BSD.C10
