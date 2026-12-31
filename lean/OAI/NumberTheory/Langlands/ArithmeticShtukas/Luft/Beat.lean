module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Bundle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Lines
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Glaze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Fields
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard

/-!
# Paying echoes

For an open pair of coats at an increment, coins matched in the
boat yield echoing payments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications PIT Supply Yard Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable {q : Fleet} {w : Height} {g : Grade}
    {d : Coin q.D.B (q.coeff g)}
    {s : q.Fam (tUnit _) (q.coeff g)}
    {u : q.HE w (tUnit _) (q.coeff g)}

lemma echo_pay
    (D : q.SeesD w d u) (A : q.SeesA w s u)
    (h : OpenAt q.CD g) (k : ∀ i, OpenAt (q.CA i) g) (X : q.N) :
    q.Echo w
      (pay X (d ≫ₐ q.D.B.F.map ((hem q.CD).send g)))
      (fun i => pay _ (s i ≫ₐ q.A.B.F.map ((hem (q.CA i)).send g))) := by
  have l := (q.link_runit X).inv
  have e := (l.seesD w).seq (D.wl X)
  have j := (l.seesA w).seq (A.wl X)
  exact ⟨.mk _,.mk _,⟨_,rep_pay q.CD h X d,e⟩,
    ⟨_,fun i => rep_pay (q.CA i) (k i) _ (s i),j⟩,(q.veil w).refl _⟩

lemma echo_wr {a b : q.PP} {f : q.DMat a b} {g : q.AMat a b}
    (h : q.EchoM w f g) (z : q.PP) :
    q.EchoM w (f.wr z) (fun i => (g i).wr (q.pA z i)) := by
  obtain ⟨_,d⟩ := h.clean.exists_lift
  obtain ⟨_,e⟩ := q.hasAM w _ _ g
  exact (d.wr z).echo (e.wr z) ((h.near d e).wr z)

section
open Place Display
variable [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {g₀ : Foundry B S} {t : Timbral m}
    {s : g₀.Shop} {x : Host l y}
    (r : t.Twin s x) (w : Height)

lemma sees {X Y : r.fleet.N} (f : r.fleet.Fam X Y) :
    r.fleet.SeesD w ((drums t x).arrow f) (r.fleet.rise w X Y f) := by
  let P := fun _ : x.2.J => m.A
  let M := x.2.V.brew P
  let b := x.2.V.bmat P (show M.op.N from Y).unop (show M.op.N from X).unop
    (fun i => m.A.W.munop (f i))
  have h := (r.valid.valid x.1.a).holds x.2.V
  constructor
  · exact Dye.pays.ok (t.static_pays r.valid x.1.a x.2 w (M.W.mop b))
  · exact spot_eq r.fleet.ep ((h.ep_static r.z b w).op (h.ep_scalar r.z))

abbrev probe :
    (drums t x).Pair r.fleet.gearD r.fleet.gearA where
  rel := r.fleet.Echo w

theorem pulse (K : Supply.Kit) (h : Airy r.CD K) (k : ∀ i, Airy (r.CA i) K) :
    Drum.Pulse (probe r w) (hem r.CD) (fun i => hem (r.CA i)) K where
  zero := r.fleet.echo_zero ..
  add := Yard.Fleet.Echo.add (q := r.fleet) (w := w)
  thenTo e f g := Yard.Fleet.Echo.thenTo (q := r.fleet) (w := w) f g e
  pure {X Y} f := r.fleet.echo_pure w (sees (X := X) (Y := Y) r w f) ⟨rfl⟩
  id := r.fleet.echo_id w
  paid {W} p u X f :=
    echo_pay (q := r.fleet) (g := deg W) (sees (X := tUnit _) (Y := r.fleet.coeff _) r w f)
      ⟨rfl⟩ (h p u) (fun i => k i p u) X

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
