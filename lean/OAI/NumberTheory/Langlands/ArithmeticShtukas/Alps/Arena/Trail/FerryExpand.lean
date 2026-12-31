module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Duplicate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Ferry

/-!
# Invoice duplication from annual compatibility

Handle inclusions for the EP bridge. We use the mixed clearance
hypothesis annually; on the right of the square *all* columns
are present even on a good year, so the annual hypothesis must
allow matrix twinning just on large sets of columns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face}

variable {D ι : Type} [AddCommGroup D]
variable {a a' : Arena x t s U f D ι}
variable (k : a.Trail) (k' : a'.Trail)

def Adapts : Prop :=
  ∀ᶠ i in U.f, let q := k.foam i; let q' := k'.foam i; let T := (a.old.st.K i).tokens
    ∀ {x y z w : q.PP}, x.Housed T → y.Housed T → z.Housed T → w.Housed T →
    ∀ {f : q.DMat x y} {f' : q'.DMat x y}
      {g : q.AMat y w} {g' : q'.AMat y w}
      {h : q.AMat x z} {h' : q'.AMat x z}
      {j : q.DMat z w} {j' : q'.DMat z w},
      f.Twin f' →
      (∀ᶠ r in q.U.f, (g r).Twin (g' r)) →
      (∀ᶠ r in q.U.f, (h r).Twin (h' r)) →
      j.Twin j' →
      q.Square (a.j.level i) f g h j → q'.Square (a'.j.level i) f' g' h' j'

section
variable {k k'}
variable (u : k.pier.hedge.Includes (M := a.engine) (R := a'.engine.R) k'.pier.hedge)
    (v : k.platform.hedge.Includes (M := k.engine) (R := k'.engine.R) k'.platform.hedge)
    (r : k.portage)
    (x₀ x₁ x₂ x₃ : Sparse k.pier.hedge)

private lemma houses :
    ∀ᶠ i in U.f, ((x₀.val.root a.engine).box i).Housed (a.old.st.K i).tokens :=
  x₀.property.usage.valid.mono fun _ h _ => Housed.deg h

omit [AddCommGroup D] in
private lemma clear (k : a.Trail) {b₀ b₁ b₂ b₃ : Batch a.engine.N}
    (d : MX a.engine b₀ b₁)
    (d' : MX a.engine b₂ b₃)
    (c : MX k.engine (k.parrot b₁) (k.parrot b₃))
    (c' : MX k.engine (k.parrot b₀) (k.parrot b₂)) :
    k.passer.Cleared d c c' d' ↔ ∀ᶠ i in U.f,
      (k.foam i).Square (a.j.level i) (d.val i ()) (k.reprise c i) (k.reprise c' i) (d'.val i ()) :=
  k.crossing_cleared _

include u v r in
private lemma carry (e : k.Adapts k')
    (f : Shoot a.engine (x₀.val.root _) (x₁.val.root _))
    (f' : Shoot a'.engine (x₀.val.root _) (x₁.val.root _))
    (g : Shoot k.engine ((x₁.val.reweave Sigma.fst).root _) ((x₃.val.reweave Sigma.fst).root _))
    (h : Shoot k.engine ((x₀.val.reweave Sigma.fst).root _) ((x₂.val.reweave Sigma.fst).root _))
    (j : Shoot a.engine (x₂.val.root _) (x₃.val.root _))
    (tw : ∀ᶠ i in U.f, (f.val i).Twin (f'.val i))
    (b : k.passer.Cleared f.mx g.mx h.mx j.mx) :
    k'.passer.Cleared f'.mx (g.clone (M := k.engine) k'.engine.R).mx
      (h.clone (M := k.engine) k'.engine.R).mx (j.clone (M := a.engine) a'.engine.R).mx := by
  have bs := (k.clear f.mx j.mx g.mx h.mx).mp b
  let g' := g.clone (M := k.engine) k'.engine.R
  let h' := h.clone (M := k.engine) k'.engine.R
  let j' := j.clone (M := a.engine) a'.engine.R
  have tg : ∀ᶠ i in U.f, ∀ᶠ s in (k.foam i).U.f, (g.val ⟨i,s⟩).Twin (g'.val ⟨i,s⟩) :=
    v.twin (r x₁) (r x₃) g
  have th : ∀ᶠ i in U.f, ∀ᶠ s in (k.foam i).U.f, (h.val ⟨i,s⟩).Twin (h'.val ⟨i,s⟩) :=
    v.twin (r x₀) (r x₂) h
  have tj : ∀ᶠ i in U.f, (j.val i).Twin (j'.val i) :=
    u.twin x₂.property x₃.property j
  refine (k'.clear f'.mx j'.mx g'.mx h'.mx).mpr ?_
  unfold Adapts at e
  filter_upwards [e,houses x₀,houses x₁,houses x₂,houses x₃,tw,tg,th,tj,bs]
    with i E z o t d F G H J B
  refine E z o t d ?_ ?_ ?_ ?_ B
  · exact fun _ _ => F
  · exact G.mono fun _ b _ _ => b
  · exact H.mono fun _ b _ _ => b
  · exact fun _ _ => J

lemma Adapts.duplicates (e : k.Adapts k') :
    Duplicates u v r k.passer k'.passer := by
  intro x y f c p
  refine ⟨p.width_x,p.width_z,p.width_y,?_,?_⟩
  · exact carry u v r x y c.x' c.y' e f.shoot
      (f.shoot.clone (M := a.engine) a'.engine.R)
      c.j.shoot c.i.shoot c.f'.shoot (u.twin x.property y.property _) p.square
  · exact carry u v r c.z c.z c.x' c.y' e (.id _ _) (.id _ _)
      c.b.shoot c.a.shoot c.f'.shoot
      (u.covers.mono fun _ h => Car.Twin.ofEq _ h rfl _) p.triangle

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail
