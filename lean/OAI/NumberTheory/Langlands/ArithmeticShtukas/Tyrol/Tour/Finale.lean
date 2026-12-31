module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Balcony
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Projector

/-!
# EP scan and flight
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a) {c k : Cabin}

omit [Brew] [Blend] in
lemma Wing.forward_route (w : Wing hp s f x b i) (c : Cabin) (e : Bool) :
    w.forward e ≫ (x.hall c).diskScan hp s V frame f (bell hp s f x e) =
      w.route e := by
  unfold Tyrol.Wing.forward
  rw [Category.assoc]
  rfl

variable {o} {j : J}

lemma Good.ring (h : o.Good j) (c : Cabin) (e : Bool) :
    (stop (x.isle j) c).Backstage m f e (baseCamp f) (pad m f (x.isle j) e) :=
  ⟨(h.safe.crown_peak o.post.main c).snow,h.safe.pad_tight o.post.main c e⟩

variable (o)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma stitch {C : Type*} [Category* C]
    {A B D B' D' S S' : C}
    {f : A ⟶ B} {g : A ⟶ D} {r : B ⟶ S} {s : D ⟶ S} {m : S ⟶ S'}
    {i : B ⟶ B'} {k : D ⟶ D'} {r' : B' ⟶ S'} {s' : D' ⟶ S'} {t : A ⟶ D'}
    (a : f ≫ r = g ≫ s) (b : i ≫ r' = r ≫ m) (c : s ≫ m = k ≫ s') (d : g ≫ k = t) :
    (f ≫ i) ≫ r' = t ≫ s' := by
  rw [Category.assoc,b,← Category.assoc,a,Category.assoc,c,← Category.assoc,d]

abbrev stalls (hp : m.Polished) (s : g.Shop) (f : Face) (x : Channel l y U V)
    (c : Cabin) (e : Bool) :=
  fun j => studio hp s f (x.isle j) c e

abbrev spanEcho (hp : m.Polished) (s : g.Shop) (f : Face) (x : Channel l y U V)
    (c : Cabin) (e : Bool) :=
  mixMap V (destinations hp s f x e) (stalls hp s f x c e)
    (fun j => echo hp s f (x.isle j) c e)

abbrev spanEpic (M : Model t hp s l y) (f : Face) (x : Channel l y U V)
    (c : Cabin) (e : Bool) (σ) :=
  mixMap V (Bronze.gates M x f c ((x.hall c).ep e σ)) (stalls hp s f x c e)
    (fun j => epic M f (x.isle j) c e (σ ∘ strand j))

include o

lemma finale [Theme.GrowLaw] [Price.InitialAPI] [BookLaw] [BareLaw]
    (c : Cabin) (e : Bool) (σ) :
    d.flight T c ((x.hall c).adeptEp e σ) ≫ spanEpic M f x c e σ =
      (w e).route e ≫ spanEcho hp s f x c e := by
  have r := o.post.ring c e
  have ae : ∀ᶠ j in V.f, ((x.hall c).row j).Backstage m f e (baseCamp f)
      ((x.hall c).libretto (bell hp s f x e) j) :=
    o.good.mono fun _ h => h.ring c e
  have join := o.ready.climb_ep o.post c e σ
  unfold Joined at join
  have a := o.post.rail.epic.scan (σ := σ) (o.mount c) r.page
    (ae.mono fun _ h => h.page)
  have b := echo_burstScan (di := fun _ => baseCamp f) o.post.oxygen o.post.ci r ae
  have z := stitch join a b (Wing.forward_route (w e) c e)
  exact z

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
