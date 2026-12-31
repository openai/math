module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.FerryLaunch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Bank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PorcelainSummons.Porcelain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.MallKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Booster
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Domestic

/-!
# EP transportation (bare)

The riggings supply production and a launch via the receipt comparison.
Production ensures the Mall opens.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

variable {D ι : Type} [AddCommGroup D] {a : Arena x t s U f D ι}

namespace Arena.Trail

variable (k : a.Trail) {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}

omit [VelocityKit] [AddCommGroup D] in
lemma admit_acceptsD (m) : k.admitD m a.acceptsD :=
  fun _ _ h => h.1

omit [VelocityKit] [AddCommGroup D] in
lemma admit_acceptsEP (m) : k.admitA m k.acceptsEP :=
  fun _ _ h => h

/- Sale at every edge, with pivots. -/
omit [VelocityKit] in
lemma shelf [CanvasLaw] [CastLaw] (h : a.Mall)
    (prod : ∃ n, k.platform.full.Production L n) :
    ∃ r, Shelf.Valid r k.passer (h.sells k).honors (k.platform.win L) ∧
      ∀ {x y} (f : (sparse a.hedge).graph.edge x y), (r.sale f).Pivots k.office.lamp := by
  obtain ⟨_,p⟩ := prod
  exact Emporium.Turns.shelf (Y := k.platform) (h.turns k p.toStocked) p (h.sells k) h.supplied

end Arena.Trail

variable {μ : Mist l y t} {c : t.DayRights s l y Flt}
variable [JacketKit]
variable (snow : Snowman c μ) (sep : ∀ a, Display.Separable a t.pod)

namespace Arena.Trail

variable [Module ℚ D]

include snow sep
lemma Rigging.summon [Forge.DialLaw] [SailLaw] [SundayKit] [PorcelainSummons]
    {σ : Type} [Fintype σ] {pat : Pattern σ D}
    {k : a.Trail} {r : k.portage} {u : k.pier.yaw.Map k.platform.yaw}
    {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}
    {d : Vault pat a.engine} {e : Vault pat k.engine}
    (run : Tale μ c a) (rig : k.Rigging r u L d e) :
    k.Supply r u L :=
  rig.supply k.airmail run (PorcelainSummons.porcelain sep snow run.story)

end Arena.Trail

variable [Forge.DialLaw] [SailLaw] [SundayKit] [FlorinLaw] [PorcelainSummons]

include snow sep
lemma Rise.Stay.supply (h : x.Stay t f d r)
    {H} (run : Tale μ c (h.bare c H)) (k : (h.bare c H).Trail) (p) :
    k.Supply p (.id _) (Lab.orthant f) := by
  have w := (FlorinLaw.bank sep snow).silver h H run EventuallyEq.rfl
  exact Arena.Trail.Rigging.summon snow sep run
    (.of_wire (w.epic k _) (fun _ => rfl) (k.admit_acceptsD _) (k.admit_acceptsEP _))

theorem boating [CanvasLaw] [CastLaw] [MallKit] : FerryLaw c := by
  apply FerryLaw.of_launch
  intro I U x f r d h k
  let a := h.thin c
  have run : Tale μ c a := .thin h
  have mall := MallKit.mall sep snow run.story
  have supply := h.supply snow sep run k (mall.sells k).honors
  obtain ⟨s,w,-⟩ := k.shelf mall supply.there
  exact ⟨_, supply.depart ⟨s,w⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
