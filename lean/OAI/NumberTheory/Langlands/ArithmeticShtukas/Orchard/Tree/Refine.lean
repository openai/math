module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Harvest.Local
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.TenderLocal

/-!
Yearwise refinement with any uniform transfer on single-slot budgets.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

variable {f : Face} {D : Deck U}

abbrev recipe : Harvest g (Acre g K) B W := ⟨Acre.r,t.harvest⟩

variable {d e : District g (Acre g K) I} {x y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

theorem refine_ok (h : D.Under f)
    (hr : (fun i => (d.page i).r) =ᶠ[U.f] fun i => (e.page i).r)
    (hc : ∀ᶠ i in U.f, ∀ a ∈ f, x.colors i a = y.colors i a)
    (N : ℕ → ℕ)
    (hq : ∀ᶠ i in U.f, ∀ n (w : Sigils), Ordinary.Single w → w.forget.face ⊆ f → ∀ b,
      t.harvest (d.page i) (x.colors i) w (N n) b →
      t.harvest (e.page i) (y.colors i) w n b)
    {q m} (p : ((t.bureau q).patch d x).OK D m) :
    ((t.bureau q).patch e y).OK D m :=
  t.recipe.refine_ok h hr hc N hq p

theorem assay_local {X Y : Col → g.clock.Color} {w : Sigils} (v : Visit g K)
    (h : ∀ a ∈ w.forget.face, X a = Y a) :
    t.assay v X w = t.assay v Y w := by
  unfold assay check
  funext n m
  apply propext
  refine forall_congr' fun k => ?_
  rw [Terrain.tender_local (t.o ⟨v.d,k⟩)
    (t := g.bankVisit (t.scope ⟨v.d,k⟩) v X)
    (u := g.bankVisit _ v Y) rfl
    (fun a ha => congrArg (g.clock.fold _ v.l) (h a ha))
    (fun a ha => congrArg (g.bankSide _ v.l v.r) (h a ha))]

lemma local_recipe : t.recipe.Local := by
  intro j X Y w e
  funext n m
  unfold recipe
  dsimp only
  unfold harvest
  simp_rw [fun v => t.assay_local v e]

theorem ext_ok (hxy : Ramp.LE U.f x y) (h : D.Under x.shape) {q m} :
    ((t.bureau q).patch d x).OK D m ↔ ((t.bureau q).patch d y).OK D m :=
  t.local_recipe.ext_ok hxy h

theorem drop (q : Fuel) (h : ∀ᶠ j in U.f, (d.page j).DropsTo (e.page j)) (x) :
    (t.bureau q).Lets U d e x :=
  fun _ _ k => t.refine_ok k (h.mono fun _ a => a.ref) (.of_forall fun _ _ _ => rfl) id
    (h.mono fun _ a _ _ _ _ _ b _ v => b _ (a.sub v))

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
