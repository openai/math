module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Luff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Boarding
import OAI.NumberTheory.Langlands.DG.Cell.Negative
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Detection of transformations out of a dock

Sealed restriction is faithful between displays. To descend through a
quiver diagram to its vertices, use concentration with respect to
some common price (allowed to depend on the pair of vertices).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

omit [Serre.Available] in
private theorem negative (G : DG.Graph) : G.shape.Negative := by
  intro i j n a h e w
  have l : Deg (-1) a :=
    G.mem_of_eps ((G.free i j).piece (-1)) (fun _ => G.deg_cell (.edge _)) e
  rw [h.unique l w]
  decide

variable {D : DGCat.{0}} [Stable D] {f g : Enh A.D D}

namespace Dock

section
variable [SealLaw] (o : A.Open)

include o in
theorem ext_core
    (xf : (A.scene.seal A.mode).Echo A.mode f)
    (xg : (A.scene.seal A.mode).Echo A.mode g)
    (orth : (A.scene.seal A.mode).Orth f g)
    (neg : ∀ v X u Y, D.NoNeg (f.ob (A.cell v X)) (g.ob (A.cell u Y)))
    (α β : f ⟶ g)
    (e : ∀ v X, atV α (A.cell v X) = atV β (A.cell v X)) :
    α = β := by
  refine ((o.ready.spec A.mode).bijective xf xg orth).injective ?_
  let R := (A.scene.seal A.mode).gen
  refine Cell.atV_injective (negative (z.seeds F L)) ?_ ((R.pre D).h.map α)
    ((R.pre D).h.map β) ?_
  · intro i j
    obtain ⟨u, rfl⟩ := (z.nameEquiv F L).surjective i
    obtain ⟨v, rfl⟩ := (z.nameEquiv F L).surjective j
    exact neg u.y u.X v.y v.X
  · intro i
    rw [atV_pre, atV_pre]
    obtain ⟨u, rfl⟩ := (z.nameEquiv F L).surjective i
    exact e u.y u.X

end

variable {p : (F → ℂ) → Price D.triCat} {r s : ℝ}

theorem echo (c : ∀ ⦃z⦄, z ∈ (Lab.orthant F).tube → A.mode.Complete (p z))
    (h : A.Runs p r (DMap.mk f)) :
    (A.scene.seal A.mode).Echo A.mode f :=
  Seal.echo_of_bounded (fun i => c i.2) (fun i =>
    (h.base i).bounded.of_iso (DMap.hMk _))

theorem orth (hf : A.Runs p r (DMap.mk f)) (hg : A.Runs p s (DMap.mk g)) :
    (A.scene.seal A.mode).Orth f g := by
  intro i a X Y hx hy
  exact (p _).orth (Cuts.high_iso _ ((hf.base i).high hx) (DMap.objMk ..))
    (Cuts.low_iso _ ((hg.base i).low hy) (DMap.objMk ..))

theorem wears {w : F → ℂ} (hw : w ∈ (Lab.orthant F).tube)
    {X a b} (h : A.Runs p r (DMap.mk f))
    (u : (A.price w).Ioc a b X) :
    (p w).Ioc a b (f.ob X) :=
  ⟨Cuts.high_iso _ ((h hw).high u.1) (DMap.objMk ..),
    Cuts.low_iso _ ((h hw).low u.2) (DMap.objMk ..)⟩

namespace Open

variable [Db.Law] [InkLaw] [U.CI] [S.Pulls] [PricingAPI] (o : A.Open)
include o

theorem neg (hf : A.Runs p r (DMap.mk f)) (hg : A.Runs p s (DMap.mk g))
    (v X u Y) :
    D.NoNeg (f.ob (A.cell v X)) (g.ob (A.cell u Y)) := by
  obtain ⟨_, hr⟩ := (Lab.orthant F).exists_pos
  obtain ⟨w, e, l, k⟩ := o.slight₂ v u (show (0 : ℝ) < 1/2 by norm_num) hr
  have hw : w ∈ (Lab.orthant F).tube := show (Lab.orthant F).Pos _ from e.symm ▸ hr
  refine (p w).noNeg_heart (p := -(1/2)) ⟨_, ?_⟩ ⟨_, ?_⟩
  · rw [show -(1/2 : ℝ)+1=1/2 by norm_num]; exact wears hw hf (l X)
  · rw [show -(1/2 : ℝ)+1=1/2 by norm_num]; exact wears hw hg (k Y)

/-- Detection out of a dock between any two lifts running on the
same list of prices. -/
theorem ext [SealLaw] (c : ∀ ⦃z⦄, z ∈ (Lab.orthant F).tube → A.mode.Complete (p z))
    (hf : A.Runs p r (DMap.mk f)) (hg : A.Runs p s (DMap.mk g))
    {α β : f ⟶ g}
    (e : ∀ v X, atV α (A.cell v X) = atV β (A.cell v X)) :
    α = β :=
  ext_core o (echo c hf) (echo c hg) (orth hf hg) (o.neg hf hg) α β e

end Open
end Dock
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
