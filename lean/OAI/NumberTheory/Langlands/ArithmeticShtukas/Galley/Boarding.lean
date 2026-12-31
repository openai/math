module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink
import OAI.NumberTheory.Langlands.Probe.Show

/-!
# Boarding from a plate

Adapters for lifting and comparing through a plate instead of the
literal seed graph. The residual relief coordinate of bare scenes
is trivial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}

namespace Bow

variable (z F L)

theorem whole (g : (z.seeds F L).Obj) :
    z.name F L (z.decode F L g) = g := (z.nameEquiv F L).right_inv g

/-- Read the inventory. -/
@[instance_reducible] def tab : (z.seeds F L).Map (z.plate F L).graph where
  obj := z.decode F L
  map {g h} := Eq.mp (congrArg₂ (z.seeds F L).edge (z.whole F L g).symm (z.whole F L h).symm)

variable {C : Type} [SmallCategory C] {z F L}
variable (X Y : (z.seeds F L).Rep C)

/-- Extend an iso of seed representations. Computes literally at names. -/
@[instance_reducible] def widen
    (i : X.pre (z.names F L) ≅ Y.pre (z.names F L))
    (g : (z.seeds F L).Obj) :
    X.obj g ≅ Y.obj g :=
  Eq.mp (congrArg (fun t => X.obj t ≅ Y.obj t) (z.whole F L g))
    (DG.Graph.Rep.isoAt i (z.decode F L g))

@[instance_reducible] def widenIso
    (i : X.pre (z.names F L) ≅ Y.pre (z.names F L)) :
    X ≅ Y :=
  DG.Graph.Rep.isoMk (widen X Y i) <| by
    intro g h
    obtain ⟨u, rfl⟩ := (z.nameEquiv F L).surjective g
    obtain ⟨v, rfl⟩ := (z.nameEquiv F L).surjective h
    exact fun f => i.hom.naturality (i := u) (j := v) f

end Bow

namespace Dock

variable [SealLaw] {b : Dock z F L}
variable {D E : DGCat.{0}} [Stable D] [Stable E]
variable {p : (F → ℂ) → Price D.triCat} {q : (F → ℂ) → Price E.triCat}
variable {r s : ℝ}

abbrev Runs (b : Dock z F L) :=
  b.scene.Runs (D := D) b.mode

abbrev Ready (b : Dock z F L) :=
  b.scene.Ready

variable (hd : b.Ready)
    (hp : ∀ ⦃w⦄, w ∈ (Lab.orthant F).tube → b.mode.Complete (p w))
include hd hp

/-- Lift according to given prices and plate representation. -/
theorem board {X : (z.plate F L).graph.Rep D.Obj}
    {d : D ⟶ E} {j : b.D ⟶ E}
    (hq : ∀ ⦃w⦄, w ∈ (Lab.orthant F).tube → b.mode.Complete (q w))
    (dsp : ∀ ⦃w⦄, w ∈ (Lab.orthant F).tube → d.Shows (p w) (q w) s)
    (run : b.Runs q (r * s) j)
    (agree : Nonempty (b.batch.post j.h ≅ X.post d.h)) :
    ∃ j' : b.D ⟶ D, b.Runs p r j' ∧ j' ≫ d = j ∧ Nonempty (b.batch.post j'.h ≅ X) := by
  let g := X.pre (z.tab F L)
  let a : b.gen.post j.h ≅ g.post d.h := Bow.widenIso _ _ agree.some
  obtain ⟨h, e⟩ := hd.lift (g := g) hp hq dsp ⟨⟨a⟩, run⟩
  exact ⟨_, h.runs, e, ⟨DG.Graph.Rep.isoPre h.gen.some (z.names F L)⟩⟩

/-- Enhanced comparison with prescribed values. -/
theorem compare {f g : Enh b.D D}
    (hf : b.Runs p r (DMap.mk f))
    (hg : b.Runs p s (DMap.mk g))
    (i : b.batch.post f.h ≅ b.batch.post g.h) :
    ∃ j : f ≅ g, ∀ u, atV j.hom (b.batch.obj u) = i.hom.app u := by
  let l := DMap.mkRepIso f
  let k := DMap.mkRepIso g
  let i' := b.batch.postIso (isoH l) ≪≫ i ≪≫ b.batch.postIso (isoH k).symm
  obtain ⟨j, e⟩ := hd.iso hp hf hg (Bow.widenIso _ _ i')
  refine ⟨l.symm ≪≫ j ≪≫ k, fun u => ?_⟩
  let X := b.batch.obj u
  have c : atV j.hom X = atV l.hom X ≫ i.hom.app u ≫ atV k.inv X :=
    e (z.name F L u)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, atV_comp, atV_comp, c]
  erw [Category.assoc, Category.assoc, atV_inv_hom_id, Category.comp_id, ← Category.assoc,
    atV_inv_hom_id, Category.id_comp]

end Dock

/-! A price list tested along any course. -/
variable {σ : Type} [Fintype σ] {d : σ → ℕ}

structure Course (F : Face) (σ : Type) where
  point : (F → ℂ) → (σ → ℂ)
  safe ⦃w⦄ : w ∈ (Lab.orthant F).tube → point w ∈ Probe.upper

namespace Course

variable (c : Course F σ)

def Runs (s : Lab.Stencil σ F) :=
  ∀ ⦃w⦄, w ∈ (Lab.orthant F).tube → s.route (c.point w) = w

omit [Serre.Available] in
theorem exists_runs {s : Lab.Stencil σ F} (h : s.Covers (Lab.orthant F)) :
    ∃ c : Course F σ, c.Runs s := by
  have t (w) : ∃ v, w ∈ (Lab.orthant F).tube → v ∈ Probe.upper ∧ s.route v = w := by
    by_cases k : w ∈ (Lab.orthant F).tube
    · exact ⟨_, fun _ => (h k).choose_spec⟩
    · exact ⟨0, fun m => (k m).elim⟩
  choose p hp using t
  exact ⟨⟨p, fun w k => (hp w k).1⟩, fun w k => (hp w k).2⟩

variable [PricingAPI] {M N : Metal}

abbrev price (d : σ → ℕ) (g : M.Good) (w) := M.tariff g d (c.point w)

omit [Serre.Available] in
theorem complete (g : M.Good) (m : Seal.Mode) {w} (_ : w ∈ (Lab.orthant F).tube) :
    m.Complete (c.price d g w) := by
  have h := Probe.complete d ⟨_, g.complete⟩ (c.point w)
  exact ⟨fun _ => h.direct, fun _ => h.inverse⟩

theorem runs (g : M.Good) {b : Dock z F L} {j : Light b.D M d}
    {s : Lab.Stencil σ F} (r : c.Runs s)
    {a} (h : Light.Shines j (Lab.orthant F) s b.price a) :
    b.Runs (c.price d g) a j := by
  intro w hw
  have p := h (c.safe hw) ((r hw).symm ▸ hw)
  rw [r hw] at p
  exact p.shows g

omit [Serre.Available] in
theorem shows_post [ComparisonAPI] (g : M.Good) (g' : N.Good)
    {f : Enh M.C N.C} {a} (p : (DMap.mk f).Shows M.price N.price a)
    {w} (hw : w ∈ (Lab.orthant F).tube) :
    (DMap.mk (f.post (shape ℚ d))).Shows (c.price d g w) (c.price d g' w) a := by
  rw [← DMap.diag_mk]
  exact shows_diag d g.complete g'.complete p (c.safe hw)

end Course
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
