module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Boarding

/-!
# Comparing via Arrow
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable [Db.Law] [PrismLaw] [PricingAPI] [InkLaw] [U.CI]

namespace Aperture.Inked

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {a : Aperture z F d} {m : S.Move}

theorem detects (w : a.Inked A m) {u v X Y}
    {f g : A.cell u X ⟶ A.cell v Y}
    (h : ∀ t, a.Sees u t → a.Sees v t →
      a.ink A m u X t ≫ (a.snapshot A m t).map f =
        a.ink A m u X t ≫ (a.snapshot A m t).map g) :
    f = g := by
  apply w.shines.detect x.good w.opens.cover (w.lit u X) (w.lit v Y)
  have k : ∀ᶠ i in atTop, a.Sees u (bundle d i) ∧ a.Sees v (bundle d i) :=
    (w.opens.high u).and (w.opens.high v)
  refine k.mono fun i e => ?_
  have := w.iso u X _ e.1
  exact (cancel_epi (a.ink A m u X _)).mp (h _ e.1 e.2)

end Aperture.Inked

namespace Dock.Open

variable [S.Pulls] (h : A.Open)
include h

theorem read {u v} (e : z.Edge F L u v) :
    A.batch.map e = A.send (Bow.read e) := by
  obtain ⟨_, _, _, _, o⟩ := h.watch
  have w := o.inked h.ready (bay_one L)
  exact w.detects fun t l r => (w.edge e t l r).symm.trans (w.send (Bow.read e) t l r)

/-- Enhanced comparisons via arrows. -/
theorem compare [SealLaw] {R : DGCat.{0}} [Stable R]
    {f g : Enh A.D R}
    {p : (F → ℂ) → Price R.triCat} {r s}
    (c : ∀ ⦃z⦄, z ∈ (Lab.orthant F).tube → A.mode.Complete (p z))
    (hf : A.Runs p r (DMap.mk f))
    (hg : A.Runs p s (DMap.mk g))
    (i : ∀ v X, f.ob (A.cell v X) ≅ g.ob (A.cell v X))
    (n : ∀ {u v X Y} (e : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩),
      f.h.map (A.send e) ≫ (i v Y).hom = (i u X).hom ≫ g.h.map (A.send e)) :
    ∃ j : f ≅ g, ∀ v X, atV j.hom (A.cell v X) = (i v X).hom := by
  have w {u v} (e : z.Edge F L u v) :
      f.h.map (A.batch.map e) ≫ (i v.y v.X).hom =
        (i u.y u.X).hom ≫ g.h.map (A.batch.map e) := by
    rw [h.read e]
    exact n _
  obtain ⟨j, q⟩ := Dock.compare h.ready c hf hg
    (DG.Graph.Rep.isoMk (fun u => i u.y u.X) (fun e => w e))
  exact ⟨j, fun v X => q ⟨v, X⟩⟩

end Dock.Open

omit [Serre.Available] [Db.Law] [PrismLaw] [PricingAPI] [InkLaw] in
theorem ratio_square {C : Type*} [Category* C] {a b c a' b' c' : C}
    (i : a ≅ c) (j : b ≅ c) (i' : a' ≅ c') (j' : b' ≅ c')
    {f : a ⟶ a'} {g : b ⟶ b'} {e : c ⟶ c'}
    (p : f ≫ i'.hom = i.hom ≫ e) (q : g ≫ j'.hom = j.hom ≫ e) :
    f ≫ (i' ≪≫ j'.symm).hom = (i ≪≫ j.symm).hom ≫ g := by
  apply (cancel_mono j'.hom).mp
  rw [Category.assoc, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, p, Category.assoc, q]
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

namespace Winch.Tight

variable [S.Pulls] [SealLaw]
    {N : Layout S} {D : Dock z F N} {w : Winch z F L N} (h : w.Tight A D)
include h

theorem compare (d : 0 < w.weight)
    {f : Enh A.D D.D} {r}
    (run : A.Runs (D.price ∘ w.forward) r (DMap.mk f))
    (i : ∀ v X, f.ob (A.cell v X) ≅ w.load D v X)
    (n : ∀ {u v X Y} (e : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩),
      f.h.map (A.send e) ≫ (i v Y).hom = (i u X).hom ≫ D.send (w.turn e)) :
    ∃ j : f ≅ w.send A D, ∀ v X,
      atV j.hom (A.cell v X) ≫ w.line A D v X = (i v X).hom := by
  obtain ⟨j, q⟩ := h.clear.port.compare (fun _ hz =>
    (h.clear.starboard.ready.complete D.mode (w.safe hz)).mono h.clear.le) run
    (fun _ hz => h.shows d hz)
    (fun v X => i v X ≪≫ (h.grip v X).symm)
    (fun e => ratio_square _ _ _ _ (n e) (h.turns e))
  refine ⟨j, fun v X => ?_⟩
  change _ ≫ (h.grip v X).hom = _
  rw [q, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Winch.Tight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
