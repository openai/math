module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Central
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Grouping

/-!
# Centrality on a sector

Compare shifts over a grouped place and a sector, on sector-local torsion, using
the canonical fraction from grouping's span tests. To check the additive cocycle
without choices of compatible spans: characterized even on non-span twins, so in
particular on a tensor product of spans.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands
open scoped Ac
open Cast

variable {R : Arith} {v u : Place R} {t : ℝ} {X : R.C} (h : v.SectorOf u)

private theorem unit {A B : R.C} {f : Mor A B} (k : UnitAt v f)
    (hx : v.IsLocal X) : (X ◁ₐ f).IsIso := by
  obtain ⟨i, e⟩ := ((k.wl X).bijective (hx.tensor_right A)).2 (aid _)
  change X ◁ₐ f ≫ₐ i = _ at e
  refine ⟨i, e, ((k.wl X).bijective (hx.tensor_right B)).1 ?_⟩
  beta_reduce
  rw [← Mor.seq_assoc, e, Mor.aid_seq, Mor.seq_aid]

include h in
private theorem tests : Crosses u v := by
  obtain ⟨_, _, g, i, rfl⟩ := h
  exact (aligned g).cross i

private theorem factor (l : TestSpan u v t) (A : R.Bundle)
    {f : Mor A.obj (u.line t)} {g : Mor A.obj (v.line t)}
    (p : A.map (u.lineBundle t) f = A.map (v.lineBundle t) g) :
    ∃ r, f = r ≫ₐ l.a ∧ g = r ≫ₐ l.b := by
  have eq (r) : f = r ≫ₐ l.a ↔ g = r ≫ₐ l.b := by
    rw (transparency := .instances) [← (A.map_injective (u.lineBundle t)).eq_iff,
      ← (A.map_injective (v.lineBundle t)).eq_iff, Bundle.map_seq _ l.src, Bundle.map_seq _ l.src,
      l.twin, p]
  rcases l.first with ⟨i, _, e⟩ | ⟨i, _, e⟩
  · refine ⟨f ≫ₐ i, ?_⟩
    rw [← eq, Mor.seq_assoc, e, Mor.seq_aid]; exact ⟨rfl, rfl⟩
  · refine ⟨g ≫ₐ i, ?_⟩
    rw [eq, Mor.seq_assoc, e, Mor.seq_aid]; exact ⟨rfl, rfl⟩

variable [u.Central]
private noncomputable def transfer (t : ℝ) (hx : v.IsLocal X) :
    IsoA (X ⊗ₒ v.line t) X :=
  let l := Classical.choice (tests h t)
  (unit l.right hx).iso.symm.trans ((unit l.left hx).iso.trans (u.triv t (h.under.isLocal hx)))

private theorem twin (hx : v.IsLocal X) (A : R.Bundle)
    {f : Mor A.obj (u.line t)} {g : Mor A.obj (v.line t)}
    (p : A.map (u.lineBundle t) f = A.map (v.lineBundle t) g) :
    X ◁ₐ g ≫ₐ (transfer h t hx).hom = X ◁ₐ f ≫ₐ (u.triv t (h.under.isLocal hx)).hom := by
  let l := Classical.choice (tests h t)
  obtain ⟨r,rfl,rfl⟩ := factor l A p
  rw [wl_seq, wl_seq, Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  exact (unit l.right hx).iso.hom_inv_seq _

private theorem swap {Y A B : R.C} (f : Mor X Y) (g : Mor A B)
    {Z} (r : Mor (Y ⊗ₒ B) Z) :
    X ◁ₐ g ≫ₐ f ▷ₐ B ≫ₐ r = f ▷ₐ A ≫ₐ Y ◁ₐ g ≫ₐ r := by
  rw [← Mor.seq_assoc, wl_seq_wr, ← wr_seq_wl, Mor.seq_assoc]

variable {a b c : ℝ}

private theorem doubleLeft (k : a + b = c) {A B : R.C}
    (f : Mor A (v.line a)) (g : Mor B (v.line b)) (r : Mor (v.shift c X) X) :
    (X ◁ₐ f) ⊗ₐ g ≫ₐ (v.shiftMul k X).hom ≫ₐ r =
    (tAssoc X A B).hom ≫ₐ X ◁ₐ (f ⊗ₐ g ≫ₐ (v.lineMul k).hom) ≫ₐ r := by
  rw (transparency := .instances) [shiftMul_hom, Mor.seq_assoc, ← Mor.seq_assoc,
    tAssoc_nat, Mor.seq_assoc, ← Mor.seq_assoc (X ◁ₐ _), ← wl_seq]

private theorem doubleRight {A B : R.C}
    (f : Mor A (v.line a)) (g : Mor B (v.line b))
    (p : Mor (v.shift a X) X) (q : Mor (v.shift b X) X) :
    (X ◁ₐ f) ⊗ₐ g ≫ₐ (v.shift b).map p ≫ₐ q =
    (X ◁ₐ f ≫ₐ p) ▷ₐ B ≫ₐ X ◁ₐ g ≫ₐ q := by
  rw (transparency := .instances) [← wr_seq_wl, wr_seq, Mor.seq_assoc, Mor.seq_assoc, ← swap p]
  rfl

private theorem coherence (k : a + b = c) (hx : v.IsLocal X) :
    (v.shiftMul k X).hom ≫ₐ (transfer h c hx).hom =
    (v.shift b).map (transfer h a hx).hom ≫ₐ (transfer h b hx).hom := by
  obtain ⟨l⟩ := tests h a
  obtain ⟨m⟩ := tests h b
  have i : ((X ◁ₐ l.b) ⊗ₐ m.b).IsIso := by
    rw [← wr_seq_wl]
    exact ((tRight _).map_isIso (unit l.right hx)).seq (unit m.right (hx.tensor_right _))
  have eq : (l.src.tensor m.src).map (u.lineBundle c) (l.a ⊗ₐ m.a ≫ₐ (u.lineMul k).hom) =
      (l.src.tensor m.src).map (v.lineBundle c) (l.b ⊗ₐ m.b ≫ₐ (v.lineMul k).hom) := by
    rw (transparency := .instances) [Bundle.map_seq _ ((u.lineBundle a).tensor (u.lineBundle b)),
      Bundle.map_seq _ ((v.lineBundle a).tensor (v.lineBundle b)),
      Bundle.map_tensor, Bundle.map_tensor, map_lineMul_hom, map_lineMul_hom, l.twin, m.twin]
    rfl
  apply i.cancel_left.mp
  rw (transparency := .instances) [doubleLeft, doubleRight, twin h hx _ eq,
    twin h hx _ l.twin, twin h hx _ m.twin, ← doubleLeft, ← doubleRight, triv_mul]

private theorem underAssoc (Y : R.C) {A B : R.C}
    (g : Mor A B) (f : Mor (X ⊗ₒ B) X) :
    (Y ⊗ₒ X) ◁ₐ g ≫ₐ (tAssoc Y X B).hom ≫ₐ Y ◁ₐ f =
    (tAssoc Y X A).hom ≫ₐ Y ◁ₐ (X ◁ₐ g ≫ₐ f) := by
  rw [← Mor.seq_assoc, tAssoc_nat₃, Mor.seq_assoc, ← wl_seq]

private theorem cancelUnit (v : Place R) (X : R.C) :
    X ◁ₐ v.lineUnit.inv ≫ₐ (v.shiftUnit X).hom = (tRUnit X).hom := by
  rw (transparency := .instances) [shiftUnit_hom, ← Mor.seq_assoc, ← wl_seq, IsoA.inv_hom]
  simp

include h in
/-- A sector of a central place is central. -/
public theorem SectorOf.central : Nonempty v.Central := by
  refine ⟨{
      triv := fun t => transfer h t, nat := ?_, tensor := ?_, zero := ?_,
      mul := fun k => coherence h k }⟩
  · intro t X Y hx hy f
    obtain ⟨l⟩ := tests h t
    apply (unit l.right hx).cancel_left.mp
    rw (transparency := .instances) [← Mor.seq_assoc (X ◁ₐ l.b) _ f, twin h _ _ l.twin]
    rw (transparency := .instances) [swap f l.b, twin h _ _ l.twin, ← swap f l.a]
    rw (transparency := .instances) [Mor.seq_assoc, ← u.triv_nat _ _ (h.under.isLocal hy)]
    rfl
  · intro t Y X hx hy
    obtain ⟨l⟩ := tests h t
    apply (unit l.right hy).cancel_left.mp
    rw (transparency := .instances) [twin h _ _ l.twin, underAssoc, twin h _ _ l.twin, ← underAssoc,
      ← triv_tensor]
  · intro X hx
    apply IsoA.ext
    apply ((tLeft X).map_isIso v.lineUnit.inv_isIso).cancel_left.mp
    rw (transparency := .instances) [twin h hx _ (u.map_lineUnit_inv.trans v.map_lineUnit_inv.symm),
      triv_zero, cancelUnit, cancelUnit]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
