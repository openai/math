module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Feather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Feather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Calibration

/-!
# Internal to external matching
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5.Libra

open Common P4 P4.Spec Pin Rect P3.Raw BSDSpec BSDSpec.Libra

namespace Nib

-- Compare P4.Spec.Isobar.map (morphism of Primary there,
-- arbitrary raw arrow compatible with portal here).
section wet
open Isobar P3.Spec History

private lemma wet_map {C : Context} {I : Finset ℝ} {S : Finset Nat.Primes}
    {live : (I : Set ℝ) ⊆ C.model.axes} {d : Page I} {D : Sheet C}
    (e : sheet C live d = D)
    (Y X : Primary) (r : ℝ) (a : Laurent.Shape I) (v : (world S).V)
    (p : Nat.Primes) (n : ℕ) {u : Y.obj.floe p n ⟶ X.obj.floe p n}
    {f : D.deck (spokes a) Y r p n ⟶ D.deck (spokes a) X r p n}
    (h : D.portal (spokes a) Y r p n ≫ f =
      D.coeff (spokes a) u ≫ D.portal (spokes a) X r p n) :
    wet e Y r a v p n ≫ (f.localMap v.val).mapL =
      (chronicle S live).map (.laur v) d a (frost Y p n) (frost X p n) u.hom ≫
        wet e X r a v p n := by
  subst D
  rw [wet_portal, wet_portal]
  have k := congrArg (torch C v.val).map h
  rw [Functor.map_comp, Functor.map_comp] at k
  exact k

end wet

private lemma witness {C : Context}
    {Y X : Wide (Place ℚ) (Curr C)} {a} {hy : Y.High a} {hx : X.High a}
    (f : Y ⟶ X) {b} (hb : Wide.Intertwines f.localMap hy hx b)
    {v} {M N} {l : M ⟶ (Y.band v).L} [hi : IsIso l] {m : N ⟶ (X.band v).L}
    {u : M ⟶ N} (h : l ≫ (f.localMap v).mapL = u ≫ m)
    {P Q} (y : (Y.band v).L ⟶ P) (x : (X.band v).L ⟶ Q) :
    ∃ z, z ≫ l ≫ y = (Y.intoTotal hy ≫ Y.expand v) ≫ y ∧
      z ≫ u ≫ m ≫ x = b ≫ (X.intoTotal hx ≫ X.expand v) ≫ x := by
  have w := hb.unique (f.intertwines hy hx hb.allows)
  refine ⟨(Y.intoTotal hy ≫ Y.expand v) ≫ inv l, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [Category.assoc, ← Category.assoc u, ← h, Category.assoc l, IsIso.inv_hom_id_assoc,
    w, Category.assoc, Category.assoc, f.onE_intoTotal_assoc,
    f.mapTotal_expand_assoc]

end Nib

variable (B : Basin) (S : Finset Nat.Primes)
  (I : Finset ℝ) (live : ↑I ⊆ B.model.axes)

/-- Expansion as entering the matching predicate. -/
abbrev Nib.arch (Y : Primary) (a : Ports.Test) (r : ℝ)
    {d} (hy : (berth B Y a r).wide.High d) (p : Nat.Primes) (n : ℕ) :=
  let v := (scene S).arch.val
  let L := Afloat.lake B.toContext (berth B Y a r) p n
  (L.intoTotal hy ≫ L.expand v) ≫ (Afloat.gust B.toContext (berth B Y a r) v p n).hom

lemma tinted_of_quilled
    (Y X : menu.Entries S) (a : Ports.Test) (ha : (lookout B I live).fits a)
    (r : ℝ) (d : Wide.Pole (Place ℚ))
    (hy : (berth B Y.obj a r).wide.High d)
    (hx : (berth B X.obj a r).wide.High d)
    (p : Nat.Primes) (v : Matrix (menu.systemOf X).ι (menu.systemOf Y).ι ℤ)
    (β : Tower p (sand B.toContext ((berth B Y.obj a r).wide.E d))
      (sand B.toContext ((berth B X.obj a r).wide.E d)))
    (h : Quilled B.toContext Y.obj X.obj ((route B).obj a).val r d hy hx p v β) :
    Tinted (Spec.entry B S I live) Y X a ha r p
      (Nib.arch B S Y.obj a r hy p) (Nib.arch B S X.obj a r hx p) v β := by
  intro n
  obtain ⟨u, hu, f, hf, eq⟩ := h n
  exact ⟨u.hom, hu, Nib.witness f hf (Nib.wet_map (sheet_base B I live) Y.obj X.obj r
    ((lookout B I live).shape a ha) (scene S).arch p n eq) _ _
    (hi := inferInstanceAs (IsIso
      (Isobar.wet (sheet_base B I live) Y.obj r
        ((lookout B I live).shape a ha) (scene S).arch p n)))⟩

end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
