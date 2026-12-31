module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Jackets on the column book

The quotient from ambient terms to terms in the chart is a book
morphism.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open CategoryTheory.Langlands

open LatticeModifications Dust Supply
open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {F : TFun K N}

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {b c : Book K α} {x y : Book N α} {s : Finset α}

variable {f : ∀ A, Mor (F (b.v A)) (x.v A)}
variable {g : ∀ A, Mor (F (c.v A)) (y.v A)}

private theorem cross_pull {t : Finset β} {u : Finset β → Finset α}
    (hf : Book.IsHom s (b.map F) x f) (p : Book.Takes t s u) :
    Book.IsHom t ((b.pull u p.empty).map F) (x.pull u p.empty)
      (fun A => f (u A)) where
  unit := by
    have e {A B} (h : A = B) : ArrowEq (f A) (f B) := by cases h; exact .rfl
    exact ((ArrowEq.seq (.refl F.unit.hom) ((b.pull_unit u p.empty).map F.toAF)).seq
      (e p.empty)).transfer (x.pull_unit u p.empty) hf.unit
  mul q h := hf.mul (p.cat q h) (p.sub h)

private theorem weave_iso (F : TFun K N) (s : Finset α) (b c : Book K α) :
    Book.IsHom s ((b.tensor c).map F) ((b.map F).tensor (c.map F)) (fun _ => (F.mul _ _).inv) where
  unit := by simp only [Book.tensor, Book.map]; strings [F]
  mul _ _ := by simp only [Book.tensor, Book.map, tInterchange]; strings [F]

private theorem cross_tensor
    (hf : Book.IsHom s (b.map F) x f) (hg : Book.IsHom s (c.map F) y g) :
    Book.IsHom s ((b.tensor c).map F) (x.tensor y)
      (fun A => (F.mul _ _).inv ≫ₐ f A ⊗ₐ g A) := by
  apply (weave_iso F s b c).seq
  exact {
    unit := by simp only [Book.tensor]; erw [Mor.seq_assoc, ← tMap_seq, hf.unit, hg.unit]
    mul p h := by
      simp only [Book.tensor]
      erw [Mor.seq_assoc, ← tMap_seq, hf.mul p h, hg.mul p h,
        tMap_seq, raₐ% tInterchange_nat]
      rfl }

private theorem copies_iso (F : TFun K N) (s : Finset α) (b : Book K α)
    (u : Finset α → Finset β) :
    Book.IsHom s ((b.copies u).map F) ((b.map F).copies u) (fun _ => (F.biproIso _).hom) where
  unit := bipro.ext_in fun i => by
    simp only [Book.copies, Book.map, Mor.seq_assoc]
    rw [F.biproIso_hom_proj, ← F.map_seq, bipro.lift_proj, bipro.lift_proj]
  mul _ _ := bipro.ext_in fun i => by
    simp only [Book.copies, Book.map, Mor.seq_assoc]
    rw [F.biproIso_hom_proj, ← F.map_seq, bipro.lift_proj, bipro.lift_proj,
      ← raₐ% tMap_seq, F.biproIso_hom_proj, F.biproIso_hom_proj,
      F.map_seq, raₐ% F.mul_nat]

end

variable {m : Mill K Badge} {g : Chart m F} {T : Tray}

public theorem sends (n : T.Names) (q : g.Quotient T.badges) :
    Book.IsHom T.kit.tokens ((m.columnBook T).map F) (g.mill.columnBook T)
      (fun A => (g.col (T.cell A)).down) := by
  have b : Book.IsHom T.badges (m.b.map F) g.book g.π :=
    ⟨rfl, q.mul⟩
  have x := cross_pull b n.takes_base
  have y := cross_pull (Book.IsHom.refl _ (m.r.book.map F)) n.takes_dust
  have z := cross_tensor x y
  exact (copies_iso ..).seq (z.copies T.dust)


private theorem relocate {E : Ac} {X Y : E} {s : Slice X}
    (p : s.Split) (e : IsoA X Y) :
    (s.move e).Split := by
  simpa [Slice.move, Slice.Split] using p

private theorem sum_split {E : Ac} {ι : Type} [Finite ι] {X : ι → E}
    {s : ∀ i, Slice (X i)} (p : ∀ i, (s i).Split) :
    (Slice.bipros s).Split := by
  simp only [Slice.Split, Slice.bipros]
  refine bipro.ext_in fun i => ?_
  rw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, bipro.map_proj,
    Mor.seq_assoc, p i, Mor.seq_aid, Mor.aid_seq]

public theorem col_split (n : T.Names) (q : g.Quotient T.badges)
    {A} (a : A ⊆ T.kit.tokens) :
    (g.col (T.cell A)).Split := by
  refine relocate (sum_split fun _ => relocate ?_ _) _
  have h := q.split (n.base_sub a)
  simp only [Slice.wr, Slice.Split]
  rw [← wr_seq]
  erw [h, tMap_aid]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
