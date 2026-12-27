module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Torch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti

/-!
# Betti drawing

At the arch place, identify the inserted deck with the ordinary
scalar Laurent system with coefficients, via the beta columns
and rows. (The portal formula will be relative to this identification.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
open _root_.CategoryTheory CategoryTheory P4 Pin SharedCat

variable {C : Context} (D : Sheet C) (a : Wheel C (.laur arch))
variable (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

abbrev pageDeck := (torch C arch).obj (D.deck a.val A c p n)

abbrev pageMusic := (torch C arch).obj (D.music a.val 1 p n)

abbrev pageFrames (X : Coeff) :=
  (Frost.parts X p n).map (D.V a)

abbrev pageSocket : (D.V a).obj (flake p n) ≅ D.pageMusic a p n :=
  (torch C arch).mapIso (D.socket a.val p n)

abbrev pageCol (i : A.obj.ι) :
    D.pageMusic a p n ⟶ D.pageDeck a A c p n :=
  blaze p n (Ribbon.betaCol C (D.ribbon a.val) A c i)

abbrev pageRow (i : A.obj.ι) :
    D.pageDeck a A c p n ⟶ D.pageMusic a p n :=
  blaze p n (Ribbon.betaRow C (D.ribbon a.val) A c i)

@[instance_reducible] def palettePages :
    Parts (fun _ : A.obj.ι => D.pageMusic a p n) (D.pageDeck a A c p n) where
  ι := D.pageCol a A c p n
  π := D.pageRow a A c p n
  ι_π _ := by
    erw [pageCol,pageRow,blaze_blaze,Ribbon.betaCol_row (D.valid a.valid),ite_eq_left rfl,blaze_id]
  ι_π_ne h := by
    erw [pageCol,pageRow,blaze_blaze,Ribbon.betaCol_row (D.valid a.valid),ite_eq_right h,map_zero]
  sum_id := ⟨Finset.univ, by
    unfold pageCol pageRow
    simp_rw [blaze_blaze]
    erw [← map_sum,Ribbon.sum_betaRow_col (D.valid a.valid),blaze_id]⟩

def drawing : D.pageDeck a A c p n ≅ (D.V a).obj (A.obj.floe p n) :=
  (D.palettePages a A c p n).diagIso (D.pageFrames a p n A.obj) (fun _ => (D.pageSocket a p n).symm)

@[reassoc] lemma drawing_row (i) :
    (D.drawing a A c p n).hom ≫ (D.V a).map (Frost.row A.obj p n i) =
      D.pageRow a A c p n i ≫ (D.pageSocket a p n).inv :=
  (D.palettePages a A c p n).diag_π (D.pageFrames a p n A.obj)
    (fun _ => (D.pageSocket a p n).inv) i

@[reassoc] lemma pageCol_drawing (i) :
    D.pageCol a A c p n i ≫ (D.drawing a A c p n).hom =
      (D.pageSocket a p n).inv ≫ (D.V a).map (Frost.column A.obj p n i) :=
  (D.palettePages a A c p n).ι_diag (D.pageFrames a p n A.obj)
    (fun _ => (D.pageSocket a p n).inv) i

variable {D a A c p n} {E : Sheet C} {b : Wheel C (.laur arch)} {B : Primary} {d : ℝ} {m : ℕ}

private lemma shift_matrix {I J : Type*} {R : Type*} [Category* R] [Preadditive R]
    {A₁ A₂ : I → R} {B₁ B₂ : J → R} {X₁ X₂ Y₁ Y₂ : R}
    (p : Parts A₁ X₁) (q : Parts A₂ X₂) (r : Parts B₁ Y₁) (s : Parts B₂ Y₂)
    (d : ∀ i, A₂ i ≅ A₁ i) (c : ∀ i, B₂ i ≅ B₁ i)
    {u : X₁ ⟶ Y₁} {f : X₂ ⟶ Y₂}
    (e : ∀ i j, (d i).hom ≫ p.ι i ≫ u ≫ r.π j =
      q.ι i ≫ f ≫ s.π j ≫ (c j).hom) :
    u ≫ r.diag s (fun j => (c j).inv) = p.diag q (fun i => (d i).inv) ≫ f := by
  refine p.ι_ext fun i => s.π_ext fun j => ?_
  rw [← cancel_epi (d i).hom, ← cancel_mono (c j).hom, p.ι_diag_assoc]
  simp only [Category.assoc, Parts.diag_π_assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.hom_inv_id_assoc]
  exact e i j

/-- Recognition by entries of a transition in the drawing frame. -/
lemma drawing_shift {u : D.pageDeck a A c p n ⟶ E.pageDeck b B d p m}
    {f : (D.V a).obj (A.obj.floe p n) ⟶ (E.V b).obj (B.obj.floe p m)}
    (e : ∀ i j, (D.pageSocket a p n).hom ≫
        D.pageCol a A c p n i ≫ u ≫ E.pageRow b B d p m j =
      (D.V a).map (Frost.column A.obj p n i) ≫ f ≫
        (E.V b).map (Frost.row B.obj p m j) ≫ (E.pageSocket b p m).hom) :
    u ≫ (E.drawing b B d p m).hom = (D.drawing a A c p n).hom ≫ f := by
  exact shift_matrix (D.palettePages a A c p n) (D.pageFrames a p n A.obj)
    (E.palettePages b B d p m) (E.pageFrames b p m B.obj)
    (fun _ => D.pageSocket a p n) (fun _ => E.pageSocket b p m) e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
