module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Weave
public import OAI.NumberTheory.Langlands.WireSquares
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Cylinder
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Double-loaded arrows on tensor products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Loader

open scoped Ac
open HeckeLFunctions

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {H K X Y Z : C}

variable (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)

theorem weave_cyl (p : S.Cut (H ⊗ₒ X)) (hp : M.cut p = S.sys.ten.lcyl K p) (Y) :
    M.cut (S.sys.ten.cyl12 Y p) =
      S.sys.map (weave H K X Y).hom (S.sys.ten.cyl (K ⊗ₒ Y) p) := by
  rw [TensorPP.cyl12, M.map, M.cyl, hp, TensorPP.cyl12, TensorPP.lcyl, TensorPP.cyl_map]
  rw [← S.sys.ten.cyl_assoc p, ← S.sys.map_seq, ← S.sys.map_seq, ← S.sys.map_seq]
  congr 1
  change _ = _ ≫ₐ (tSlide (H ⊗ₒ X) K Y).hom ≫ₐ _
  rw [slide_hom, Mor.seq_assoc, IsoA.hom_inv_seq, Mor.seq_assoc]
  rfl

abbrev comb (f : S.A X Y) : S.A (K ⊗ₒ H ⊗ₒ X) (K ⊗ₒ H ⊗ₒ Y) :=
  M.arr (L.arr f)

private lemma natural (f : Mor X Z) (K Y) :
    (H ◁ₐ f) ▷ₐ (K ⊗ₒ Y) ≫ₐ (weave H K Z Y).hom =
      (weave H K X Y).hom ≫ₐ K ◁ₐ (H ◁ₐ (f ▷ₐ Y)) := by
  apply (tAssoc (H ⊗ₒ X) K Y).hom_isIso.cancel_left.mp
  change _ ≫ₐ _ ≫ₐ (tSlide _ _ _).hom ≫ₐ K ◁ₐ _ =
    _ ≫ₐ ((tSlide _ _ _).hom ≫ₐ K ◁ₐ _) ≫ₐ _
  rw [← tMap_aid K Y, ← Mor.seq_assoc, ← tAssoc_nat, Mor.seq_assoc]
  simp only [slide_hom, Mor.seq_assoc, IsoA.hom_inv_seq]
  rw [← Mor.seq_assoc, ← wr_seq, tBraid_nat, wr_seq, Mor.seq_assoc,
    ← Mor.seq_assoc ((aid _ ⊗ₐ _) ▷ₐ Y), tAssoc_nat, Mor.seq_assoc, ← wl_seq,
    tAssoc_nat, wl_seq]

/-- Passive after loading the graph by L. -/
def Still (f : S.A X Y) : Prop :=
  M.cut (L.cut (S.graph f)) = S.sys.ten.lcyl K (L.cut (S.graph f))

theorem weave_first (f : S.A X Z) (h : L.Still M f) (Y) :
    (L.arr f) ▷ₐ S.i (K ⊗ₒ Y) ≫ₐ S.i.map (weave H K Z Y).hom =
      S.i.map (weave H K X Y).hom ≫ₐ
        L.comb M (X := X ⊗ₒ Y) (Y := Z ⊗ₒ Y) (f ▷ₐ S.i Y) := by
  let A := (tLeft H).seq (tRight (K ⊗ₒ Y))
  let B := ((tRight Y).seq (tLeft H)).seq (tLeft K)
  let t : AT A B := ⟨fun x => (weave H K x Y).hom, fun f => natural f K Y⟩
  refine Scope.square_of_gph (X := X) (Y := Z) t ?_
  unfold A
  rw [← Scope.gph_cyl, ← L.graph]
  have k := M.weave_cyl _ h Y
  erw [← L.cyl, S.graph_cyl, L.gph, M.gph] at k
  exact k.ge

variable {V : C}

lemma turn_nat (c : L.Commute M)
    (f : S.A (X ⊗ₒ Y) (Z ⊗ₒ V)) (g : S.A (Y ⊗ₒ X) (V ⊗ₒ Z))
    (h : f ≫ₐ S.i.map (tBraid Z V).hom = S.i.map (tBraid X Y).hom ≫ₐ g) :
    L.comb M f ≫ₐ S.i.map (turn H K Z V).hom =
      S.i.map (turn H K X Y).hom ≫ₐ M.comb L g := by
  have a := congrArg (fun x => L.arr (M.arr x)) h
  simp only [arr_seq, arr_map] at a
  unfold comb
  change _ ≫ₐ S.i.map ((tSlide ..).hom ≫ₐ H ◁ₐ (K ◁ₐ (tBraid ..).hom)) =
    S.i.map ((tSlide ..).hom ≫ₐ H ◁ₐ (K ◁ₐ (tBraid ..).hom)) ≫ₐ _
  rw [S.i.map_seq, S.i.map_seq, ← Mor.seq_assoc, (c _).symm.arrow f, Mor.seq_assoc,
    a, Mor.seq_assoc]

lemma _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.braid_left (g : S.A Y Z) (X) :
    S.i X ◁ₐ g ≫ₐ S.i.map (tBraid X Z).hom =
      S.i.map (tBraid X Y).hom ≫ₐ g ▷ₐ S.i X := by
  change _ ≫ₐ (S.i.iso (tBraid ..)).hom = (S.i.iso (tBraid ..)).hom ≫ₐ _
  erw [S.i_braid, S.i_braid]
  exact tBraid_nat (aid _) g

theorem weave_second (c : L.Commute M)
    (g : S.A Y V) (h : M.Still L g) (X) :
    S.i (H ⊗ₒ X) ◁ₐ (M.arr g) ≫ₐ S.i.map (weave H K X V).hom =
      S.i.map (weave H K X Y).hom ≫ₐ
        L.comb M (X := X ⊗ₒ Y) (Y := X ⊗ₒ V) (S.i X ◁ₐ g) := by
  refine (S.i.iso (turn H K X V)).hom_isIso.cancel_right.mp ?_
  change (_ ≫ₐ _) ≫ₐ S.i.map (turn ..).hom = (_ ≫ₐ _) ≫ₐ S.i.map (turn ..).hom
  erw [Mor.seq_assoc, Mor.seq_assoc, L.turn_nat M c _ _ (Scope.braid_left g X),
    ← S.i.map_seq, weave_turn, ← Mor.seq_assoc (S.i.map (weave ..).hom),
    ← S.i.map_seq, weave_turn, S.i.map_seq, S.i.map_seq (tBraid ..).hom, Mor.seq_assoc,
    ← M.weave_first L g h, ← Mor.seq_assoc (aid _ ⊗ₐ _), Scope.braid_left, Mor.seq_assoc]

lemma comb_seq (f : S.A X Y) (g : S.A Y Z) :
    L.comb M (f ≫ₐ g) = L.comb M f ≫ₐ L.comb M g := by
  unfold comb; rw [L.arr_seq, M.arr_seq]

theorem weave_both (c : L.Commute M) (f : S.A X Z) (g : S.A Y V)
    (hf : L.Still M f) (hg : M.Still L g) :
    L.arr f ⊗ₐ M.arr g ≫ₐ S.i.map (weave H K Z V).hom =
      S.i.map (weave H K X Y).hom ≫ₐ
        L.comb M (X := X ⊗ₒ Y) (Y := Z ⊗ₒ V) (f ⊗ₐ g) := by
  erw [← wr_seq_wl (L.arr f), ← wr_seq_wl f, Mor.seq_assoc, weave_second L M c g hg Z,
    ← Mor.seq_assoc, weave_first L M f hf Y, comb_seq L M (f ▷ₐ _) (S.i Z ◁ₐ g), Mor.seq_assoc]

end OAI.NumberTheory.Langlands.WireSys.Loader
