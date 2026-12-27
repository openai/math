module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.Limits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IdemSplit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope
open _root_.CategoryTheory CategoryTheory Limits P3.Paired

variable {P : Config} {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  {X Y Z : Sys P C} {R S : ℤ → C} {s : Script P}

namespace Lines

/-- Whole-residual lanes, with coordinates. -/
structure Taut (L : Lines X R) : Prop where
  diag (n i) : L.give n i ≫ L.take n i = X.residual 0 n i
  off {n i j} (ne : i ≠ j) : L.give n i ≫ L.take n j = 0
  total (n) : ∑ i, L.take n i ≫ L.give n i = 𝟙 _

attribute [reassoc] Taut.diag Taut.off

/-- Descent to residual coordinates: give the map out of each center's
cell, factoring through its residual. -/
def desc (L : Lines X R) {n : ℤ} {A : C} (f : ∀ i, X.cell 0 n i ⟶ A) :
    R n ⟶ A :=
  ∑ i, L.take n i ≫ f i

namespace Taut
variable {L : Lines X R} (h : L.Taut) {A : C} {n : ℤ}
include h

@[reassoc] lemma give_desc (f : ∀ i, X.cell 0 n i ⟶ A) (i) :
    L.give n i ≫ L.desc f = X.residual 0 n i ≫ f i := by
  rw [desc, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    h.diag_assoc]
  intro j _ hne
  rw [h.off_assoc (Ne.symm hne), zero_comp]

lemma ext {f g : R n ⟶ A}
    (he : ∀ i, L.give n i ≫ f = L.give n i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← h.total]
  simp_rw [Preadditive.sum_comp, Category.assoc, he]

@[reassoc] lemma residual_give (i : Center n) :
    X.residual 0 n i ≫ L.give n i = L.give n i := by
  rw [← h.give_desc (L.give n), desc, h.total, Category.comp_id]

lemma fits : L.Fits where
  diag n i := by
    rw [Sys.active, ← h.diag_assoc, h.diag_assoc n i (L.give n i ≫ _), h.residual_give_assoc]
  off e := by rw [h.off_assoc e, zero_comp]

lemma map (F : C ⥤ D) [F.Additive] : (L.map F).Taut where
  diag n i := (F.map_comp ..).symm.trans ((F.congr_map (h.diag n i)).trans (X.map_residual ..))
  off e := (F.map_comp ..).symm.trans ((F.congr_map (h.off e)).trans (F.map_zero ..))
  total n := by simpa [Lines.map,F.map_sum] using! F.congr_map (h.total n)

/-- Every map of star systems induces a map on residual lanes. -/
lemma inter {M : Lines Y S} (k : M.Taut) (f : X ⟶ Y) :
    L.Inter M f (fun n => L.desc (fun i => f.app _ ≫ M.give n i)) := by
  have w (n i) : L.give n i ≫ L.desc (fun j => f.app _ ≫ M.give n j) =
      f.app _ ≫ M.give n i := by
    rw [h.give_desc, f.residual_assoc, k.residual_give]
  refine ⟨w, fun n j => h.ext (fun i => ?_)⟩
  rw [← Category.assoc _ (L.desc _), w, Category.assoc]
  obtain rfl|ne := eq_or_ne i j
  · rw [h.diag_assoc, k.diag, f.residual]
  · rw [h.off_assoc ne, k.off ne, zero_comp, comp_zero]

/-- The lane is the sum over centers of the quotients by leaf insertions. -/
lemma descends (l : X.Laws) (f : ∀ i, X.cell 0 n i ⟶ A) :
    (∃! g : R n ⟶ A, ∀ i, L.give n i ≫ g = f i) ↔
      ∀ i j (hj : (P.cell 0 n i).Leaf j),
        X.arr (Test.erase_rem hj (P.F_window 0)).le ≫ f i = 0 := by
  constructor
  · rintro ⟨g,hg,-⟩ i j hj
    rw [← hg i, ← h.residual_give, Category.assoc]
    rw [l.insert_residual_assoc (Test.erase_rem hj (P.F_window 0)), zero_comp]
  · intro hf
    have eq (i) : L.give n i ≫ L.desc f = f i :=
      (h.give_desc _ _).trans (Sys.Laws.residual_post _ (hf i))
    exact ⟨_,eq,fun _ w => h.ext fun i => (w i).trans (eq i).symm⟩

lemma isZero (n) (lo : n ≤ 0) : IsZero (R n) := by
  have := Center.isEmpty n lo
  rw [IsZero.iff_id_eq_zero, ← h.total]
  simp

lemma isIso : IsIso (L.give 1 first) := by
  refine ⟨L.take 1 first, ?_, ?_⟩
  · rw [h.diag]
    change X.factors _ _ _ (0+1) = _
    rw [Sys.factors, Sys.factors, Category.id_comp, Sys.factor, _root_.dite_eq_right]
    exact fun e => e.2 rfl
  · rw [← h.total, Finset.sum_eq_single_of_mem first (Finset.mem_univ _)]
    intro j _ hj
    exact (hj (Subsingleton.elim ..)).elim

end Taut

lemma exists_taut [HasFiniteBiproducts C] [IsIdempotentComplete C] (l : X.Laws) :
    ∃ (R : ℤ → C) (L : Lines X R), L.Taut := by
  let s (n i) := SharedCat.IdemSplit.choose (l.residual_idem 0 n i)
  refine ⟨fun n => ⨁ fun i => (s n i).obj,
    { give := fun n i => (s n i).π ≫ biproduct.ι (fun i => (s n i).obj) i
      take := fun n i => biproduct.π (fun i => (s n i).obj) i ≫ (s n i).ι },
    ?_, ?_, ?_⟩
  · intro n i; rw [Category.assoc, biproduct.ι_π_self_assoc, (s n i).π_ι]
  · intro n i j ne; rw [Category.assoc, biproduct.ι_π_ne_assoc _ ne]; simp
  · intro n; simpa only [Category.assoc, SharedCat.IdemSplit.ι_π_assoc] using
      (biproduct.total (f := fun i => (s n i).obj))

/-! ## Transport across system isomorphism -/

def pull (L : Lines Y R) (e : X ≅ Y) : Lines X R where
  give n i := e.hom.app _ ≫ L.give n i
  take n i := L.take n i ≫ e.inv.app _

omit [Preadditive C] in
lemma pull_inter (L : Lines Y R) (e : X ≅ Y) :
    (L.pull e).Inter L e.hom (fun _ => 𝟙 _) where
  give _ _ := Category.comp_id _
  take _ _ := by
    dsimp only [pull]
    rw [Category.assoc, ← Sys.comp_app, e.inv_hom_id, Sys.id_app, Category.comp_id,
      Category.id_comp]

lemma Taut.pull {L : Lines Y R} (h : L.Taut) (e : X ≅ Y) : (L.pull e).Taut where
  diag n i := by
    dsimp only [Lines.pull]
    rw [Category.assoc, h.diag_assoc, e.inv.residual, ← Category.assoc, ← Sys.comp_app,
      e.hom_inv_id, Sys.id_app, Category.id_comp]
  off ne := by
    dsimp only [Lines.pull]
    rw [Category.assoc, h.off_assoc ne, zero_comp, comp_zero]
  total n := by
    rw [← h.total]
    apply Finset.sum_congr rfl
    intro i _
    change (L.pull e).take n i ≫ e.hom.app _ ≫ _ = _
    rw [(L.pull_inter e).take_assoc, Category.id_comp]

end Lines

namespace Script

/-- A recurrence with residual lanes. -/
structure Canon (s : Script P) (X : Sys P C) where
  pair : Pair C ℤ
  lines : Lines X pair.R
  taut : lines.Taut
  realizes : s.Realizes pair lines

lemma Sound.canon [HasFiniteBiproducts C] [IsIdempotentComplete C]
    (h : s.Sound X) (l : X.Laws) : Nonempty (s.Canon X) := by
  obtain ⟨_,L,hL⟩ := Lines.exists_taut l
  exact ⟨⟨h.pair hL.fits,L,hL,h.realizes _⟩⟩

namespace Canon
variable (x : s.Canon X) (y : s.Canon Y) (z : s.Canon Z)

def pull (e : X ≅ Y) : s.Canon X where
  pair := y.pair
  lines := y.lines.pull e
  taut := y.taut.pull e
  realizes := ⟨(y.taut.pull e).fits, y.realizes.blocks.trans <| Blocks.get_ext fun t i => by
    simpa only [Category.id_comp,Category.comp_id] using ((y.lines.pull_inter e).blocks s).get t i⟩

def map (F : C ⥤ D) [F.Additive] : s.Canon (X.map F) where
  pair := x.pair.map F
  lines := x.lines.map F
  taut := x.taut.map F
  realizes := x.realizes.map F

/-- Map residual recurrence to residual recurrence, by the cell maps. -/
def arrow (f : X ⟶ Y) : x.pair ⟶ y.pair :=
  x.realizes.hom y.realizes (x.taut.inter y.taut f)

lemma inter (f : X ⟶ Y) :
    x.lines.Inter y.lines f (x.arrow y f).f :=
  x.taut.inter y.taut f

lemma arrow_eq (f : X ⟶ Y) (g : x.pair ⟶ y.pair)
    (h : ∀ n i, x.lines.give n i ≫ g.f n = f.app _ ≫ y.lines.give n i) :
    x.arrow y f = g := by
  ext n
  exact x.taut.ext fun i => ((x.inter y f).give n i).trans (h n i).symm

lemma arrow_id : x.arrow x (𝟙 X) = 𝟙 _ := x.arrow_eq _ _ _ (by simp)

lemma arrow_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.arrow z (f ≫ g) = x.arrow y f ≫ y.arrow z g := by
  refine x.arrow_eq z _ _ fun n i => ?_
  rw [Pair.comp_f, (x.inter ..).give_assoc, (y.inter ..).give, Sys.comp_app, Category.assoc]

end Canon
end Script
end BSD.P4.Rope

namespace BSD.P4.Rope.Script.Canon

open _root_.CategoryTheory CategoryTheory Limits P3.Paired SharedCat

/-! ## Exactness

For each lane the arrow is a retract of the map on whole-cell sums:
embed by `take`, project by `give`.
-/

variable {P : Config} {C : Type*} [Category* C] [Abelian C]
  {X Y Z : Sys P C} {s : Script P}
  (x : s.Canon X) (y : s.Canon Y) (z : s.Canon Z)

private def cells (X : Sys P C) (n : ℤ) : Parts (X.cell 0 n) (∏ᶜ X.cell 0 n) :=
  .product .finite

private def retract (n : ℤ) : Retract (x.pair.R n) (∏ᶜ X.cell 0 n) where
  i := (cells X n).lift (x.lines.take n)
  r := (cells X n).desc (x.lines.give n)
  retract := by
    let p := cells X n
    change p.lift _ ≫ p.desc _ = _
    rw [← Category.comp_id (p.lift _), ← p.total (s := Finset.univ) (by simp)]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, p.lift_π_assoc,
      Category.assoc, p.ι_desc, x.taut.total]

private lemma comm (f : X ⟶ Y) (n) :
    (x.retract n).Comm (y.retract n) ((x.arrow y f).f n)
      ((cells X n).diag (cells Y n) (fun _ => f.app _)) where
  i := by
    dsimp only [retract]
    refine (cells Y n).π_ext (fun i => ?_)
    rw [Category.assoc, Parts.diag_π, Parts.lift_π_assoc, Category.assoc, Parts.lift_π,
      (x.inter ..).take]
  r := by
    dsimp only [retract]
    refine (cells X n).ι_ext (fun i => ?_)
    rw [Parts.ι_diag_assoc, Parts.ι_desc, Parts.ι_desc_assoc, (x.inter ..).give]

lemma epi (f : X ⟶ Y) (h : ∀ a, Epi (f.app a)) : Epi (x.arrow y f) :=
  Pair.epi_of_lanes _ fun n => (x.comm y f n).epi (Parts.diag_epi _ _ _ (fun _ => h _))

lemma isSES (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ a, IsSES (f.app a) (g.app a)) :
    IsSES (x.arrow y f) (y.arrow z g) := by
  have v n := (x.comm y f n).isSES (y.comm z g n)
    (Parts.diag_isSES _ _ _ _ _ (fun _ => h _))
  exact ((Pair.shortExact_iff (.mk _ _ (Pair.hom_ext fun n => (v n).zero))).mpr
    (fun n => (v n).shortExact)).ses

end BSD.P4.Rope.Script.Canon

end OAI.NumberTheory.BirchSwinnertonDyer
