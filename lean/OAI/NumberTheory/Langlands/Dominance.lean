module

public import OAI.NumberTheory.Langlands.MeterBasic
public import OAI.NumberTheory.Langlands.BiproWhisker
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Meter dominance on passive tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA.ModData

open scoped Ac

variable {N C D : Ac} [Tensor N] {S : ActionA C N} {T : ActionA D N}
  {F : AF C D} (m : ModData S T F)

private lemma assoc_step (X : C) (Y A : N) :
    (T.assoc (F X) Y A).inv ≫ₐ T.map (m.move X Y).hom (aid A) ≫ₐ (m.move _ _).hom =
    (m.move _ _).hom ≫ₐ F.map (S.assoc _ _ _).inv := by
  apply (F.map_isIso (S.assoc ..).hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, m.assoc, IsoA.inv_hom_seq,
      Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.seq_aid]

theorem insert_square {X Z : C} {Y A B : N} (g : Mor A (Y ⊗ₒ B))
    (f : Mor (S X Y) Z) :
    T.insert g ((m.move X Y).hom ≫ₐ F.map f) ≫ₐ (m.move Z B).hom =
    (m.move X A).hom ≫ₐ F.map (S.insert g f) := by
  have h := m.natural (aid X) g
  rw [F.map_aid] at h
  have h' := T.map_seq (m.move X Y).hom (F.map f) (aid B) (aid B)
  rw [Mor.aid_seq] at h'
  simp only [insert, Mor.seq_assoc, h', F.map_seq]
  rw [m.natural, raₐ% (m.assoc_step X Y B), raₐ% h]

end OAI.NumberTheory.Langlands.ActionA.ModData

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open scoped Ac

variable {N : Ac.{0}} [Tensor N]

namespace Insert
variable {X Y Z P E A B : N}

/-- Supply the input to `p`. More general than `through` (two different carriers). -/
def feed (p : Mor P (Y ⊗ₒ E)) (g : Mor A (P ⊗ₒ B)) :
    Mor A (Y ⊗ₒ E ⊗ₒ B) :=
  g ≫ₐ p ▷ₐ B ≫ₐ (tAssoc ..).hom

private lemma pent (X Y E B : N) :
    X ◁ₐ (tAssoc Y E B).hom ≫ₐ (tAssoc ..).inv =
    (tAssoc ..).inv ≫ₐ (tAssoc X Y E).inv ▷ₐ B ≫ₐ (tAssoc ..).hom := by
  apply (tAssoc ..).hom_isIso.cancel_left.mp
  apply ((tRight B).map_isIso (tAssoc X Y E).hom_isIso).cancel_left.mp
  change (tAssoc X Y E).hom ▷ₐ B ≫ₐ _ = (tAssoc X Y E).hom ▷ₐ B ≫ₐ _
  rw [raₐ% tPentagon, IsoA.hom_inv, Mor.seq_aid, IsoA.hom_inv_seq,
      ← raₐ% wr_seq, IsoA.hom_inv, tMap_aid, Mor.aid_seq]

theorem one_feed (f : Mor (X ⊗ₒ Y) Z)
    (p : Mor P (Y ⊗ₒ E)) (g : Mor A (P ⊗ₒ B)) :
    one f (feed p g) = one (one f p) g ≫ₐ (tAssoc ..).hom := by
  simp only [one, feed, wl_seq, wr_seq, Mor.seq_assoc]
  rw [raₐ% pent, raₐ% tAssoc_inv_nat, tAssoc_nat, tMap_aid]

theorem one_through (f : Mor (X ⊗ₒ Y) Z)
    (p : Mor P (Y ⊗ₒ E)) (g : Mor A (P ⊗ₒ A)) :
    one f (through p g) = one (one f p) g ≫ₐ (tAssoc ..).hom :=
  one_feed ..

theorem one_left {X' : N} (f : Mor (X ⊗ₒ Y) Z) (g : Mor A (Y ⊗ₒ B))
    (i : Mor X' X) :
    i ▷ₐ A ≫ₐ one f g = one (i ▷ₐ Y ≫ₐ f) g := by
  have h := tAssoc_inv_nat i (aid Y) (aid B)
  rw [tMap_aid] at h
  rw [one, raₐ% wr_seq_wl, ← raₐ% wl_seq_wr, raₐ% h, one, wr_seq]

theorem one_push (f : Mor (X ⊗ₒ Y) Z) (p : Mor P Y)
    (g : Mor A (P ⊗ₒ B)) :
    one f (g ≫ₐ p ▷ₐ B) = one (X ◁ₐ p ≫ₐ f) g := by
  rw [one, wl_seq, Mor.seq_assoc, raₐ% tAssoc_inv_nat, one, wr_seq]

end Insert

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

namespace Cost
variable {c : Cost N}
variable {X Y Z P E A B : N}

theorem Agree.one (m : c.Meter) {g g' : Mor A (Y ⊗ₒ B)} (h : c.Agree g g')
    (f : Mor (X ⊗ₒ Y) Z) :
    c.Agree (one f g) (one f g') :=
  (h.wl m X).seq_right m _

theorem Reading.cost_one (r : Reading c) (f : Mor (X ⊗ₒ Y) Z)
    (g : Mor A (Y ⊗ₒ B)) :
    c.cost (one f g) =
    r.ℓ.rk (r.S.insert g ((r.moduleData.move X Y).hom ≫ₐ r.eval.map f)) := by
  rw [r.cost]
  exact (r.ℓ.rk_iso_square (r.moduleData.insert_square g f)).symm

namespace Meter

variable [RotorKit.{0,0}] (m : c.Meter)
include m

theorem dominates {v : Spigot Y} (hv : v.Rotor c.rank)
    (f : Mor (X ⊗ₒ Y) Z) (g : Mor A (Y ⊗ₒ B))
    (hA : c.rank A = 1) (hB : c.rank B = 1) :
    c.cost (one f g) ≤ c.cost (one f v.val) := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost_one, r.cost_one]
  exact (RotorKit.rotor r.spec hv).dominates _ _ hA hB

theorem dominates_one {v : Spigot P} (hv : v.Rotor c.rank)
    (f : Mor (X ⊗ₒ Y) Z) (p : Mor P (Y ⊗ₒ E))
    (x : Mor A (Y ⊗ₒ E ⊗ₒ B))
    (hA : c.rank A = 1) (hB : c.rank B = 1)
    (hx : ∃ g : Mor A (P ⊗ₒ B), c.Agree x (feed p g)) :
    c.cost (one f x) ≤ c.cost (one f (through p v.val)) := by
  obtain ⟨g,h⟩ := hx
  rw [(h.one m _).cost m, one_feed, one_through,
      m.cost_post _ (IsoA.hom_isIso _), m.cost_post _ (IsoA.hom_isIso _)]
  exact m.dominates hv _ _ hA hB

end Meter
end Cost

section Row

variable {ι : Type} [Fintype ι] {X Y P : ι → N} {Z E A B : N}

namespace Insert

/-- Bundle a family of tests into one. -/
def bundle (f : ∀ i, Mor (X i ⊗ₒ Y i) Z) :
    Mor (bipro X ⊗ₒ bipro Y) Z :=
  bipro.descWr fun i => X i ◁ₐ bipro.proj Y i ≫ₐ f i

theorem one_bundle (f : ∀ i, Mor (X i ⊗ₒ Y i) Z) (g : Mor A (bipro Y ⊗ₒ B)) :
    one (bundle f) g =
    (bipro.wrIso ..).hom ≫ₐ row f (fun i => g ≫ₐ bipro.proj Y i ▷ₐ B) := by
  apply bipro.ext_out_wr
  intro i
  rw [one_left, bundle, bipro.incl_descWr, ← Mor.seq_assoc,
    bipro.incl_wrIso_hom, row, bipro.incl_desc, one_push]

theorem row_feed (f : ∀ i, Mor (X i ⊗ₒ Y i) Z)
    (p : ∀ i, Mor (P i) (Y i ⊗ₒ E))
    (g : ∀ i, Mor A (P i ⊗ₒ B)) :
    row f (fun i => feed (p i) (g i)) =
    row (fun i => one (f i) (p i)) g ≫ₐ (tAssoc ..).hom := by
  apply bipro.ext_out
  intro i
  rw [row, bipro.incl_desc, ← Mor.seq_assoc, row, bipro.incl_desc, one_feed]
end Insert

namespace Cost
variable {c : Cost N} (m : c.Meter)
include m

theorem Agree.desc {f g : ∀ i, Mor (X i) Z} (h : ∀ i, c.Agree (f i) (g i)) :
    c.Agree (bipro.desc f) (bipro.desc g) := by
  have e : bipro.desc f - bipro.desc g =
      bipro.map (fun i => f i - g i) ≫ₐ bipro.desc (fun _ => aid Z) := by
    apply bipro.ext_out
    intro i
    rw [Mor.seq_sub, bipro.incl_desc, bipro.incl_desc, ← Mor.seq_assoc, bipro.incl_map,
        Mor.seq_assoc, bipro.incl_desc, Mor.seq_aid]
  rw [Agree, e]
  apply le_antisymm _ (m.cost_nonneg _)
  apply (m.cost_seq_l _ _).trans
  rw [m.cost_map, Finset.sum_eq_zero (fun i _ => h i)]

theorem Agree.row (f : ∀ i, Mor (X i ⊗ₒ Y i) Z)
    {g g' : ∀ i, Mor A (Y i ⊗ₒ B)} (h : ∀ i, c.Agree (g i) (g' i)) :
    c.Agree (row f g) (row f g') :=
  Agree.desc m fun i => (h i).one m _

variable [RotorKit.{0,0}]

theorem Meter.dominates_bundle {v : Spigot (bipro Y)} (hv : v.Rotor c.rank)
    (f : ∀ i, Mor (X i ⊗ₒ Y i) Z)
    (g : ∀ i, Mor A (Y i ⊗ₒ B))
    (hA : c.rank A = 1) (hB : c.rank B = 1) :
    c.cost (row f g) ≤ c.cost (row f (leg v)) := by
  have h := m.dominates hv (bundle f) (bipro.liftWr g) hA hB
  rw [one_bundle, one_bundle,
      m.cost_pre (IsoA.hom_isIso _), m.cost_pre (IsoA.hom_isIso _)] at h
  simpa only [bipro.liftWr_proj] using! h

theorem Meter.dominates_row {v : Spigot (bipro P)} (hv : v.Rotor c.rank)
    (f : ∀ i, Mor (X i ⊗ₒ Y i) Z)
    (p : ∀ i, Mor (P i) (Y i ⊗ₒ E))
    (x : ∀ i, Mor A (Y i ⊗ₒ E ⊗ₒ B))
    (hA : c.rank A = 1) (hB : c.rank B = 1)
    (hx : ∀ i, ∃ g : Mor A (P i ⊗ₒ B), c.Agree (x i) (feed (p i) g)) :
    c.cost (row f x) ≤ c.cost (row f (fun i => through (p i) (leg v i))) := by
  change _ ≤ c.cost (row f (fun i => feed _ _))
  obtain ⟨g,h⟩ := Classical.axiomOfChoice hx
  rw [(Agree.row m f h).cost m, row_feed f p g, row_feed f p (leg v),
      m.cost_post _ (IsoA.hom_isIso _), m.cost_post _ (IsoA.hom_isIso _)]
  exact m.dominates_bundle hv _ _ hA hB

end Cost
end Row

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
