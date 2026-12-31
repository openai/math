module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Storm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Mews
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Tow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Haul

/-! # Storms go over a span -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

variable {m' : L.Officers}
  {c : Pilot m} {d : Pilot m'}
  {F : (L.pier m).C.Obj ⥤ (L.pier m').C.Obj}
  {B : L.Wire} {Z : (L.pier m).C.Obj} {Z' : (L.pier m').C.Obj}
  {t : c.seat B ⟶ Z} {t' : d.seat B ⟶ Z'}
  {u : (L.pier m).Rate} {v : (L.pier m').Rate}

theorem Spans.target (h : Spans c d F t t') : Nonempty (F.obj Z ≅ Z') := by
  obtain ⟨_, z, _⟩ := h (fun _ => ⊥) (.of_forall fun _ => ⟨s.D.S.tiny_bot, bot_le⟩)
  exact ⟨z⟩

omit [Serre.Available] in
private theorem shrink {X Y : L.Wire} (g : L.Line X Y) :
    ∃ r, Pocket L r ∧ Thread.Supported r g.1 := by
  classical
  choose! r a b e using fun i (h : s.D.R.stored.Supports (X := X.1 i) (Y := Y.1 i)
    y.region (g.1 i)) => h.shrink
  exact ⟨r, g.2.mono fun i h => ⟨a i h, b i h⟩, g.2.mono e⟩

private theorem rung (h : Spans c d F t t') {X : L.Wire} (g : L.Line X B) :
    ∃ (x : F.obj (c.seat X) ≅ d.seat X) (z : F.obj Z ≅ Z'),
      F.map (c.drive g ≫ t) ≫ z.hom = x.hom ≫ d.drive g ≫ t' := by
  obtain ⟨r, pocket, b⟩ := shrink g
  obtain ⟨e, z, s⟩ := h r pocket
  refine ⟨DG.Graph.Rep.isoAt e X, z, ?_⟩
  rw [F.map_comp, Category.assoc, s]
  exact e.hom.naturality_assoc ⟨g.1, b⟩ t'

theorem Spans.storm (h : Spans c d F t t') (tc : Tow c) (td : Tow d)
    (p : Pass (L.pier m).price u (L.pier m').price v F)
    (hv : IsCharge (C := (L.pier m').C.triCat) v)
    (q : Sirocco) (P : K) :
    Storm q P c u t ↔ Storm q P d v t' := by
  unfold Storm
  rw [← p.fee Z, hv.iso h.target.some]
  refine or_congr Iff.rfl (exists_congr fun n => and_congr Iff.rfl (exists_congr fun f => ?_))
  refine forall_congr' fun b => imp_congr Iff.rfl ?_
  rw [← Category.assoc, tc.after, ← Category.assoc (f := d.drive n), td.after]
  obtain ⟨x, z, eq⟩ := rung h (n.after f)
  rw [← Price.readIm_map p.exact p.cut hv p.fee b,
    Price.readIm_iso _ hv b x z eq]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
