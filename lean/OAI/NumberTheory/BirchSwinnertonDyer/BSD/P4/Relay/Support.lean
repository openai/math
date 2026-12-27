module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SectorProjection

/-!
# Support of relay paths

Nonzero evaluation (even after cutting to prescribed input and output
sectors) implies existence of exact compatible times for the path.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay

open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]
  {I : Face} {a b : Room} {A B : Set Times}

namespace Ops
variable (R : Ops C)

@[reassoc] lemma cut_root (hA : IsSector I A) (i : ℕ) :
    R.cut I A ≫ R.root I i = R.root I i ≫ R.cut I A :=
  (R.proj I).commute hA (sector_chamber ..)

@[reassoc] lemma cut_cut (hA : IsSector I A) (hB : IsSector I B) :
    R.cut I A ≫ R.cut I B = R.cut I (A ∩ B) :=
  ((R.proj I).inter hA hB).symm

end Ops

namespace Packet
variable (R : Packet C)

@[reassoc] lemma cut_atom (e : Step a b) (ha : IsSector a.I A) (hb : IsSector b.I A) :
    R.cut a.I A ≫ R.atom e = R.atom e ≫ R.cut b.I A := by
  cases e with
  | leaf | switch => exact R.cut_ins _ ha
  | drop => exact R.cut_rm _ hb
  | cut _ hs => exact (R.proj _).commute ha hs

@[reassoc] lemma cut_step (e : Step a b) (ha : IsSector a.I A) (hb : IsSector b.I A) :
    R.cut a.I A ≫ R.val.step e = R.val.step e ≫ R.cut b.I A := by
  rw [Ops.step_eq, R.cut_root_assoc ha, R.cut_atom_assoc _ ha hb, R.cut_root hb,
    Category.assoc, Category.assoc]

@[reassoc] lemma cut_path (p : Path a b) (h : p.On fun c => IsSector c.I A) :
    R.cut a.I A ≫ p.eval R.val = p.eval R.val ≫ R.cut b.I A := by
  induction p with
  | nil => exact R.cut_root h _
  | snoc p e ih =>
    rw [Word.eval, ← Category.assoc, ih h.1, Category.assoc, R.cut_step _ h.1.dst h.2,
      Category.assoc]

namespace FitsRange

variable {R} {s : Scale} (h : R.FitsRange s)
include h

lemma cut_region (a : Room) :
    R.cut a.I (a.region s) = R.root a.I a.r := by
  rw [Room.region, ← R.cut_cut (sector_chamber ..) (sector_spanCut ..), h.horizon]
  exact R.root_unit ..

@[reassoc] lemma step_region (e : Step a b) :
    R.val.step e ≫ R.cut b.I (b.region s) = R.val.step e := by
  rw [h.cut_region]
  exact R.val.step_unit _

@[reassoc] lemma guard_step (e : Step a b) :
    R.cut a.I (e.guard s) ≫ R.val.step e = R.val.step e := by
  rw [Ops.step_eq, R.cut_root_assoc (e.sector_guard _), ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [Category.assoc]
  cases e with
  | leaf | switch => simp only [Step.guard, Ops.atom]; rw [show R.cut _ Set.univ = R.unit _ from rfl, R.unit_ins]
  | drop _ e he => exact h.window e (he.symm ▸ Room.mem _)
  | cut _ hs => congr 1; exact (R.proj _).idem hs

lemma exists_fits_cut (p : Path a b) (hA : IsSector a.I A) (hB : IsSector b.I B)
    (hne : R.cut a.I A ≫ p.eval R.val ≫ R.cut b.I B ≠ 0) :
    ∃ t ∈ A, ∃ u ∈ B, Fits s p t u := by
  induction p generalizing B with
  | nil =>
    change _ ≫ R.root _ _ ≫ _ ≠ 0 at hne
    rw [← h.cut_region, R.cut_cut (a.sector_region s) hB,
      R.cut_cut hA ((a.sector_region s).inter hB)] at hne
    obtain ⟨t,ht,ht',ht''⟩ : (A ∩ (a.region s ∩ B)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun eq => hne (eq.symm ▸ (R.proj a.I).empty)
    exact ⟨t,ht,t,ht'',.nil ht'⟩
  | @snoc c d p e ih =>
    let B' := d.region s ∩ B
    have hB' : IsSector d.I B' := (d.sector_region s).inter hB
    let U : Set Times := {u | ∃ v ∈ B', ∀ i ∈ c.I ∩ d.I, v i = u i}
    have hU : IsSector (c.I ∩ d.I) U := hB'.project _
    have hc := hU.mono Finset.inter_subset_left
    have hd := hU.mono Finset.inter_subset_right
    have hUB : R.cut d.I U ≫ R.cut d.I B' = R.cut d.I B' :=
      (R.proj d.I).comp_of_superset hB' hd fun v hv => ⟨v,hv,fun _ _ => rfl⟩

    have cut :
        R.cut c.I (U ∩ e.guard s) ≫ R.val.step e ≫ R.cut d.I B' =
          R.val.step e ≫ R.cut d.I B := by
      rw [← R.cut_cut hc (e.sector_guard s), Category.assoc, h.guard_step_assoc,
        R.cut_step_assoc _ hc hd, hUB]
      unfold B'
      rw [← R.cut_cut (d.sector_region s) hB, h.step_region_assoc]
    have hne' : R.cut a.I A ≫ p.eval R.val ≫ R.cut c.I (U ∩ e.guard s) ≠ 0 := by
      intro hz; apply hne
      rw [Word.eval, Category.assoc, ← cut, ← Category.assoc (p.eval _),
        ← Category.assoc, hz, Limits.zero_comp]
    obtain ⟨t,ht,u,⟨⟨v,⟨hv,hv'⟩,he⟩,hg⟩,hp⟩ := ih (hc.inter (e.sector_guard s)) hne'
    exact ⟨t,ht,v,hv',hp.snoc ⟨hp.dst,hv,
      fun _ hi hj => (he _ (Finset.mem_inter.mpr ⟨hi,hj⟩)).symm,hg⟩⟩

lemma exists_fits (p : Path a b) (hne : p.eval R.val ≠ 0) :
    ∃ t u, Fits s p t u := by
  obtain ⟨t, _, u, _, hp⟩ := h.exists_fits_cut p (sector_chamber a.I a.r)
    (sector_chamber b.I b.r) (by
      change R.val.unit a ≫ _ ≫ R.val.unit b ≠ 0
      rwa [Word.eval_unit, Word.unit_eval])
  exact ⟨t,u,hp⟩

end FitsRange
end Packet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
