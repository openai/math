module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatEdge

/-!
# Width of an edge

Local objects are exactly lattice edges. More precisely, form edges are killed on a
given width iff the two forms bound each other with that width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {a : ℝ}

namespace Place

variable (v : R.Place)

theorem map_shiftUnit_hom (A : R.Bundle) :
    (A.shift v 0).map A (v.shiftUnit A.obj).hom = aid _ := by
  change (A.shift v 0).map A (aid _ ⊗ₐ v.lineUnit.hom ≫ₐ (tRUnit _).hom) = _
  unfold Bundle.shift
  rw [Bundle.map_from_reframe, Bundle.map_seq _ (A.tensor R.unit), Bundle.map_tensor,
    Bundle.map_aid, map_lineUnit_hom, Bundle.map_tRUnit_hom]
  erw [tMap_aid, Mor.aid_seq, IsoA.inv_hom]
  rfl

theorem map_shiftUnit_inv (A : R.Bundle) :
    A.map (A.shift v 0) (v.shiftUnit A.obj).inv = aid _ := by
  have h := A.map_seq (A.shift v 0) A (v.shiftUnit A.obj).inv (v.shiftUnit A.obj).hom
  rw [IsoA.inv_hom, Bundle.map_aid, map_shiftUnit_hom, Mor.seq_aid] at h
  exact h.symm

theorem map_lower (h : a ≤ 0) (A : R.Bundle) :
    (A.shift v a).map A (v.lower a A.obj) = aid _ := by
  rw [lower, Bundle.map_seq _ (A.shift v 0), map_trans _ h, map_shiftUnit_hom, Mor.aid_seq]
  rfl

theorem map_raise (h : 0 ≤ a) (A : R.Bundle) :
    A.map (A.shift v a) (v.raise a A.obj) = aid _ := by
  rw [raise, Bundle.map_seq _ (A.shift v 0), map_trans _ h, map_shiftUnit_inv, Mor.aid_seq]
  rfl

theorem range_lower (h : a ≤ 0) (A : R.Bundle) :
    (v.lower a A.obj).range = A.shadow (A.form.shift v a) := by
  rw [Bundle.shift_form]
  simpa using (A.shadow_reframe (A.shift v a) (.refl _) _ (v.map_lower h A)).2.symm

theorem push_range_lower (a : ℝ) {X Y} {f : Mor X Y} (hf : f.Epic) :
    f.push (v.lower a X).range = (v.lower a Y).range := by
  rw [← Mor.range_seq, ← v.lower_nat, ((v.shift_exact a).map_epic hf).range_seq]

end Place

variable {X : R.C}

namespace Form.Edge

variable {P : R.G} {L M : Form P}

theorem killed_iff (e : L.Edge M X) (v : R.Place) (ha : 0 ≤ a) :
    v.Killed a X ↔ M.shift v (-a) ≤ L := by
  have ha' := neg_nonpos.mpr ha
  obtain ⟨p, hp⟩ := e
  have h : M.shift v (-a) ≤ M.rep.form := by
    simpa using shift_mono v (le_refl M) ha'
  rw [← v.lower_eq_zero ha, ← ((v.shift_exact (-a)).map_epic hp.epic).cancel,
    Mor.seq_zero, v.lower_nat, ← Mor.range_le_ker_iff, hp.ker,
    v.range_lower ha' M.rep, form_rep,
    M.rep.shadow_le_shadow h (by rw [form_rep]; exact hp.le)]

theorem isLocal_iff (e : L.Edge M X) (v : R.Place) :
    v.IsLocal X ↔ v.Near M L := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨-a, 0, (e.killed_iff v ha.1).mp ha, by simpa using e.le⟩
  · rintro ⟨a, _, h, _⟩
    have h0 : 0 ≤ -min a 0 := neg_nonneg.mpr (min_le_right ..)
    refine ⟨_, (e.killed_iff v h0).mpr ?_⟩
    rw [neg_neg]
    exact (shift_mono v le_rfl (min_le_left ..)).trans h

end Form.Edge

namespace Place

variable {v : R.Place}

theorem IsLocal.edge_cover (h : v.IsLocal X) (A : R.Bundle) {p : Mor A.obj X} (hp : p.Epic) :
    ∃ x : v.Lat A, x.Edge 0 X ∧ A.shadow x.form = p.ker := by
  have hz : R.η.map p = 0 := h.isTorsion.1.eq_to _
  have : A.fiber p.ker = ⊤ := by
    rw [Bundle.fiber, R.exact.sub_ker, hz, Mor.ker_zero, Mor.push_top, A.iso.hom_epic.range]
  obtain ⟨L, hl, he⟩ := A.exists_shadow _ this
  have edge := Form.Edge.of_shadow A hl p hp he.symm
  exact ⟨⟨L, (edge.isLocal_iff v).mp h⟩, edge, he⟩

theorem IsLocal.exists_edge (h : v.IsLocal X) :
    ∃ (A : R.Bundle) (x : v.Lat A), 0 < A.rank ∧ x.Edge 0 X := by
  obtain ⟨Y, p, hy, hp⟩ := R.cover' X
  have : IsBundle Y := ⟨hy⟩
  let B := Bundle.of Y
  obtain ⟨x, hx, _⟩ := h.edge_cover (R.unit.bip B) ((bip.short_inl ..).epic.seq hp)
  refine ⟨_, x, ?_, hx⟩
  change 0 < R.rank (Langlands.bip (tUnit _) B.gen)
  rw [R.rank_bip, R.rank_unit]
  exact add_pos_of_pos_of_nonneg zero_lt_one (R.rank_nonneg _)

theorem Lat.Edge.killed_iff {A : R.Bundle} {x y : v.Lat A} (h : x.Edge y X) (ha : 0 ≤ a) :
    v.Killed a X ↔ y.move (-a) ≤ x :=
  h.form.killed_iff v ha

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
