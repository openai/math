module
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeMore
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Width calculus on mixed shapes

Marker block, positivity, unary shapes, translated lines on pairs.
-/

public section
noncomputable section

set_option autoImplicit false

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.Mixed

open FMat

namespace Frame

variable {z u : Scope} (h : Frame z u)
include h

lemma outer_z {x : MarkRow} (hx : GoodRowIn z .E x) (q : ℚ) :
    GoodWidthIn z (q • outer x) := hx.outer.qsmul h.unif_z.2 q

lemma outer_u {x : MarkRow} (hx : GoodRowIn u .E x) (q : ℚ) :
    GoodWidthIn u (q • outer x) := hx.outer.qsmul h.unif_u.2 q

lemma drop_u {n : Width} (hn : n.In u) : pullW (projW z) n = 0 := by
  rw [← zero_pullW n]
  exact hn.pullW_congr fun i hi j => by simp [projW, proj_apply, Finset.disjoint_right.mp h.disj hi]

end Frame

namespace Shape

variable {s t r : Shape} {d e m n : Width}

lemma marker_eq_restrict (s : Shape) : s.marker = s.w.restrict s.z s.z :=
  pullW_proj ..

lemma marker_in (s : Shape) : s.marker.In s.z := by
  rw [marker_eq_restrict]; exact .restrict

lemma Valid.mark (h : s.Valid) : GoodWidthIn s.z s.marker := by
  rw [marker_eq_restrict]; exact h.valid.restrict _

@[simp] lemma zero_marker : (0 : Shape).marker = 0 := by
  simp [marker]

lemma Pure.marker (h : s.Pure m n) : s.marker = m := by
  rw [Shape.marker, h.eq, pullW_add, h.mz.2.pullW_proj, h.drop_u h.nu.2, add_zero]

lemma Pure.uniq (h : s.Pure m n) (h' : s.Pure d e) : m = d ∧ n = e := by
  obtain rfl := h.marker.symm.trans h'.marker
  exact ⟨rfl, add_left_cancel (h.eq.symm.trans h'.eq)⟩

lemma inc_marker (s : Shape) (d : Width) :
    (s.inc d).marker = s.marker + pullW (projW s.z) d := pullW_add ..

lemma dec_marker (s : Shape) (d : Width) :
    (s.dec d).marker = s.marker - pullW (projW s.z) d := pullW_sub ..

lemma inc_z_marker (hd : d.In s.z) : (s.inc d).marker = s.marker + d := by
  rw [inc_marker, hd.pullW_proj]

lemma dec_z_marker (hd : d.In s.z) : (s.dec d).marker = s.marker - d := by
  rw [dec_marker, hd.pullW_proj]

lemma Valid.inc_u_marker (hs : s.Valid) (hd : d.In s.u) : (s.inc d).marker = s.marker := by
  rw [inc_marker, hs.drop_u hd, add_zero]

lemma Valid.dec_u_marker (hs : s.Valid) (hd : d.In s.u) : (s.dec d).marker = s.marker := by
  rw [dec_marker, hs.drop_u hd, sub_zero]

lemma Same.sub_marker (h : s.Same t) :
    t.marker - s.marker = pullW (projW s.z) (t.w - s.w) := by
  rw [pullW_sub, marker, marker, h.1]

lemma Step.mark_eq (h : s.Step t d) : t.marker - s.marker = d := by
  rw [h.same.sub_marker, h.diff, h.marker.pullW_proj]

lemma Same.marker_le (h : s.Same t) (hw : s.w ≤ t.w) : s.marker ≤ t.marker := by
  rw [marker_eq_restrict, marker_eq_restrict, h.1]
  exact restrict_le_restrict hw _

lemma Join.marker_left (h : s.Join t r) : pullW (projW r.z) s.w = s.marker := by
  refine h.left.valid.2.pullW_congr ?_
  intro i hi j
  simp only [projW, proj_apply, h.z, Finset.mem_union]
  have : i ∉ t.z := fun he => Finset.disjoint_left.mp h.apart hi (t.sub_z he)
  simp only [or_iff_left this]

lemma Join.marker (h : s.Join t r) : r.marker = s.marker + t.marker := by
  rw [Shape.marker, h.w, pullW_add, h.marker_left, h.symm.marker_left]

lemma Good.zero : (0 : Shape).Good := ⟨.zero, by rw [zero_marker, zero_z]; exact .empty⟩

lemma Valid.good (h : s.Valid) (hp : s.marker.PD s.z) : s.Good := ⟨h, hp⟩

lemma Pure.good (h : s.Pure m n) (hp : m.PD s.z) : s.Good :=
  h.valid.good (h.marker.symm ▸ hp)

lemma Join.good (h : s.Join t r) (hs : s.Good) (ht : t.Good) : r.Good :=
  h.valid.good (by rw [h.marker, h.z]; exact hs.pd.add_union ht.pd)

namespace Good

lemma add (hs : s.Good) (ht : t.Good) (h : s.Apart t) : (s + t).Good :=
  (hs.join ht.toValid h).good hs ht

lemma mono_marker (hs : s.Good) (ht : t.Valid) (h : s.z = t.z) (hm : s.marker ≤ t.marker) :
    t.Good :=
  ht.good ((h ▸ hs.pd : s.marker.PD t.z).mono t.marker_in hm)

lemma mono (hs : s.Good) (ht : t.Valid) (h : s.Same t) (hw : s.w ≤ t.w) : t.Good :=
  hs.mono_marker ht h.1 (h.marker_le hw)

lemma inc (hs : s.Good) (hd : GoodWidthIn s.scope d) (hn : 0 ≤ d) : (s.inc d).Good :=
  hs.mono (hs.toValid.inc hd) (.refl s) (by rwa [inc_w, le_add_iff_nonneg_right])

lemma inc_z (hs : s.Good) (hd : GoodWidthIn s.z d) (hn : 0 ≤ d) : (s.inc d).Good :=
  hs.inc (hd.mono s.sub_z) hn

lemma inc_u (hs : s.Good) (hd : GoodWidthIn s.u d) : (s.inc d).Good :=
  hs.mono_marker (hs.toValid.inc_u hd) rfl (hs.inc_u_marker hd.2).ge

lemma dec_u (hs : s.Good) (hd : GoodWidthIn s.u d) : (s.dec d).Good :=
  hs.mono_marker (hs.toValid.dec_u hd) rfl (hs.dec_u_marker hd.2).ge

lemma dec_mono (hd : GoodWidthIn s.scope d) (he : GoodWidthIn s.scope e) (h : d ≤ e)
    (hs : (s.dec e).Good) : (s.dec d).Good := by
  rw [show s.dec d = (s.dec e).inc (e-d) from Shape.ext rfl rfl (sub_add_sub_cancel ..).symm]
  exact hs.inc (he.sub hd) (sub_nonneg.mpr h)

end Good

lemma Valid.good_dec_z (hs : s.Valid) (hd : GoodWidthIn s.z d)
    (hp : (s.marker - d).PD s.z) : (s.dec d).Good :=
  (hs.dec_z hd).good (by rw [dec_z_marker hd.2]; exact hp)

lemma Diff.good (h : s.Diff t d) (hs : s.Good) (hn : 0 ≤ d) : t.Good :=
  hs.mono h.right h.same (sub_nonneg.mp <| by rwa [h.diff])

section Sum

variable {ι : Type*} {I : Finset ι} {f : ι → Shape}

lemma marker_sum (h : ∀ i ∈ I, (f i).Valid)
    (hd : (I : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i ∈ I, f i).marker = ∑ i ∈ I, (f i).marker := by
  classical
  refine apart_induction I _ h hd ?_ ?_
  · simp
  · intro i J hi hv hv' hd' ha ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact (hv.join (.sum hv' hd') ha).marker

lemma Good.sum (h : ∀ i ∈ I, (f i).Good)
    (hd : (I : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i ∈ I, f i).Good := by
  classical
  refine apart_induction I _ h hd ?_ ?_
  · rw [Finset.sum_empty]; exact .zero
  · intro i J hi hv _ _ ha ih
    rw [Finset.sum_insert hi]
    exact hv.add ih ha

variable [Fintype ι]

lemma marker_sum_univ (h : ∀ i, (f i).Valid)
    (hd : Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i, f i).marker = ∑ i, (f i).marker :=
  marker_sum (fun i _ => h i) (fun _ _ _ _ he => hd he)

lemma Good.sum_univ (h : ∀ i, (f i).Good)
    (hd : Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i, f i).Good :=
  Good.sum (fun i _ => h i) (fun _ _ _ _ he => hd he)

end Sum

namespace Unary

variable {x : Axis} {w : ℚ} (hx : s.Unary x w)
include hx

lemma mem : x ∈ s.z := by simp [hx.axis]
lemma row : GoodRowIn s.z .E x.row := hx.row_z hx.mem
lemma color : x.color = .E := hx.unif_z.1 hx.mem
lemma div : x.div = true := hx.unif_z.2 hx.mem

lemma sq (q : ℚ) : GoodWidthIn s.z (q • x.sq) := hx.outer_z hx.row q

lemma marker' : s.marker = w • x.sq := hx.marker

lemma diag : s.marker.mat x x = w := by
  simp [hx.marker', Rat.smul_def]

lemma good (hw : 0 < w) : s.Good := by
  refine hx.toValid.good ?_
  rw [hx.marker', hx.axis, x.sq_eq_proj, ← Rat.cast_smul_eq_qsmul ℝ]
  exact PD.proj.smul (by exact_mod_cast hw)

lemma good_iff : s.Good ↔ 0 < w := by
  refine ⟨fun h => ?_, hx.good⟩
  have : 0 < (w : ℂ) := by simpa only [hx.diag] using h.pd.diag_pos hx.mem
  simpa using this.1

lemma uniq {x' : Axis} {w' : ℚ} (hx' : s.Unary x' w') : x = x' ∧ w = w' := by
  obtain rfl := Finset.singleton_injective (hx.axis.symm.trans hx'.axis)
  exact ⟨rfl, Rat.cast_injective (hx.diag.symm.trans hx'.diag)⟩

lemma of_same (ht : t.Valid) (hz : s.z = t.z) (hm : s.marker = t.marker) :
    t.Unary x w :=
  ⟨ht, hz.symm.trans hx.axis, hm.symm.trans hx.marker⟩

lemma inc (q : ℚ) : (s.inc (q • x.sq)).Unary x (w + q) :=
  ⟨hx.inc_z (hx.sq q), hx.axis, by rw [inc_z_marker (hx.sq q).2, hx.marker, add_smul]⟩

lemma dec (q : ℚ) : (s.dec (q • x.sq)).Unary x (w - q) :=
  ⟨hx.dec_z (hx.sq q), hx.axis, by rw [dec_z_marker (hx.sq q).2, hx.marker, sub_smul]⟩

lemma inc_u (hd : GoodWidthIn s.u d) : (s.inc d).Unary x w :=
  hx.of_same (hx.toValid.inc_u hd) rfl (hx.inc_u_marker hd.2).symm

lemma dec_u (hd : GoodWidthIn s.u d) : (s.dec d).Unary x w :=
  hx.of_same (hx.toValid.dec_u hd) rfl (hx.dec_u_marker hd.2).symm

lemma ne_of_apart {x' : Axis} {w' : ℚ} (hx' : t.Unary x' w') (h : s.Apart t) : x ≠ x' :=
  Finset.disjoint_iff_ne.mp h.z _ hx.mem _ hx'.mem

end Unary
end Shape

namespace Pair.Valid

variable {p : Pair} (h : p.Valid) (c w : ℚ)
include h

lemma zrow : GoodRowIn {p.z} .E p.z.row :=
  h.row_z (Finset.mem_singleton_self _)

lemma urow : GoodRowIn {p.u} .E p.u.row :=
  h.row_u (Finset.mem_singleton_self _)

lemma row : GoodRowIn p.scope .E (p.row c) :=
  (h.zrow.mono Finset.subset_union_left).sub ((h.urow.qsmul c).mono Finset.subset_union_right)

lemma line : (p.line c w).Valid :=
  ⟨h.toFrame, (h.row c).outer.qsmul h.unif.2 w⟩

lemma marker : (p.line c w).marker = w • p.z.sq := by
  rw [Shape.marker, line_w, line_z, pullW_smul, pullW_outer]
  suffices he : (projW {p.z}).vecMul (p.row c) = p.z.row by rw [he]
  ext i : 1
  rw [projW, vecMul_proj_apply]
  by_cases hi : i = p.z
  · subst i
    simp [Pair.row, Axis.row_apply, h.ne]
  · simp [hi, Axis.row_apply]

lemma unary : (p.line c w).Unary p.z w :=
  ⟨h.line c w, rfl, h.marker c w⟩

lemma pure : (p.line 0 w).Pure (w • p.z.sq) 0 :=
  ⟨h.toFrame, (h.unary 0 w).sq w, .zero, by rw [add_zero, line_w, row_zero]⟩

variable {w}

lemma good (hw : 0 < w) : (p.line c w).Good :=
  (h.unary c w).good hw

lemma center (hw : 0 < w) :
    (p.line c w).Center (fun _ => w) (fun _ => c • p.u.row) 0 :=
  ⟨h.toFrame, fun _ _ => hw, fun _ _ => h.urow.qsmul c, .zero,
    by rw [add_zero, line_z, Finset.sum_singleton]; rfl⟩

end Pair.Valid

end OAI.NumberTheory.BSD.Mixed
