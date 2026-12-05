module

public import OAI.GeometricTopology.TorusEmbedding.RadialMap

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusEmbedding.RadiusChange
open Set Function Metric Topology TopologicalSpace SmoothEmbedding Filter
open scoped NNReal ContDiff
set_option autoImplicit false
noncomputable section
variable {p : TorusParametrization} {U : Set ComplexPlanePair} {l x y z : ℝ}
lemma CanChangeRadius.trans (a : CanChangeRadius p U l x y) (b : CanChangeRadius p U l y z) :
    CanChangeRadius p U l x z := by
 obtain ⟨s, u, h⟩ := a; obtain ⟨t, v, w⟩ := b
 exact ⟨s.compose t, (show t.θ (s.θ x) = z by rw [u, v]), fun x a => (show t.θ (s.θ x) = x by rw [h x a, w x a])⟩
lemma CanChangeRadius.sym (a : CanChangeRadius p U l x y) : CanChangeRadius p U l y x := by
 obtain ⟨s, u, h⟩ := a; exact ⟨s.inv, s.θ.symm_apply_eq.mpr u.symm, fun x a => s.θ.symm_apply_eq.mpr (h x a).symm⟩
lemma CanChangeRadius.refl : CanChangeRadius p U l x x := ⟨root, rfl, fun _ _ => rfl⟩

/-- Transmit, staying inside the actor's open region. -/
theorem aim_at (h : p.AdmissibleRegion U) (v : 0 ≤ l) (a : x ∈ Ioo l 1) (b : y ∈ Ioo l 1) :
    CanChangeRadius p U l x y := by
 by_contra not
 let P := Ioo l 1 ∩ {y| CanChangeRadius p U l x y}; let Q := Ioo l 1 ∩ Pᶜ
 have C : IsOpen P := isOpen_iff_mem_nhds.mpr (fun x d => inter_mem (isOpen_Ioo.mem_nhds d.1)
   ((change_nearby h v d.1.1 d.1.2).mono fun _ c => CanChangeRadius.trans d.2 c))
 have W : IsOpen Q := isOpen_iff_mem_nhds.mpr (by
   intro z d; filter_upwards [isOpen_Ioo.mem_nhds (show z ∈ Ioo l 1 from d.1), (change_nearby h v d.1.1 d.1.2)] with y c g
   exact ⟨c, fun p => d.2 (show z ∈ P from ⟨d.1, CanChangeRadius.trans p.2 g.sym⟩)⟩)
 obtain ⟨k,-, u, v⟩ := isPreconnected_Ioo (a := l) (b := 1) P Q C W (fun z d => by
   by_cases w : z ∈ P; exact Or.inl w; exact Or.inr ⟨d, w⟩) ⟨x, a, a, CanChangeRadius.refl⟩ ⟨y, b, b, fun x => not x.2⟩
 exact v.2 u

variable (h : p.AdmissibleRegion U)
lemma preserves_openInterval (a : RadiusChange p U) (x : ℝ) : a.θ x ∈ Ioo 0 1 ↔ x ∈ Ioo 0 1 :=
    ⟨fun v =>
 ⟨a.θ.lt_iff_lt.mp (a.fixes_zero.symm ▸ v.1), a.θ.lt_iff_lt.mp (a.fixes_one.symm ▸ v.2)⟩, fun v =>
 ⟨a.fixes_zero ▸ a.θ.strictMono v.1, a.fixes_one ▸ a.θ.strictMono v.2⟩⟩

include h
theorem exists_two_radii (x y v z : ℝ) (l : 0<x) (m : x<y) (u : y<1) (r : 0<v) (s : v<z) (w : z<1) :
    ∃ a : RadiusChange p U, a.θ x = v ∧ a.θ y = z := by
 obtain ⟨g, b,-⟩ := aim_at h (le_refl 0) (show x ∈ Ioo 0 1 from ⟨l, lt_trans m u⟩) (show v ∈ Ioo 0 1 from ⟨r, s.trans w⟩)
 obtain ⟨e, i, a⟩ := aim_at h r.le (show g.θ y ∈ Ioo v 1 from ⟨b ▸ g.θ.strictMono m, g.fixes_one ▸ g.θ.strictMono u⟩)
    (show z ∈ Ioo v 1 from ⟨s, w⟩)
 exact ⟨g.compose e, b.symm ▸ a (g.θ x) (b.symm ▸ right_mem_Icc.mpr r.le), i⟩

theorem exists_four_radii {x y z l m n a b : ℝ} (i : 0<x) (j : x<y) (k : y<z) (e : z<l) (f : l<1)
   (u : 0<m) (v : m<n) (w : n<a) (p' : a<b) (q : b<1) : ∃ g : RadiusChange p U,
     g.θ x = m ∧ g.θ y = n ∧ g.θ z = a ∧ g.θ l = b := by
 obtain ⟨g, B, C⟩ := exists_two_radii h x y m n i j (k.trans (e.trans f)) u v (w.trans (p'.trans q))
 obtain ⟨r, c, H⟩ := aim_at h (u.le.trans v.le) (show g.θ z ∈ Ioo n 1 from
    ⟨C ▸ g.θ.strictMono k, g.fixes_one ▸ g.θ.strictMono (e.trans f)⟩) (show a ∈ Ioo n 1 from ⟨w, p'.trans q⟩)
 let s := g.compose r; change s.θ z = a at c
 have d : s.θ y = n := by change r.θ (g.θ y) = _; rw [C]; exact H _ ⟨u.le.trans v.le, le_rfl⟩
 have R : s.θ x = m := by change r.θ (g.θ x) = _; rw [B]; exact H _ ⟨u.le, v.le⟩
 obtain ⟨t, z', L⟩ := aim_at h (u.le.trans (v.trans w).le) (show s.θ l ∈ Ioo a 1 from
    ⟨c ▸ s.θ.strictMono e, s.fixes_one ▸ s.θ.strictMono f⟩) (show b ∈ Ioo a 1 from ⟨p', q⟩)
 exact ⟨s.compose t, (show t.θ (s.θ x) = m by rw [R]; exact L _ ⟨u.le, (v.trans w).le⟩),
    (show t.θ (s.θ y) = n by rw [d]; exact L _ ⟨(u.trans v).le, w.le⟩),
    (show t.θ (s.θ z) = a by rw [c]; exact L _ ⟨(u.trans (v.trans w)).le, le_rfl⟩), z'⟩

end
end GeometricTopology.TorusEmbedding.RadiusChange

end

end OAI
