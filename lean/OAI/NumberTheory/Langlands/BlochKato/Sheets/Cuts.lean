module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Atlas

/-!
# Triangles, polygons and coefficient stripes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

variable (p) (s t : ℝ)

private abbrev Index (s t : ℝ) :=
  {i : ℝ × ℝ // 0 ≤ i.1 ∧ 0 ≤ i.2 ∧ t ≤ i.1+s*i.2}

private lemma triangle (x : F) :
    F.triangle p s t x = ⨆ i : Index s t, F.monoCut p i.val.1 i.val.2 x :=
  le_antisymm ((F.triangle_le_iff ..).mpr (fun {a} ha {b} hb l =>
    le_iSup (fun i : Index s t => F.monoCut p i.val.1 i.val.2 x) ⟨(a,b),ha,hb,l⟩))
    (iSup_le fun i => F.monoCut_le_triangle _ _ i.property.1 i.property.2.1 i.property.2.2 x)

lemma Quiet.tri {x : F} (h : Quiet x) : Quiet (F.triangle p s t x) := by
  have b := h.small.mono (F.triangle_le p s t x)
  rw [triangle] at b ⊢
  exact Quiet.iSup (fun i => h.cut _) b

lemma Quiet.poly {x : F} (h : Quiet x) (v : Curve m) : Quiet (polygon p v x) := by
  classical
  unfold polygon
  rw [← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset m.Index) = s
  induction s using Finset.induction with
  | empty => simpa using h
  | insert i s _ ih =>
    rw [Finset.inf_insert, inf_left_comm]
    exact (h.tri p _ _).inf ih

namespace Glass

variable (g : Glass F E)

lemma tri_tip {x : F} (h : Quiet x) (u : E) :
    F.triangle p s t x ⊓ g.inc u = F.triangle p s t (x ⊓ g.inc u) := by
  rw [triangle, triangle]
  unfold Fam.monoCut
  rw [g.iSup (fun _ => h.cut _)]
  simp only [OrderIso.map_inf, g.cut]

lemma poly_tip {x : F} (h : Quiet x) (u : E) (v : Curve m) :
    polygon p v x ⊓ g.inc u = polygon p v (x ⊓ g.inc u) := by
  apply eq_of_forall_le_iff
  intro z
  simp only [polygon, ← g.tri_tip _ _ _ h, le_inf_iff, le_iInf_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,fun i => ⟨b i,c⟩⟩,
    fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,fun i => (c i).1⟩,b⟩⟩

variable {S : Stencil E}

lemma monoCut_bracket (a b : ℝ) (x : S.I → F) :
    F.monoCut p a b (g.bracket S x) = g.bracket S (fun i => F.monoCut p a b (x i)) :=
  g.cut_bracket _ _

lemma tri_bracket (x : S.I → F) :
    F.triangle p s t (g.bracket S x) ≤ g.bracket S (fun i => F.triangle p s t (x i)) :=
  (F.triangle_le_iff ..).mpr fun {_} ha {_} hb l => by
    rw [g.monoCut_bracket]
    exact g.bracket_mono (fun i => F.monoCut_le_triangle p s ha hb l _)

end Glass

def area (s t : ℝ) := (max 0 t)^2/(2*s)

lemma area_nn {s} (hs : 0 < s) (t) : 0 ≤ area s t := by unfold area; positivity

variable {p s}

lemma area_price (t : ℝ) {j : Gap F} {x : F} {c} (f : Film j p x c) (hs : 0 < s) :
    j x (F.triangle p s t x) = ENNReal.ofReal (c * area s t) := by
  rcases le_total 0 t with h|h
  · rw [f.triangle hs h,area,max_eq_right h,← mul_div_assoc]
  · rw [F.triangle_nonpos _ _ h,area,max_eq_left h]
    simp

namespace Clear

variable {j : Gap F} {g : Glass F E} {S : Stencil E}

lemma tri (f : Clear g j p) (hs : 0 < s)
    (d : S.I → Nib B) (k : ∀ {i h}, i ≤ h → d i = d h)
    {t : S.I → ℝ} (m : Monotone t) :
    j (g.bracket S (fun i => Sheets.base F (d i)))
      (g.bracket S (fun i => F.triangle p s (t i) (Sheets.base F (d i)))) =
      ENNReal.ofReal (S.avg (fun i => area s (t i))) := by
  refine g.charge j ?_ ?_
    (fun i => .base _ _) (fun i => (Quiet.base ..).tri ..)
    (fun i => F.triangle_le ..) _ (fun i => area_nn hs _) ?_
  · intro i h l; dsimp only; rw [k l]
  · intro i h l
    dsimp only
    rw [k l]
    exact F.triangle_anti _ _ (m l) _
  · intro i a
    rw [g.tri_tip _ _ _ (Quiet.base ..)]
    exact area_price _ (f.tip ..) hs

end Clear

lemma poly_anti (p) {v w : Curve m}
    (l : ∀ s : m.Index, v.eval s.val ≤ w.eval s.val) (x : F) :
    polygon p w x ≤ polygon p v x :=
  inf_le_inf le_rfl (iInf_mono (fun s => F.triangle_anti _ _ (l s) _))

lemma Clear.poly {j : Gap F} {g : Glass F E} {S : Stencil E}
    (f : Clear g j p) (d : S.I → Nib B) (k : ∀ {i h}, i ≤ h → d i = d h)
    (v : S.I → Curve m) (nn : ∀ i, 0 ≤ (v i).curv)
    (mono : ∀ s : m.Index, Monotone (fun i => (v i).eval s.val)) :
    j (g.bracket S (fun i => Sheets.base F (d i)))
      (g.bracket S (fun i => polygon p (v i) (Sheets.base F (d i)))) =
      ENNReal.ofReal (S.avg (fun i => ‖v i‖^2 / 2)) := by
  refine g.charge j ?_ ?_
    (fun i => .base _ _) (fun i => (Quiet.base ..).poly ..)
    (fun i => polygon_le ..) _ (fun i => by positivity) ?_
  · intro i h l; dsimp only; rw [k l]
  · intro i h l
    dsimp only
    rw [k l]
    exact poly_anti _ (fun s => mono s l) _
  · intro i a
    rw [g.poly_tip _ (Quiet.base ..), (f.tip _ _).polygon_area (nn i), mul_div_assoc]

end OAI.NumberTheory.Langlands.BlochKato.Sheets
