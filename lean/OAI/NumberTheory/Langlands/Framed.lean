module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Current
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Polygon
public import OAI.NumberTheory.Langlands.BlochKato.EnergyAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.FramePaint
public import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# Cellwise gaps and polygons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.CellFrame
open BlochKato.Section

variable {L : Type*} [CompleteLattice L] [IsModularLattice L]
  {I : Type*} [Fintype I] (A : CellFrame L I)

lemma gap_blend (g : Gap L) (X Y : I → L) :
    g (A.blend X) (A.blend Y) = ∑ i, g (X i ⊓ A.cell i) (Y i) := by
  classical
  suffices ∀ s : Finset I, g (s.sup fun i => X i ⊓ A.cell i) (A.blend Y) =
      ∑ i ∈ s, g (X i ⊓ A.cell i) (Y i) by
    simpa only [blend,Finset.sup_univ_eq_iSup] using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let X' := s.sup fun j => X j ⊓ A.cell j
    have le : X' ≤ A.other i := Finset.sup_le fun j hj =>
      inf_le_right.trans (A.cell_le_other (ne_of_mem_of_not_mem hj hi))
    have eq : (X' ⊔ A.blend Y) ⊓ A.cell i = Y i ⊓ A.cell i := by
      apply le_antisymm
      · apply (A.inf_le_proj _ _).trans
        rw [proj_sup, A.proj_zero le, bot_sup_eq, proj_blend]
      · exact le_inf ((A.at_le_blend Y i).trans le_sup_right) inf_le_right
    rw [Finset.sup_insert, g.split' le_sup_right, ih, Finset.sum_insert hi,
      g.trim_sup _ le_sup_left, ← g.trim_inf inf_le_right, eq, g.inf_diag]

end OAI.NumberTheory.Langlands.CellFrame

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Framer

open Probability.Langlands

open Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}


variable {I : Type} [Fintype I] (A : Framer F I)

def Good : Prop := ∀ s, F.Regular (A.generic s)

def mass (i) := rk (A.generic.cell i)

omit [Fintype I] in
lemma mass_nn (i) : 0 ≤ A.mass i := rk_nonneg _

lemma mass_total [F.Sound] [BasicAPI] : ∑ i, A.mass i = 1 :=
  A.generic.sum_rk_cell.trans F.basic.rk_top

omit [Fintype I] in
lemma rolls_blend {X : I → ℝ → F} (h : ∀ i, F.Rolls p s (X i)) :
    F.Rolls p s (fun t => A.blend fun i => X i t) where
  anti _ _ ht := A.blend_mono fun i => (h i).anti ht
  step t _ _ ha hb := by
    rw [monoCut, A.cut_blend]
    exact A.blend_mono fun i => (h i).step t ha hb

variable {w : F}

lemma framed_triangle (h : A.Framed w) (p s t) :
    A.Framed (F.triangle p s t w) := by
  unfold triangle
  iterate 5 refine CellFrame.framed_iSup fun _ => ?_
  exact A.framed_cut h _

omit [Fintype I] in
lemma proj_monoCut (p a b i u) :
    A.proj i (F.monoCut p a b u) = F.monoCut p a b (A.proj i u) := by
  simp [CellFrame.proj,CellFrame.other,CellFrame.cell,monoCut,A.cut]

omit [Fintype I] in
lemma proj_triangle (p s t i u) :
    A.proj i (F.triangle p s t u) = F.triangle p s t (A.proj i u) := by
  simp only [triangle,(A.proj_gc i).l_iSup,proj_monoCut]

lemma triangle_cell (h : A.Framed w) (p s t i) :
    F.triangle p s t (w ⊓ A.cell i) = F.triangle p s t w ⊓ A.cell i := by
  rw [← h.proj,← A.proj_triangle,(A.framed_triangle h ..).proj]

variable {m : Mesh}

lemma framed_polygon (h : A.Framed w) (p) (P : Curve m) :
    A.Framed (polygon p P w) :=
  h.inf (CellFrame.framed_iInf fun _ => A.framed_triangle h ..)

lemma polygon_cell (h : A.Framed w) (p) (P : Curve m) (i) :
    polygon p P (w ⊓ A.cell i) = polygon p P w ⊓ A.cell i := by
  refine eq_of_forall_le_iff fun x => ?_
  simp only [polygon,A.triangle_cell h,le_inf_iff,le_iInf_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,fun j => (c j).1⟩,b⟩,
    fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,fun j => ⟨c j,b⟩⟩⟩

variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] {A}

omit [Fintype I] in
lemma Good.film (h : A.Good) (k : Current R p L) (hm : M.Admissible) (z i) :
    Film (R.j p z) p (M.val ⊓ A.cell i) (A.mass i) := by
  simpa only [tip,A.rep_generic] using! k.jet.film_tip k.good z hm (h {i})

lemma Good.area (h : A.Good) (k : Current R p L) (hm : M.Admissible)
    (hs : A.Splits M) (z i) {P : Curve m} (hp : 0 ≤ P.curv) :
    R.j p z (M.val ⊓ A.cell i) (polygon p P M.val) =
      e+ (A.mass i * ‖P‖^2/2) := by
  rw [← (R.j p z).trim_inf inf_le_right, ← A.polygon_cell hs]
  exact (h.film k hm z i).polygon_area hp

lemma Good.cell_trail (h : A.Good) (k : Current R p L) (hm : M.Admissible)
    (hf : A.Splits M) (hs : 0 < s) (z i) :
    Trail s (fun t => R.j p z (M.val ⊓ A.cell i) (cone p s M t)) (A.mass i) 0 := by
  refine ((h.film k hm z i).intrinsic hs).transfer (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [A.triangle_cell hf,(R.j p z).inf_diag]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.Section.Framer
