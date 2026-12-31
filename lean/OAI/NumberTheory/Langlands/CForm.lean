module

public import OAI.NumberTheory.Langlands.LClip
public import OAI.NumberTheory.Langlands.BL.BLBT
public import OAI.Geometry.Langlands.Finish.CompleteEBT
public import OAI.NumberTheory.Langlands.EBT.Cell.CellEBT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! Completed local forms (d₁), and the d₂ cell of a form. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands
open scoped Ac ENNReal
open Filter Topology

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

namespace LForm

private theorem orbit (L : LForm P) (t : ℝ) :
    egap (L.shift t) L = ENNReal.ofReal (len (FG C) P) * ENNReal.ofReal t := by
  suffices ∀ {A}, L.Chart A → _ by exact this L.chart
  intro A a
  have H := a.egap_put (BT.shift (BL.base A) t) (BL.base A)
  rw [← BL.gap_eq_bGap, gap_shift_self, BL.mass_eq, ← len_gen, (len (FG C)).iso a.iso,
    ENNReal.ofReal_mul ((len (FG C)).nonneg _), BL.shift_eq_move, a.put_move, a.put_base] at H
  simpa using H

instance : EBT (LForm P) where
  egap := egap
  egap_zero := egap_eq_zero
  egap_inf := egap_inf
  egap_sup := egap_sup
  egap_triangle := egap_triangle
  egap_chain := egap_add
  edist_eq := edist_eq
  mass := (len (FG C) P).toNNReal
  eshift := shift
  eshift_zero := shift_zero
  eshift_add := shift_shift
  egap_eshift := egap_shift
  egap_orbit := by exact orbit

@[simp] theorem ebt_egap (L M : LForm P) : EBT.egap L M = egap L M := rfl
@[simp] theorem ebt_eshift (L : LForm P) (t : ℝ) : EBT.eshift L t = L.shift t := rfl

instance : TopologicalLattice (LForm P) := EBT.topological _
instance : OrderClosedTopology (LForm P) := EBT.orderClosed _

@[fun_prop] theorem continuous_shift {X : Type*} [TopologicalSpace X] {f : X → LForm P} {g}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).shift (g x)) := EBT.continuous_eshift hf hg

@[fun_prop] theorem continuous_egap {X : Type*} [TopologicalSpace X] {f g : X → LForm P}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ egap (f x) (g x)) := EBT.continuous_egap hf hg

end LForm

/-- The d₁ completion, with infinite distances allowed. -/
abbrev CForm (P : FG C) := Finish (LForm P)

/-- The d₂ cell at a form. -/
abbrev LForm.Cell (L : LForm P) := EBT.Cell (Finish.mk L)

@[simp] theorem LForm.mass : (EBT.mass (LForm P) : ℝ) = len (FG C) P :=
  Real.coe_toNNReal _ ((len (FG C)).nonneg _)

namespace LForm

variable {L M : LForm P}
open Finish

theorem mass_cell : BT.mass (Cell L) = len (FG C) P := mass

theorem Near.same (h : Near L M) : EBT.Same (Finish.mk L) (Finish.mk M) := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
  exact ⟨EBT.cost_shift_bound (s := s) (by simpa), EBT.cost_shift_bound (s := t) (by simpa)⟩

namespace Chart

def embed (a : L.Chart A) (T : BL A) : Cell L :=
  ⟨_, (a.near_put T).same.symm⟩

variable (a : L.Chart A)

@[simp] theorem val_embed (T : BL A) : (a.embed T).val = Finish.mk (a.put T) := rfl

@[simp] theorem embed_base : a.embed (BL.base A) = 0 := EBT.Cell.ext (by simp)

theorem embed_shift (T : BL A) (t : ℝ) :
    a.embed (BT.shift T t) = BT.shift (a.embed T) t :=
  EBT.Cell.ext (by simp [BL.shift_eq_move, put_move])

theorem embed_inf (T U : BL A) : a.embed (T ⊓ U) = a.embed T ⊓ a.embed U :=
  EBT.Cell.ext (by simp [put_inf])

theorem embed_sup (T U : BL A) : a.embed (T ⊔ U) = a.embed T ⊔ a.embed U :=
  EBT.Cell.ext (by simp [put_sup])

@[simp] theorem embed_le {T U : BL A} : a.embed T ≤ a.embed U ↔ T ≤ U := by
  rw [← EBT.Cell.val_le, val_embed, val_embed, mk_le, put_le]

@[simp] theorem gap_embed (T U : BL A) : gap (a.embed T) (a.embed U) = gap T U := by
  rw [EBT.Cell.gap_eq]
  simp [ egap_put, ← BL.gap_eq_bGap, gap_nonneg]

@[simp] theorem rk_embed (T : BL A) : rk (a.embed T) = rk T := by
  have h := EBT.Cell.gap_sub_gap (a.embed T) (a.embed (BL.base A))
  rw [gap_embed, gap_embed, gap, gap, inf_comm T, BL.rk_base, embed_base, EBT.Cell.rk_zero] at h
  linarith

@[simp] theorem dist_embed (T U : BL A) : dist (a.embed T) (a.embed U) = d₂ T U := by
  simp [dist_eq_d₂, d₂, ← embed_shift]

theorem scalar_embed (T : BL A) : IsScalarBound 0 (a.embed T) := by
  obtain ⟨t,h,k⟩ := BL.isScalarBound (BL.base A) T
  exact ⟨t, by simpa only [embed_shift, embed_base] using (embed_le a).mpr h,
    by simpa only [embed_shift, embed_base] using (embed_le a).mpr k⟩

theorem edist_put (T U : BL A) :
    edist (Finish.mk (a.put T)) (Finish.mk (a.put U)) = ENNReal.ofReal (rdist T U) := by
  rw [← val_embed, ← val_embed, EBT.Cell.edist_val, rdist, gap_embed, gap_embed]
  rfl


theorem dense_put (x : CForm P) (hx : edist x (Finish.mk L) ≠ ∞) :
    x ∈ closure (Set.range (fun T ↦ Finish.mk (a.put T))) := by
  suffices x ∈ {x | edist x (Finish.mk L) = ∞} ∪ closure (Set.range (fun T ↦ Finish.mk (a.put T)))
    from this.resolve_left hx
  clear hx
  refine Finish.ind x ((isClosed_eq (by fun_prop) continuous_const).union isClosed_closure) ?_
  intro M
  refine or_iff_not_imp_left.mpr ?_
  intro h
  have hh : edist M L ≠ ∞ := by simpa using h
  exact mem_closure_of_tendsto ((isometry_mk.continuous.tendsto _).comp (tendsto_clip hh))
    (Eventually.of_forall fun t ↦ ⟨_, congrArg _ (a.put_get (near_clip M L t))⟩)

theorem put_interval (x : CForm P) (T U : BL A) (h : Finish.mk (a.put T) ≤ x)
    (k : x ≤ Finish.mk (a.put U)) :
    ∃ S, Finish.mk (a.put S) = x := by
  let f (S : BL A) := Finish.mk (a.put S)
  let g (x : CForm P) := f T ⊔ (x ⊓ f U)
  have gx : g x = x := by unfold g f; rw [inf_eq_left.mpr k, sup_eq_right.mpr h]
  have hx := EBT.Same.between h k (a.embed T).same (a.embed U).same
  have tu : T ≤ U := a.put_le.mp ((mk_le ..).mp (h.trans k))
  let := Ranked.metricSpace (BL A)
  have i : Isometry f := fun x y ↦ (a.edist_put x y).trans (edist_dist x y).symm
  have cl : IsClosed (g ⁻¹' (f '' Set.Icc T U)) :=
    ((isComplete_image_iff i.isUniformInducing).mpr (RankCC.complete _ _)).isClosed.preimage (by unfold g; fun_prop)
  have sub : Set.range f ⊆ g ⁻¹' (f '' Set.Icc T U) := by
    rintro _ ⟨S,rfl⟩
    exact ⟨T ⊔ (S ⊓ U), ⟨le_sup_left, sup_le tu inf_le_right⟩,
      by simp [f, g, put_sup, put_inf]⟩
  obtain ⟨S,_,hS⟩ := closure_minimal sub cl (a.dense_put x hx.edist.ne)
  exact ⟨S,hS.trans gx⟩

theorem exists_embed (x : Cell L) (hx : IsScalarBound 0 x) : ∃ T, a.embed T = x := by
  obtain ⟨t,h,k⟩ := hx
  rw [← embed_base a, ← embed_shift] at h k
  obtain ⟨T,hT⟩ := a.put_interval x.val _ _ h k
  exact ⟨T, EBT.Cell.ext hT⟩

theorem dense_embed : DenseRange a.embed := by
  exact (dense_isScalarBound (0 : Cell L)).mono (fun x hx ↦ a.exists_embed x hx)

end Chart
end LForm
end OAI.NumberTheory.Langlands
