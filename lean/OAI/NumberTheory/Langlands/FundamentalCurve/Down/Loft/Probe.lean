module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Palette

/-! Probe presentation, interior detection and currency on ticket fees. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

open Spindle Var Entangle
open scoped Ac Matrix.Norms.Elementwise

noncomputable section

open Matrix

section Lists

variable {ι : Type} {xs ys zs : List (ι → ℝ)}

theorem match_left {α : Type} {R : α → α → Prop} {us vs} (h : List.Forall₂ R us vs)
    {u} (hu : u ∈ us) : ∃ v ∈ vs, R u v := by
  induction h with
  | nil => simp at hu
  | cons hr _ ih =>
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨_,List.mem_cons_self,hr⟩
    obtain ⟨v,hv,e⟩ := ih hu
    exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

theorem slide_rich (h : Slide xs ys zs) (hx : Rich (xs ++ ys)) : Rich (zs ++ ys) := by
  refine top_unique ?_
  rw [← hx]
  set S := Submodule.span ℝ {u | u ∈ zs ++ ys}
  have hy : Submodule.span ℝ {u | u ∈ ys} ≤ S :=
    Submodule.span_mono (fun _ hu => List.mem_append_right _ hu)
  refine Submodule.span_le.mpr fun u hu => ?_
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨z,hz,he⟩ := match_left h hu
    exact (sub_sub_cancel z u) ▸ S.sub_mem (Submodule.subset_span
      (List.mem_append_left _ hz)) (hy he)
  · exact hy (Submodule.subset_span hu)

variable [Fintype ι]

def bundle (xs : List (ι → ℝ)) : Test ι :=
  (xs.map fun x => probe 0 x).sum

theorem bundle_mem (xs : List (ι → ℝ)) : bundle xs ∈ tests ι := by
  induction xs with
  | nil => simpa [bundle] using probe_mem (ι := ι) 0 0
  | cons x xs ih =>
    simpa [bundle] using (tests_cone ι).add (probe_mem 0 x) ih

omit [Fintype ι] in
theorem bundle_sym (xs : List (ι → ℝ)) : sym (bundle xs) = bundle xs := by
  induction xs <;> simp [bundle, sym_probe, *] at *

theorem bundle_null (v : ι → ℝ) (h : v ⬝ᵥ (bundle xs 0) *ᵥ v ≤ 0) :
    ∀ x ∈ xs, x ⬝ᵥ v = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hp := (bundle_mem xs 0).dotProduct_mulVec_nonneg v
    rw [bundle_sym, star_trivial] at hp
    have eq : bundle (x::xs) = probe 0 x + bundle xs := by simp [bundle]
    rw [eq, Pi.add_apply, probe_apply, ite_eq_left rfl, add_mulVec, dotProduct_add,
      vecMulVec_mulVec, dotProduct_smul, dotProduct_comm v x] at h
    simp at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · nlinarith
    · exact ih (by nlinarith) y hy

theorem bundle_pos (hx : Rich xs) : (bundle xs 0).PosDef := by
  have hp := bundle_mem xs 0
  rw [bundle_sym] at hp
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hp.1, ?_⟩
  intro v hv
  rw [star_trivial]
  by_contra! h
  have he (x) : x ⬝ᵥ v = 0 := by
    induction rich_iff.mp hx x using Submodule.span_induction with
    | mem x e => exact bundle_null v h x e
    | zero => simp
    | add => simp [add_dotProduct, *]
    | smul => simp [smul_dotProduct, *]
  exact hv (dotProduct_self_eq_zero.mp (he v))

theorem bundle_pad (hx : Rich xs) :
    ∃ Y ∈ interior (tests ι), Y 0 = bundle xs 0 := by
  refine ⟨fun _ => bundle xs 0, interior_iff_posDef.mpr (fun b => ?_), rfl⟩
  have e : sym (fun _ => bundle xs 0) b = sym (bundle xs) 0 := by simp [sym_apply]
  rw [e, bundle_sym]
  exact bundle_pos hx

end Lists

variable {C : Ac.{0}} {M : ModeAlg} {w : Tree} {X : C}

theorem test_mem (t : Ticket M w) : t.test ∈ tests _ := bundle_mem _

theorem test_probes (t : Ticket M w) :
    ∃ X : Probes w.channel (Fin 2 × w.channel), X.test = t.test := by
  obtain ⟨X,hX⟩ := Probes.exists_eq (test_mem t)
  exact ⟨X,hX.trans (bundle_sym _)⟩

variable [Abel C] [Tensor C] [Measured C] [LengthComplete C]
  {s : Studio M X} (hs : s.Valid)
include hs

theorem cash (c : Col) (K) (h : s.reg w c K) :
    Currency.Legal (fun t : Ticket M w => t.degree s c K) := by
  obtain ⟨g,_,e⟩ := hs.money _ _ h
  refine Currency.mk (M.eval g) ?_
  rintro ⟨p,xs⟩
  simp [Ticket.degree, Ticket.test, Ticket.point, map_list_sum, Function.comp_def, e]
