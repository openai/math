module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Formula

/-!
# Effective operations on coded sets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

variable {X Y : Type} [Var X] [QForm X] [Code X] [Var Y] [QForm Y] [Code Y]

@[scoped effect]
lemma eff_univ : Eff (univ : Set X) := coded_univ.eff

@[scoped effect]
lemma eff_empty : Eff (∅ : Set X) := coded_empty.eff

@[scoped effect]
lemma eff_union : Eff (fun s t : Set X => s ∪ t) := by
  eff_intro (s,h) (t,k)
  eff_split
  · rw [image_union]
    esa_eff
  · exact (coded h).union (coded k)

@[scoped effect]
lemma eff_inter : Eff (fun s t : Set X => s ∩ t) := by
  eff_intro (s,h) (t,k)
  eff_split
  · rw [image_inter Code.inj]
    esa_eff
  · exact (coded h).inter (coded k)

@[scoped effect]
lemma eff_sdiff : Eff (fun s t : Set X => s \ t) := by
  eff_intro (s,h) (t,k)
  eff_split
  · rw [image_sdiff Code.inj]
    esa_eff
  · exact (coded h).inter (coded k).compl

@[scoped effect]
lemma eff_subset : Eff (fun s t : Set X => s ⊆ t) := by
  eff_intro s t
  rw [← image_subset_image_iff Code.inj]
  eff_apply esa.decide
  esa_eff

@[scoped effect]
lemma eff_ssubset : Eff (fun s t : Set X => s ⊂ t) := by
  change Eff (fun s t : Set X => s ⊆ t ∧ ¬ t ⊆ s)
  eff

@[scoped effect]
lemma eff_eq : Can (decEqE (Set X)) := by
  eff_intro s t
  rw [Subset.antisymm_iff]
  eff

@[scoped effect]
lemma eff_nonempty : Eff (Set.Nonempty (α := X)) := by
  eff_intro s
  rw [nonempty_iff_ne_empty]
  eff

@[scoped effect]
lemma eff_ZC : Eff (ZC (X := X)) := by
  eff_intro s
  have : ZC s ↔ zcl s = s := @closure_eq_iff_isClosed X (zar X) s |>.symm
  rw [this]
  eff

@[scoped effect]
lemma eff_ZLC : Eff (ZLC (X := X)) := by
  eff_intro s
  eff_via ZC (zcl s \ s)
  · eff
  · let := zar X
    rw [ZLC, isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff]; rfl

lemma Coded.can_prod {ι κ : Type} [Finite ι] [Finite κ]
    [ERep ι] [ERep κ] [Easy ι] [Easy κ]
    {u : Set ((ι → ℂ) × (κ → ℂ))} (h : Coded u) :
    Can (esa (fun p => p ∈ u)) := by
  let g : (ι ⊕ κ → ℂ) → _ := fun z => (fun i => z (.inl i), fun j => z (.inr j))
  have hg : QMorph g := by unfold g; fun_prop
  have := (h.preimage hg).can
  esa_via fun p => Sum.elim p.1 p.2 ∈ g ⁻¹' u
  · esa_eff
  · rfl

lemma eff_rel {r : Set (X × Y)} (hr : Coded r) :
    Eff (fun s : Set X => {y | ∃ x ∈ s, (x,y) ∈ r}) := by
  let u : Set ((Code.ind X → ℂ) × (Code.ind Y → ℂ)) := {p | ∃ x y, (x,y) ∈ r ∧ stamp x = p.1 ∧ stamp y = p.2}
  have hu : Coded u :=
    coded_exists (coded_exists
      ((hr.preimage (qmorph_fst.snd.prodMk qmorph_snd)).inter
        ((Code.graph.preimage (qmorph_fst.snd.prodMk qmorph_fst.fst.fst)).inter
          (Code.graph.preimage (qmorph_snd.prodMk qmorph_fst.fst.snd)))))
  have := hu.can_prod
  eff_intro (s,h)
  eff_split
  · esa_via fun v => ∃ w ∈ stamp '' s, (w,v) ∈ u
    · esa_eff
    · ext; simp [u,Code.inj.eq_iff]
      grind
  · exact (coded h).rel hr

lemma eff_image_graph {f : X → Y} (hf : Coded {p : X × Y | f p.1 = p.2}) :
    Eff (fun s => f '' s) :=
  eff_rel hf

lemma eff_preimage_graph {f : X → Y} (hf : Coded {p : X × Y | f p.1 = p.2}) :
    Eff (fun s => f ⁻¹' s) := by
  have := eff_rel (hf.preimage (qmorph_snd.prodMk qmorph_fst))
  simpa [preimage] using this

lemma eff_image {f : X → Y} (hf : QMorph f) : Eff (fun s => f '' s) :=
  eff_image_graph (coded_graph hf)

lemma eff_preimage {f : X → Y} (hf : QMorph f) : Eff (fun s => f ⁻¹' s) :=
  eff_preimage_graph (coded_graph hf)

@[scoped effect]
lemma can_enum : Can (enumerate {s : Set X // Coded s}) := by
  have e := eff_preimage_graph (X := X) Code.graph
  let f (l : Form (Code.ind X)) : {s : Set X // Coded s} :=
    ⟨stamp ⁻¹' variety l, coded_iff.mpr (by
      have := (coded_variety l).eff
      eff)⟩
  eff_enum f
  · rintro ⟨s,h⟩
    obtain ⟨l,hl⟩ := h.stamp.exists_form
    exact ⟨l,Subtype.ext (by simp [f,hl,preimage_image_eq _ Code.inj])⟩
  · eff
  · unfold f; eff

@[scoped effect]
lemma eff_union_mem : Eff (fun l : Finset (Set X) => ⋃ s ∈ l, s) := by
  eff_apply can_finset_induction (Set X) (fun l => getE (⋃ s ∈ l, s))
  · simp; eff
  · eff_intro x s h ih
    simp
    eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
