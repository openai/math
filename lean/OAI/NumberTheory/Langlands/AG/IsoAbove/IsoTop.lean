module

public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.TopAPI
import OAI.NumberTheory.Langlands.AG.IsoAbove.IsoEtale
import OAI.NumberTheory.Langlands.AG.ECy.Top
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Pushing étale cycles from an iso locus containing all top points
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace IsoAbove

open Langlands

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y} {s : Set Y.Pt}
variable [ChartDimAPI k]

lemma dimCl_at (h : IsoAbove f s) (hs : IsOpen s)
    (hx : Charted X) (hy : Charted Y) (x : X.Pt) (hxs : ptMap f x ∈ s) :
    dimCl (ptMap f x) = dimCl x := by
  let t := ptMap f ⁻¹' s
  have ht : IsOpen t := hs.preimage (continuous_ptMap f)
  let u := (X.onSet t).ι
  have hu : OpenImm u := openImm_onSet ht
  have ha := hx.openImm hu
  have r : Set.range (ptMap u) = t := range_ptMap_onSet t
  have hg := h.etale_comp hs hu.etale (by
    rintro _ ⟨a,rfl⟩
    rw [ptMap_comp]
    have : ptMap u a ∈ t := r.subset ⟨a,rfl⟩
    exact this)
  obtain ⟨a,rfl⟩ : x ∈ Set.range (ptMap u) := by rw [r]; exact hxs
  rw [← ptMap_comp, ha.dimCl_etale hy hg, ha.dimCl_etale hx hu.etale]

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]
variable {n : ℤ}

open ECy

lemma push_top (h : IsoAbove f s) (hs : IsOpen s)
    (hx : Charted X) (hy : Charted Y) (hf : PQPProper f)
    (dx : DimLE X n) (dy : DimLE Y n)
    (tx : ∀ x, HasDim x n → ptMap f x ∈ s) (ty : ∀ y, HasDim y n → y ∈ s) :
    Function.Bijective (ECy.push f (n := n)) ∧
      ∀ z : ECy X n, Effective (ECy.push f z) → Effective z := by
  let v := (Y.onSet s).ι
  have hv : OpenImm v := openImm_onSet hs
  have hb := hy.openImm hv
  have rv : Set.range (ptMap v) = s := range_ptMap_onSet s
  let u := pb.fst f v
  let g := pb.snd f v
  have t : IsPullback u g f v := pb.isPullback ..
  have hu : OpenImm u := hv.pb_fst f
  have ha := hx.openImm hu
  have := h.base_isIso t rv.subset
  have hg := ChartedAPI.etale_isIso g
  have su : Hits u n := by
    intro x hx
    obtain ⟨b,e⟩ := rv.symm.subset (tx x hx)
    obtain ⟨a,rfl,_⟩ := t.exists_pt x b e.symm
    exact ⟨a,rfl⟩
  have sv : Hits v n := fun y hy => rv.symm.subset (ty y hy)

  have eq (z : ECy X n) : pull u z = pull g (pull v (ECy.push f z)) := by
    rw [ECy.pull_push hf hv.etale t, pull_push_iso]
  refine ⟨⟨?_,?_⟩, ?_⟩
  · intro x y e
    exact pull_injective hx ha hu.etale dx su (by rw [eq,eq,e])
  · intro y
    have := hu.mono
    obtain ⟨x,e⟩ := pull_surjective hx ha hu.etale dx (injective_ptMap _) (pull g (pull v y))
    rw [eq] at e
    exact ⟨x, pull_injective hy hb hv.etale dy sv ((bijective_pull_iso g).1 e)⟩
  · intro z hz x hx'
    obtain ⟨a,rfl⟩ := su hx'
    have ha' := (ha.hasDim_etale hx hu.etale a).mp hx'
    obtain ⟨r,hr,e⟩ := coeff_pull hx ha hu.etale dx a ha'
    rw [← mul_nonneg_iff_of_pos_left hr, ← e, eq, ← pull_comp hg hv.etale]
    exact hz.pull hy ha (hg.comp hv.etale) dy a ha'

end IsoAbove
end OAI.NumberTheory.Langlands.AG
