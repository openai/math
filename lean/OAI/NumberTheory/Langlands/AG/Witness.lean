module

public import OAI.NumberTheory.Langlands.AG.Taps
public import OAI.NumberTheory.Langlands.AG.ByList
public import OAI.NumberTheory.Langlands.AG.Specializes
public import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Witnesses to taps, and closed points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y U V : Space k} [ChartDimAPI k]
variable {f : Y ⟶ X}

lemma Charted.existsClosedLC (hx : Charted X) {s : Set X.Pt}
    (hs : IsLocallyClosed s) (h : s.Nonempty) : ∃ x ∈ s, IsClosed {x} := by
  have hr := hx.red hs
  rw [← range_red s] at h ⊢
  have := hr.t0
  have : CompactSpace (X.red s).space.Pt := ⟨hr.ptCompact⟩
  obtain ⟨x, -, hc⟩ := isClosed_univ.exists_closed_singleton
    (show (Set.univ : Set (X.red s).space.Pt).Nonempty from by obtain ⟨_, x, -⟩ := h; exact ⟨x, trivial⟩)
  have := hx.t0
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  rwa [← isMax_iff_closed, ← dimCl_eq_zero, hr.dimCl_immersion hx (hx.red_immersion hs),
    dimCl_eq_zero, isMax_iff_closed]

lemma Charted.finiteLC (hx : Charted X) {s : Set X.Pt}
    (hs : IsLocallyClosed s) : s.Finite ↔ ∀ x ∈ s, dimCl x = 0 := by
  constructor
  · intro hf
    let t := {x ∈ s | IsClosed {x}}
    have ht : IsClosed t := by
      rw [show t = ⋃ x ∈ t, {x} from by simp]
      exact (hf.subset (Set.sep_subset ..)).isClosed_biUnion (fun x h => h.2)
    have := hx.t0
    intro x h
    rw [dimCl_eq_zero, isMax_iff_closed]
    by_contra hn
    obtain ⟨y, ⟨hy, hyt⟩, hc⟩ := hx.existsClosedLC (hs.inter ht.isOpen_compl.isLocallyClosed)
      ⟨x, h, (fun e => hn e.2)⟩
    exact hyt ⟨hy, hc⟩
  · intro h
    have hr := hx.red hs
    have z (x : (X.red s).space.Pt) : HasDim x 0 := by
      unfold HasDim
      rw [← hr.dimCl_immersion hx (hx.red_immersion hs), h _ ((range_red s).subset ⟨x, rfl⟩)]
      rfl
    rw [← range_red s, ← Set.image_univ]
    exact ((hr.finite_hasDim (dim_le_iff.mpr (fun x => le_of_eq (z x)))).subset
      (fun x _ => z x)).image _

structure TapWitness (f : Y ⟶ X) (y : Y.Pt) : Prop where
  domain : Charted Y
  codomain : Charted X
  fiber : ∀ u : Y.Pt, ptMap f u = ptMap f y → dimCl u = 0
  big : ∃ z ≤ y, ∀ w ≤ ptMap f y, dimCl w ≤ dimCl z

variable {y : Y.Pt}

lemma TapWitness.closed (h : TapWitness f y) : IsClosed {ptMap f y} := by
  have := h.codomain.t0
  rw [← isMax_iff_closed, ← dimCl_eq_zero]
  exact nonpos_iff_eq_zero.mp ((h.domain.dimCl_map_le h.codomain f y).trans (h.fiber y rfl).le)

lemma TapWitness.finite (h : TapWitness f y) :
    (ptMap f ⁻¹' {ptMap f y}).Finite :=
  (h.domain.finiteLC (h.closed.preimage (continuous_ptMap f)).isLocallyClosed).mpr h.fiber

lemma TapWitness.refine (h : TapWitness f y) {g : V ⟶ U}
    (hu : Charted U) (hv : Charted V)
    {a : U ⟶ X} {b : V ⟶ Y} (ha : Etale a) (hb : Etale b)
    (e : b ≫ f = g ≫ a) {v : V.Pt} (he : ptMap b v = y) :
    TapWitness g v where
  domain := hv
  codomain := hu
  fiber u eq := by
    rw [← hv.dimCl_etale h.domain hb, h.fiber]
    rw [← he, ← ptMap_comp, ← ptMap_comp, e, ptMap_comp, ptMap_comp, eq]
  big := by
    subst y
    obtain ⟨z, hz, m⟩ := h.big
    obtain ⟨z', hz', rfl⟩ := hv.generalizing h.domain hb.etOpenMap hz
    refine ⟨_, hz', fun w hw => ?_⟩
    rw [← hv.dimCl_etale h.domain hb, ← hu.dimCl_etale h.codomain ha]
    apply m
    rw [← ptMap_comp, e, ptMap_comp]
    exact ptMap_mono a hw

lemma QFTap.witness {x : X.Pt} (h : QFTap f x)
    (hx : Charted X) (hc : IsClosed {x}) :
    ∃ (U : Space k) (j : U ⟶ Y) (u : U.Pt),
      TapWitness (j ≫ f) u ∧ ptMap (j ≫ f) u = x := by
  obtain ⟨hy, y, rfl, ⟨s, hs, hys, hf⟩, z, hz, m⟩ := h
  have hj := (openImm_onSet hs).etale
  have hu := hy.openImm (openImm_onSet hs)
  obtain ⟨u, rfl⟩ := (range_ptMap_onSet s).symm.subset hys
  refine ⟨_, _, u, ⟨hu, hx, ?_, ?_⟩, ptMap_comp ..⟩
  · intro w e
    rw [ptMap_comp, ptMap_comp] at e
    rw [← hu.dimCl_etale hy hj]
    exact (hy.finiteLC (hs.isLocallyClosed.inter
      (hc.preimage (continuous_ptMap f)).isLocallyClosed)).mp hf _
        ⟨(range_ptMap_onSet s).subset ⟨_, rfl⟩, e⟩
  · obtain ⟨z', hz', rfl⟩ := hu.generalizing hy hj.etOpenMap hz
    rw [ptMap_comp]
    rw [hu.dimCl_etale hy hj] at m
    exact ⟨_, hz', m⟩

end OAI.NumberTheory.Langlands.AG
