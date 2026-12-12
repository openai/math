module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Operations
public import OAI.AlgebraicGeometry.ZilberPink.AG.CPProjection

/-!
# Projective code

Use normalized representatives (first nonzero coordinate 1)
for coding. Take closure on the cone.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open OAI.NumberTheory.Transcendence.Analytic _root_.AlgebraicGeometry.PSpace FormulaCode

variable {n : ℕ}

lemma unique_norm (p : CP (Fin n)) : ∃! v, Rep p v ∧ Normalized v := by
  obtain ⟨i,(hi : InChart p i),h⟩ :=
    exists_min_image {i | InChart p i} id (toFinite _) (exists_inChart p)
  refine ⟨_, ⟨hi.rep, i, hi.normVec_self, ?_⟩, ?_⟩
  · intro j hj
    by_contra ne
    exact hj.not_ge (h j ((rep_inChart hi.rep).mpr ne))
  · rintro w ⟨hw,j,wj,hj⟩
    have r := normVec_eq hw wj
    have ge : j ≤ i := le_of_not_gt fun lt => (rep_inChart hw).mp hi (hj i lt)
    have : i = j := le_antisymm (h j r.1) ge
    subst j; exact r.2.symm

def firstVec (p : CP (Fin n)) := (unique_norm p).exists.choose

lemma firstVec_eq (p : CP (Fin n)) (v) : firstVec p = v ↔ Rep p v ∧ Normalized v :=
  ⟨by rintro rfl; exact (unique_norm p).exists.choose_spec,
    (unique_norm p).unique (unique_norm p).exists.choose_spec⟩

lemma firstVec_rep (p : CP (Fin n)) : Rep p (firstVec p) ∧ Normalized (firstVec p) :=
  (firstVec_eq p _).mp rfl

lemma firstVec_inj : Function.Injective (firstVec (n := n)) := by
  intro p q h
  have := (firstVec_rep p).1
  rw [h] at this
  exact this.unique (firstVec_rep q).1

lemma coded_norm : Coded {v : Fin n → ℂ | Normalized v} := by
  simp only [Normalized, ofPred_exists, ofPred_and, ofPred_forall]
  refine coded_iUnion fun i => (coded_equal (qmorph_apply i) ?_).inter
    (coded_iInter fun j => coded_iInter fun _ => coded_equal (qmorph_apply j) ?_)
  all_goals apply qmorph_const; intro; simp

lemma coded_rep : Coded {p : CP (Fin n) × (Fin n → ℂ) | Rep p.1 p.2} :=
  ⟨zlc_rep.zk, defined_rep⟩

lemma firstVec_graph : Coded {p : CP (Fin n) × _ | firstVec p.1 = p.2} := by
  simp only [firstVec_eq]
  exact coded_rep.inter (coded_norm.preimage qmorph_snd)

lemma firstVec_image (s : Set (CP (Fin n))) :
    firstVec '' s = repSet s ∩ {v | Normalized v} := by
  ext v
  refine ⟨?_, fun ⟨⟨p,hp,hv⟩,hn⟩ => ⟨p,hp,(firstVec_eq _ _).mpr ⟨hv,hn⟩⟩⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨⟨p,hp,(firstVec_rep p).1⟩, (firstVec_rep p).2⟩

lemma via_firstVec (s : Set (CP (Fin n))) :
    repSet s = {w | ∃ v ∈ firstVec '' s, ∃ a : ℂ, a ≠ 0 ∧ a • v = w} := by
  ext w
  constructor
  · rintro ⟨p,hp,hv⟩
    obtain ⟨a,ha⟩ := (firstVec_rep p).1.exists_unit_smul hv
    exact ⟨_, ⟨_, hp, rfl⟩, _, a.ne_zero, ha⟩
  · rintro ⟨_, ⟨p,hp,rfl⟩, a, ha, rfl⟩
    exact ⟨p,hp,(firstVec_rep p).1.unit_smul (Units.mk0 a ha)⟩

instance : Code (CP (Fin n)) where
  ind := Fin n
  stamp := firstVec
  inj := firstVec_inj
  graph := firstVec_graph
  close := by
    have := (coded_norm (n := n)).can
    eff_intro s h _
    eff_have : esa (fun v => v ∈ repSet s)
    · rw [via_firstVec]
      esa_eff
    rw [firstVec_image, repSet_zcl, ← h.zk.repSet.closure_eq]
    esa_eff

lemma proj_preimage (p : FormulaCode) :
    p.projective n = firstVec ⁻¹' (p.affine n) := by
  ext z
  refine ⟨?_, fun h => ⟨_,h,(firstVec_rep z).2,(firstVec_rep z).1⟩⟩
  rintro ⟨v,h,hn,hz⟩
  rwa [mem_preimage, (firstVec_eq z v).mpr ⟨hz,hn⟩]

lemma Coded.exists_projective {s : Set (CP (Fin n))} (h : Coded s) :
    ∃ p : FormulaCode, p.projective n = s := by
  obtain ⟨p,hp⟩ := (h.image_graph firstVec_graph).exists_affine
  exact ⟨p, by rw [proj_preimage, hp, preimage_image_eq _ firstVec_inj]⟩

@[scoped effect]
lemma eff_projective : Eff (projective n) := by
  eff_intro p
  rw [proj_preimage]
  eff_apply (eff_preimage_graph firstVec_graph)
  eff

/-- An immersion into a coded variety yields existence of a code. -/
lemma hasCode {X Y : Type} [Var X] [QForm X] [Var Y] [QForm Y] [Code Y]
    {j : X → Y} (hj : Imm j) (q : QMorph j) : Nonempty (Code X) :=
  ⟨{ ind := Code.ind Y
     stamp := stamp ∘ j
     inj := Code.inj.comp hj.injective
     graph := Code.graph.preimage ((q.comp qmorph_fst).prodMk qmorph_snd)
     close := by
       simp_rw [image_comp]
       have := ((coded_univ.image q).stamp).can
       eff_intro s h _
       eff_have := Code.close (j '' s) (h.image q)
       · eff
       rw [← hj.preimage_zcl_image, image_preimage_eq_inter_range,
         ← image_univ, image_inter Code.inj]
       esa_eff }⟩

lemma coded_projective (p : FormulaCode) : Coded (p.projective n) := by
  have : Eff p := Can.of_enumerate (by eff) _
  exact coded_iff.mpr (by eff)

lemma exists_projective_iff (s : Set (CP (Fin n))) :
    (∃ p : FormulaCode, p.projective n = s) ↔ ZK s ∧ Defined s :=
  ⟨by rintro ⟨p,rfl⟩; exact ⟨(coded_projective p).zk, (coded_projective p).defined⟩,
    fun ⟨h,d⟩ => Coded.exists_projective ⟨h,d⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Listing
