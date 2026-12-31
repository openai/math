module

public import OAI.NumberTheory.Langlands.AG.ChowLocalization
public import OAI.NumberTheory.Langlands.AG.Rep
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Joint conservativity for disjoint support restrictions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatAPI k] [FlatCyclesAPI k] [ProjLineAPI k] [CycleRelAPI k]
variable {X Y Z : Space k}

omit [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k] in
private lemma eval_push_mono [Good X] {f : Y ⟶ X} (hf : BProper f) [Mono f] (ho : BFlat f 0)
    [Good Y] (y : CH Y) :
    (flatOp f).eval (push f y) = y := by
  have s : IsPullback (𝟙 Y) (𝟙 Y) f f := .of_horiz_isIso_mono (by simp)
  refine Eq.trans ((flatOp f).natural s (.id_horiz f) (b := 𝟙 Y) hf (by simp)
    (by simp) (by simp) y) ?_
  rw [push_id, flatOp_act ho, flatOp_id, Op.unit_eval]

private lemma vanish_clopen [Good X] {s t : Set X.Pt}
    (hs : IsOpen s) (ht : IsOpen t) (e : t = sᶜ) {x : CH X}
    (hx : (flatOp (locus.incl s)).eval x = 0)
    (hy : (flatOp (locus.incl t)).eval x = 0) : x = 0 := by
  have fs : BFlat (locus.incl s) 0 := (openImm_onSet hs).bsmooth.flat
  have ft : BFlat (locus.incl t) 0 := (openImm_onSet ht).bsmooth.flat
  have := fs.rep.source
  have := ft.rep.source
  have pt : BProper (locus.incl t) := locus.proper (by rw [e]; exact hs.isClosed_compl)
  obtain ⟨z, rfl⟩ := (ch_localization fs pt (openImm_onSet ht).injective
    (by simp only [locus.incl,range_ptMap_onSet,e]) x).mp hx
  rw [eval_push_mono pt ft] at hy
  rw [hy,map_zero]

/-- An operation is determined by its restriction to a two-open cover
of its image, if the opens are disjoint on that image. -/
lemma Op.eq_of_base_cover_overlap_empty {f : Y ⟶ X} (hf : BRep f) {a b : Op f}
    {s t : Set X.Pt} (hs : IsOpen s) (ht : IsOpen t)
    (e : ptMap f ⁻¹' t = (ptMap f ⁻¹' s)ᶜ)
    (xs : a.base (locus.pb f s) = b.base (locus.pb f s))
    (xt : a.base (locus.pb f t) = b.base (locus.pb f t)) :
    a = b := by
  apply Op.ext
  intro T U _ u v p i x
  have := hf i
  suffices h : ∀ (r : Set X.Pt) (_ : IsOpen r),
      a.base (locus.pb f r) = b.base (locus.pb f r) →
      (flatOp (locus.incl (ptMap v ⁻¹' (ptMap f ⁻¹' r)))).eval (a.act i x - b.act i x) = 0 by
    exact sub_eq_zero.mp (vanish_clopen (hs.preimage (continuous_ptMap f) |>.preimage
      (continuous_ptMap v)) (ht.preimage (continuous_ptMap f) |>.preimage (continuous_ptMap v))
      (by rw [e, preimage_compl]) (h s hs xs) (h t ht xt))
  intro r hr xr
  have fr : BFlat (locus.incl r) 0 := (openImm_onSet hr).bsmooth.flat
  let q := locus.pb f r
  have fq := fr.base q.flip
  have eq : a.thenOp (flatOp (locus.incl (ptMap f ⁻¹' r))) =
      b.thenOp (flatOp (locus.incl (ptMap f ⁻¹' r))) := by
    unfold Op.thenOp
    rw [← flatOp_base fr q.flip, ← Op.interchange a _ hf fr.rep q rfl q.w.symm,
      ← Op.interchange b _ hf fr.rep q rfl q.w.symm, xr]
  rw [map_sub, sub_eq_zero]
  let j := (locus.pb v (ptMap f ⁻¹' r)).flip
  rw [← flatOp_act fq j, ← a.thenOp_act _ hf fq.rep i j x,
    ← b.thenOp_act _ hf fq.rep i j x, eq]

end OAI.NumberTheory.Langlands.AG
