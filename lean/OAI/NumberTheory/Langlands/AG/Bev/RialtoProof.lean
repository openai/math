module

public import OAI.NumberTheory.Langlands.AG.BevAPI.BevAPI
public import OAI.NumberTheory.Langlands.AG.Bev.Divisor
import OAI.NumberTheory.Langlands.AG.Bev.Relation
import OAI.NumberTheory.Langlands.AG.Grass.Pre
import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-! Proof of the Bev lemma. -/

namespace OAI.NumberTheory.Langlands.AG.Bev
open _root_.CategoryTheory CategoryTheory.Limits Space QC

variable {k : Type} [Field k] {C Z : Space k} [QP Z]
  {i : C ⟶ Z} {Q Q' : QC Z} {m : Q ⟶ unit Z} {m' : Q' ⟶ unit Z}

private lemma compare (h : Cuts i m) (h' : Cuts i m') :
    ∃ f : Q ⟶ Q', f ≫ m' = m := by
  have := h'.mono
  refine ⟨_, Abelian.monoLift_comp m' m ?_⟩
  apply QC.hom_ext
  intro A x v
  apply (exact_cokernel_app m' x (m.app x v)).mpr
  change _ ∈ (imageIdeal m').val x
  rw [h'.image, ← h.image]
  exact ⟨_,rfl⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

private lemma bridge (h : Cuts i m) (h' : Cuts i m') :
    ∃ f : ProjB Q' ⟶ ProjB Q, f ≫ Grass.π Q 1 = Grass.π Q' 1 ∧
      A.pull f (hyperplane Q) = hyperplane Q' := by
  obtain ⟨f,hf⟩ := compare h h'
  obtain ⟨g,hg⟩ := compare h' h
  have := h'.mono
  have e : g ≫ f = 𝟙 _ := (cancel_mono m').mp (by rw [Category.assoc, hf, hg, Category.id_comp])
  have surj : Surjective f := Surjective.of_comp
    (e.symm ▸ Surjective.of_isIso _ : Surjective (g ≫ f))
  refine ⟨_, Grass.pre_π surj, ?_⟩
  have r := (Grass.hasRank_Q Q 1).isBundle
  unfold hyperplane
  rw [← chern_pull r]
  exact chern_iso (r.pull _) (Grass.preIso _ _) _

variable [PerfectField k] [AmpleAPI] [Grass.API]
  [ChowModelAPI k] [FlatCyclesAPI k] [QPFlatAPI k] [QPCycleAPI k]
  [QPPushAPI k] [FlatAPI k] [ChowPointAPI k]
  [LineCycleAPI k] [EulerAPI k] [ProjChowAPI k]

public lemma main : BevAPI k where
  geometry h sc sz dc dz hr := by
    have fin := h.finite (lft _)
    have hb := h.clean ⟨sc,dc⟩ ⟨sz,dz⟩ hr
    exact ⟨qp_proj fin, hb.smooth, hb.dim, Grass.projMap fin 1⟩
  monic := by
    intro C Z _ _ i c r hi sc sz dc dz hr g hg
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨Q,m,h⟩ := exists_cuts hi
    -- Geometric conclusions.
    let N := (QC.pull i).obj Q
    have hc : Clean C c := ⟨sc,dc⟩
    have hz : Clean Z (c+(r+1)) := ⟨sz,dz⟩
    have hb := h.clean hc hz hr
    have rk : N.HasRank (r+1) := h.rk hc hz
    have he := clean_proj hc rk
    obtain ⟨χ, hχ⟩ := h.exceptional
    have fin := h.finite (lft _)
    have := qp_proj fin
    have : QP (ProjB N) := qp_proj (fin.pull _)
    have hp := (Grass.proper_π fin 1).bproper
    obtain ⟨U,u,v,ho,e,s⟩ := h.away
    have hmod := modification hb hz hc (Nat.lt_add_of_pos_right hr) hp hi ho e s
    have hdiv := divisor (L := ⟨_,Grass.hasRank_Q Q 1⟩) hχ hb he
    -- Apply abstract computation.
    have wz := sz.bsmooth_pt hz.pure
    have wc := sc.bsmooth_pt hc.pure
    have wb := hb.smooth.bsmooth_pt hb.pure
    have gg : g.eval (fundamental Z) = push i (fundamental C) := by
      have e' := congrArg (fun a => Op.eval a (ptClass k)) hg
      erw [Op.thenAs_eval _ _ _ (.id _), Op.post_eval _ hi.bproper wz.rep] at e'
      exact e'
    have f : BFlat (Grass.π N 1) r := by simpa using (grass_smooth rk 1).flat
    have fm : (flatOp (Grass.π N 1)).eval (fundamental C) = fundamental (ProjB N) := by
      have e' := congrArg (fun a => Op.eval a (ptClass k))
        (flatOp_thenAs wc.flat f (show _ = toPt _ from rfl))
      rw [Op.thenAs_eval _ _ _ f.rep] at e'
      exact e'
    have hdeg : (hyperplane N).HasDegree 1 :=
      chern_degree (Grass.hasRank_Q N 1).isBundle 1
    have hpull : A.pull (Grass.pullback i Q 1) (hyperplane Q) = hyperplane N :=
      (chern_pull (Grass.hasRank_Q Q 1).isBundle (Grass.pullback i Q 1) 1).symm
    obtain ⟨b,hd,rel⟩ := relation (H := hyperplane Q)
      wc.duality wz.duality wb.duality hp hi.bproper
      (Grass.isPullback i Q 1).flip hmod hdiv gg (projLaw rk) f.degree fm hdeg hpull
    -- Change presentation of the ideal.
    refine ⟨b,hd,?_⟩
    intro a ha Q' m' h'
    obtain ⟨φ,e,p⟩ := bridge h h'
    have := congrArg (A.pull φ) (rel a ha)
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero, p, ← A.pull_comp, e] using! this

end OAI.NumberTheory.Langlands.AG.Bev
