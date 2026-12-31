module

public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.Op.Gap

/-!
## Recovery of a correspondence on specialization

An abstract argument for identifying a specialization cycle, using
a line on the common model whose restriction is the "cut" for a
universal gap calculation. For Paper 4, `exchange:special`.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Space
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

lemma Carries.pull_inside {S E X P : Space k}
    {i : S ⟶ X} {C : Set X.Pt} (ci : Carries i C)
    {g : E ⟶ X} (hg : ∀ e, ptMap g e ∈ C)
    {p : P ⟶ S} {q : P ⟶ E}
    (sq : IsPullback p q i g) : BEquiv q := by
  refine ci.bequiv.base (show IsPullback p q ci.map (locus.lift g hg) from ?_)
  refine .mk' ((cancel_mono (locus.incl C)).mp sq.w) (fun _ _ _ => sq.hom_ext) ?_
  intro _ a b e
  have w : a ≫ i = b ≫ g := congrArg (· ≫ locus.incl C) e
  exact ⟨sq.lift a b w,sq.lift_fst ..,sq.lift_snd ..⟩

variable [CycleAPI k]

variable {S X : Space k} [Good S] [Good X]
    {i : S ⟶ X} {C : Set X.Pt} (ci : Carries i C)
    {I : Op i} (hI : I.post i (Category.comp_id _) = 0)
include ci hI



omit [Good S] [Good X] in
lemma Op.dead_base {E P : Space k}
    {g : E ⟶ X} (hg : ∀ e, ptMap g e ∈ C)
    {p : P ⟶ S} {q : P ⟶ E}
    (sq : IsPullback p q i g) : I.base sq = 0 := by
  apply (Op.post_bijective (.id _) (ci.pull_inside hg sq) (Category.comp_id _)).1
  dsimp only
  rw [← I.post_base (e := Category.comp_id i) ci.proper (.id _) (.id_vert g) sq _ sq, hI]
  exact (map_zero (Op.baseₗ _)).trans (map_zero (Op.postₗ _ _)).symm

lemma Op.dead_after {E P : Space k}
    {g : E ⟶ X} (hg : ∀ e, ptMap g e ∈ C) (rg : BRep g)
    {p : P ⟶ S} {q : P ⟶ E}
    (sq : IsPullback p q i g)
    (e : Op g) (x : CH X) :
    (e.base sq.flip).eval (I.eval x) = 0 := by
  have := rg.source
  have eq := I.comm e rg (.id_horiz i) (.id_horiz g) sq x
  rw [Op.base_eval]
  refine eq.symm.trans ?_
  have : (I.base sq).eval (e.eval x) = 0 := by
    rw [I.dead_base ci hI hg sq, Op.eval, Op.zero_act]
    rfl
  rwa [Op.base_eval] at this

variable [Orientation k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k]
  {U : Space k} {M : QC X} (hm : M.HasRank 1)
  (v : M.Sec) (hv : v.zeroSet ⊆ C)
  {N : QC U} (hn : N.HasRank 1) (s : N.Sec)

include hm hn hv

/-- The gap Euler cut annihilates every specialization on which it
comes from a vertical line with vertically supported section. -/
lemma eulerOfVertical
    (f : S ⟶ U)
    (e : (QC.pull i).obj M ≅ (QC.pull f).obj N)
    (he : (v.pull i).map e.hom = s.pull f)
    {D : Space k} {j : D ⟶ locus s.zeroSet} {g : D ⟶ S}
    (sq : IsPullback j g (locus.incl _) f)
    (x : CH X) :
    ((eulerOn s s.zeroSet).base sq).eval (I.eval x) = 0 := by
  -- first the cut on S with support in locus
  have cv := v.isClosed_zeroSet hm.isBundle
  have eq := Op.dead_after ci hI (fun z => hv (locus.mem z)) (locus.proper cv).rep
    (locus.pb i _) (eulerOn v v.zeroSet) x
  rw [eulerOn_base hm v i cv (by exact Set.Subset.rfl)] at eq
  have esc : ptMap i ⁻¹' v.zeroSet = ptMap f ⁻¹' s.zeroSet := by
    rw [← QC.Sec.zeroSet_pull, ← QC.Sec.zeroSet_pull, ← he, QC.Sec.zeroSet_iso]
  rw [← eulerOn_iso e (hm.pull i) _ (cv.preimage (continuous_ptMap i)),
    he, esc] at eq
  -- post injectivity not needed: D *is* the locus up to iso
  have cs := s.isClosed_zeroSet hn.isBundle
  rw [← eulerOn_base hn s f cs Set.Subset.rfl, Op.base_eval] at eq
  let a := (locus.pb f s.zeroSet).flip
  have eq' := (eulerOn s s.zeroSet).natural a sq (.id S) (Category.id_comp _)
      (sq.lift_fst _ _ a.w)
      ((sq.lift_snd _ _ a.w).trans (Category.comp_id _).symm)
      (I.eval x)
  rw [push_id, eq, map_zero] at eq'
  rw [Op.base_eval, eq']

/-- Specialization law. Say:
* `μ` is a correspondence with universal gap cut;
* `U'` is the pair space pulled back over some `B'`;
* we have a map `g : S ⟶ U'` from a special fibre, on which the gap
  section comes from a section with vertical support on the total space;
* the specialization of `x` on `S` is computed by a bivariant
  operation `I` with zero composite into the total space (such as
  cut by a scalar parameter; here special means `i` carries `C`).

Then on specialization we get exactly `μ`:
push along `g` equals push along the map to `B'` followed by
the correspondence. -/
theorem Op.UGap.vapor
    {B B' U' : Space k} [Good B'] {g : S ⟶ U'}
    {j : U ⟶ B} (pj : BProper j)
    {μ : Op j} (gap : μ.UGap (eulerOn s s.zeroSet))
    {a : U' ⟶ U} {j' : U' ⟶ B'} {b : B' ⟶ B}
    (sq : IsPullback a j' j b)
    (e : (QC.pull i).obj M ≅ (QC.pull (g ≫ a)).obj N)
    (he : (v.pull i).map e.hom = s.pull (g ≫ a))
    (pg : BProper (g ≫ j')) (x : CH X) :
    push g (I.eval x) = (μ.base sq).eval (push (g ≫ j') (I.eval x)) := by
  have pj' := pj.base sq
  have pg' := BProper.of_comp pg pj'.rep
  have := pj'.rep.source
  rw [push_comp pg' pj']
  symm
  let sq₁ := pb.isPullback (locus.incl s.zeroSet) a
  let sq₂ := pb.isPullback (pb.snd (locus.incl s.zeroSet) a) g
  apply (gap sq sq₁).recover pj' ((locus.proper
    (s.isClosed_zeroSet hn.isBundle)).base sq₁)
  rw [Op.eval_push_base _ pg' sq₂, Op.base_base,
    eulerOfVertical ci hI hm v hv hn s (g ≫ a) e he (sq₂.paste_horiz sq₁) x, map_zero]

end OAI.NumberTheory.Langlands.AG
