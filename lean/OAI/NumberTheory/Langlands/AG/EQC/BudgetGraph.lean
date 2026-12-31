module

public import OAI.NumberTheory.Langlands.AG.EQC.BudgetStep
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.EQC.BShort
import OAI.NumberTheory.Langlands.AG.EQC.Principal
import OAI.NumberTheory.Langlands.AG.EQC.BudgetFiber
import OAI.NumberTheory.Langlands.AG.BudgetHull

/-!
# Graph proof for budget slopes
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EQC
open BudgetFiber Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {M N : EQC G} {a b r s : ℕ}

lemma thru {K W U T : EQC G}
    {i : K ⟶ M} {q : M ⟶ W} {j : U ⟶ N} {c : N ⟶ T}
    (h : BShort i q) (g : BShort j c) (hr : Reduced X)
    {L : Type} [Field L] [Algebra k L] {x : X (CommAlgCat.of k L)}
    (hx : G.PrincipalPoint (point x ⊥)) (m : M ⟶ N)
    (e : ∀ v, (i ≫ m).hom.app x v = 0)
    (d : ∀ v, (m ≫ c).hom.app x v = 0) :
    ∃ t, q ≫ t ≫ j = m := by
  obtain ⟨a,rfl⟩ := h.exists_desc m (ext_at_principal hr h.left g.mid hx e)
  have := h.epi
  obtain ⟨t,w⟩ := g.exists_lift a (by
    rw [← cancel_epi q, Limits.comp_zero, ← Category.assoc]
    exact ext_at_principal hr h.mid g.right hx d)
  exact ⟨t,by rw [w]⟩

lemma grass_short (h : M.val.HasRank a) (r : ℕ) :
    BShort (M.grassIncl r) (M.grassProj r) :=
  BShort.of_app (Grass.hasRank_K r h).isBundle (h.pull _).isBundle
    (Grass.hasRank_Q _ r).isBundle Grass.injective_ι Grass.exact_ι_q
    (fun _ => Grass.surjective_q_app)

lemma grass_ranked (h : M.val.HasRank (r+s)) :
    QC.RankedSES r s (M.grassIncl s).hom (M.grassProj s).hom :=
  fun _ x => ⟨by simpa using! Grass.hasRank_K s h x, Grass.hasRank_Q _ s x,
    Grass.exact_ι_q x, Grass.injective_ι x, Grass.surjective_q_app x⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

public theorem budgetGraphAPI [Grass.API] : BudgetGraphAPI k p where
  diagram_at := by
    intro X G M N m a b ha hb K _ _ _ x hx hm
    obtain ⟨r,s,y,rfl,sharp,pos,rfl⟩ := exists_sharp m x hm hb
    let N' := over M N r
    have hb' : N'.val.HasRank (r+s) := hb.pull _
    let F := M.grassMap r
    let F' := N'.grassMap s
    obtain ⟨Z,I,j,H,z,perfect,pa,rfl,hz,hc,ho,ha',inj⟩ :=
      GD.upgrade p (F'.trans F) ((N'.grassAction s).cart.trans (M.grassAction r).cart)
        ((Grass.proper_π (fun _ x => (hb' x).finite) _).universallyClosed.comp
          (Grass.proper_π (fun _ x => (ha x).finite) _).universallyClosed)
        y hx
    let U := H.trans (F'.trans F)
    let V := H.trans F'
    let first := (grass_short ha r).pull V
    let second := (grass_short hb' s).pull H
    obtain ⟨t,ht⟩ := thru first second (PerfectLocal.perfectPresentation p Z).reduced hz
        ((pull U).map m)
        (fun v => sharp.1.le v.prop)
        (fun v => Submodule.Quotient.mk_eq_zero _ |>.mpr (sharp.2.le ⟨v,rfl⟩))
    have e {A} (w : Z A) (v) :
        (t.hom.app w ((j.app w).base.pt.kernel.mkQ v)).val =
          m.hom.app (j.app w).base.base v :=
      congrArg (fun n => n.hom.app w v) ht
    have bi {A} (w : Z A) : Function.Bijective (t.hom.app w) ↔ sharpAt m (j.app w) :=
      bij_iff (t.hom.appL w) (e w)
    refine ⟨{
      base := Z
      groupoid := I
      f := _
      F := U
      perfect := perfect
      perfect_arr := pa
      closed := hc
      onto := ho
      onto_arr := ha'
      r := r
      pos := pos
      s := s
      Q := _
      I := _
      C := _
      q := (pull V).map (M.grassProj r)
      t := t
      i := (pull H).map (N'.grassIncl s)
      c := (pull H).map (N'.grassProj s)
      rank := (Grass.hasRank_Q M.val r).pull _
      surj := first.surjective
      ses := (grass_ranked hb').pull _
      good := ⟨K, inferInstance, inferInstance, z, rfl, hz, (bi z).mpr sharp⟩
      unique := ?_
    },z,ht,rfl,hz,(bi z).mpr sharp⟩
    intro L _ _ _ w w' eq b
    exact inj _ (unique m (y' := j.app w') ((bi w).mp b) (dull (t.hom.appL w') (e w')) eq)

end OAI.NumberTheory.Langlands.AG.EQC
