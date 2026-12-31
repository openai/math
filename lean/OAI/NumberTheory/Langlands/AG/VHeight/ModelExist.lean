module

public import OAI.NumberTheory.Langlands.AG.ModelPatch
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Local finite lists produce models -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

namespace VHeight

variable {k : Type} [Field k]
variable {X : Space k} {G : GD X} {t : Parameter G} {h : VHeight t}

lemma Polarized.unshift [AmpleAPI] {Y} {f : X ⟶ Y} {n m : ℕ}
    (p : Polarized (n • h + m • scalar t) f) (hn : n > 0) :
    Polarized h f := by
  obtain ⟨a, L, ha, e, r⟩ := p
  let M := VDiv.rep (L.div + a • m • VDiv.scalar t.bare)
  have d : M.div = _ := VDiv.div_rep _
  refine ⟨a*n, M, mul_pos ha hn, ?_, r.of_iso
    (Classical.choice ((Line.cls_eq_iff ..).mp ?_))⟩
  · have u : ofBare t (VDiv.scalar t.bare) = scalar t := ofDiv_scalar
    rw [d, map_add, e, map_nsmul, map_nsmul, u, smul_add, neg_add, add_assoc,
      neg_add_cancel, add_zero, mul_smul]
  · simpa using congrArg (EPic.forget _ ∘ VDiv.cls) d.symm

private lemma unify {ι : Type*} {U : ι → Space k} {a : ∀ i, U i ⟶ X}
    (l : ∀ i, Listed (h.over (a i))) (s : Finset ι) :
    ∃ n m : ℕ, n > 0 ∧ ∀ i ∈ s,
      ByList (n • h.over (a i) + m • scalar (t.over (a i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, Nat.one_pos, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨n, m, hn, b⟩ := ih
    obtain ⟨n', m', hn', c⟩ := l i
    refine ⟨n*n', m*n'+m'*n, mul_pos hn hn', fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · convert (c.nsmul n).add ((byList_scalar _).nsmul (m*n')) using 1
      module
    · convert ((b _ hj).nsmul n').add ((byList_scalar _).nsmul (m'*n)) using 1
      module

variable [ChartedAPI k] [ChartedExtra k] [ChartedNormalizationAPI k]
variable [AmpleAPI] [AmpleDescent] [BlowupAPI] [RowsAPI k]

theorem Verdant.modelExists (hv : h.Verdant) (hx : Charted X) (hnorm : NormalP X) :
    ∃ (Y : Space k) (f : Y ⟶ X), h.IsModel f := by
  choose A a ca hit l using hv.piece hx
  obtain ⟨s, r⟩ := hx.ptCompact.elim_finite_subcover _
    (fun x => (ca x).etale.etOpenMap.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨_, hit x⟩)
  have c : FpqcJoint (fun x : s => a x) :=
    .of_flat_lfp (fun x => (ca x).etale.smooth.flat)
      (fun x => (ca x).etale.smooth.locallyFinitePresentation)
      (fun x => by
        obtain ⟨y, m⟩ := Set.mem_iUnion.mp (r (Set.mem_univ x))
        obtain ⟨i, h⟩ := Set.mem_iUnion.mp m
        exact ⟨⟨y, i⟩, h⟩)
  obtain ⟨n, m, hn, b⟩ := unify l s
  let h' := n • h + m • scalar t
  have vr : h'.Verdant := (hv.nsmul n).add ((verdant_scalar t).nsmul m)
  have localModel (x : s) : ∃ (V : Space k) (g : V ⟶ Spec (A x)),
      (h'.over (a x)).IsModel g ∧ ∃ D, Seal ((h'.over (a x)).over g) D := by
    have bl : ByList (h'.over (a x)) := b x x.property
    obtain ⟨I, fg, sub, e⟩ := bl.ideal
    rw [← e]
    obtain ⟨_, _, _, hg, hs, -⟩ := ideal_model (t := t.over (a x)) (ca x).domain.charted
      (hnorm.etale (ca x).etale) fg (Set.compl_subset_compl.mpr sub)
    exact ⟨_, _, hg, _, hs⟩
  choose V g mg sg using localModel
  obtain ⟨Y, f, mf⟩ := patchModel hx vr.regular c (fun x => ca x) mg sg
  have p : Polarized (n • h.over f + m • scalar (t.over f)) f := mf.polarized
  exact ⟨Y, f, mf.charted, mf.normal, mf.proper, mf.iso, mf.dense, p.unshift hn⟩

end VHeight
end OAI.NumberTheory.Langlands.AG
