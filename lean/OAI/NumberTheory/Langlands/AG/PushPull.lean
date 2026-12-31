module

public import OAI.NumberTheory.Langlands.AG.ChargeWork
public import OAI.NumberTheory.Langlands.AG.EO.Leads

/-!
# Pull with support inclusion
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)]
variable {s u v : Set X.Pt} {t : Set Y.Pt} {w : Set Z.Pt}

namespace SupOp

variable [BMLaws (Space k)] [CycleAPI k]


lemma enlarge_self (hs : IsClosed s) (x : SupOp s) :
    enlarge Set.Subset.rfl x = x :=
  Op.post_id _ (proper hs).rep

lemma enlarge_enlarge (hs : IsClosed s) (hu : IsClosed u) (hv : IsClosed v)
    (h : s ⊆ u) (k : u ⊆ v) (x : SupOp s) :
    enlarge k (enlarge h x) = enlarge (h.trans k) x :=
  Op.post_post _ (proper_sub hs h) (proper_sub hu k) (proper hv).rep
    (sub_incl h) (sub_incl k) (by rw [Category.assoc,sub_incl,sub_incl])

end SupOp

namespace EO

variable {G : GD X} {H : GD Y} {I : GD Z}
variable {f f' : Y ⟶ X} {g : Z ⟶ Y}

/-- Pull with support enlargement. -/
def pullLE (a : GD.Map H G f) (h : ptMap f ⁻¹' s ⊆ t) :
    EO G s →ₗ[ℚ] EO H t :=
  (enlarge h).comp (pull a rfl)

lemma pullLE_apply (a : GD.Map H G f) (h : ptMap f ⁻¹' s ⊆ t) (x) :
    pullLE a h x = enlarge h (pull a rfl x) := rfl

lemma pullLE_via (a : GD.Map H G f) {t'} (e : ptMap f ⁻¹' s = t') (h : t' ⊆ t) (x) :
    pullLE a (e.subset.trans h) x = enlarge h (pull a e x) := by subst t'; rfl

lemma pullLE_eq (hs : Support G s)
    {a : GD.Map H G f} {a' : GD.Map H G f'} (e : GD.Transform a a')
    (h : ptMap f ⁻¹' s ⊆ t) (h' : ptMap f' ⁻¹' s ⊆ t) :
    pullLE a h = pullLE a' h' := by
  have r : ptMap f ⁻¹' s = ptMap f' ⁻¹' s := by
    ext y
    let z := e.obj
    rw [show f = z ≫ G.src by ext; exact (e.edge _).src.symm,
      show f' = z ≫ G.tgt by ext; exact (e.edge _).tgt.symm,
      Set.mem_preimage,Set.mem_preimage,ptMap_comp,ptMap_comp]
    exact hs.stable _
  ext1 x
  rw [pullLE_via a r h',pullLE_apply,pull_eq e _ rfl]

variable [BMLaws (Space k)] [CycleAPI k]

lemma enlarge_self (hs : Support G s) (x : EO G s) :
    enlarge Set.Subset.rfl x = x :=
  ext' fun _ _ e => by rw [act_enlarge hs hs _ _ e,SupOp.enlarge_self (e.closed hs.closed)]

lemma enlarge_enlarge (hs : Support G s) (hu : Support G u) (hv : Support G v)
    (h : s ⊆ u) (k : u ⊆ v) (x : EO G s) :
    enlarge k (enlarge h x) = enlarge (h.trans k) x := by
  refine ext' fun P _ e => ?_
  have d := P.cut hs.stable
  have c := P.cut hu.stable
  rw [act_enlarge hu hv _ _ c, act_enlarge hs hu _ _ d, act_enlarge hs hv _ _ d,
    SupOp.enlarge_enlarge (d.closed hs.closed) (c.closed hu.closed) (e.closed hv.closed)]

lemma pullLE_of_eq (hs : Support G s) (a : GD.Map H G f) (e : ptMap f ⁻¹' s = t) (x) :
    pullLE a e.subset x = pull a e x := by
  rw [pullLE_via a e .rfl, enlarge_self (hs.pull a e)]

lemma pullLE_trans (hs : Support G s) (ht : Support H t) (hw : Support I w)
    (b : GD.Map I H g) (a : GD.Map H G f)
    (eb : ptMap g ⁻¹' t ⊆ w) (ea : ptMap f ⁻¹' s ⊆ t)
    (e : ptMap (g ≫ f) ⁻¹' s ⊆ w) (x) :
    pullLE (b.trans a) e x = pullLE b eb (pullLE a ea x) := by
  have r : ptMap (g ≫ f) ⁻¹' s = ptMap g ⁻¹' ptMap f ⁻¹' s := by
    ext; simp only [Set.mem_preimage,ptMap_comp]
  rw [pullLE_via _ r ((Set.preimage_mono ea).trans eb),pullLE_apply,pullLE_apply,
    pull_trans _ _ rfl rfl,pull_enlarge (hs.preimage a) ht _ _ rfl rfl (Set.preimage_mono ea),
    enlarge_enlarge ((hs.preimage a).preimage b) (ht.preimage b) hw]

lemma pullLE_refl (hs : Support G s) (h : ptMap (𝟙 X) ⁻¹' s ⊆ s) (x : EO G s) :
    pullLE G.refl h x = x := by
  rw [pullLE_of_eq hs _ (locus.identity s), pull_refl]

lemma pullLE_charge [ChowCharge k] [ChargeAPI k] [WK.StackAPI k]
    (hs : Support G s) (ht : Support H t)
    (a : GD.Map H G f) (h : ptMap f ⁻¹' s ⊆ t) (x : WK s G.steps) :
    pullLE a h (charge x) = charge (WK.pullG a h x) := by
  rw [pullLE_apply,pull_charge hs.closed,← charge_enlarge (hs.preimage a) ht]
  congr 1
  induction x using WK.inductionOn <;> simp [*]

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma part_pullLE (hs : Support G s) (ht : Support H t)
    (a : GD.Map H G f) (h : ptMap f ⁻¹' s ⊆ t) (i : ℤ) (x : EO G s) :
    part i (pullLE a h x) = pullLE a h (part i x) := by
  rw [pullLE_apply,pullLE_apply,pull_part a hs.closed,enlarge_part (hs.preimage a) ht]

lemma Leads.pullLE {x y : EO G s} {i} (hx : Leads x i y)
    (hs : Support G s) (ht : Support H t)
    (a : GD.Map H G f) (h : ptMap f ⁻¹' s ⊆ t) :
    Leads (pullLE a h x) i (pullLE a h y) :=
  (hx.pull hs.closed a rfl).enlarge (hs.preimage a) ht h

end EO
end OAI.NumberTheory.Langlands.AG
