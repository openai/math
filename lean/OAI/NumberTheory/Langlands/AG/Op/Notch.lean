module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Op.Poincare
import OAI.NumberTheory.Langlands.AG.Op.Pad

/-! Notching (restricting to a flat piece) an operation. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X Y Z U V : Space k} {f : Y ⟶ X} {g : Z ⟶ Y}
  {u : U ⟶ Y} {v : V ⟶ Z} {j : U ⟶ X} {p : V ⟶ U} {d : ℕ}

def notch (a : Op f) (u : U ⟶ Y) (e : u ≫ f = j) : Op j :=
  a.thenAs (flatOp u) e

variable [FlatBasic k]
  (a : Op f) (b : Op g)

lemma thenAs_notch {i : Z ⟶ X} {h : V ⟶ Y} {r : V ⟶ X}
    (hf : BRep f) (hg : BRep g) (hv : BFlat v d)
    (k : g ≫ f = i) (e : v ≫ i = r) (w : v ≫ g = h) (q : h ≫ f = r) :
    (a.thenAs b k).notch v e = a.thenAs (b.notch v w) q :=
  assoc _ _ _ hf hg hv.rep k e w q

lemma move_notch {i : Z ⟶ X} {r : V ⟶ X}
    (hf : BRep f) (hg : BRep g) (hu : BFlat u d)
    (s : IsPullback v p g u)
    (k : g ≫ f = i) (e : v ≫ i = r) (w : u ≫ f = j) (q : p ≫ j = r) :
    (a.thenAs b k).notch v e = (a.notch u w).thenAs (b.base s) q := by
  subst i j
  unfold notch
  rw [slide _ _ _ hf hg hu.rep s _ rfl ((Category.assoc ..).trans e), flatOp_base hu]
  exact assoc _ _ _ hf hg (hu.base s.flip).rep _ _ _ _

lemma post_notch {i : Z ⟶ X} (c : Op i) {r : V ⟶ X}
    (hf : BRep f) (hg : BProper g) (hu : BFlat u d)
    (s : IsPullback v p g u)
    (k : g ≫ f = i) (w : u ≫ f = j) (e : v ≫ i = r) (q : p ≫ j = r) :
    (c.post g k).notch u w = (c.notch v e).post p q := by
  unfold notch
  rw [post_thenAs _ _ hg hf hu.rep s.flip k w e q,flatOp_base hu]

lemma post_notch_self (c : Op j) [Mono u]
    (hf : BRep f) (hu : BProper u) (h : BFlat u d) (w : u ≫ f = j) :
    (c.post u w).notch u w = c := by
  subst j
  have hj := h.rep.comp hf
  rw [post_notch _ hf hu h (.of_horiz_isIso_mono ⟨rfl⟩) _ _ (Category.id_comp _) (Category.id_comp _),
      post_id _ hj,notch,flatOp_id,thenAs_unit _ hj]

lemma poincare_notch {L : Space k} {o : X ⟶ L} {p : Z ⟶ X}
    {θ : Op o} {β : Op (prod.lift g (p ≫ o))}
    {i n : ℤ} (h : θ.Strong i) (b : β.Calibrated n) (y : BRep Y.toPt)
    {q : V ⟶ U} (s : IsPullback v q g u)
    (hu : BFlat u d)
    (x z : Op Y.toPt) (e : x.notch u rfl = z.notch u rfl) :
    (poincare θ β x).notch v rfl = (poincare θ β z).notch v rfl := by
  have r := poincare_rep h b y
  have l : IsPullback prod.fst (prod.map u (𝟙 L)) u prod.fst :=
    .of_bot (prod.isPullback ..) rfl (prod.isPullback ..)
  let w := prod.lift q (v ≫ p ≫ o)
  have k : IsPullback v w (prod.lift g (p ≫ o)) (prod.map u (𝟙 L)) :=
    .of_bot s (prod.hom_ext s.w rfl) l.flip
  apply h.cancel ((hu.base s.flip).rep.comp r) (Category.assoc ..)
  have a (z : Op Y.toPt) :
      (z.notch u rfl).base (prod.isPullback U L) =
        (z.base (prod.isPullback Y L)).notch (prod.map u (𝟙 _)) rfl := by
    unfold notch
    erw [thenAs_base _ _ y hu.rep (prod.isPullback ..) l rfl,flatOp_base hu]
  simp only [← thenAs_notch _ _ h.rep r (hu.base s.flip) rfl rfl rfl (Category.assoc ..),
    poincare_rule h b y]
  erw [move_notch _ _ (y.base (prod.isPullback Y L)) b.rep (hu.base l) k rfl rfl rfl rfl,
       move_notch _ _ (y.base (prod.isPullback Y L)) b.rep (hu.base l) k
      rfl rfl rfl rfl]
  erw [← a,← a, e]

end OAI.NumberTheory.Langlands.AG.Op

