module

public import OAI.NumberTheory.Langlands.AG.SupOp
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.Expansion
import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

/-!
# Operations with support: forgetting support and Euler operations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.SupOp

open Space _root_.CategoryTheory locus

variable {k : Type} [Field k] {X Y : Space k}
  {s t : Set X.Pt}
variable [ChowBM k] [Biv (Space k)]

def ink (x : SupOp s) : A X := x.post (incl s) (Category.comp_id _)

section

variable [BMLaws (Space k)] [CycleAPI k] (cs : IsClosed s)
include cs

lemma ink_scale (a : A X) (x : SupOp s) : ink (Op.scale a x) = a * ink x := by
  rw [mul_comm]
  exact (a.thenAs_post x (.iso _) (proper cs) (.iso _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)).symm

variable (f : Y ⟶ X) {s'} (e : ptMap f ⁻¹' s = s')

lemma pull_ink (x : SupOp s) : A.pull f (ink x) = ink (pull f e x) :=
  x.post_base (proper cs) (.iso _) (.id_vert f) (EO.change _ e) _ _

lemma pull_scale (a : A X) (x : SupOp s) :
    pull f e (Op.scale a x) = Op.scale (A.pull f a) (pull f e x) :=
  a.thenAs_base x (.iso _) (proper cs).rep (.id_vert f) (EO.change _ e) _ _

lemma pull_ink_lift (x : SupOp s) {g : Y ⟶ locus s}
    (sq : IsPullback g (𝟙 _) (incl s) f) :
    A.pull f (ink x) = x.base sq :=
  (x.post_base (proper cs) (.iso _) (.id_vert f) sq (Category.id_comp _) sq).trans
    (Op.post_id _ (.iso _))

end

variable [Orientation k] {G : GD X} {H : GD Y}

/-- Euler operation of a stamp (to be used only with s containing the support). -/
def traceInk (d : EStamp G) (s : Set X.Pt) : SupOp s :=
  eulerOn d.stamp.sec s

lemma traceInk_same [EulerOnAPI k] (cs : IsClosed s)
    {d d' : EStamp G} (h : d.Same d') :
    traceInk d s = traceInk d' s := by
  obtain ⟨i,e⟩ := h
  let j := QC.dualIso d'.stamp.L.bund d.stamp.L.bund ((EQC.forget _).mapIso i.symm)
  have eq : d'.stamp.sec.map j.hom = d.stamp.sec := by
    apply QC.Sec.ext
    intro A x
    exact congrArg (fun u : d.L.sheaf ⟶ _ => u.hom.appL x) e
  unfold traceInk
  rw [← eq]
  exact EulerOnAPI.eulerOn_iso j d'.stamp.L.dual.isLine _ cs

omit [ChowBM k] [Biv (Space k)] [Orientation k] in
private lemma ze (d : EStamp G) : d.stamp.sec.zeroSet = d.supp := by
  rw [QC.Sec.zeroSet_eq, d.stamp.nonvanishing_sec]
  rfl

variable [FlatAPI k] [TotalChowAPI k]

lemma traceInk_degree (d : EStamp G) (s) : (traceInk d s).HasDegree 1 :=
  eulerOn_degree d.stamp.L.dual.isLine _ _

variable [CycleAPI k]

lemma traceInk_pull (cs : IsClosed s) {d : EStamp G} (ds : d.supp ⊆ s)
    {f : Y ⟶ X} (F : H.Map G f) {s'} (e : ptMap f ⁻¹' s = s') :
    pull f e (traceInk d s) = traceInk (d.pull F) s' := by
  subst s'
  exact eulerOn_base d.stamp.L.dual.isLine _ _ cs (by rwa [ze])

lemma traceInk_enlarge (cs : IsClosed s) (ct : IsClosed t)
    {d : EStamp G} (ds : d.supp ⊆ s) (h : s ⊆ t) :
    enlarge h (traceInk d s) = traceInk d t :=
  eulerOn_sub d.stamp.L.dual.isLine _ cs ct (by rwa [ze]) h

end OAI.NumberTheory.Langlands.AG.SupOp
