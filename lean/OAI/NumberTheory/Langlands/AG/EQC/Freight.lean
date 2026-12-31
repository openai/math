module

public import OAI.NumberTheory.Langlands.AG.Wind
public import OAI.NumberTheory.Langlands.AG.EQC.Quire
public import OAI.NumberTheory.Langlands.AG.EQC.BudgetStep
public import OAI.NumberTheory.Langlands.AG.PennonPass.Pass
import OAI.NumberTheory.Langlands.AG.EQC.Funds.BudgetCampus
import OAI.NumberTheory.Langlands.AG.Shadow
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-!
# Budgeting line claims by vector freight
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace EQC
open EPicR

variable {G : GD X} {M : Bund G} {N : EQC G} {L : ELine G}

private lemma transpose_ferry (f : L.sheaf ⟶ homObj M N) (x : X A)
    (h : f.hom.appL x ≠ 0) :
    ∃ g : M.obj ⟶ N.tensor L.dual.sheaf, g.hom.appL x ≠ 0 := by
  let i := tensorComm N L.dual.sheaf ≪≫ dualTensorIso L.bund N
  let g := curry L.bund ((tensorComm _ _).hom ≫ uncurry f)
  refine ⟨g ≫ i.inv,fun z => h (LinearMap.ext fun v => QC.happ_ext fun u => ?_)⟩
  have e : g.hom.app x u = 0 := by
    rw [show g = (g ≫ i.inv) ≫ i.hom by rw [Category.assoc,i.inv_hom_id,Category.comp_id] ]
    exact (congrArg (i.hom.hom.app x) (DFunLike.congr_fun z u)).trans (QC.Hom.app_zero ..)
  exact congrArg (QC.happ · v) e

private lemma freight_unit (f : L.sheaf ⟶ unit G)
    {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K))
    (h : f.hom.appL x ≠ 0) :
    cls L.dual ∈ G.weakAt (point x ⊥) := by
  let s : EStamp G := ⟨L,f⟩
  exact G.weakAt_of_section L.dual s.ticket (fun _ _ _ _ => s.ticket_act)
    ((s.ticket.nonvanishing_field x).mpr h)


variable {ι : Type} [Finite ι] (W : ι → Bund G) (V : ι → EQC G)

abbrev freight := (quire fun i => homObj (W i) (V i)).withOne

private def lastPort : freight W V ⟶ unit G := ⟨QC.snd _ _,fun _ _ => rfl⟩
private def loadPort (i : ι) : freight W V ⟶ homObj (W i) (V i) :=
  ⟨QC.fst _ _ ≫ QC.sumProj _ i, fun _ _ => rfl⟩

private lemma loaded (f : L.sheaf ⟶ freight W V) (hf : QC.SplitIncl f.hom)
    {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)) :
    (f ≫ lastPort W V).hom.appL x ≠ 0 ∨ ∃ i, (f ≫ loadPort W V i).hom.appL x ≠ 0 := by
  by_contra! h
  have s (v) : f.hom.app x v = 0 :=
    Prod.ext (funext fun i => DFunLike.congr_fun (h.2 i) v) (DFunLike.congr_fun h.1 v)
  have : Subsingleton (L.sheaf.val.obj x) := ⟨fun _ _ => (hf x).injective ((s _).trans (s _).symm)⟩
  have h : Module.finrank K (L.sheaf.val.obj x) = 1 :=
    HasRank.finrank (L.val.isLine x)
  exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans h)


private lemma pull_homObj {H : GD Y} {f} (α : H.Map G f) (M : Bund G) (N : EQC G) :
    (EQC.pull α).obj (homObj M N) = homObj (M.pull α) ((EQC.pull α).obj N) := rfl

lemma pull_freight {H : GD Y} {f} (α : H.Map G f) :
    (EQC.pull α).obj (freight W V) =
      freight (fun i => (W i).pull α) (fun i => (EQC.pull α).obj (V i)) := by
  change withOne (quire fun i => (EQC.pull α).obj (homObj (W i) (V i))) = _
  exact congrArg (fun L => withOne (quire L)) (funext (fun i => pull_homObj α (W i) (V i)))

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [ChartedAPI k] [ProperDescent k] [BudgetGraphAPI k p]

lemma freight_paid (hy : Charted X) (ha : Charted G.arr)
    (f : L.dual.sheaf ⟶ freight W V) (hf : QC.SplitIncl f.hom)
    {a : EPicR G} (w : a ∈ G.weak)
    (h : ∀ i, (W i).obj.Funds p a (1/2))
    (j : ∀ i, (V i).Funds p a (1/2)) :
    a + (1/4 : ℝ) • cls L ∈ G.weak := by
  rw [show cls L = cls L.dual.dual by simp [cls]]
  apply GD.mem_weak_iff.mpr
  intro y
  obtain ⟨_,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect p y
  rcases loaded W V f hf x with hn|⟨i,hi⟩
  · exact add_mem (GD.mem_weak_iff.mp w _) ((G.weakAt _).smul_mem (by norm_num) (freight_unit _ x hn))
  obtain ⟨g,hg⟩ := transpose_ferry _ x hi
  have s := (h i).slope' (j i) hy ha (by norm_num) g hg
  rw [show a + (1/4 : ℝ) • _ = (1/2 : ℝ) • (a + a + (1/2 : ℝ) • cls L.dual.dual) by module]
  exact (G.weakAt _).smul_mem (by norm_num) s


lemma freight_pass {H : GD Y} {f} (α : H.Map G f)
    (hy : Charted Y) (ha : Charted H.arr) {l : ELine H}
    (q : PennonPass (freight W V) α l)
    {a : EPicR G} (w : a ∈ G.weak)
    (h : ∀ i, (W i).obj.Funds p a (1/2))
    (j : ∀ i, (V i).Funds p a (1/2)) :
    EPicR.pull α a + (1/4 : ℝ) • cls l ∈ H.weak := by
  have t : ∃ g : l.dual.sheaf ⟶ (EQC.pull α).obj (freight W V), QC.SplitIncl g.hom :=
    ⟨q.v,q.split⟩
  rw [pull_freight] at t
  obtain ⟨g,r⟩ := t
  exact freight_paid _ _ p hy ha g r (GD.weak_pull α w)
    (fun i => (h i).pull α) (fun i => (j i).pull α)

end OAI.NumberTheory.Langlands.AG.EQC
