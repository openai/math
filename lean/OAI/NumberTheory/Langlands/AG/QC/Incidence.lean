module

public import OAI.NumberTheory.Langlands.AG.QC.SplitIncl.Split
public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.Dense

/-!
# Reduced tests cut by a factorization condition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

structure QC.Incidence (pass : ∀ {A : CommAlgCat.{0} k}, X A → Prop) where
  set : Set X.Pt
  closed : IsClosed set
  le {A : CommAlgCat.{0} k} (x : X A) : pass x → ∀ p, point x p ∈ set
  iff {A : CommAlgCat.{0} k} [IsReduced A.carrier] (x : X A) : (∀ p, point x p ∈ set) → pass x
  detect {Y : Space k} (g : Y ⟶ X) : Reduced Y → (∀ p, ptMap g p ∈ set) →
    ∀ {A : CommAlgCat.{0} k} (y : Y A), pass (g.app y)

namespace QC

variable {M N P : QC X}

private lemma cut (hn : N.IsBundle) (s : N.Sec) (pass : ∀ {A : CommAlgCat.{0} k}, X A → Prop)
    (h : ∀ {A : CommAlgCat.{0} k} (x : X A), s.eval x = 0 ↔ pass x) :
    Nonempty (Incidence pass) :=
  ⟨⟨s.zeroSet,s.isClosed_zeroSet hn,
    fun x hx => s.mem_zeroSet ((h x).mpr hx),
    fun x hx => (h x).mp (s.eval_zero_of_fiber hn x hx),
    fun g hr hg _ y => (h _).mp (by
      change (s.pull g).eval y = _
      rw [Sec.zero_of_dense_zero (s.pull g) (hn.pull g) hr
        (by rw [Sec.zeroSet_pull]; exact dense_univ.mono fun p _ => hg p)]
      rfl)⟩⟩

lemma SplitIncl.incidence_sec {f : M ⟶ N} (hf : SplitIncl f)
    (hn : N.IsBundle) (s : N.Sec) :
    Nonempty (Incidence (fun x => ∃ u, f.app x u = s.eval x)) := by
  obtain ⟨Q,q,hq,e⟩ := hf.quotient hn
  exact cut hq (s.map q) _ fun x => (e x).exact _

private def arrSec {M : Bund X} (f : M.obj ⟶ N) : (homObj M N).Sec where
  eval x := f.appL x
  naturality {_ _ x _} φ h := (M.obj.isBC φ h).ext fun v =>
    ((M.obj.isBC φ h).mapHom_apply (N.mapL φ h) (f.appL x) v).trans
      (f.naturality φ h v).symm

lemma SplitIncl.incidence {f : M ⟶ N} (hf : SplitIncl f)
    (hn : N.IsBundle) (hp : P.IsBundle) (g : P ⟶ N) :
    Nonempty (Incidence (fun x => ∀ v, ∃ u, f.app x u = g.app x v)) := by
  obtain ⟨Q,q,hq,e⟩ := hf.quotient hn
  let D : Bund X := ⟨P,hp⟩
  apply cut (hq.homObj D) (arrSec (M := D) (g ≫ q))
  intro A x
  exact ⟨fun h v => ((e x).exact _).mp (congrFun (congrArg happ h) v),
    fun h => happ_ext (fun v => ((e x).exact _).mpr (h v))⟩

end OAI.NumberTheory.Langlands.AG.QC
