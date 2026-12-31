module

public import OAI.NumberTheory.Langlands.AG.Orbit.Compare
public import OAI.NumberTheory.Langlands.AG.EO.Focus
public import OAI.NumberTheory.Langlands.AG.QCTest
public import OAI.NumberTheory.Langlands.AG.ZarCover
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Op.Rebase

/-!
# Detecting EO classes via perfected profiles
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Langlands

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

open EO

variable {S T X : Space k}

/-- Adapted from `../GD/Cart.lean`, `GD.Map.Cart.factor`. -/
lemma factor {H : GD X} {I : GD T} {f : X ⟶ B} {F : H.Map G f}
    (c : F.Cart) (d : Displays p f) [IsPerfect p T] [IsPerfect p I.arr]
    {u : T ⟶ B} (U : I.Map G u) :
    ∃ (v : T ⟶ X) (V : I.Map H v), v ≫ f = u ∧ V.arr ≫ F.arr = U.arr := by
  obtain ⟨v, e⟩ := (d.hom _).2 u
  subst u
  have ew : U.arr ≫ G.src = (I.src ≫ v) ≫ f := by rw [Category.assoc, U.square_src]
  let w := c.sq.lift _ _ ew
  have wf {A} (a : I.arr A) : F.arr.app (w.app a) = U.arr.app a :=
    congrArg (·.app a) (c.sq.lift_fst _ _ ew)
  have ws {A} (a : I.arr A) : H.src.app (w.app a) = v.app (I.src.app a) :=
    congrArg (·.app a) (c.sq.lift_snd _ _ ew)
  have wt : w ≫ H.tgt = I.tgt ≫ v := by
    apply (d.hom _).1
    ext A a
    change f.app (H.tgt.app _) = _
    rw [← F.tgt, wf, U.tgt]
    rfl
  refine ⟨v, ⟨w, ws, fun a => congrArg (·.app a) wt, ?_⟩, rfl, c.sq.lift_fst _ _ ew⟩
  intro A a b e'
  exact c.sq.app_ext
    (by rw [wf, U.comp, F.comp]; exact G.comp_congr (wf _).symm (wf _).symm)
    (by rw [ws, GD.src_comp, GD.src_comp, ws])

lemma zar [PerfectLocal p T] {f : X ⟶ T} (hf : ZarSurj f) :
    ZarSurj (perfection.proj p X ≫ f) := by
  have g : PerfectZarSurj p (perfection.proj p X) := by
    intro A _ x
    obtain ⟨y, rfl⟩ := (PerfectEquiv.proj p X A).2 x
    exact ZLocal.of_forall fun φ => ⟨_, (perfection.proj p X).naturality φ y⟩
  intro A x
  refine (PerfectLocal.locally p x).bind ?_
  rintro R φ ⟨D,_,y,ψ,e⟩
  refine (ZLocal.base (g.comp (hf.perfectZarSurj p) y) ψ).mono ?_
  intro W ρ
  rw [T.map_comp, e, T.map_comp]
  exact id

variable [ChowBM k] [Biv (Space k)] [ChowModelAPI k]
variable {s : Set B.Pt}

omit [ChowModelAPI k] in
lemma refine_zero {α : EO G s} (Q : Profile G T) [PerfectLocal p T] {v}
    (c : Q.Cut s v)
    (h : ∀ R : Profile G T, IsPerfect p R.U → ∀ l : R.Cut s v, R.act l α = 0) :
    Q.act c α = 0 := by
  let i := perfection.proj p Q.U
  have e : i ≫ Q.cover = (i ≫ Q.cover) ≫ 𝟙 _ := rfl
  let R : Profile G T :=
    ⟨_, _, zar p Q.surj, _, (GD.pairMap e).trans Q.map⟩
  have o : R.Over Q (𝟙 _) := ⟨i, e, ⟨.ofEq rfl rfl⟩⟩
  have d : R.Cut s v := by
    change ptMap (i ≫ Q.cover) ⁻¹' _ = ptMap (i ≫ Q.f) ⁻¹' _
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, ptMap_comp, ptMap_comp, c.iff]
  rw [← o.eq d c, h R (inferInstanceAs (IsPerfect p (Q.U.perfection p))) d]

lemma eo_zero {α : EO G s}
    (h : ∀ (T : Space k) [QP T] (Q : Profile G (T.perfection p)),
      IsPerfect p Q.U → ∀ v (c : Q.Cut s v), Q.act c α = 0) :
    α = 0 := by
  apply EO.ext'
  intro S P v c
  rw [map_zero]
  apply Op.ext_perf p
  intro T U _ f _ _ sq x
  have e := refine_zero p (α := α) (P.base f) (c.base f) (fun Q d => h T Q d _)
  rw [← (P.over_base f).act (c.base f) c rfl] at e
  change (P.act c α).base (EO.change f rfl) = 0 at e
  apply_fun Op.rebase sq (EO.change f rfl) (Category.id_comp f) at e
  rw [Op.rebase_base, map_zero] at e
  rw [← Op.base_eval, e, Op.eval, Op.zero_act, Op.zero_act]

lemma pull_injective {H : GD X} {f : X ⟶ B} {F : H.Map G f}
    (cart : F.Cart) (d : Displays p f)
    {t} (e : ptMap f ⁻¹' s = t) :
    Function.Injective (pull F e) := by
  subst t
  refine (injective_iff_map_eq_zero _).mpr fun α h => eo_zero p ?_
  intro T _ P hp v c
  have : IsPerfect p (GD.pair P.cover).arr :=
    (pb.isPullback P.cover P.cover).isPerfect p
  obtain ⟨g, V, e, r⟩ := factor p cart d P.map
  let Q : Profile H _ := ⟨_,_,P.surj,g,V⟩
  have cq : Q.Cut (ptMap f ⁻¹' s) v := by
    change ptMap P.cover ⁻¹' _ = ptMap g ⁻¹' _
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← ptMap_comp, e, c.iff]
  have o : (Q.post F).Over P (𝟙 _) := ⟨𝟙 _,rfl,⟨.ofEq e r⟩⟩
  rw [← o.eq (cq.post F rfl) c, ← Profile.act_pull cq F rfl, h, map_zero]

end Orbit
end OAI.NumberTheory.Langlands.AG
