module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodProbe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.CategoryTheory.Langlands.TensorTransfer.ProbePromote
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-! # GoodModelAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S : Arith} {p : Passage U R S}
  {h : GoodClosed U R} {k : UIClosed U R}


private theorem WeakShort.tensor_right {A B C : S.C} {u : Mor A B} {v : Mor B C}
    (W : S.C) (h : ShortExactA u v) : WeakShort ((tRight W).map u) ((tRight W).map v) := by
  obtain ⟨he,hv⟩ := S.rightExact_right W h.exact h.epic
  refine ⟨?_,he,hv⟩
  let a := S.ηT.mul A W
  let b := S.ηT.mul B W
  have hq : (tRight (S.η W)).map (S.η.map u) ≫ₐ b.hom = a.hom ≫ₐ S.η.map ((tRight W).map u) := by
    have k := S.ηT.monoidal.mul_nat u (aid W)
    rw [AF.map_aid] at k
    exact k
  rw [← a.inv_hom_seq (S.η.map ((tRight W).map u)), ← hq]
  exact a.inv_monic.seq (((tRight_exact _).map_monic (S.exact.map_monic h.monic)).seq b.hom_monic)


namespace GoodSeq

variable [∀ i, Coherent (R i)]
  {D : Ac} [Abel D] {G : AF (GoodSeq h) D}

private theorem RightExact.right (hG : RightExact G) (X : GoodSeq h) :
    RightExact ((tRight X).seq G) where
  congr {_ _ v v'} he := hG.congr (v := (tRight X).map v) (v' := (tRight X).map v')
    (he.mono fun i hi => congrArg (tRight (X.1 i)).map hi)
  ses {_ _ _ v w} he := hG.weak (v := (tRight X).map v) (w := (tRight X).map w)
    (he.mono fun i hi => WeakShort.tensor_right (X.1 i) hi)

private theorem extendsNaturals :
    (inclusion h k).ExtendsNaturals (RightExact (D := D)) where
  ext _ _ hf _ α β eq := by
    apply AT.ext
    intro X
    refine (hf.probed k).jointly fun p => ?_
    rw [α.natural, β.natural, eq]
  lift _ _ hf _ := (hf.probed k).lift

private theorem promote [Tensor D] [TensorRightExact D]
    (hG : RightExact G) (F : TFun (UISeq k) D)
    (e : AI F.toAF ((inclusion h k).seq G)) :
    ∃ m : G.Monoidal, Nonempty (TI F ((h.ofBundle k).seq m.promote)) := by
  have covers (X : GoodSeq h) : ∃ x, ∃ p : Mor (inclusion h k x) X, (G.map p).Epic := by
    obtain ⟨_,_,f,g,hp⟩ := exists_presentation k X
    exact ⟨_,g,(hG.ses (v := (inclusion h k).map f) hp).2⟩
  obtain ⟨m,a,-⟩ := TensorTransfer.promote (h.ofBundle k) F e.symm extendsNaturals covers
    (fun _ => hG.seq (tLeft_rightExact _)) (fun _ => hG.seq (tRight_rightExact _))
    hG.left hG.right
  exact ⟨m, ⟨a.symm⟩⟩

end GoodSeq


open GoodSeq

namespace Passage

private abbrev source (p : Passage U R S) := p.bundleT.seq S.objT

private theorem source_map {A B : UISeq p.closed} (f : Mor A B) :
    p.source.map f =
      (p.bridge (UISeq.ui A)).mor (p.bridge (UISeq.ui B)) (UISeq.coord f) := by
  have e : f = UISeq.mor A B (UISeq.coord f) := by
    change p.closed.sub.incl.map f = p.closed.sub.incl.map _
    exact Mor.pi_ext fun _ => rfl
  change _ = aid _ ≫ₐ p.source.map (UISeq.mor A B (UISeq.coord f)) ≫ₐ aid _
  rw [Mor.aid_seq, Mor.seq_aid, ← e]

private theorem exact_ui (p : Passage U R S) : UISeq.Exact p.source.toAF where
  congr {A B} _ _ hh := by
    rw [source_map, source_map]
    exact (p.bridge (UISeq.ui A)).mor_congr (p.bridge (UISeq.ui B)) hh
  ses {A B C} _ _ hh := by
    rw [source_map, source_map]
    have he := (p.bridge (UISeq.ui A)).mor_short (p.bridge (UISeq.ui B)) (p.bridge (UISeq.ui C)) hh
    exact ⟨he.exact, he.epic⟩
  mono {A B} _ hh := by
    rw [source_map]
    exact (p.bridge (UISeq.ui A)).mor_monic (p.bridge (UISeq.ui B)) hh


private theorem lan_tendsto
    (L : (inclusion h p.closed).ProbeLan p.source.toAF)
    (d : ∀ T : Arith, T.C → ℝ)
    (ex : ∀ {T : Arith} {X Y Z : T.C} {f : Mor X Y} {g : Mor Y Z},
      ShortExactA f g → d T Y = d T X + d T Z)
    (ht : ∀ A, Tendsto (fun i => d (R i) (UISeq.bd A i).obj) U.f (𝓝 (d S (p.source A))))
    (X : GoodSeq h) :
    Tendsto (fun i => d (R i) (X.1 i)) U.f (𝓝 (d S (L.ext X))) := by
  have := p.coherent_src
  obtain ⟨A,B,_,_,hp⟩ := exists_presentation p.closed X
  have he := ex (lan_short L p.exact_ui hp)
  rw [← sub_eq_iff_eq_add'.mpr he]
  exact ((ht B).sub (ht A)).congr' (hp.mono fun _ hi => sub_eq_iff_eq_add'.mpr (ex hi))

private theorem exists_model (p : Passage U R S) : Nonempty (GoodModel p) := by
  have := p.coherent_src
  obtain ⟨L⟩ := exists_lan (h := p.goodClosed) p.exact_ui.toRightExact
  have he := lan_exact L p.exact_ui
  obtain ⟨m,⟨a⟩⟩ := promote he.right p.source (L.iso inclusion_full inclusion_faithful)
  refine ⟨⟨_,m.promote,a,lan_tendsto L deg (@Arith.deg_exact) (fun A => (p.bridge (UISeq.ui A)).tendsto_deg),
    lan_tendsto L Arith.rk (rk_exact _) ?_, he.congr,he.mono,he.ses⟩⟩
  intro A
  have t := (p.bridge (UISeq.ui A)).tendsto_rank
  simp only [Bundle.rank_eq_rk] at t
  exact t

end Passage


public theorem GoodModelAPI.proved : GoodModelAPI where
  stable p := by
    have := p.coherent_src
    exact goodStable _ _
  model := Passage.exists_model

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
