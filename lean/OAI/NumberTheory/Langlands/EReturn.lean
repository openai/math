module

public import OAI.NumberTheory.Langlands.PortCalc
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.ETFun.Retracts.ERetractsStage
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LawObservations

/-!
# Externality via a measured return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

open Filter Topology Law

variable {I : Type} {l : Filter I} {A B : Ac.{0}} [Tensor A] [Tensor B]

namespace ETFun.Frame
variable {G : ETFun l B A} {X Y : B} {X' Y' : I → A} {x : G.Frame X X'} {y : G.Frame Y Y'}

theorem finiteSum {ι : Type} (s : Finset ι) {f : ι → Mor X Y}
    {f' : ι → ∀ i, Mor (X' i) (Y' i)}
    (h : ∀ j, x.Link y (f j) (f' j)) :
    x.Link y (∑ j ∈ s, f j) (fun i => ∑ j ∈ s, f' j i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using x.zero y
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end ETFun.Frame

variable [Abel A] [Abel B] [Measured A] [Measured B]

namespace EMeasuredRetract

open CategoryTheory.Langlands

variable {j : TFun A B} (r : EMeasuredRetract l j)

theorem rank_map {X Y : B} (f : Mor X Y) :
    ∀ᶠ i in l, (len A).rk (r.g.map f i) = (len B).rk f := by
  filter_upwards [r.exact f.short_factor, r.exact f.range.short,
      r.length f.range.obj, r.g.map_seq f.factor f.range.incl] with i he hm hl k
  rw [f.factor_incl] at k
  rw [k,Length.rk_seq_monic _ _ hm.monic, Length.rk_epic _ he.epic,hl]
  rfl

theorem rank_frame {X Y : B} {f : Mor X Y} {X' Y' : I → A}
    {x : r.g.Frame X X'} {y : r.g.Frame Y Y'} {f'}
    (h : x.Link y f f') :
    ∀ᶠ i in l, (len A).rk (f' i) = (len B).rk f := by
  filter_upwards [h,x.iso,y.iso,r.rank_map f] with i e hx hy k
  exact ((len A).respectsSplit.sq hx.iso hy.iso e).trans k

include r in
theorem port [NeBot l] {ι : Type} [Fintype ι] (p : Fmt B ι) :
    (p.portVal ((ActionA.regular B).restrict j).toBiAF).Admissible := by
  let x := r.g.idFrame p.src
  let y := r.g.idFrame p.tgt
  let q (i : I) : Fmt A ι :=
    ⟨r.g p.src i, r.g p.tgt i, fun k => x.lift y (p.arr k) i⟩
  have ht : Tendsto (fun i => (q i).portVal (tensorBi A)) l
      (𝓝 (p.portVal ((ActionA.regular B).restrict j).toBiAF)) := by
    refine (tendsto_const_nhds.congr' (EventuallyEq.symm (r.length p.src))).prodMk_nhds
      ((tendsto_const_nhds.congr' (EventuallyEq.symm (r.length p.tgt))).prodMk_nhds
        (tendsto_pi_nhds.mpr ?_))
    intro a
    refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
    exact r.rank_frame (ETFun.Frame.finiteSum Finset.univ
      (fun k => (x.link y (p.arr k)).tensor (r.ret.anchor_map (a.arr k))))
  exact PortVal.isClosed_admissible.mem_of_tendsto ht
    (Eventually.of_forall fun i => admissible_portVal (q i))

end EMeasuredRetract

theorem TFun.HasEMeasuredRetract.external [PortCriterion] [TensorMeasured A]
    {j : TFun A B} (h : j.HasEMeasuredRetract) : j.External := by
  obtain ⟨_,_,_,_,⟨r⟩⟩ := h
  rw [TFun.external_iff,realizable_iff_portVal]
  exact fun p => r.port p

end OAI.NumberTheory.Langlands
