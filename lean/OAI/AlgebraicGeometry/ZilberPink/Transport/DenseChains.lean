module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.StepBounds
import all OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Itinerary

/-!
Dense chains of short steps. Compare *Arithmetic estimates* StrideProof.
In particular, reuse dense_induction from PathArms via import-all,
as in the path constructions for iterated periods.
-/

public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Set Filter _root_.Topology

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]
variable {B : BoundaryPair E ι} (G : VariationBase B)

private lemma lh (B : BoundaryPair E ι) : IsLocalHomeomorph B.z :=
  B.open.isOpenEmbedding_coord.isLocalHomeomorph.comp B.U.covering.isLocalHomeomorph

private lemma dense : Dense {x | ∃ k, G.Cheap x k} := by
  let f (p : ℝ × ℝ) : ℂ := p.1 + p.2 * Complex.I
  have hf : Function.Surjective f := fun z => ⟨(z.re,z.im), Complex.re_add_im _⟩
  have d := DenseRange.piMap (fun _ : Option ι =>
    hf.denseRange.comp (Rat.denseRange_cast.prodMap Rat.denseRange_cast) (by unfold f; fun_prop))
  refine (d.preimage (lh B).isOpenMap).mono ?_
  rintro x ⟨p,h⟩
  let cost i := (p i).1.num.natAbs + (p i).1.den + (p i).2.num.natAbs + (p i).2.den
  have := Fintype.ofFinite (Option ι)
  refine ⟨Finset.univ.sup cost, .inr (fun i =>
    ⟨_,_,?_,Finset.le_sup (f := cost) (Finset.mem_univ i)⟩)⟩
  rw [← h]
  simp [Pi.map,f]

private lemma near (x : B.U.Mark) :
    ∃ s ∈ 𝓝 x, ∀ a ∈ s, ∀ b ∈ s, B.Step a b := by
  obtain ⟨e,hx,he⟩ := lh B x
  let f (p : (B.U.Mark × B.U.Mark) × ℂ) :=
    B.z p.1.1 + p.2 • (B.z p.1.2 - B.z p.1.1)
  have cf : Continuous f :=
    let h := (lh B).continuous
    (h.comp continuous_fst.fst).add (continuous_snd.smul
      ((h.comp continuous_fst.snd).sub (h.comp continuous_fst.fst)))
  obtain ⟨u,v,ou,_,mu,mv,h⟩ := generalized_tube_lemma
    (s := {(x,x)}) isCompact_singleton (isCompact_closedBall 0 16)
    (e.open_target.preimage cf) (by
      rintro ⟨p,z⟩ ⟨rfl : p = _,_⟩
      simpa [f,← he] using e.map_source hx)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp (ou.mem_nhds (mu (mem_singleton _)))
  refine ⟨_,inter_mem (e.open_source.mem_nhds hx) (inter_mem hs ht), ?_⟩
  rintro a ⟨ha,as',_⟩ b ⟨hb,_,bt⟩
  have hh : MapsTo (fun z => f ((a,b),z)) (Metric.ball 0 16) e.target :=
    fun _ hz => @h ((a,b),_) ⟨hst ⟨as',bt⟩,mv (Metric.ball_subset_closedBall hz)⟩
  refine ⟨_, e.continuousOn_symm.comp (by fun_prop) hh, ?_, ?_, fun z hz => ?_⟩
  · simpa [f,← he] using e.left_inv ha
  · simpa [f,← he] using e.left_inv hb
  · exact (congrFun he _).trans (e.right_inv (hh hz))

private lemma tour_any (p) : ∃ k, G.ReturnPath G.cp (G.finish p) k := by
  refine OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Itinerary.dense_induction (dense G).denseRange_val
    (fun a b => ∃ k, G.ReturnPath a b k)
    (by rintro _ _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_, h.trans g⟩)
    ?_ ⟨_,0, .inl rfl⟩ ⟨_,0, .inl ?_⟩
  · intro x
    obtain ⟨s,hs,h⟩ := near x
    refine ⟨s,hs, ?_⟩
    rintro ⟨_,_,ha⟩ ⟨_,_,hb⟩ va vb
    exact ⟨_, .step ha hb (h _ va _ vb)⟩
  · exact congrArg B.open.coord (B.U.covering.monodromy p ⟨_,rfl⟩).property

public lemma VariationBase.budget_cost : G.Budget G.cost := by
  choose k h using tour_any G
  have e : ∃ n, G.Budget n := ⟨G.loops.sup k,
    fun p hp => ⟨k p, Finset.le_sup hp, h p⟩⟩
  intro p hp
  obtain ⟨j,hj,t⟩ := Classical.epsilon_spec e p hp
  exact ⟨_, hj.trans (Nat.le_add_left ..), t⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport
