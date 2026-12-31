module

public import OAI.NumberTheory.Langlands.BlochKato.Choir
public import OAI.NumberTheory.Langlands.BlochKato.Scale
public import OAI.NumberTheory.Langlands.BlochKato.AssemblyAPI
public import OAI.NumberTheory.Langlands.BlochKato.Kit.FlowAPI

/-!
# Price Assembly

Results putting components together under upstream APIs.
Closure of hypotheses
in `Assembly.{Closure,StageClosure}` and `Kit.InvoiceClosure`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}
  {D : PosReal}

open Descent

namespace Engine

open Analysis.Langlands

lemma Deflation.replicate [ReplicaAPI] (k : E.Deflation) (p : E.Pays D) :
    (E.repl D).Deflation := by
  intro A ι _ d e t g g' h r
  let s n j := dist (((t j).copies n).state E.X) 0
  have a (z : ι → B.D) :
      RevenueLimit D (fun n => ample z (s n)) (ample z r) := by
    refine tendsto_const_nhds.congr fun n => ?_
    unfold ample
    rw [← B.form_smul, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by
      rw [smul_smul, show repScale D n * s n j = r j from (g.tone j).norm_copies E.X D n])
  have b := E.remote.refs_zero D A
  exact ((p.line g b).sub (a d)).le ((p.line g' b).sub (a e))
    (fun n => k (g.stack n) (g'.stack n) h)

variable {L : Type} [Fintype L] {S : Stencil G L}

open Tone

omit [Fintype L] in
lemma mask_norm (E : Engine B) (p : Pulse G L Y Z) (l)
    (onto : Function.Surjective (p.read l)) :
    dist ((p.tone l).state E.X) 0 ^ 2 = rate E.X Z.lab := by
  obtain ⟨N, g, h⟩ := Flow.mask_gate (p.read l) onto
  have e : p.tone l = ((Tone.full Z.lab 1).product 0).pull g := by
    funext a b
    exact (Flow.right_blank (V := N) (good_full Z.lab 1)
      (fun _ _ => by unfold Tone.full; split <;> simp)
      (g a).1 (g b).1 (g a).2 (g b).2).trans
        (congrArg₂ (Tone.full Z.lab 1) (h a) (h b)) |>.symm
  rw [e, Tone.state_pull _ _ ((good_full ..).product good_zero), dist_push_zero,
    state_product _ (good_full ..) good_zero, state_zero, state_full,
    dist_tens_zero_sq, dist_anchor_zero_sq]
  simp

theorem Flow.yieldLaw (k : E.Flow) (b : E.Insertion S) (m : E.Deflation) :
    E.YieldLaw S where
  toPayLaw := k.law b
  assemble := k.chorus b
  fee := k.fee b
  diminish := by
    intro Y Z p hp onto f hf hl
    let d (s : Age G) l := B.rel (s.mask (S.clopen l))
    let r l := dist ((p.tone l).state E.X) 0
    have a s : ample (d s) r = E.face s Z.lab := by
      have e : r = fun _ => Real.sqrt (rate E.X Z.lab) := by
        funext l
        rw [← mask_norm E p l (onto l), Real.sqrt_sq dist_nonneg]
      unfold ample d
      rw [e, ← Finset.smul_sum, ← map_sum, S.sum_texture, B.form_smul,
        Real.sq_sqrt (rate_nonneg ..), face, ← B.cross_rel, B.cross_self]
      ring
    have t := fun l => (p.tone_chime l).good
    rw [← a, ← a]
    exact m (S.good_relInk B hp.nonneg hp.narrow t)
      (S.good_relInk B hf (Pitched.clip_short hp.narrow hf hl) t)
      (fun l => B.rel.monotone (Age.mask_mono _ hl))

theorem Flow.assembled [Fintype B.Bad] (k : E.Flow) (b : E.Insertion S)
    (m : E.Deflation) (a : E.Modulated) : E.Assembled S where
  insertion := b
  yields := k.yieldLaw b m
  axisFresh := k.axisFresh
  continuous_pay := by
    intro A s hs
    obtain ⟨ι, _, d, t, h, rfl⟩ := hs
    obtain ⟨_, u⟩ := a.tune d
    exact u.continuous_line h

end Engine
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type} [Fintype ι] {d : ι → B.D}

open Assembly

namespace Kit.Valid

variable [Fintype B.Bad] [F.Sound] [DeckAPI]
  (h : K.Valid)

include h

lemma modulated : K.engine.Modulated :=
  ⟨h.pay_at_zero, fun d => ⟨_, h.tuned d⟩⟩

end Kit.Valid

open Assembly

namespace Kit

variable [DeckAPI]

theorem value_api : StageValueAPI :=
  ⟨fun h => h.value_proof⟩

variable [ReplicaAPI]

theorem invoice_api : InvoiceAPI := by
  constructor
  intro G _ _ _ _ _ _ _ _ B F _ _ K h
  let := K.finite
  let := Fintype.ofFinite B.Bad
  let := h.cart.sound
  exact ⟨h.cast_bills, h.pay_at_zero, h.modulated.pays⟩

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

theorem flow_api : FlowAPI := by
  constructor
  intro G _ _ _ _ _ _ _ _ B F _ _ K h
  let := K.finite
  let := Fintype.ofFinite B.Bad
  let := h.cart.sound
  exact ⟨h.supply, h.supply.replicate h.modulated⟩

theorem assembly_api : AssemblyAPI := by
  constructor
  intro G _ _ _ _ _ _ _ _ B F _ _ K h L _ S b D
  let := K.finite
  let := Fintype.ofFinite B.Bad
  let := h.cart.sound
  have f := h.supply
  have m := h.modulated
  exact (f.replicate m D).assembled (b.replicate f (m.pays D))
    (Engine.Deflation.replicate h.deflation (m.pays D)) (m.rep_modulated f D)

end Kit
end OAI.NumberTheory.Langlands.BlochKato
