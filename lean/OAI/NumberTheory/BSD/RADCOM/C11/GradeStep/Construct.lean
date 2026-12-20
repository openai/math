module

public import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Moments
public import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Points
public import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Lim
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.WordLemmas
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chain
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Construction and Euler moments of the grade label

The letter-stage labels are atomic. By the fourth moment and finite
T-range we have tightness, and moment passage including Euler values.
We get genuine link convergence on events and internal lifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy MeasureTheory Filter
open scoped Topology

namespace Sample
variable {C : Sheet} [C.Ab] [C.Tensor] [C.Length] [C.Complete]
variable {β : Beta} (s : Sample C β)

def spots : Label s.gr.End GVal := s.fil.stack.points s.val

lemma atoms_spots : Atoms s.spots.law s.chain.mass s.val := by
  suffices s.chain.mass = fun i => (s.fil.stack.part i).rk by
    rw [this]
    exact s.fil.stack.atoms_points _
  have h : s.fil.Valid := s.chain.chain_toFil.toValid
  funext i
  rw [← h.obj, (h.cell i).rk_obj]
  change _ = OAI.NumberTheory.HeckeWeil.AR.len (s.chain.toFil.hi i) - OAI.NumberTheory.HeckeWeil.AR.len (s.chain.toFil.lo i)
  rw [FChain.toFil_hi, FChain.toFil_lo]
  rfl

lemma spots_cost (p q) :
    ∫ x, (quadM x.g p * quadM x.g q - (β : ℝ) * (p ⬝ᵥ x.g.mulVec q)^2) ∂s.spots.law =
    (s.e - s.centeredE) (β.sq p) (β.sq q) := by
  rw [s.atoms_spots.integral, centeredE, sub_sub_cancel]
  simp only [sum_apply, smul_apply, Beta.Q_sq_self]
  rfl

lemma spots_power [C.Rectangle] [C.ProductLength] (I : Type) [Fintype I] :
    (s.spots.power I).Same ((s.fil.power I).stack.points (fun a => s.val ∘ a)) :=
  s.fil.stack.power_points _ _

end Sample

variable [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
  [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
  [D.Tensor] [D.Rectangle] [D.Length] [D.Complete]
  [C.Linear KB] [D.Linear KB] [D.Linear ℂ]
  {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Sym]
  {β : Beta} {S : Finset TBin} {s : ℕ → Sample C β}
  {w : Step F β}

structure GradeData (S : Finset TBin) (s : ℕ → Sample C β) (w : Step F β)
    (L : Label w.l.tgt.End GVal) : Prop where
  step : w.Valid s
  bounds : GSeq u β S (fun i => (s i).spots.law)
  lim : w.l.Lim (fun i => (s i).spots) L

namespace GradeData
variable [F.LengthPreserving]

lemma exists_label (samples : Sample.ValidSeq u S s) (step : w.Valid s) :
    ∃ L, GradeData S s w L := by
  have b : GSeq u β S (fun i => (s i).spots.law) := by
    refine ⟨fun i => ⟨?_⟩, _, _, _, _, fun i => (s i).atoms_spots, samples.labels⟩
    rw [Label.law_univ, Ob.Hom.rr_one, (step.seq.unc.stage i).rk, ENNReal.ofReal_one]
  obtain ⟨μ,μlim⟩ := b.has_limit
  obtain ⟨L,h⟩ := w.l.exists_lim (.of_forall (congrFun step.link_unc.src)) μlim
  exact ⟨L,step,b,h⟩

variable {L : Label w.l.tgt.End GVal} (h : GradeData S s w L)
include h

lemma grade : GradeLabel β S L.law :=
  h.bounds.grade h.lim.weakLimit

lemma unary_euler (p q) :
    w.e (β.sq p) (β.sq q) = ∫ x, (quadM x.g p * quadM x.g q -
      (β : ℝ) * (p ⬝ᵥ x.g.mulVec q)^2) ∂L.law := by
  refine tendsto_nhds_unique ?_ ((h.bounds.euler p q).tendsto h.lim.weakLimit)
  have c : Continuous (fun e : β.Euler (Fin 2) => e (β.sq p) (β.sq q)) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have t := h.step.seq.unc.tendsto_e.sub h.step.seq.cen.tendsto_e
  rw [sub_zero] at t
  exact ((c.tendsto _).comp t).congr (fun i => ((s i).spots_cost p q).symm)

omit [F.LengthPreserving] in
lemma sel [Nonempty S] (E : Set S) : w.l.Arr w.l
    (fun n => ((s n).fil.stack.selector
      {a | ((s n).t a).clamp S ∈ E}).arr)
    (L.gradeSel S E).arr := by
  let T := GVal.bin S ⁻¹' E
  have ht : IsClopen T :=
    (isClopen_discrete E).preimage (GVal.bin_continuous _)
  have t : ContinuitySet L.law T := ⟨ht.isOpen.measurableSet, by simp [ht.frontier_eq]⟩
  exact (h.lim.proj t).congr (.of_forall fun i =>
    (s i).fil.stack.proj_points _ t.measurableSet)

lemma internal [FreeUl u] (E) : ∃ A : (n : ℕ) → Set (s n).chain.ι,
    w.l.Arr w.l (fun n => ((s n).fil.stack.selector (A n)).arr) (L.proj E) := by
  obtain ⟨T,t,g⟩ := h.lim.lift_proj E
  exact ⟨fun i => (s i).val ⁻¹' T i, g.congr (.of_forall fun i =>
    (s i).fil.stack.proj_points _ (t i).measurableSet)⟩

variable [D.ProductLength]

lemma euler (I : Type) [Fintype I] :
    ∫ x, GVal.q β (∑ j, (x j).g) ∂(L.power I).law =
      Fintype.card I * w.e (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1)) := by
  rw [Label.law_power, h.grade.q_sum, h.unary_euler]
  simp [quadM, GVal.q]

lemma internal_word [FreeUl u] (I : Type) [Fintype I] (E) :
    ∃ A : (n : ℕ) → Set (I → (s n).chain.ι),
    (w.l.word I).Arr (w.l.word I) (fun n => (((s n).fil.power I).stack.selector (A n)).arr)
      ((L.power I).proj E) := by
  have : BorelSpace (I → GVal) := Pi.borelSpace
  obtain ⟨T,t,g⟩ := (h.lim.power I).lift_proj E
  refine ⟨fun n => (fun a => (s n).val ∘ a) ⁻¹' T n, g.congr (.of_forall fun n => ?_)⟩
  exact (((s n).spots_power I).proj_eq _).trans (Stack.proj_points _ _ (t n).measurableSet)

end GradeData
end OAI.NumberTheory.BSD.RADCOM.C11
