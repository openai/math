module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Good.ShadowProof
import OAI.NumberTheory.Langlands.Cyc.Contact
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Fog

/-! # Short coalescence by contact jump -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Good

open FundamentalCurve Filter Topology
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
    {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
    {L : T.Lock} {J I : Type} [Finite J]
    {A : T.Atlas} {x : Option J} {y : J} {U : UFrame I}
    {s : Sampling L M J U} (h : s.Good A x y)
variable [RankQuotients.{0}]
include h

private theorem short (ne : x ≠ some y) {X} (p : L.unary.pred X) :
    Tendsto (fun d => s.breeze.dif d (L.axis x p) (L.axis (some y) p) / d)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, _, f⟩ := h.song
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  obtain ⟨c, pc, jump⟩ := f.jump (L.shift (s.a y) p) (ε/2) (by positivity)
  let E := Real.exp (s.a y).1.toAdd
  have pE : 0 < E := Real.exp_pos _
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (1/E)/c by positivity)] with d hd
  obtain ⟨pd,dd⟩ := hd
  obtain ⟨_,⟨u⟩⟩ := s.breeze.exists_ul pd
  rw [Breeze.dif_eq _ u, mul_div_cancel_right₀ _ pd.ne', Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg]
  apply lt_of_le_of_lt _ (half_lt_self pe)
  apply le_of_tendsto (u.tendsto_dist ..)
  filter_upwards [h.earlier p ne, h.later p, h.contact] with i a b t
  have pi := s.pos i
  have small : c * (s.Q i * d) ≤ s.q y (s.Q i) :=
    calc
      _ = s.Q i * (d*c) := by ring
      _ ≤ s.Q i * (1/E) := mul_le_mul_of_nonneg_left ((le_div_iff₀ pc).mp dd) pi.le
      _ = _ := by rw [← mul_div_assoc, mul_one]; rfl
  change dist ((s.breeze.site i).tag pd (s.read i d (L.axis x p)))
      ((s.breeze.site i).tag pd (s.read i d (L.axis (some y) p))) ≤ ε / 2
  erw [Site.dist_tag]
  apply (div_le_iff₀ (mul_pos pi pd)).mpr
  unfold read
  erw [a,b,f.swing,f.swing, dist_comm]
  exact jump (s.z i).property (s.post x (s.index i)).property (mul_pos pi pd) (Cyc.Contact.mono t.1 small)

public theorem reads [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [L.CanFold] [T.SecantLaws] [HaveDiagFlat]
    {J' : Type} [Finite J'] {i : J' ↪ Option J}
    {r : (L.prod (Option J)).Spec (L.prod J')} (hr : Hinge x (some y) i r) :
    s.breeze.Reads r (L.reindex i) :=
  Breeze.reads_tie hr (h.shadows i (fun j => (hr.range _).mp ⟨j,rfl⟩)) (short h hr.ne)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Good
