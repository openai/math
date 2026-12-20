module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Ambient
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivBasic
import OAI.NumberTheory.BSD.RADCOM.C10.Var.HessAPI
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped

/-!
# Variational theorem

Restrict vertical pressure by penalties, and average over generic
filters to conclude.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
namespace Walk
open Filter Topology DualVar Drift OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  [Finite D] {G : Sheet} [G.Length]
  {N I J : Type} [Fintype N] [Fintype I] [Fintype J]

/-- Clamp vertical pressure by penalties. -/
def restrict (K T : G.Cut) (o : Offer D G.Cut J) (r : ℝ) :
    Offer D G.Cut ((J ⊕ Unit) ⊕ Unit) :=
  ⟨o.rate + r, (o.pen.push r K).push r T, o.twist⟩


variable {K T : G.Cut} {B : N → G.Cut}

omit [Finite D] [G.Length] [Fintype J] in
lemma restrict_ok {V : Deg G.Cut ℝ} (hK : V.Reg K) (hT : V.Reg T)
    {o : Offer D G.Cut J} (ho : o.Ok V) {r} (hr : 0 ≤ r) :
    (restrict K T o r).Ok V := by
  refine ⟨(ho.nonneg.push hr K).push hr T, ?_⟩
  rintro ((j|_)|_)
  · exact ho.reg j
  · exact hK
  · exact hT

omit [Finite D] in
lemma restrict_gain (H : QCol D → Deg G.Cut ℝ) (m : Move N)
    (hB : ∀ n, B n ∈ Set.Icc K T) (hle : B m.lo ≤ B m.hi)
    (o : Offer D G.Cut J) (r) (p) :
    gain H B m (restrict K T o r) p = gain H B m o p := by
  have hK : m.clamp B K = B m.lo :=
    sup_eq_left.mpr (inf_le_right.trans (hB _).1)
  have hT : m.clamp B T = B m.hi := by
    rw [Move.clamp, inf_eq_left.mpr (hB _).2, sup_eq_right.mpr hle]
  simp [gain, restrict, Fintype.sum_sum_type, hK, hT, delta, deltaAt]
  ring


namespace World
variable (w : World s Ω a G)

def V (K T : G.Cut) := w.vertical.restrict (fun x => x ∈ Set.Icc K T)

omit [Fintype N] in
lemma restrict_cost (hK : w.v.Reg K) (hT : w.v.Reg T) (hle : K ≤ T)
    (m : Move N) (hx : B m.lo ∈ Set.Icc K T)
    {o : Offer D G.Cut J} (ho : o.pen.Nonneg) :
    Tendsto (fun r => cost w.vertical B m (restrict K T o r)) atTop
      (𝓝 (cost (w.V K T) B m o)) := by
  let v' := w.v.restrict (fun x => x ∈ Set.Icc K T)
  change Tendsto _ _ (𝓝 (cost (v'.shift (-w.c)) B m o))
  rw [cost, Deg.P_shift, Deg.pObj_shift]
  have ht := w.weak.tendsto_clamped hK hT hle ho (o.rate + -w.c)
  change Tendsto _ _ (𝓝 (m.mass * (_ - w.v.pObj _ _ _)))
  refine (tendsto_const_nhds.mul (ht.sub tendsto_const_nhds)).congr fun r => ?_
  change m.mass * (_ - _) = cost (w.v.shift (-w.c)) B m (restrict K T o r)
  rw [cost, Deg.P_shift, Deg.pObj_shift, ← w.v.clampedObj_mem _ _ r hx]
  simp only [Deg.clamped, Deg.clampedObj, restrict,
    sub_sub_sub_cancel_right, add_right_comm o.rate r (-w.c)]


variable [s.Law] [s.FirstVar] [s.PosReturn] [s.EndpointLaw]
  [Finite C] [Nonempty D] {U : Ultrafilter (HMat D)} {k : w.r.Idx}
  [LinearOrder N] [OrderBot N] [OrderTop N] [Nontrivial N]

lemma generic (F : w.frame k) (hk : K = w.r.eval k F.K) (ht : T = w.r.eval k F.T)
    {m : I → Move N} {t} (hm : DualVar.Path m t)
    (hB : Label B (w.V K T) K T)
    {o : I → Offer D G.Cut J} (ho : ∀ i, (o i).Ok (w.V K T))
    (hU : Hess.Generic U) :
    Bound s.a t w.Y (w.H F) m B o
      (fun i => cost (w.V K T) B (m i) (o i))
      (fun x => correction F.mfun s.a w.g U x.cov w.Y) := by
  have hK : w.v.Reg K := hk ▸ w.recover.ok _ _
  have hT : w.v.Reg T := ht ▸ w.recover.ok _ _
  have hle : K ≤ T := hk ▸ ht ▸ w.order F
  have hx (n) : B n ∈ Set.Icc K T := (hB.reg n).2
  refine Bound.limit (l := atTop) (b := fun _ => B) (u := fun _ => o)
    (w.H_feasible F) (fun _ => tendsto_const_nhds)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => tendsto_const_nhds) (fun _ _ => rfl)
    (f := fun r i => cost w.vertical B (m i) (restrict K T (o i) r))
    (fun i => w.restrict_cost hK hT hle _ (hx _) (ho i).nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  have ha := w.ambient hU F hm (B := B)
    ⟨fun n => (hB.reg n).1, hB.mono, hB.bot.trans hk, hB.top_eq.trans ht⟩
    (o := fun i => restrict K T (o i) r) (fun i =>
      restrict_ok (V := w.vertical) hK hT
        ⟨(ho i).nonneg, fun j => ((ho i).reg j).1⟩ hr)
  unfold Bound at ha
  refine ha.congr (fun _ _ => rfl) (fun p _ => ?_)
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) rfl ?_) rfl
  exact restrict_gain _ (m i) hx (hB.mono (hm.ok i).le) _ _ _

end World


lemma average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {F : E → E} {c : E → ℝ}
    {α : Type*} [Fintype α] [Nonempty α] (d : E → ℝ) (e : α → E → ℝ)
    (h : ∀ i, DivBound O F (fun p => c p - (e i p - d p))) :
    DivBound O F (fun p => c p - ((Nat.card α : ℝ)⁻¹ * (∑ i, e i p) - d p)) := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
  refine ((DivBound.sum (s := Finset.univ) fun i _ => h i).smul
    (show 0 ≤ (Fintype.card α : ℝ)⁻¹ by positivity)).congr (fun p _ => ?_) (fun p _ => ?_)
  · beta_reduce; rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hn]
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    field_simp


namespace World

variable (w : World s Ω a G)
  [s.Law] [s.FirstVar] [s.PosReturn] [s.EndpointLaw]
  [Finite C] [Nonempty D] {k : w.r.Idx}
  [LinearOrder N] [OrderBot N] [OrderTop N] [Nontrivial N]

lemma final_bound (F : w.frame k) (hk : K = w.r.eval k F.K) (ht : T = w.r.eval k F.T)
    {m : I → Move N} {t} (hm : DualVar.Path m t)
    (hB : Label B (w.V K T) K T)
    {o : I → Offer D G.Cut J} (ho : ∀ i, (o i).Ok (w.V K T)) :
    Bound s.a t w.Y (w.horiz K T) m B o
      (fun i => cost (w.V K T) B (m i) (o i))
      (fun x => (w.r.stage k).euler F.K F.T w.g x.cov w.Y) := by
  let := Fintype.ofFinite (D ≃ Fin (Nat.card D))
  let : Nonempty (D ≃ Fin (Nat.card D)) := ⟨Finite.equivFin D⟩
  rw [show w.horiz K T = w.H F from congrArg₂ w.horiz hk ht]
  unfold Bound
  have he (x) : (w.r.stage k).euler F.K F.T w.g x w.Y =
      Hess.mean F.mfun (Nat.card D) x w.Y -
        F.mfun 0 * QEuler.corr (s.a : ℝ)⁻¹ w.g x w.Y := rfl
  simp_rw [he, Hess.mean_apply]
  refine average (c := fun p : Pair D => ∑ i, (cost (w.V K T) B (m i) (o i) -
      gain (w.H F) B (m i) (o i) p))
    (fun p => F.mfun 0 * QEuler.corr (s.a : ℝ)⁻¹ w.g p.1.cov w.Y)
    (fun i p => Hess.along F.mfun (Hess.reindex (Nat.card D) i) p.1.cov w.Y) ?_
  exact fun i => w.generic F hk ht hm hB ho (Hess.reindex_generic (Nat.card D) i)

end World
end Walk


open Walk

theorem var_law (s : Kit) [s.Law] [s.FirstVar] [s.Recovery]
    [s.PosReturn] [s.EndpointLaw] : s.Var := by
  constructor
  intro Ω D C _ _ _ a G _ _ r R host S K T M f g hr hf h hm h0 hb
  obtain ⟨k, e, he⟩ := hf
  let F : Frame S g := ⟨K, T, M, h, hm, h0, hb⟩
  change DualVar _ (fun x Y => S.euler F.K F.T g x.cov Y) _ _ _ _
  simp_rw [← F.euler_lift e]
  intro Y hy N I J _ _ _ _ _ _ _ t m B o hp hB ho
  let w : World s Ω a G := ⟨r, R, host, hr, Kit.Recovery.out hr, g, Y, hy⟩
  exact w.final_bound (k := k) (F.lift e) (he K).symm (he T).symm hp hB ho


public theorem varService [ReturnService] [EndpointService] : VarService where
  out s _ _ _ := by
    let := ReturnService.pos s
    let := EndpointService.out s
    exact var_law s

end OAI.NumberTheory.BSD.RADCOM.C10
