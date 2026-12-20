module

public import OAI.NumberTheory.BSD.C11.D.Joint.Spec
public import OAI.NumberTheory.BSD.C11.D.Surface.Spec
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
import OAI.NumberTheory.BSD.C11.D.Joint.Section
import OAI.NumberTheory.BSD.C11.D.Joint.Forward
import OAI.NumberTheory.BSD.C05.Energy.Limit.StaticAPI
import OAI.NumberTheory.BSD.C05.Energy.Optimize

/-!
# Construction of the joint matrix degree
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR

variable {L : Type 1} [RankLat L] {P : Paint}
  {D : MatrixDegree P L} {e : P.Euler}

theorem ProbeChecks.ei (h : D.ProbeChecks e) : D.EI e where
  toBasic := basic_of_probe h.finite h.symm (fun hU i x _ hY _ _ =>
    (h.pass hU i x).dec hY)
  mix hU i x y _ _ _ ha hb hc := h.pass hU i x y _ le_rfl _ _ _ ha hb hc

theorem EI.established [DraftAPI] (h : D.EI e) (hc : D.Closed) :
    D.Established e where
  finite := h.finite
  closed := hc
  detects hx := (hc.regular_view h.finite hx).mp
  usc hx := (h.toBasic.rusc hc).view hx
  attains hU _ hx _ ha :=
    h.toBasic.attains hc (D.on_bid hU hx ha).simple.regular
  mix hU i x y _ _ _ ha hb hk :=
    h.pay_mix_le_eval (x := x) (y := y) hc
      (D.joint_bid hU (P.probe_nonneg _ _) (P.probe_nonneg _ _)
        (P.mix i x y) ha hb hk).simple.regular le_rfl le_rfl rfl

end OAI.NumberTheory.BSD.Paints.MatrixDegree

namespace OAI.NumberTheory.BSD.C11.D

open HeckeWeil.AR ShaFiniteness Paints
namespace Display

variable {ι S : Type} [Fintype ι] [Fintype S]
variable {C : Stage} [C.Full] {V : C.Obj} (g : Display V ι S) {L : Lines ι S}

theorem setup [AtlasGap] [VariationGap] (h : L.Good) :
    Lattice.Setup g.blocks L.rate (g.degree L) ((inkD ι).bill g.laneWeight L.rate) where
  closed := g.degree_closed h
  double x := by
    convert g.degree_nsmul h x 2 using 2 <;> norm_num [two_smul]
  block := g.degree_blockSemistable h
  symm := (inkD ι).bill_symm _ _
  variation := by
    convert g.variation h using 1
    funext x y
    rw [determinant, Paint.bill_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm _ (len _), laneWeight, blocks_block]
    congr 1
    rw [← h.latticeProbe_dot_rate, ← h.latticeProbe_dot_rate, ← h.latticeProbe_dot_rate]
    unfold latticeProbe
    rw [Paint.price_probe, show (inkD ι).k () = 1 from rfl, one_mul, Paint.mix, rvec_add,
      Paint.dot_smul_left, Paint.dot_sub_left, Paint.dot_sub_left, inv_mul_eq_div]

variable {κ : Type} [Fintype κ] {k : Set.Ioc (0:ℝ) 1}
  {H : MatrixDegree (Paint.mono κ k) V.Cut} {e : (Paint.mono κ k).Euler}
  {r : S → (Paint.mono κ k).Swatch}

theorem join [AtlasGap] [DraftAPI]
    (h : g.Host H e r) (hL : L.Good) (hv : g.ValidMatrix L) :
    g.Joined H e r L := by
  have hc := MatrixDegree.cohesive_duo
    (Paint.jointEuler_symm e g.laneWeight r L.rate h.ei.symm)
    (by rw [Paint.jointEuler_left]; exact h.ei.established h.closed)
    (by rw [Paint.jointEuler_right]; exact hv.ei.established hv.closed)
    (h.flows hL hv)
  exact ⟨hc.checks.ei,
    fun _ hx => hc.call (i := false) hx, fun _ hy => hc.call (i := true) hy⟩

end Display

public theorem sectionOnly [AtlasGap] [VariationGap] : MatrixGap where
  valid g _ h := by
    have s := g.setup h
    exact ⟨s.captures, s.block_extract, s.closed_extract, s.probeChecks.ei, s.call⟩

public theorem hasJoin [AtlasGap] [MatrixGap] [DraftAPI] : JoinGap where
  joined h _ hL := Display.join _ h hL (MatrixGap.valid _ hL)

end OAI.NumberTheory.BSD.C11.D
