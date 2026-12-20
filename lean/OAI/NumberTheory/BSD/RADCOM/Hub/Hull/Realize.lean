module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Services
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Spans
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-! # Realization of a hull -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet OAI.NumberTheory.BSD.RADCOM.Log Carpet OAI.NumberTheory.HeckeWeil.AR

variable {I : Type 1} {W V : Coh} {A : V.Anchors I} {B : W.Anchors I}
    {M : Expr I → Set V.G.Cut}

private theorem pObj (c : Comparison B A)
    (x) {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ) (hp : ∀ i, p.tgt i ≤ B.top x)
    {X} (h : W.Reg (B.bun x) X) :
    (V.D (A.bun x)).pObj (p.map (c.cut x)) t (c.cut x X) = (W.D (B.bun x)).pObj p t X := by
  have loss : (p.map (c.cut x)).loss (c.cut x X) = p.loss X := by
    apply Finset.sum_congr rfl
    intro i _
    change p.w i * (len (c.cut x X) - len (c.cut x X ⊓ c.cut x (p.tgt i))) = _
    rw [← c.inf h.le (hp i), c.len_cut h.le, c.len_cut (inf_le_left.trans h.le)]
  change V.deg (A.bun x) (c.cut x X) + t * len (c.cut x X) - _ = _
  rw [c.deg h, c.len_cut h.le, loss]
  rfl

private theorem deep [W.Metric] [V.Metric]
    {c : Comparison B A} (hc : c.Onto M) (h : A.Hull M) : c.Deep := by
  intro x n p t h0 hp
  have fw := (B.bundle x).good.feasible
  have fv := (A.bundle x).good.feasible
  apply le_antisymm
  · obtain ⟨Y, m, reg, eq⟩ := h.opt x (p.map (c.cut x)) t h0 (fun i ↦ hc.mem (hp i))
    obtain ⟨X,u,rfl⟩ := hc.surj m
    rw [← eq, pObj c x p t hp (hc.reg u reg)]
    exact fw.pObj_le_P _ _ (hc.reg u reg)
  · refine fw.P_le_iff.mpr fun X reg ↦ ?_
    rw [← pObj c x p t hp reg]
    exact fv.pObj_le_P _ _ (c.reg reg)

/-- Compose the view of the subcarpet going into A with the inverse
of the exact view afforded by realization links. -/
private theorem obtain_comparison
    {P : Carpet (studio I)}
    {u : P.View B} (e : u.Exact)
    {v : P.View A} (hv : A.Subcarpet M P v) :
    ∃ c : Comparison B A, c.Onto M := by
  refine ⟨e.paint.comparison v, ?_, ?_, ?_⟩
  · intro x X _
    rw [← hv.range]
    exact Set.mem_range_self _
  · intro x Y m
    rw [← hv.range] at m
    obtain ⟨y,rfl⟩ := m
    refine ⟨u.cut y, u.le y, ?_⟩
    change v.cut (u.back _ _) = _
    rw [u.back_cut]
  · intro x X le reg
    have r := hv.reg (u.back x X) reg
    rw [← e.cut_back le]
    exact u.reg r

private theorem covers [W.Strict]
    {P : Carpet (studio I)} {R : P.Realization W}
    (s : R.Spans) (f : R.anchors.Framed (fun x ↦ Set.Iic (R.anchors.top x))) :
    R.anchors.Covers := by
  intro X b
  obtain ⟨x,l,K,i,p,_,hi,m,sat,hp,e⟩ := s b
  obtain ⟨j,hj,t,_⟩ := R.alias_iso l (R.mark x)
  rw [← R.anchors_bun] at hj
  exact f.spans (x := x) (i := j ⊚ i) (by wt) (by wt)
    (by rw [Arr.im_comp]; exact sat.map_of_iso hj t) hp e b

public theorem provide_hull [RealizationTheory] [ComparisonTheory]
    [Alias.Reflection] : HullTheory where
  hull := by
    intro I V _ A M h
    obtain ⟨P, v, hv⟩ := h.exists_subcarpet
    obtain ⟨W, s, m, d, t, free, _, R, _, spans⟩ := RealizationTheory.realize (hv.ready h.dense)
    obtain ⟨c, onto⟩ := obtain_comparison R.view_exact hv
    have cov := covers spans (onto.framed h.framed)
    have dp := deep onto h
    obtain ⟨F,_⟩ := ComparisonTheory.strong c cov dp
    let core : W.Core := {
      toStrict := s
      toMetric := m
      toTiltCompat := Alias.Reflection.tilt F
      free := free }
    exact ⟨W, core, d, t, R.anchors, c, cov, onto, dp⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
