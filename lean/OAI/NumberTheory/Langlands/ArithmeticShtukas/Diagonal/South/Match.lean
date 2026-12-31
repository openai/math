module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Slot overlap through passive traces -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
open Filter Weather Topology

variable [Wires.ExtensionKit.{0,0}]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {P Q : WireSys K} {G H : Stock K.op S}
    (g : Console M.op P.op G)
    {X : K} {d : ℝ}

section

variable {E : Cloud} {F : TFun K.op E.N} (w : Weather G H E F)

omit [Wires.ExtensionKit] in
theorem charge [G.Sound] (p : P.pred X) :
    (len G.C).sb (bare g p) = P.mass X - rk p := by
  have h := g.amp.base.rk_app (P.toOp X p)
  change (len G.C).sb (bare g p) / G.port.W = _ at h
  rw [Stock.Sound.unit, div_one] at h
  exact h

def overlap (d : ℝ) (p q : P.pred X) :=
  (len E.C).sb (w.cut d (bare g p) ⊓ w.cut d (bare g q))

abbrev pairTest (p q : P.pred X) : PPTrial P.pred Empty X :=
  .sup (.var (.inl p)) (.var (.inl q))

theorem trace_overlap (p q : P.pred X) :
    w.trace g d (PPTerm.top (X := X) : PPTrial P.pred Empty X) (fun x => x) (fun _ => 0)
      - w.trace g d (pairTest p q) (fun x => x) (fun _ => 0)
      = overlap g w d p q := by
  change (_ - (len E.C).sb ⊥) - (_ - overlap g w d p q) = _
  simp

theorem cross (p q : P.pred X)
    (h : overlap g w d p q = overlap g w d p p) :
    w.cut d (bare g p) ≤ w.cut d (bare g q) := by
  unfold overlap at h
  rw [inf_idem] at h
  exact le_of_inf_eq ((len_faithful _).sb_eq inf_le_left h)

theorem caliber [G.Sound] (p q : P.pred X) {a b ε : ℝ} (hb : 0 < b)
    (short : w.cut a (bare g p) ≤ w.cut a (bare g q))
    (long : overlap g w b p q ≤ (a+ε) * (len G.C).sb (bare g p)) :
    w.Caliber (bare g p) (bare g q) a b ε := by
  refine ⟨short, ?_⟩
  rw [w.size, Stock.Sound.unit, div_one, max_eq_left hb.le]
  unfold overlap at long
  linarith

end

variable [GenericKit.{0}]

def cost (s : Site M P) (d : ℝ) (p q : P.pred X) :=
  (len s.C (win (s.scale*d) (s.V X)) - (len s.C).sb (s.view d p ⊔ s.view d q)) / s.scale

variable [Serre.Available.{0}] [Brew]
    {g} {h : Console M.op Q.op H} {r : P.Spec Q} {ι : Q.Emb P}
    {b : Breeze M P} {w : b.Air G H} (hw : b.Forecast g h r ι w)

include hw

theorem cost_limit (hd : 0 < d) (p q : P.pred X) :
    Tendsto (fun i => cost (b.site i) d p q) b.U.f (𝓝 (overlap g w d p q)) := by
  rw [← trace_overlap]
  refine ((hw.trace hd ..).sub (hw.trace hd ..)).congr ?_
  intro i
  unfold cost
  rw [sub_div, ← Length.sb_top]
  rfl

theorem crossing (hd : 0 < d) (p q : P.pred X)
    (hc : ∀ᶠ i in b.U.f, (b.site i).view d q ≤ (b.site i).view d p) :
    w.cut d (bare g p) ≤ w.cut d (bare g q) := by
  refine cross g w p q (tendsto_nhds_unique_of_eventuallyEq
    (cost_limit hw hd p q) (cost_limit hw hd p p) ?_)
  filter_upwards [hc] with i hi
  unfold cost
  rw [sup_eq_left.mpr hi, sup_idem]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
