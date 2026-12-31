module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Relay
import OAI.NumberTheory.Langlands.AF.AFGraph

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Rectification at levels by complements in split active stocks. -/

open scoped Ac

private theorem rectifyL {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]
    (h : ∀ p : L, ∃ c, p ⊓ c = ⊥ ∧ p ⊔ c = ⊤) (p y : L) :
    ∃ q, q ⊓ y = ⊥ ∧ q ⊔ y = ⊤ ∧
      rdist q p ≤ rdist (p ⊔ y) ⊤ + rdist (p ⊓ y) ⊥ := by
  obtain ⟨c,hc,hc'⟩ := h (p ⊓ y)
  let u := p ⊓ c
  have hy : u ⊓ y = ⊥ := by rw [show u ⊓ y = p ⊓ y ⊓ c by unfold u; ac_rfl, hc]
  have r₁ := rk_sup_add_rk_inf (p ⊓ y) c
  rw [hc,hc'] at r₁
  have r₂ := rk_sup_add_rk_inf u y
  rw [hy] at r₂
  have r₃ := rk_sup_add_rk_inf p c
  change _ + rk u = _ at r₃
  have r₄ := rk_sup_add_rk_inf p y
  obtain ⟨d,hd,hd'⟩ := h (u ⊔ y)
  have r₅ := rk_sup_add_rk_inf (u ⊔ y) d
  rw [hd,hd'] at r₅
  have r₆ := rk_sup_add_rk_inf u d
  have hq : u ⊔ d ⊔ y = ⊤ := by rw [show u ⊔ d ⊔ y = u ⊔ y ⊔ d by ac_rfl, hd']
  have r₇ := rk_sup_add_rk_inf (u ⊔ d) y
  rw [hq] at r₇
  have r₈ : rk ⊥ ≤ rk (u ⊓ d) := rk_mono bot_le
  refine ⟨u ⊔ d, Eq.symm (eq_of_le_of_rk_ge bot_le (by linarith)), hq,
    (rdist_triangle _ u _).trans ?_⟩
  rw [rdist_comm _ u, rdist_of_le le_sup_left, rdist_of_le (show u ≤ p from inf_le_left),
    rdist_of_le le_top, rdist_comm _ ⊥, rdist_of_le bot_le]
  have r₉ : rk (p ⊔ c) ≤ rk ⊤ := rk_mono le_top
  linarith

private theorem compl {A : Ac} [Tensor A] {S : Store} (W : Stock A S) [W.Sound]
    {X : W.C} (p : Sb X) : ∃ c, p ⊓ c = ⊥ ∧ p ⊔ c = ⊤ := by
  obtain ⟨g,e⟩ := Stock.Sound.split (W := W) p.proj p.proj_epic
  have a (y) : p.proj (g y) = y := by rw [← Mor.seq_apply,e,Mor.aid_apply]
  refine ⟨g.range, le_bot_iff.mp ?_, top_le_iff.mp ?_⟩
  · rintro _ ⟨h,y,rfl⟩
    have : y = 0 := (a y).symm.trans (Sb.proj_eq_zero.mpr h)
    rw [this,Mor.map_zero,Sb.mem_bot]
  · rw [sup_comm]
    intro x _
    refine Sb.mem_sup_iff.mpr ⟨_, ⟨p.proj x,rfl⟩, Sb.proj_eq_zero.mp ?_⟩
    rw [Mor.map_sub,a,sub_self]

variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  {S T : Store.{0}} {x : Case K A S} {y : Case K B T}

theorem rectify [x.w.Sound] (e : x.sys.Emb y.sys) {X Y}
    (p : x.sys.pred (bip X Y)) (f : y.stock.arr X Y) :
    ∃ f', dist (e (x.graph f')) (y.graph f) ≤ 2 * dist (e p) (y.graph f) := by
  let u : x.sys.pred (bip X Y) := x.stock.F.prodSb ⊥ ⊤
  obtain ⟨q,i,s,h⟩ := rectifyL (L := x.sys.pred (bip X Y)) (fun _ => compl x.w _) p u
  obtain ⟨f',r⟩ := x.stock.F.of_complement q i s
  refine ⟨f', ?_⟩
  change x.graph f' = q at r
  rw [r,two_mul]
  apply (dist_triangle _ (e p) _).trans
  rw [e.dist_app]
  apply add_le_add_left
  refine h.trans ?_
  let v : y.sys.pred (bip X Y) := y.stock.F.prodSb ⊥ ⊤
  have a : e u = v := by
    change e (x.sys.pre bip.fst ⊥ ⊓ x.sys.pre bip.snd ⊤) = v
    rw [e.app_inf,e.app_pre,e.app_pre,e.app_bot,e.app_top]
    rfl
  have b : y.graph f ⊓ v = ⊥ := y.stock.F.graphSb_inf _
  have c : y.graph f ⊔ v = ⊤ := y.stock.F.graphSb_sup _
  change dist (p ⊔ u) ⊤ + dist (p ⊓ u) ⊥ ≤ _
  rw [← e.dist_app, ← e.dist_app (p ⊓ u),e.app_inf,e.app_sup,a,e.app_bot,e.app_top, ← b, ← c]
  exact (rdist_sup_add_rdist_inf (e p) v (y.graph f) v).trans
    (by rw [rdist_self,add_zero]; exact le_rfl)

theorem Case.atUnit_surj (x : Case K A S) : Function.Surjective x.atUnit := by
  intro f
  refine ⟨x.w.F.map x.wire.unit.hom ≫ₐ f ≫ₐ x.w.F.map x.wire.unit.inv, ?_⟩
  unfold Case.atUnit
  erw [Mor.seq_assoc _ (f ≫ₐ _), Mor.seq_assoc f, ← x.w.F.map_seq,
    IsoA.inv_hom,x.w.F.map_aid,Mor.seq_aid, ← Mor.seq_assoc, ← x.w.F.map_seq,
    IsoA.inv_hom,x.w.F.map_aid,Mor.aid_seq]

theorem Case.dist_unit (x : Case K A S) [x.w.Sound] (f f' : Shelf x.w) :
    dist (x.graph (x.atUnit f)) (x.graph (x.atUnit f')) = 2 * (len x.w.C).rk (f - f') := by
  rw [x.dist_graph]
  let i := x.w.F.iso x.wire.unit
  change 2 * (len x.w.C).rk ((i.inv ≫ₐ f ≫ₐ i.hom) - (i.inv ≫ₐ f' ≫ₐ i.hom)) = _
  rw [← Mor.seq_sub, ← Mor.sub_seq, Length.rk_epic_seq _ i.inv_epic,
    Length.rk_seq_monic _ _ i.hom_monic]

open WireSys
variable [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}

theorem dist_close {P Q : WireSys K} (a : P.Amplifier k Q) (t)
    {X} (p q : P.pred (k.bat t ⊗ₒ X)) :
    dist (a.close t p) (a.close t q) = dist p q := by
  change rdist (a.close t p) (a.close t q) = rdist p q
  rw [rdist_eq, rdist_eq, ← a.close_inf, ← a.close_sup, a.rk_close, a.rk_close]

/-- If a cut closing to the target graph can be approximated by a source
cut, then the active arrow too can be approximated. -/
theorem Relay.approx [x.w.Sound] [y.w.Sound] {P : Socket k x} {Q : Socket k y}
    {g : Gate x.w y.w} {e} (r : Relay P Q g e)
    (f : Shelf y.w) (t : D.Chart) {q}
    (hq : Q.core.close t q = y.graph (y.atUnit f))
    (p : x.wire.wireSys.pred (k.bat t ⊗ₒ bip (tUnit K) (tUnit K))) :
    ∃ f', (len y.w.C).rk (f - g.send f') ≤ dist (e p) q := by
  obtain ⟨u,h⟩ := rectify r.emb (P.core.close t p) (y.atUnit f)
  obtain ⟨f',rfl⟩ := x.atUnit_surj u
  rw [r.graph_unit, dist_comm, y.dist_unit, r.close, ← hq, dist_close] at h
  exact ⟨f', le_of_mul_le_mul_left h (by norm_num)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
