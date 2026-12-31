module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Product
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-! Transport gauges along a coherent map scaling degrees. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R S : Arith}

/-- Weaker notion of mapping a gauge: only quotient and target rank. -/
structure Sent (F : AF R.C S.C) (f : Gauge R) (g : Gauge S) : Prop where
  rank : g.B.rank = f.B.rank
  iso : Nonempty (IsoA (F f.U.quot) g.U.quot)

/-- Coherent map and scaling law. -/
structure Fare (F : AF R.C S.C) (c : ℝ) : Prop where
  exact : F.Exact
  isBundle (A : R.Bundle) : IsBundle (F A.obj)
  rk (X) : S.rk (F X) = R.rk X
  deg (X) : S.deg (F X) = c * R.deg X
  tensor (X Y) : Nonempty (IsoA (F X ⊗ₒ F Y) (F (X ⊗ₒ Y)))

variable {F : AF R.C S.C} {c : ℝ} {f f' : Gauge R} {g g' : Gauge S}

lemma Sent.copy (s : Sent F f g) (s' : Sent F f g') : g.Copy g' :=
  ⟨s.rank.trans s'.rank.symm, ⟨s.iso.some.symm.trans s'.iso.some⟩⟩

lemma Sent.seq {Z : Arith} {H : AF S.C Z.C} {G : AF R.C Z.C}
    (e : ∀ X, Nonempty (IsoA (G X) (H (F X)))) {k : Gauge Z}
    (s : Sent F f g) (t : Sent H g k) : Sent G f k :=
  ⟨t.rank.trans s.rank, ⟨(e _).some.trans ((H.iso s.iso.some).trans t.iso.some)⟩⟩

lemma fare (i : TMap R S) (r : ∀ X, S.rank (i.g X) = R.rank X)
    (d : ∀ X, S.deg (i.c X) = c * R.deg X) : Fare i.c c :=
  ⟨i.exactC, fun _ => i.isBundle, fun X => (S.rank_iso (i.fiber.app X)).trans (r _),
    d, fun X Y => ⟨i.tc.mul X Y⟩⟩

lemma unitFare (i : Map R S) : Fare i.c 1 :=
  fare i.toTMap i.rank_eq (fun X => by rw [i.deg_eq, one_mul])

namespace Fare

variable (p : Fare F c)
include p

lemma takes : Takes F := by
  intro f
  have := p.isBundle f.B
  have t : IsTorsion (F f.U.quot) := S.rk_eq_zero.mp ((p.rk _).trans (IsTorsion.rk_eq _))
  refine ⟨⟨Bundle.of (F f.B.obj), F.sub f.U, ?_ ,
    .of_iso (p.exact.rightExact.quotComp_isIso _).iso⟩, .refl _, ?_⟩
  · exact (f.pos.trans_eq f.B.rank_eq_rk).trans_eq (p.rk _).symm
  · exact Mor.aid_push ..

lemma sent (t : Taken F f g) : Sent F f g := by
  obtain ⟨e,h⟩ := t
  constructor
  · rw [g.B.rank_eq_rk, ← S.rk_iso e, p.rk, f.B.rank_eq_rk]
  · rw [← h]
    exact ⟨(p.exact.rightExact.quotComp_isIso _).iso.symm.trans (quot_push e _).some⟩

lemma sends (f : Gauge R) : ∃ g, Sent F f g :=
  (p.takes f).imp fun _ => p.sent

lemma mass (s : Sent F f g) : g.mass = c * f.mass := by
  unfold Gauge.mass
  rw [s.rank, ← S.deg_iso s.iso.some, p.deg, mul_div_assoc]

lemma bill {X : R.C} {Y : S.C} (s : Sent F f g) (e : IsoA (F X) Y) :
    g.bill Y = c * f.bill X := by
  let w : IsoA (F (X ⊗ₒ f.U.quot)) (Y ⊗ₒ g.U.quot) := (p.tensor ..).some.symm.trans
    (((tRight _).iso e).trans ((tLeft _).iso s.iso.some))
  unfold Gauge.bill
  rw [s.rank, ← S.deg_iso w, p.deg, mul_div_assoc]

lemma pair (s : Sent F f g) (t : Sent F f' g') : g.pair g' = c * f.pair f' := by
  rw [pair_bill, pair_bill, p.bill t s.iso.some, s.rank, mul_div_assoc]

lemma delta (s : Sent F f g) (t : Sent F f' g') : g.delta g' = c * f.delta f' := by
  rw [delta_mass, delta_mass, p.mass s, p.mass t, p.pair s t]
  ring

lemma effective {a : ℕ → Gauge R} {b : ℕ → Gauge S}
    (h : Effective a) (s : ∀ n, Sent F (a n) (b n)) : Effective b := by
  simpa only [Effective, p.delta (s _) (s _), mul_zero] using Tendsto.const_mul c h

end Fare

lemma takenProduct (G : STFun R.C S.C) (ex : G.toAF.RightExact)
    (a : Taken G.toAF f g) (b : Taken G.toAF f' g') :
    Taken G.toAF (f.product f') (g.product g') := by
  obtain ⟨e,h⟩ := a
  obtain ⟨k,l⟩ := b
  refine ⟨(G.mul f.B.obj f'.B.obj).symm.trans (e.tensor k), ?_⟩
  change ((G.mul ..).inv ≫ₐ e.hom ⊗ₐ k.hom).push (G.sub (f.U.tensor f'.U)) = g.U.tensor g'.U
  rw [Mor.seq_push, G.sub_tensor ex, ← Mor.seq_push (G.mul ..).hom, IsoA.hom_inv, Mor.aid_push,
    Sb.push_tensor, h, l]

lemma Taken.product (i : TMap R S)
    (a : Taken i.c f g) (b : Taken i.c f' g') :
    Taken i.c (f.product f') (g.product g') :=
  takenProduct i.cT.toSTFun i.exactC.rightExact a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
