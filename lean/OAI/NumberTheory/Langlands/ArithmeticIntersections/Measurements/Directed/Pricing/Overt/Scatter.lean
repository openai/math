module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Late

/-!
# Separating a grouped stack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

open Splice
variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {J K : Label I} {U V : Duo I} {h : H} {a b ε z : ℝ}
variable {x : Offer C H (J ×ₗ K)} {d : Tape J K}

private structure Fail (w : World I C H) (h : H) (a b ε z : ℝ)
    (x : Offer C H (J ×ₗ K)) (d : Tape J K) : Prop where
  hx : x.Legal w.t w.k
  hd : d.Valid w.t
  ab : a ≤ b
  bal : (x.pair (d.offer C h a b)).Balance
  no {U V : Duo I} (p : Stroke J K U V) (hp : p.Valid w.t ε) :
    ¬ (x.pair (p.offer C h a b)).Win w (z-(b-a)*ε)

private lemma Fail.tabs (f : Fail w h a b ε z x d)
    {p : Stroke J K U V} {q : Stroke J K V U}
    (hp : p.Valid w.t ε) (hq : q.Valid w.t ε)
    (e : V.energy - U.energy = (d.offer C h a b).delta) :
    ∃ u v, z-(x.bill+d.bill a b) = u+v ∧
      TabX w x (U.rack h) (V.rack h) (p.step C) u 0 ∧
      TabY w (d.offer C h a b) (V.rack h) (U.rack h) (q.step C) v 0 := by
  have bx : (x.pair (p.offer C h a b)).Balance := by
    have k := Tray.balance_iff.mp f.bal
    rw [Tray.delta_pair, ← e] at k
    rw [Tray.balance_iff, Tray.delta_pair]
    exact k
  have by' : (together C h a b d q).Balance := by
    rw [together, Tray.balance_iff, Tray.delta_pair, ← e]
    exact sub_add_sub_cancel U.energy V.energy U.energy |>.trans (sub_self _)
  refine ⟨z-(b-a)*ε-(x.bill+p.bill a b), (b-a)*ε-(q.bill a b+d.bill a b), ?_,
    ⟨(f.hx.pair (hp.legal C h a b w.k)).safe bx,
      le_of_not_gt fun pos => f.no p hp ⟨bx,pos⟩⟩,
    (legal C h a b f.hd hq w.k).safe by',
    le_of_not_gt fun pos => too_late f.hd hq f.ab (h := h) ⟨by',pos⟩⟩
  linarith [hp.cancel a b hq]

private lemma Fail.bill (f : Fail w h a b ε z x d)
    {c} (path : Path w.t ε (d.offer C h a b).delta U c) :
    Bill w x (d.offer C h a b) (U.rack h) c (z-(x.bill+d.bill a b)) 0 := by
  cases path with
  | xy hp hq e =>
    obtain ⟨_,_,s,X,Y⟩ := f.tabs hp hq e
    rw [s]
    simpa only [mul_zero, add_zero] using bill_xy X Y
  | yx hp hq e =>
    obtain ⟨_,_,s,X,Y⟩ := f.tabs hp hq e
    rw [s]
    simpa only [mul_zero, add_zero] using bill_yx X Y

theorem scatter (plans : HasPlans w.t w.k)
    (mj : Modest w.t J) (mk : Modest w.t K) (ab : a ≤ b) (he : 0 < ε)
    (hx : x.Legal w.t w.k) (hd : d.Valid w.t)
    (win : (x.pair (d.offer C h a b)).Win w z) :
    ∃ (U V : Duo I) (p : Stroke J K U V), p.Valid w.t ε ∧
      (x.pair (p.offer C h a b)).Win w (z-(b-a)*ε) := by
  have hy := hd.legal C h a b w.k
  obtain ⟨r,sm⟩ := mj.prod mk
  have r0 := sm.nonneg
  obtain ⟨g⟩ := plans mj mk he (show 0 < 2*r+1 by positivity) hy.rate
  by_contra! no
  have f : Fail w h a b ε z x d :=
    ⟨hx,hd,ab,win.balance,no _ _⟩
  have valid : w.Valid (g.U.rack h) := ⟨g.valid.A,g.valid.B⟩
  exact burst valid hx hy win g.covers sm (lt_add_one _) (fun j => f.bill (g.path j))

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
