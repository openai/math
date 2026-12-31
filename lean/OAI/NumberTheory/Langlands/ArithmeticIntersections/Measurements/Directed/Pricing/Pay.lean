module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Desk.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Audit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Bound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Desk.Normalize

/-!
# Slack-payment theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter
open scoped Ac Topology

open Player
variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L S : Label I} {z ε : ℝ}

namespace Desk

/-- Coefficient for slack use on sites W. -/
abbrev wage (g : Gap H) (W : Finset (H × ℝ)) :=
  (echo W (I := Unit) .one).toll g (0,0)

lemma wage_nonneg (g : Gap H) (W) : 0 ≤ wage g W := toll_nonneg ..

/-- Each leaf also sees information given by π. -/
abbrev plus (D : Desk (H × ℝ) L) (π : L.Arr S) :=
  D.reset fun j => Info.ker π ⊓ D.see j

lemma plus_ahead [TableLaw w] (D : Desk (H × ℝ) L) (π : L.Arr S)
    {W : Finset (H × ℝ)} (h : D.On (· ∈ W)) (m : Modest w.t L) :
    ((D.plus π).play w).Ahead (D.play w * ((echo W S).play w).pull π) := by
  rw [play_pull, ← play_pair]
  refine ahead m (fun x => ?_)
  rw [hear_pair]
  rintro i l k ⟨d,e⟩ j rfl
  change ((echo W S).hear (D.site j) i).r (π i l) (π i k) at e
  unfold echo at e
  rw [hear_span_iff] at e
  exact ⟨e (h j), d j rfl⟩

end Desk

namespace Player

variable [TableLaw w]

lemma Audited.pay_click {W : Finset (H × ℝ)} {P : Player w L}
    (h : P.Audited (· ∈ W)) (m : Modest w.t L) {D : Desk (H × ℝ) L}
    (d : D.On (· ∈ W)) (c : (P * D.play w).Click ε z) :
    (P * D.play w).Attain (z-ε*Desk.wage w.g W) := by
  obtain ⟨S,s,_,⟨_,y,po,dy,rfl⟩,win⟩ := c
  obtain ⟨A,x,a,legal,rfl,col⟩ := h s.small.modest _ po
  -- tickets (original, slack) and extra K
  let M := L ×ₗ S
  let T := M ×ₗ A.K
  have mt : Modest w.t T := (m.prod s.small.modest).prod a.modest
  let f : T.Arr L := fun _ l => l.1.1
  let π : T.Arr S := fun _ l => l.1.2
  let k : T.Arr A.K := fun _ => Prod.snd
  let D' := D.pull f
  let E := A.desk.pull k
  let F := (frozen legal).pull (K := T) fun i l => (k i l,f i l)
  -- Win with both desks seeing slack
  have v : (F * (D'.plus π).play w * (E.plus π).play w).Attain z := by
    let q : M.Arr A.K := fun i l => A.query i l.2
    let x₀ := x.pull (K := Label.one ×ₗ T) (fun i l => (k i l.2,f i l.2))
    let y₀ := y.pull (K := Label.one ×ₗ T) (fun i l => (π i l.2,f i l.2))
    have px : F.permits x₀ := ⟨_,rfl,rfl⟩
    have py : ((D'.plus π).play w).permits y₀ :=
      D.permits_change (S := .one) (L := T) (fun i l => (π i l.2,f i l.2))
        (fun j => Info.ker π ⊓ (D.see j).pull f) (fun _ _ _ _ e => e.2) dy
    refine Desk.test (L := M) q _ ?_ (px.mul py)
      ((Offer.win_equiv (K := M) _ (fun _ => Equiv.prodComm ..)).mpr win)
    intro i l u ne
    by_contra! no
    apply ne (a.sep ?_)
    intro j
    obtain ⟨r,g,c⟩ := no j
    have eq : q i l = q i r := congrArg (A.query i) g
    rw [eq]
    exact c
  -- Split the slack off to its own echo
  let G := Desk.echo W S
  have gain : (F * ((E.play w * D'.play w) * (G.play w).pull π)).Attain z := by
    have sites : (E.pair D').On (· ∈ W) := by
      rintro (j|j); exact a.onSites j; exact d j
    refine ((E.pair D').plus_ahead π sites mt) F ?_
    -- plus need not preserve pair definitionally
    have goal : ((E.pair D').plus π).play w =
        (E.plus π).play w * (D'.plus π).play w := rfl
    rw [goal]
    exact ((Sim.right_comm ..).trans (Sim.assoc ..)).attain v
  have base : ((frozen legal).pull (K := L ×ₗ A.K) (fun _ => Prod.swap) *
      (A.desk.play w).pull (fun _ => Prod.snd)).Forgets P := by
    rintro _ _ ⟨_,_,⟨_,rfl,rfl⟩,⟨_,py,rfl⟩,rfl⟩
    exact col _ py
  -- Attach remaining desks and sum over K
  have pass := (((base.pull (T := M) (fun _ => Prod.fst)).mul
    ((D.play w).pull (fun _ => Prod.fst))).mul ((G.play w).pull (fun _ => Prod.snd)))
  rw [pull_mul,pull_pull,pull_pull,pull_pull,pull_pull] at pass
  apply Attain.par_left (Q := G.play w) (z := z) _ (G.cap s.small (0,0))
  rw [par,pull_mul]
  apply pass.attain
  rw [A.desk.play_pull,D.play_pull]
  exact ((Sim.rassoc ..).trans ((Sim.rassoc ..).right _)).attain gain

lemma Audited.pay {W : Finset (H × ℝ)} (root : (0,0) ∈ W) {P : Player w L}
    (h : P.Audited (· ∈ W)) (m : Modest w.t L) {D : Desk (H × ℝ) L}
    (d : D.On (· ∈ W)) (c : (P * D.play w).Hit ε z) :
    (P * D.play w).Attain (z-ε*Desk.wage w.g W) :=
  Attain.unpad ((Sim.rassoc ..).attain (h.pay_click m (D := D.pair (.leaf (0,0) ⊤))
    (by rintro (j|j); exact d j; exact root)
    ((Sim.assoc ..).click c)))

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
