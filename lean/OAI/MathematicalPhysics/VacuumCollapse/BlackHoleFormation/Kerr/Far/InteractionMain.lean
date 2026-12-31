module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Prices
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.EnergyProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.InteractionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.FarYCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.ShapeBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Nonlinear energy improvement

At each probe, we first control polarized errors in the wave
system; thus we get improved (little-o) curvature costs. We can then
control the sources in the transport equations and thus improve the
remaining connection costs too.

## Polar estimates for the wave system

Ultimately we pair a commuted solution with commuted errors. Recall the
high prices (relative to discrepancy scale ε):

* whole solution at R U; Q component at X R V;
* errors must be small-o at R V and in their P component at y R U.

These are dual in the energy estimate. Testing just whole against whole
would incur a power loss!

For errors we face differentiated products of coefficients and curvature.
In estimating their P component, either we use Q curvature (which saves),
or the better prices of the characteristic-to-characteristic coefficient.
We can pass the projections through the twisted derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

noncomputable section

open SmoothBranching.Ultra Jet
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
open scoped SmoothBranching.Ultra.Grow
variable {d : Drum}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## A pairing with a differentiated product -/

lemma paired_ap (σ : Rep E) (z : ∀ [UIdx], d.zone.Loc)
    (ℓ : Hy (E →L[ℝ] ℝ)) (r : Hy ℝ) (K : Jet d.zone (End E)) (u : Jet d.zone E) (l : Word)
    (h : ∀ a b : Word, a.length + b.length = l.length →
      ℓ ((σ.hom σ).Ys a K z (σ.Ys b u z)) ≺₀ r) :
    ℓ (σ.Ys l (K.ap u) z) ≺₀ r := by
  induction l using List.reverseRecOn generalizing K u with
  | nil => exact h [] [] rfl
  | append_singleton l i ih =>
    simp only [Rep.Ys_append, Rep.Ys_cons, Rep.Ys_nil, Rep.Y_ap σ, Rep.Ys_add, run_add, map_add]
    refine (ih _ _ ?_).add (ih _ _ ?_) <;> intro a b hab
    · simpa only [Rep.Ys_append, Rep.Ys_cons, Rep.Ys_nil] using
        h (a ++ [i]) b (by simp only [List.length_append]; omega)
    · simpa only [Rep.Ys_append, Rep.Ys_cons, Rep.Ys_nil] using
        h a (b ++ [i]) (by simp only [List.length_append]; omega)

lemma Lj_difference (S : Shape E) (K K' : Option Axis → Jet d.zone (End E))
    (u u' : Jet d.zone E) :
    S.Lj K (u - u') = S.Lj K u - S.Lj K' u' -
      ∑ j, ((K j) - K' j).ap (S.spin.Y? j u') := by
  rw [Shape.Lj_sub, sub_sub]
  congr 1
  rw [Shape.Lj, Shape.Lj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Jet.ext fun _ => ?_
  simp only [run_ap, run_add, run_sub, add_apply, sub_apply]
  rw [add_assoc, add_sub_cancel]

namespace Market
variable {s : Market d}

lemma bill_Y {T r : Hy ℝ} {b : Bool} {u : Jet d.zone E}
    (h : Bill s.c.succ T b u r) (σ : Rep E) (j : Option Axis) :
    Bill s.c T b (σ.Y? j u) r :=
  match j with
  | none => h.pred
  | some i => (h.D i).sub (h.pred.map (σ.op i))

lemma tag_Y {T r : Hy ℝ} {b : Bool} {u : Jet d.zone E}
    (h : Bill s.c T b u r) (σ : Rep E) {l : Word} (hl : l.length ≤ s.n) :
    Tag s.c.d l.length T b ‖σ.Ys l u s.p.x‖ r :=
  ⟨h.lo.val_Ys σ l, h.hi.val_Ys σ l hl⟩

/-- Estimate one term of a differentiated product. -/
lemma term {T r r' : Hy ℝ} {b b' : Bool} {K : Jet d.zone (End E)} {u : Jet d.zone E}
    (σ : Rep E) {a c : Word} (ha : a.length ≤ s.n) (hc : c.length ≤ s.n)
    (hac : a.length + c.length ≤ s.n + 1) (hb : (b || b') = true)
    (hK : Bill s.c (boost T) b K r) (hu : Bill s.c T b' u r') :
    ‖((σ.hom σ).Ys a K).ap (σ.Ys c u) s.p.x‖ ≺₀ r * r' * T := by
  have hl : s.n + 1 ≤ 2*s.c.d + 1 := by simp only [Market.c]; omega
  have h := (tag_Y hK (σ.hom σ) ha).mul (tag_Y hu σ hc) (hac.trans hl) .rfl
  rw [hb] at h
  exact Rel.norm_eval h.hi

variable {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {L : Law P W A} {w w' : Wave d P W A}

namespace Rates
variable (r : s.Rates L w w') (h : L.Good)
include r

lemma u_cost {l : Word} (hl : l.length ≤ s.n) :
    ‖L.shape.spin.Ys l (w - w').u s.p.x‖ ≲ s.ε * s.R * s.U :=
  r.u.diff.hi.val_Ys _ _ hl

include h

/-- Pair with an error meeting both dual prices. -/
lemma dual {l : Word} (hl : l.length ≤ s.n) (e : Jet d.zone W)
    (he : ‖e s.p.x‖ ≺₀ s.ε * s.R * s.V)
    (hp : ‖L.shape.p e s.p.x‖ ≺₀ s.ε * (s.y * s.R) * s.U) :
    L.shape.g (L.shape.spin.Ys l (w - w').u s.p.x) (e s.p.x) ≺₀ s.target^2 := by
  let z := L.shape.spin.Ys l (w - w').u
  have hq : ‖L.shape.q z s.p.x‖ ≲ s.ε * (s.X * s.R) * s.V := by
    simp only [z, ← h.shape.Ys_q, Wave.sub_u, Shape.q_sub]
    exact r.v.diff.hi.val_Ys _ _ hl
  refine (Bound.of_ev_eq (.of_forall ((h.shape.loc s.p.x).g_split _ _))).trans_little ?_
  apply Little.add
  · exact (L.shape.pairing _ _).trans_little
      (((u_cost r hl).mul_little hp).trans_bound r.toGood.polar_in)
  · exact (L.shape.pairing _ _).trans_little ((hq.mul_little he).trans_bound s.polar_out)

/-- Main coefficient-error estimate. The three scalar bounds allow the
factor of ε to come from either coefficient or curvature; we also get
a little-o saving from at least one factor. -/
lemma product
    {K : Jet d.zone (End W)} {u : Jet d.zone W} {k p m n : Hy ℝ} {b b' : Bool}
    {l a c : Word} (hl : l.length ≤ s.n)
    (ha : a.length ≤ s.n) (hc : c.length ≤ s.n) (hac : a.length + c.length ≤ s.n + 1)
    (hK : Bill s.c (boost s.G) b K k)
    (hp : Bill s.c (boost s.U) b (L.shape.pp K) p)
    (hu : Bill s.c s.U b' u m)
    (hv : Bill s.c s.V b' (L.shape.q u) n)
    (hb : (b || b') = true)
    (h₁ : k*m ≲ s.ε * s.R)
    (h₂ : p*m ≲ s.ε * (s.y * s.R))
    (h₃ : k*n ≲ s.ε * (s.X * s.R)) :
    L.shape.g (L.shape.spin.Ys l (w - w').u s.p.x)
      ((L.shape.spin.hom L.shape.spin).Ys a K s.p.x (L.shape.spin.Ys c u s.p.x)) ≺₀ s.target^2 := by
  let σ := L.shape.spin
  have hK' := hK.grow (boost_mono r.toGood.discount.bound)
  refine dual r h hl (((σ.hom σ).Ys a K).ap (σ.Ys c u)) ?_ ?_
  · exact (term σ ha hc hac hb hK' (hu.grow r.toGood.inward)).trans_bound (h₁.mul .rfl)
  simp only [σ, Shape.p_ap L.shape (L.shape.spin.Ys c u), ← h.shape.Ys_pp, ← h.shape.Ys_q, run_add]
  refine Rel.norm_add (b := true)
    ((term σ ha hc hac hb hp hu).trans_bound (h₂.mul .rfl)) ?_
  refine Rel.norm_eval (b := true) ?_
  exact ((L.shape.bounded_P s.p.x).mul_little (term σ ha hc hac hb hK' hv)).trans_bound
    (by ugrow [h₃, r.toGood.cross])

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] [CompleteSpace W]

lemma difference_term (j : Option Axis) {l : Word} (hl : l.length ≤ s.n) :
    L.shape.g (L.shape.spin.Ys l (w - w').u s.p.x)
      (L.shape.spin.Ys l ((L.Kj w j - L.Kj w' j).ap (L.shape.spin.Y? j w'.u)) s.p.x)
      ≺₀ s.target^2 := by
  have hp := (r.pp h j).diff
  have hv : Bill s.c s.V true (L.shape.spin.Y? j (L.shape.q w'.u)) (s.X * s.R) :=
    bill_Y r.v_more L.shape.spin j
  rw [← Shape.pp_sub] at hp
  rw [h.shape.Y?_q] at hv
  refine paired_ap _ _ _ _ _ _ _ fun a c he => ?_
  exact product r h (a := a) (c := c) hl (by omega) (by omega) (by omega)
    (r.K h j).diff hp (bill_Y r.u_more _ j) hv rfl
    (by ugrow []) (by ugrow []) (by ugrow [])

omit h in
lemma source_term {l : Word} (hl : l.length ≤ s.n) :
    L.shape.g (L.shape.spin.Ys l (w - w').u s.p.x)
      (L.shape.spin.Ys l (L.sourceW w - L.sourceW w') s.p.x) ≺₀ s.target^2 := by
  have hh := Rel.bound (r.sourceW.diff.hi.val_Ys L.shape.spin _ hl)
  refine (L.shape.pairing _ _).trans_little
    (((u_cost r hl).mul_little (hh.trans_little ?_)).trans_bound r.toGood.polar_in)
  ugrow [r.toGood.cheap, r.toGood.cross]

lemma polar {t : d.Time} (hf : L.Follows w t) (hf' : L.Follows w' t)
    (ht : Ev (s.p.x.val 0 ≤ t.val)) :
    L.shape.Polar (L.Kj w) (w - w').u s.p.x s.n s.target := by
  constructor
  · intro l hl
    let term' (j : Option Axis) :=
      (L.Kj w j - L.Kj w' j).ap (L.shape.spin.Y? j w'.u)
    have he : Around s.p.x (L.shape.Lj (L.Kj w) (w - w').u)
        (L.sourceW w - L.sourceW w' - ∑ j, term' j) := by
      rw [Wave.sub_u, Lj_difference _ _ (L.Kj w')]
      exact ((hf s.p.x ht r.tiny).1.sub (hf' s.p.x ht r.tiny).1).sub (.refl _)
    refine (Bound.of_ev_eq ((he.Ys L.shape.spin l).val.mono
      (fun hi => congrArg (L.shape.g _) hi))).trans_little ?_
    rw [Rep.Ys_sub, Rep.Ys_sum]
    simp only [run_sub, run_sum, map_sub, map_sum]
    exact (source_term r hl).sub (Little.sum fun j _ => difference_term r h j hl)
  · intro j l a c hl ha hc hac
    have hv : Bill s.c s.V false (L.shape.q (w - w').u) (s.ε * (s.X * s.R)) := by
      rw [Wave.sub_u, Shape.q_sub]; exact r.v.diff
    exact product r h hl ha hc hac (r.K h j).left (r.pp h j).left r.u.diff hv rfl
      (by ugrow []) (by ugrow []) (by ugrow [])

end Rates
end Market

/-! ## Transport equations -/

variable {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {L : Law P W A} {w w' : Wave d P W A}
variable {t : d.Time}

namespace Market
variable {s : Market d}

namespace Rates
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A]
    (r : s.Rates L w w') (h : L.Good)
include r h

/-- The extra power of x in the remaining coupling gives the source in
the deep equation a price of G even without improved curvature bounds.
This rate is strictly better than the target. -/
lemma deep_source (hf : L.Follows w t) (hf' : L.Follows w' t)
    (ht : Ev (s.p.x.val 0 ≤ t.val)) :
    ZCap s.p.x s.n true (D d.thread (L.deep (w - w')))
      (s.ε * s.p.A / √(deepWeight s.l s.p.x * s.X)) := by
  rw [Law.deep_sub, D_sub]
  suffices hc : ZCap s.p.x s.n false
      (D d.thread (L.deep w) - D d.thread (L.deep w')) (s.ε * s.G) from
    hc.trans_rel r.toGood.deep_transport
  refine Cap.congr ?_ ((Law.deep_eq h hf _ ht r.tiny).sub (Law.deep_eq h hf' _ ht r.tiny)).symm
  rw [add_sub_add_comm]
  exact (((s.split_bill L).quote.ap r.sourceA one_boost).diff.hi.trans (by ugrow [])).add
    (((r.SR h).ap r.v (boost_mono r.toGood.discount.bound)).diff.hi.trans
      (by ugrow [s.deeper]))

end Rates

/-- Coupling estimate transferring an improved high price for the
curvature difference. Note the coupling coefficient needn't be small;
we use the strict comparison of premiums. -/
lemma coupling {M M' : Jet d.zone (W →L[ℝ] A)} {u u' : Jet d.zone W} {k m : Hy ℝ}
    (h : s.Good)
    (hM : Quote s.c s.ε (boost s.G) false M M' k)
    (hu : Quote s.c s.ε s.V true u u' m)
    (hd : ZCap s.p.x s.n true (u - u') (s.ε * m * s.V)) :
    ZCap s.p.x s.n true (M.ap u - M'.ap u') (s.ε * (k * m) * s.V) := by
  rw [sub_ap]
  exact ((hM.left.ap_improved hu.diff hd h.discount).trans (by ugrow [])).add
    ((hM.diff.ap hu.right (boost_mono h.discount.bound)).hi.trans (by ugrow []))

def bulk (s : Market d) (weak : Bool) [UIdx] : ℝ :=
  s.ε * s.p.A / √(bulkWeight (farWeight s.l) weak s.p.x)

lemma bulk_in (s : Market d) : s.bulk true ≲ s.ε * s.R * s.V := by
  simp only [bulk, bulkWeight, ite_true, R, V, H]
  ugrow [s.X_pos, s.X_eq, weight_far_pos s.l s.p.x]

lemma bulk_out (s : Market d) : s.bulk false ≲ s.ε * (s.X * s.R) * s.V := by
  simp only [bulk, bulkWeight, Bool.false_eq_true, ite_false, R, V, H]
  ugrow [s.X_pos, s.X_eq, weight_far_pos s.l s.p.x]

/-- Improved bulk prices imply the shallow source estimate. The two
couplings are on exactly the same footing: one coefficient saves a
power of x and the other curvature price saves that same power. -/
lemma Rates.shallow_source [FiniteDimensional ℝ P] [FiniteDimensional ℝ A]
    (r : s.Rates L w w') (h : L.Good)
    (hf : L.Follows w t) (hf' : L.Follows w' t)
    (ht : Ev (s.p.x.val 0 ≤ t.val))
    (hu : ZCap s.p.x s.n true (w - w').u (s.bulk true))
    (hv : ZCap s.p.x s.n true (L.v (w - w')) (s.bulk false)) :
    ZCap s.p.x s.n true (D d.thread (w - w').a)
      (s.ε * s.p.A / √(transportWeight s.l s.p.x * s.X)) := by
  rw [Law.v_sub] at hv
  rw [Wave.sub_a, D_sub]
  refine Cap.trans (Cap.congr ?_
    ((Law.shallow_eq hf _ ht r.tiny).sub (Law.shallow_eq hf' _ ht r.tiny)).symm)
    s.shallow_transport
  rw [add_sub_add_comm, add_sub_add_comm]
  refine (r.sourceA.diff.hi.trans_rel ?_).add (Cap.add
    (coupling r.toGood (r.RP h) (r.u.grow r.toGood.inward) (hu.trans s.bulk_in))
    ((coupling r.toGood r.R r.v (hv.trans s.bulk_out)).trans (by ugrow [])))
  exact show _ ≺₀ _ by ugrow [r.toGood.cheap]

end Market

end

/-! ## Apply energy estimates -/
open Filter

public theorem improve {d : Drum} {P W A : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      {L : Law P W A} {w w' : Wave d P W A} {N : ℕ} {ε : Hy ℝ} {t : d.Time}
      (hp : L.Pair w w' N ε false t)
      (hu : ∀ l, EnergyData (w - w').u (farWeight l) true (l.order N) ε t)
      (hv : ∀ l, EnergyData (L.v (w - w')) (farWeight l) false (l.order N) ε t)
      (ha : ∀ l, EnergyData (w - w').a (transportWeight l) false (l.order N) ε t)
      (hd : ∀ l, EnergyData (L.deep (w - w')) (deepWeight l) false (l.order N) ε t)
      (hr : ∀ l, ∀ᶠ p in t.bulk.probes, x p.x ≺ 1 → ∃ y, Prices L w w' l (l.order N) ε p y) :
    L.Costs (w - w') N ε true t := by
  have hn (l : Level) : 0 < l.order N := by have := hp.large; have := l.order_ge N; omega
  have ht : ∀ᶠ p in t.bulk.probes, Ev (p.x.val 0 ≤ t.val) :=
    t.bulk_mem.mono fun _ hm => hm.mono fun h => h.1.2
  let := FiniteDimensional.complete ℝ W
  have hb (l : Level) :
      FarCost (w - w').u (farWeight l) true (l.order N) ε true t ∧
      FarCost (L.v (w - w')) (farWeight l) false (l.order N) ε true t := by
    refine Energy.system (hn l) hp.good.shape (hu l) (hv l) hp.coeff ?_
    filter_upwards [hr l, ht] with p hs htime hx
    obtain ⟨_, r⟩ := hs hx
    exact r.polar hp.good hp.follows hp.follows' htime
  refine ⟨fun l => (hb l).1, fun l => (hb l).2, fun l => ?_, fun l => ?_⟩
  · refine Energy.transport (hn l) (ha l) ⟨l, .inl rfl⟩ ?_
    filter_upwards [hr l, ht, (hb l).1.bulk, (hb l).2.bulk] with p hs htime bu bv hx
    obtain ⟨_, r⟩ := hs hx
    exact r.shallow_source hp.good hp.follows hp.follows' htime
      (bu (x_gate hx)) (bv (x_gate hx))
  · refine Energy.transport (hn l) (hd l) ⟨l, .inr rfl⟩ ?_
    filter_upwards [hr l, ht] with p hs htime hx
    obtain ⟨_, r⟩ := hs hx
    exact r.deep_source hp.good hp.follows hp.follows' htime

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
