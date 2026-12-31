module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilReckon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

/-!
# Post-superposition chart covariance and the gauge wave

Algebraic core of `post` (see proof guide in `Canon.Compare`).
Work over a differential algebra with
prices W and retarded wave estimates. The self link M at degree 0
will encode slow variation; at degree 1 retarded conormal waves. D
costs 1 unit of W and has degree 0.

* Dataset: two background sheets (actual and canonical),
  related by the chart law, and two compatible forcing targets;
  all with their first variations, in the dual algebra.
* Prove quantitative recovery of linearized stress, including the
  gap estimate by constraint propagation. For the off-shell errors
  cut the cost filtration and apply the exact vacuum identities.
* The difference of the variations (after chart correction and lift)
  therefore satisfies the homogeneous linearized Einstein equation to
  high precision. Subtract a gauge wave by solving the vector equation
  in degree 1, leaving an error of high precision (`pure_gauge`).

The prices (exponents):

* Work through variation using `W.dual 1` to price the waves, but
  `W.dual variationGap` to price errors. `W.dual k` allows k extra for
  the variation compared with the nominal price.
* q is just more generous than the tolerance of `Certified`,
  allowing in particular for superposition losses. q, and even
  q + variationGap, are very negative compared to the allowances
  in pricing waves (201000, …, 207000 are round budgets absorbing
  costs of their predecessors, of chart actions, energies, etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Post

set_option autoImplicit false
open scoped Price Reckon

open ER DualNumber
open ER.Sheet (wave)
open scoped Accelerate Reckon.DualCache

variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type}

section Data
variable (W : Worth R) {D : Diff (Fin 4) R} (M : RateLink 0 D D)

def Estimate (P : (ι → R) → (ι → R)) (k : ℝ) : Prop :=
  ∀ u, M.vec 1 u u → ∀ p, W.vec p (P u) → W.vec (p+k) u

def Solve (P : (ι → R) → (ι → R)) : Prop :=
  ∀ f, M.vec 1 f f → ∃ u, M.vec 1 u u ∧ P u = f

/-- Degree-one solvability and energy bounds (at the nominal sheet). -/
structure Retarded (s : Sheet R) : Prop where
  solve : Solve M (fun u => s.linF D (wave u))
  vector : Solve M (s.xAux D)
  energy : Estimate W M (fun u => s.linF D (wave u)) 10
  energy_c : Estimate W M (s.cAux D) 10
  energy_x : Estimate W M (s.xAux D) 10

variable [Epoch]

/-- Working cut tolerance. -/
@[price_unfold] def q : ℝ := -1.969 * Ep.b

variable (D) in
structure Rates : Prop where
  slope : W.Slope 1 D
  cut : ∃ S : Type, ∃ _ : CommRing S, ∃ _ : Algebra ℚ S,
    ∃ E : Diff (Fin 4) S, ∃ P : RateLink 1 D E, W.Cut q P

variable (D) in
def Scaled (s : Sheet R) : Prop :=
  ∃ m n, s.Scaled D m n ∧ W.pay 0 m ∧ W.pay 0 n

structure Background (s : Sheet R[ε]) : Prop where
  paid : s.Funded (W.dual 1) 1
  scaled : Scaled (W.dual variationGap) D.onDual s
  admissible : M.Fields s.fst s.fst
  variation : M.vec 0 s.snd s.snd

/-- Background in two gauges, before and after infinitesimal chart change;
these inputs will be obtained from `Clean`. -/
structure Pair (a c : Sheet R[ε]) (v : Four R) (l : R) : Prop where
  actual : Background W M a
  canon : Background W M c
  chart : a.Repositions D c v l
  v_cost : W.vec 1 v
  l_cost : W.pay 1 l
  v_adm : M.vec 0 v v
  l_adm : M.rel 0 l l
  lam : (W.dual variationGap).pay q a.lam
  f : (W.dual variationGap).vec q a.f
  C : (W.dual variationGap).vec q (a.C D.onDual)
  F : (W.dual variationGap).vec q (a.F D.onDual)
  lam_zero : c.lam.snd = 0
  f_zero : sndV c.f = 0
  C_zero : sndV (c.C D.onDual) = 0

structure Source (s : Sheet R[ε]) (t : Targets R[ε]) : Prop where
  force : (W.dual 1).vec 201000 t.f
  force_adm : (M.dual 0).vec 1 t.f t.f
  gauge_adm : (M.dual 0).vec 1 t.g t.g
  matches_eq : (W.dual variationGap).vec q (t.matchErr D.onDual s)
  divergence : (W.dual variationGap).vec q (t.divErr D.onDual s)

/-- Compatible triples in each gauge, also linked by covariance. Like
`Sealed` (and `Certified`), here after superposition. -/
structure Sources (a c : Sheet R[ε]) (v : Four R) (A C : Targets R[ε])
    (lift : Ten R) : Prop where
  actual : Source W M a A
  canon : Source W M c C
  force : fstV C.f = fstV A.f
  lift_cost : W.vec 201000 lift
  lift_adm : M.vec 1 lift lift
  covariance : (W.dual variationGap).vec q
    (covErr D.onDual c (pairVar 0 v) A C (pairVar 0 lift))

structure Sol (s : Sheet R[ε]) (t : Targets R[ε]) (u : Ten R[ε]) : Prop where
  admissible : (M.dual 0).vec 1 u u
  equation : s.linF D.onDual (wave u) = t.f

end Data

/-! ## Cutting at tolerance q -/
variable {W : Worth R} {D : Diff (Fin 4) R} {M : RateLink 0 D D}

lemma both {k p : ℝ} {u : ι → R[ε]} :
    (W.dual k).vec p u ↔ W.vec p (fstV u) ∧ W.vec (p+k) (sndV u) :=
  forall_and

lemma Scaled.first {k : ℝ} {s : Sheet R[ε]}
    (h : Scaled (W.dual k) D.onDual s) : Scaled W D s.fst := by
  obtain ⟨m, n, hs, hm, hn⟩ := h
  exact ⟨m.fst, n.fst, ⟨congrArg TrivSqZeroExt.fst hs.mul,
    fun i => congrArg TrivSqZeroExt.fst (hs.grad i)⟩, hm.1, hn.1⟩

section Vacuum
variable [Epoch]

lemma Rates.dual (r : Rates W D) (k : ℝ) : Rates (W.dual k) D.onDual where
  slope := r.slope.dual k
  cut := by
    obtain ⟨_, _, _, _, _, c⟩ := r.cut
    exact ⟨_, inferInstance, inferInstance, _, _, c.dual k⟩

variable (W D) in
/-- Vacuum within tolerance. In the canonical gauge, instead of first
checking the reduced equation we bound Einstein directly by covariance
(`Pair.canon_vac`). -/
structure Vacuum (s : Sheet R) : Prop where
  paid : s.Funded W 1
  scaled : Scaled W D s
  lam : W.pay q s.lam
  f : W.vec q s.f
  C : W.vec q (s.C D)
  ein : W.vec (q+2) (s.ein D)

lemma Vacuum.first {k : ℝ} {s : Sheet R[ε]}
    (h : Vacuum (W.dual k) D.onDual s) : Vacuum W D s.fst where
  paid := (Sheet.funded_dual.mp h.paid).1
  scaled := h.scaled.first
  lam := h.lam.1
  f := (both.mp h.f).1
  C := by simpa only [h.paid.dual_C] using! (both.mp h.C).1
  ein := by simpa only [h.paid.dual_ein] using! (both.mp h.ein).1

/-- Wave-to-Einstein defect and linearized conservation, by exact vacuum
identities in the rate quotient. -/
lemma Vacuum.errors {s : Sheet R} (h : Vacuum W D s) (r : Rates W D)
    {u : Ten R} {p : ℝ} (hu : W.vec p u) :
    W.vec (p+2+q) (s.unacc (s.linF D (wave u)) -
      (s.linEin D (wave u) + s.B D (s.linC D (wave u)))) ∧
    W.vec (p+3+q) (s.div D (s.linEin D (wave u))) := by
  obtain ⟨S, _, _, E, P, c⟩ := r.cut
  obtain ⟨t, f, gt⟩ := c.fields h.paid
  obtain ⟨m, n, hs, hm, hn⟩ := h.scaled
  obtain ⟨_, hm'⟩ := c.domain.mp hm
  obtain ⟨_, hn'⟩ := c.domain.mp hn
  have scale := c.single.scaled f hs hm' hn'
  have v : t.Vacuum E :=
    (gt.vac_iff
      ((c.small f.lam).mp (h.lam.mono (by price)))
      ((c.small_vec f.f).mp (h.f.mono (by price)))).mpr
      ⟨(c.small_vec f.C).mp (h.C.mono (by price)),
        (c.small_vec f.ein).mp (h.ein.mono (by price))⟩
  obtain ⟨w, g⟩ := c.repr hu
  constructor
  · refine (c.small_vec ?_).mpr (sub_eq_zero.mpr (v.unacc_linF gt w))
    reckon only [f, g]
  · refine (c.small_vec ?_).mpr (v.div_linEin gt scale w)
    reckon only [f, g]

variable {a c : Sheet R[ε]} {v : Four R} {l : R} [ladd : Ladder]

include ladd

lemma Background.grade (h : Background W M a) :
    a.Funded (W.dual variationGap) 1 := by
  obtain ⟨h₁, h₂⟩ := Sheet.funded_dual.mp h.paid
  exact Sheet.funded_dual.mpr ⟨h₁, h₂.mono (by price)⟩

lemma Pair.actual_vac (h : Pair W M a c v l) (r : Rates W D) :
    Vacuum (W.dual variationGap) D.onDual a where
  paid := h.actual.grade
  scaled := h.actual.scaled
  lam := h.lam
  f := h.f
  C := h.C
  ein := by
    rw [show a.ein D.onDual = a.unacc (a.F D.onDual) + a.f -
        a.B D.onDual (a.C D.onDual) - a.lam • a.g by
          rw [h.actual.paid.unacc_F]; abel]
    reckon only [h.actual.grade, (r.dual variationGap).slope, h.F, h.f, h.C, h.lam]

lemma Pair.canon_vac (h : Pair W M a c v l) (r : Rates W D) :
    Vacuum (W.dual variationGap) D.onDual c := by
  have hv := h.actual_vac r
  have hc := h.canon.grade
  refine ⟨hc, h.canon.scaled, ?_, ?_, ?_, ?_⟩
  · constructor
    · change W.pay q c.fst.lam; rw [h.chart.same]; exact hv.first.lam
    · rw [h.lam_zero]; exact W.zero'
  · rw [both, h.f_zero]
    refine ⟨?_, .zero⟩
    change W.vec q c.fst.f
    rw [h.chart.same]
    exact hv.first.f
  · rw [both, h.C_zero]
    refine ⟨?_, .zero⟩
    rw [hc.dual_C, h.chart.same]
    exact hv.first.C
  · obtain ⟨_, _, hs, -⟩ := hv.first.scaled
    rw [h.chart.ein hv.paid.toGood hs]
    refine hv.ein.add (fun i => ⟨W.zero', ?_⟩)
    change W.pay _ (lieTen D v (a.fst.ein D) i)
    reckon only [r.slope, h.v_cost, hv.first.ein]

end Vacuum

section
variable {S : Type} [CommRing S] [Algebra ℚ S] {E : Diff (Fin 4) S} {P : RateLink 0 D E}

lemma fields_zero {x : Sheet R} {y : Sheet S} :
    P.Fields x y ↔ P.vec 0 x y ∧ P.vec 0 x.u y.u ∧ P.rel 0 x.r y.r := by
  constructor
  · rintro ⟨g, a, l, f, u, r⟩
    refine ⟨?_, u, r⟩
    rw [mul_zero] at l f
    rintro (i | i | _ | i)
    · exact g i
    · exact a i
    · exact l
    · exact f i
  · exact fun ⟨h, u, r⟩ => ⟨fun _ => h _, fun _ => h _,
      by rw [mul_zero]; exact h _, by rw [mul_zero]; exact fun _ => h _, u, r⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fields_dual {x : Sheet R[ε]} {y : Sheet S[ε]}
    (hx : x.Good) (hy : y.Good) (h : P.Fields x.fst y.fst) (g : P.vec 0 x.snd y.snd) :
    (P.dual 0).Fields x y := by
  have m : P.vec 0 x.snd.g y.snd.g := fun i => g _
  refine fields_zero.mpr ⟨(fun i => ⟨(fields_zero.mp h).1 i, by rw [add_zero]; exact g i⟩), ?_, ?_⟩
  · rw [hx.dual_u, hy.dual_u]
    unfold withU withVar
    reckon only [h.u, m]
  · rw [hx.dual_r, hy.dual_r]
    unfold withR
    reckon only [h.r, h.u, m]

end

lemma Background.fields [Epoch] {a : Sheet R[ε]} (h : Background W M a) :
    (M.dual 0).Fields a a :=
  fields_dual h.paid.toGood h.paid.toGood h.admissible h.variation

/-! ## Dual retarded estimates and lifting solutions -/

variable {u : ι → R[ε]} {k p : ℝ}

lemma adm : (M.dual 0).vec p u u ↔
    M.vec p (fstV u) (fstV u) ∧ M.vec p (sndV u) (sndV u) := by
  refine Iff.trans (b := M.vec p (fstV u) (fstV u) ∧ M.vec (p+0) (sndV u) (sndV u))
    forall_and ?_
  rw [add_zero]

omit [CommRing R] [Algebra ℚ R] in
lemma dual_ext {v : ι → R[ε]} (h : fstV u = fstV v) (k : sndV u = sndV v) : u = v :=
  funext fun i => TrivSqZeroExt.ext (congrFun h i) (congrFun k i)

/-- Triangular system on nominal and varied equations. -/
structure System (P : (ι → R) → ι → R)
    (L : (ι → R[ε]) → ι → R[ε]) : Prop where
  add (x y) : L (x+y) = L x + L y
  fst (x) : fstV (L x) = P (fstV x)
  shadow (y) : L (pairVar 0 y) = pairVar 0 (P y)

namespace System
variable {P : (ι → R) → ι → R} {L : (ι → R[ε]) → ι → R[ε]}

omit [Algebra ℚ R] in
lemma snd (s : System P L) (x y : ι → R) :
    sndV (L (pairVar x y)) = sndV (L (pairVar x 0)) + P y := by
  have h : pairVar x y = pairVar x 0 + pairVar 0 y :=
    funext fun _ => TrivSqZeroExt.ext (add_zero _).symm (zero_add _).symm
  rw [h, s.add, s.shadow]
  rfl

lemma estimate (s : System P L) (e : Estimate W M P 10)
    (c : ∀ x b, (W.dual k).vec b x → (W.dual k).vec (b+2) (L x)) :
    Estimate (W.dual k) (M.dual 0) L 22 := by
  intro u hu p h
  obtain ⟨ad, ad'⟩ := adm.mp hu
  obtain ⟨h₁, h₂⟩ := both.mp h
  rw [s.fst] at h₁
  have fst := e _ ad _ h₁
  obtain ⟨_, hz⟩ := both.mp (c (pairVar (fstV u) 0) _ (both.mpr ⟨fst, show W.vec _ 0 from .zero⟩))
  have w : W.vec (p+10+2+k) (P (sndV u)) := by
    rw [eq_sub_of_add_eq' (s.snd (fstV u) (sndV u)).symm]
    exact (h₂.mono (by price)).sub hz
  exact both.mpr ⟨fst.mono (by price), (e _ ad' _ w).mono (by price)⟩

lemma of_shadow (D : Diff (Fin 4) R) (add : ∀ x y, L (x+y) = L x + L y)
    (map : ∀ p x y, (RateLink.shadow D).vec p x y →
      (RateLink.shadow D).vec (p+2*0) (L x) (P y)) : System P L := by
  simp only [mul_zero, add_zero] at map
  exact ⟨add,
    fun x => RateLink.shadow_zero.mp (map 0 x _ (RateLink.shadow_zero.mpr rfl)),
    fun y => RateLink.shadow_one.mp (map 1 _ y (RateLink.shadow_one.mpr rfl))⟩

end System

variable {s : Sheet R[ε]}

lemma sysF (h : s.Good) (D : Diff (Fin 4) R) :
    System (fun x => s.fst.linF D (wave x)) (fun x => s.linF D.onDual (wave x)) :=
  .of_shadow D
    (fun _ _ => by rw [(Sheet.wave_linear D.onDual).add, (h.linF_linear _).add])
    (fun _ _ _ r => (h.shadow D).linF r.wave)

lemma sysEin (h : s.Good) (D : Diff (Fin 4) R) :
    System (fun x => s.fst.linEin D (wave x)) (fun x => s.linEin D.onDual (wave x)) :=
  .of_shadow D
    (fun _ _ => by rw [(Sheet.wave_linear D.onDual).add, (h.linEin_linear _).add])
    (fun _ _ _ r => (h.shadow D).linEin r.wave)

lemma sysC (h : s.Good) (D : Diff (Fin 4) R) :
    System (s.fst.cAux D) (s.cAux D.onDual) :=
  .of_shadow D (h.cAux_linear _).add (fun _ _ _ r => (h.shadow D).cAux r)

variable [Epoch]
section Propagation

variable {t : Targets R[ε]} {U : Ten R[ε]}

/-- Given a nominal retarded solution, solve through variation. -/
lemma Source.solve (h : Source W M s t) (b : Background W M s)
    (e : Retarded W M s.fst)
    {x : Ten R} (hx : M.vec 1 x x) (eq : s.fst.linF D (wave x) = fstV t.f) :
    ∃ u, Sol M s t u ∧ fstV u = x := by
  let L y := s.linF D.onDual (wave y)
  have adm₀ : (M.dual 0).vec 1 (pairVar x 0) (pairVar x 0) :=
    adm.mpr ⟨hx, RateLink.vec.zero⟩
  have hz : (M.dual 0).vec 1 (L (pairVar x 0)) (L (pairVar x 0)) := by
    unfold L; reckon only [b.fields, adm₀]
  obtain ⟨y, hy, eqy⟩ := e.solve _ ((adm.mp h.force_adm).2.sub (adm.mp hz).2)
  have sys := sysF b.paid.toGood D
  refine ⟨pairVar x y, ⟨adm.mpr ⟨hx, hy⟩, ?_⟩, rfl⟩
  exact dual_ext ((sys.fst _).trans eq) ((sys.snd _ _).trans (eq_sub_iff_add_eq'.mp eqy))

structure Controlled (W : Worth R) (D : Diff (Fin 4) R)
    (s : Sheet R[ε]) (t : Targets R[ε]) (u : Ten R[ε]) : Prop where
  cost : (W.dual 1).vec 202000 u
  constraint : (W.dual variationGap).vec (q+203000) (s.linC D.onDual (wave u) - t.g)
  stress : (W.dual variationGap).vec (q+204000) (s.linEin D.onDual (wave u) - t.p)

lemma Sol.cost (z : Sol M s t U) (r : Rates W D) (h : Source W M s t)
    (b : Background W M s) (e : Retarded W M s.fst) :
    (W.dual 1).vec 202000 U := by
  have g := (sysF b.paid.toGood D).estimate (k := 1) e.energy (fun x p hx => by
    reckon only [b.paid, (r.dual 1).slope, hx])
  exact (g U z.admissible 201000 (by dsimp only; rw [z.equation]; exact h.force)).mono (by price)

variable [ladd : Ladder]

include ladd

lemma Sol.control (z : Sol M s t U) (r : Rates W D) (h : Source W M s t)
    (b : Background W M s) (e : Retarded W M s.fst)
    (vac : Vacuum (W.dual variationGap) D.onDual s) :
    Controlled W D s t U := by
  have paid := vac.paid
  have r' := r.dual variationGap
  have cost := z.cost r h b e
  have low : (W.dual variationGap).vec 202000 U :=
    fun i => ⟨(cost i).1, (cost i).2.mono (by price)⟩

  -- Defect is small; taking divergence gives a small wave source.
  let gap := s.linC D.onDual (wave U) - t.g
  let debt := s.linEin D.onDual (wave U) - t.p
  have err : (W.dual variationGap).vec (202000+2+q) (debt + s.B D.onDual gap) := by
    have a := (vac.errors r' low).1
    rw [z.equation] at a
    convert a.neg.sub (h.matches_eq.mono (by price)) using 1
    unfold gap debt Targets.matchErr
    rw [(paid.B_linear _).sub]; abel
  have pr : (W.dual variationGap).vec (q+202100) (s.div D.onDual (s.B D.onDual gap)) := by
    have div : (W.dual variationGap).vec (202000+3+q) (s.div D.onDual debt) := by
      unfold debt
      rw [(paid.div_linear _).sub]
      exact (vac.errors r' low).2.sub (h.divergence.mono (by price))
    rw [← add_sub_cancel_left debt (s.B D.onDual gap), (paid.div_linear _).sub]
    reckon only [r'.slope, paid, err, div]
  have force : (W.dual variationGap).vec (q+202100) (s.cAux D.onDual gap) := by
    rw [paid.cAux_eq]
    reckon only [paid, pr]

  -- Auxiliary wave forces gap small hence stress recovery.
  have g : Estimate (W.dual variationGap) (M.dual 0) (s.cAux D.onDual) 22 :=
    (sysC paid.toGood D).estimate e.energy_c fun x p hx => by
      reckon only [r'.slope, paid, hx]
  have adm : (M.dual 0).vec 1 gap gap := by
    unfold gap; reckon only [b.fields, z.admissible, h.gauge_adm]
  have small := g gap adm _ force
  refine ⟨cost, small.mono (by price), ?_⟩
  change (W.dual variationGap).vec _ debt
  rw [← add_sub_cancel_right debt (s.B D.onDual gap)]
  reckon only [r'.slope, paid, small, err]

end Propagation

/-! ## Pure gauge test -/

variable [ladd : Ladder]

include ladd

lemma pure_gauge {s : Sheet R} (r : Rates W D) (h : Vacuum W D s)
    (ready : M.Fields s s) (e : Retarded W M s) {u : Ten R}
    (adm : M.vec 1 u u) (cost : W.vec 205000 u)
    (err : W.vec (q+variationGap+205000) (s.linEin D (wave u))) :
    ∃ V, M.vec 1 V V ∧ W.vec 206000 V ∧
      W.vec (q+variationGap+207000) (u - s.J D V) := by
  obtain ⟨_, _, hs, -⟩ := h.scaled
  let f := Raw.mv s.u (s.r • s.linC D (wave u))
  have fm : M.vec 1 f f := by unfold f; reckon only [ready, adm]
  obtain ⟨V, vm, src⟩ := e.vector f fm
  have vc : W.vec 206000 V := by
    refine (e.energy_x V vm 205100 ?_).mono (by price)
    rw [src]; unfold f; reckon only [r.slope, h.paid, cost]
  refine ⟨V, vm, vc, ?_⟩

  -- Subtract this gauge solution: Lorenz constraint zero.
  let w := u - s.J D V
  have wc : W.vec 206100 w := by
    unfold w; reckon only [cost, vc, h.paid, r.slope]
  have wm : M.vec 1 w w := by unfold w; reckon only [adm, vm, ready]
  have gap : s.linC D (wave w) = 0 := by
    unfold w
    rw [(Sheet.wave_linear D).sub, (h.paid.linC_linear D).sub,
      h.paid.linC_J hs, src]
    unfold f
    rw [h.paid.inv.mv_mv, smul_smul, h.paid.mul, one_smul, sub_self]

  -- Reduced wave small, so energy applies.
  have debt : W.vec (q+variationGap+206500) (s.linEin D (wave w)) := by
    unfold w
    rw [(Sheet.wave_linear D).sub, (h.paid.linEin_linear D).sub, h.paid.linEin_J hs]
    reckon only [vc, err, h.ein, r.slope]
  have defect := (h.errors r wc).1
  rw [gap, (h.paid.B_linear D).zero, add_zero] at defect
  have res : W.vec (q+variationGap+206500) (s.unacc (s.linF D (wave w))) := by
    simpa only [sub_add_cancel] using (defect.mono (by price)).add debt
  refine (e.energy w wm (q+variationGap+206500) ?_).mono (by price)
  change W.vec _ (s.linF _ _)
  rw [← h.paid.acc_unacc (s.linF _ _)]
  reckon only [r.slope, h.paid, res]

/-! ## Chart comparison -/

omit [Epoch] ladd in
lemma lie_upper (D : Diff (Fin 4) R) (v : Four R) (x : Ten R[ε]) :
    lieTen D.onDual (pairVar 0 v) x = pairVar 0 (lieTen D v (fstV x)) := by
  have m : (RateLink.shadow D).vec 1 (pairVar 0 v) v :=
    RateLink.shadow_one.mpr rfl
  have n : (RateLink.shadow D).vec 0 x (fstV x) :=
    RateLink.shadow_zero.mpr rfl
  exact (RateLink.shadow_one (D := D)).mp (by simpa using m.lieTen n)

variable {a c : Sheet R[ε]} {v : Four R} {l : R} {A C : Targets R[ε]}
  {U T : Ten R[ε]} {lift : Ten R}

-- Residual variation: canonical minus actual after chart and source lift.

def residual (D : Diff (Fin 4) R) (a : Sheet R[ε]) (v : Four R) (l : R)
    (U T : Ten R[ε]) (lift : Ten R) : Ten R :=
  sndV T - (sndV U + a.fst.act D v l (fstV U)) - lift

/-- Subtract the recovered linearized Einstein equations across gauges. -/
lemma Sources.conjugate (src : Sources W M a c v A C lift)
    (r : Rates W D) (b : Pair W M a c v l)
    (eq : fstV T = fstV U)
    (ac : Controlled W D a A U)
    (cc : Controlled W D c C T) :
    W.vec (q+variationGap+205000)
      (a.fst.linEin D (wave (residual D a v l U T lift))) := by
  let u := residual D a v l U T lift
  let Ea := a.linEin D.onDual (wave U)
  let Ec := c.linEin D.onDual (wave T)
  let v' := pairVar 0 v
  have id : pairVar 0 (a.fst.linEin D (wave u)) =
      covErr D.onDual c v' A C (pairVar 0 lift) + (Ec - C.p) -
      (Ea - A.p) - lieTen D.onDual v' (Ea - A.p) := by
    have eqn : pairVar 0 u =
        T - (U + pairVar 0 (a.fst.act D v l (fstV U))) - pairVar 0 lift := by
      refine funext fun i => TrivSqZeroExt.ext ?_ rfl
      change 0 = fstV T i - (fstV U i + 0) - 0
      rw [eq, add_zero, sub_self, sub_zero]
    have ga := b.actual.paid.toGood
    have gc := b.canon.paid.toGood
    obtain ⟨_, _, hs, -⟩ := b.actual.scaled.first
    rw [← b.chart.same, ← (sysEin gc D).shadow, eqn,
      (Sheet.wave_linear D.onDual).sub, (Sheet.wave_linear D.onDual).sub,
      (gc.linEin_linear _).sub, (gc.linEin_linear _).sub,
      b.chart.linEin ga hs, ← (sysEin ga D).fst, ← lie_upper,
      (lieTen_linear _ _).sub]
    unfold covErr v' Ea Ec
    abel
  have pay : (W.dual variationGap).vec (q+204100)
      (pairVar 0 (a.fst.linEin D (wave u))) := by
    rw [id]; unfold v' Ea Ec
    have hv : (W.dual variationGap).vec 0 (pairVar 0 v) :=
      fun i => ⟨W.zero', (b.v_cost i).mono (by price)⟩
    reckon only [src.covariance, ac.stress, cc.stress, hv, (r.dual variationGap).slope]
  exact (both.mp pay).2.mono (by price)

/-- Both solves through variation, their constraint and stress estimates,
and comparison by the chart law modulo a retarded gauge wave. -/
theorem compare (r : Rates W D) (b : Pair W M a c v l)
    (e : Retarded W M a.fst) (src : Sources W M a c v A C lift) :
    ∃ U T V, Sol M a A U ∧ Sol M c C T ∧ fstV T = fstV U ∧
      Controlled W D a A U ∧ Controlled W D c C T ∧
      M.vec 1 V V ∧ W.vec 206000 V ∧
      W.vec (q+variationGap+207000) (residual D a v l U T lift - a.fst.J D V) := by
  obtain ⟨x, hx, eq⟩ := e.solve _ (adm.mp src.actual.force_adm).1
  have ec : Retarded W M c.fst := by rw [b.chart.same]; exact e
  obtain ⟨U, su, rfl⟩ := src.actual.solve b.actual e hx eq
  obtain ⟨T, st, same⟩ := src.canon.solve b.canon ec hx
    (by rw [b.chart.same, src.force]; exact eq)
  have ha := b.actual_vac r
  have ac := su.control r src.actual b.actual e ha
  have cc := st.control r src.canon b.canon ec (b.canon_vac r)
  let u := residual D a v l U T lift
  have adm' : M.vec 1 u u := by
    unfold u residual
    reckon only [hx, (adm.mp su.admissible).2, (adm.mp st.admissible).2,
      b.v_adm, b.l_adm, b.actual.admissible, src.lift_adm]
  have cost : W.vec 205000 u := by
    unfold u residual
    reckon only [(both.mp ac.cost).1, (both.mp ac.cost).2, (both.mp cc.cost).2,
      b.v_cost, b.l_cost, ha.first.paid, r.slope, src.lift_cost]
  obtain ⟨V, hV⟩ := pure_gauge r ha.first b.actual.admissible e adm' cost
    (src.conjugate r b same ac cc)
  exact ⟨U, T, V, su, st, same, ac, cc, hV⟩

omit ladd [Epoch]

/-! ## Transferring seal errors and dual formulas -/

inductive ErrorIndex
  | matchA (i : IdS)
  | divA (i : Fin 4)
  | matchC (i : IdS)
  | divC (i : Fin 4)
  | cov (i : IdS)

/-- The seal errors as a single vector. -/
def errors (D : Diff (Fin 4) R) (a c : Sheet R[ε]) (v : Four R)
    (s : Ink → R) : ErrorIndex → R[ε]
  | .matchA i => (Ink.actual s).matchErr D.onDual a i
  | .divA i => (Ink.actual s).divErr D.onDual a i
  | .matchC i => (Ink.canon s).matchErr D.onDual c i
  | .divC i => (Ink.canon s).divErr D.onDual c i
  | .cov i => covErr D.onDual c (pairVar 0 v) (Ink.actual s)
              (Ink.canon s) (pairVar 0 fun j => s (.lift j)) i

set_option backward.isDefEq.respectTransparency.types false in
theorem errors_link {S : Type} [CommRing S] [Algebra ℚ S] {E : Diff (Fin 4) S}
    {P : RateLink 0 D E} {y z : Sheet S[ε]} {w : Four S}
    (ha : (P.dual 0).Fields a y) (hc : (P.dual 0).Fields c z) (hv : P.vec 0 v w)
    {s : Ink → R} {t : Ink → S} (hs : P.vec 1 s t) :
    (P.dual 0).vec 1 (errors D a c v s) (errors E y z w t) := by
  intro i
  cases i <;> dsimp only [errors, Targets.matchErr, Targets.divErr, covErr,
    pairVar, Ink.actual, Ink.canon] <;> reckon only [ha, hc, hv, hs]

set_option backward.isDefEq.respectTransparency.types false in
theorem sources_of_errors [Epoch] {s : Ink → R}
    (cost : W.vec 201000 s) (adm : M.vec 1 s s)
    (h : (W.dual variationGap).vec q (errors D a c v s)) :
    Sources W M a c v (Ink.actual s) (Ink.canon s) (fun i => s (.lift i)) := by
  refine ⟨⟨?_, ?_, ?_, fun i => h (.matchA i), fun i => h (.divA i)⟩,
    ⟨?_, ?_, ?_, fun i => h (.matchC i), fun i => h (.divC i)⟩,
    rfl, fun _ => cost _, fun _ => adm _, fun i => h (.cov i)⟩
  all_goals dsimp only [Ink.actual, Ink.canon]; reckon only [cost, adm]

lemma errors_of_sealed [Epoch] {a c : Sheet DGerm} {v : Four Germ}
    {s : Ink → Germ} (h : Sealed 1 p a c v s) :
    (dCost 1).vec p (errors (Diff.jet _ _) a c v s) := by
  rintro (i | i | i | i | i)
  · exact h.actual.matches_eq i
  · exact h.actual.divergence i
  · exact h.canon.matches_eq i
  · exact h.canon.divergence i
  · exact h.covariance i

variable {σ : Type}

/-- Evaluate a vector of dual-valued families. -/
def down (i : σ) (x : ι → (σ → R)[ε]) : ι → R[ε] :=
  fun j => ⟨(x j).fst i, (x j).snd i⟩

section
variable (D) {x y : Sheet (σ → R)[ε]}

lemma down_iff {i : σ} {f : ι → (σ → R)[ε]} {g : ι → R[ε]} :
    ((RateLink.atPi D i).dual 0).vec p f g ↔ down i f = g :=
  ⟨fun h => funext fun j => TrivSqZeroExt.ext (h j).1 (h j).2,
    by rintro rfl; exact fun _ => ⟨rfl, rfl⟩⟩

lemma down_good : x.Good ↔ ∀ i, Sheet.Good (down i x) := by
  simp only [Sheet.good_dual, Sheet.good_pi]
  rfl

lemma down_fields (hx : x.Good) (i : σ) :
    ((RateLink.atPi D i).dual 0).Fields x (down i x) :=
  fields_dual hx (down_good.mp hx i) ((Sheet.good_dual.mp hx).pi_link D i) (fun _ => rfl)

lemma down_C (hx : x.Good) (i : σ) :
    down i (x.C D.pi.onDual) = Sheet.C (down i x) D.onDual :=
  (down_iff D).mp (down_fields D hx i).C

lemma down_linC (hx : x.Good) (i : σ) (u : Ten (σ → R)[ε]) :
    down i (x.linC D.pi.onDual (wave u)) =
      Sheet.linC (down i x) D.onDual (wave (down i u)) :=
  (down_iff D).mp <| (down_fields D hx i).linC
    ((down_iff D (p := 0)).mpr rfl).wave

lemma down_F (hx : x.Good) (i : σ) :
    down i (x.F D.pi.onDual) = Sheet.F (down i x) D.onDual :=
  (down_iff D).mp (down_fields D hx i).F

lemma down_linF (hx : x.Good) (i : σ) (u : Ten (σ → R)[ε]) :
    down i (x.linF D.pi.onDual (wave u)) =
      Sheet.linF (down i x) D.onDual (wave (down i u)) :=
  (down_iff D).mp <| (down_fields D hx i).linF
    ((down_iff D (p := 0)).mpr rfl).wave

lemma down_errors (hx : x.Good) (hy : y.Good) (v : Four (σ → R)) (s : Ink → σ → R) (i : σ) :
    down i (errors D.pi x y v s) =
      errors D (down i x) (down i y) (evalPi v i) (evalPi s i) :=
  (down_iff D).mp (errors_link (down_fields D hx i) (down_fields D hy i)
    (fun _ => rfl) (fun _ => rfl))

end

lemma down_vec {f : ι → (σ → R)[ε]} (h : ∀ i, (W.dual k).vec p (down i f)) :
    (W.pi.dual k).vec p f :=
  fun j => ⟨fun i => (h i j).1, fun i => (h i j).2⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Post
